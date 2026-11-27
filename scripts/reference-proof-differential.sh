#!/usr/bin/env bash
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$workspace/scripts/reference-memory-guard.sh"
reference_use_gate_reading_mode
reference_enter_whole_job "$@"
source "$workspace/scripts/reference-pins.sh"
source "$workspace/scripts/reference-cache.sh"
k_checkout=${K_CHECKOUT:-"$workspace/k"}
imp_checkout=${IMP_SEMANTICS_CHECKOUT:-"$workspace/imp-semantics"}
kompile=${K_KOMPILE:-}
kprove=${K_KPROVE:-}
reference_memory_kib=${REFERENCE_EXECUTION_MEMORY_KIB:-12582912}
rust_memory_kib=${RUST_DIFFERENTIAL_MEMORY_KIB:-6291456}
reference_k_opts=${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts}
manifest_json=$(
  WORKSPACE="$workspace" \
  K_CHECKOUT="$k_checkout" \
  IMP_SEMANTICS_CHECKOUT="$imp_checkout" \
    "$workspace/scripts/reference-manifest.py"
)

if (($#)); then
  for requested in "$@"; do
    selected_case=$(jq -c --arg name "$requested" \
      '.proof[] | select(.name == $name and ((.requires | index("semantics-support")) == null))' \
      <<<"$manifest_json")
    if [[ -z "$selected_case" ]]; then
      echo "error: unknown runnable local proof case: $requested" >&2
      echo "available cases: $(jq -r '[.proof[] |
        select((.requires | index("semantics-support")) == null) | .name] |
        join(" ")' <<<"$manifest_json")" >&2
      exit 2
    fi
  done
fi

if [[ -z "$kompile" ]]; then
  kompile=$(command -v kompile || true)
fi
if [[ -z "$kompile" || ! -x "$kompile" ]]; then
  echo "error: set K_KOMPILE to the pinned reference kompile executable" >&2
  exit 2
fi
if [[ -z "$kprove" ]]; then
  kprove=$(dirname "$kompile")/kprove
fi
if [[ ! -x "$kprove" ]]; then
  echo "error: set K_KPROVE to the matching pinned reference kprove executable" >&2
  exit 2
fi
kdep=${K_KDEP:-"$(dirname "$kompile")/kdep"}
if [[ ! -d "$k_checkout/k-distribution/include/kframework/builtin" ]]; then
  echo "error: set K_CHECKOUT to the pinned K checkout (default: $workspace/k)" >&2
  exit 2
fi
reference_require_k_version "$kompile"
reference_require_git_pin K "$k_checkout" "$K_REFERENCE_REVISION"

work=$(mktemp -d "${TMPDIR:-/tmp}/k-rust-reference-proof.XXXXXX")
if [[ "${REFERENCE_DIFFERENTIAL_KEEP_WORK:-0}" == 1 ]]; then
  trap 'echo "proof artifacts retained at: '"$work"'"' EXIT
else
  trap 'find "'"$work"'" -depth -delete' EXIT
fi

mapfile -t available < <(
  jq -r '.proof[] |
    select((.requires | index("semantics-support")) == null) | .name' <<<"$manifest_json"
)
selected=("${available[@]}")
if (($#)); then
  selected=("$@")
fi

reference_announce_krust_gate_build
(
  ulimit -v "$rust_memory_kib"
  cargo build --quiet --release "${krust_gate_cargo_args[@]}" --manifest-path "$workspace/Cargo.toml" \
    -p k-rust --bin krust
)
reference_cache_begin "$work"
for name in "${selected[@]}"; do
  if ! grep -Fxq "$name" <<<"$(printf '%s\n' "${available[@]}")"; then
    echo "error: unknown runnable local proof case: $name" >&2
    echo "available cases: ${available[*]}" >&2
    exit 2
  fi
  proof=$(jq -c --arg name "$name" '.proof[] | select(.name == $name)' <<<"$manifest_json")
  semantics=$(jq -r '.source' <<<"$proof")
  main_module=$(jq -r '.["main-module"]' <<<"$proof")
  syntax_module=$(jq -r '.["syntax-module"]' <<<"$proof")
  specification=$(jq -r '.specification' <<<"$proof")
  spec_module=$(jq -r '.["spec-module"]' <<<"$proof")
  definition_module=$(jq -r '.["definition-module"]' <<<"$proof")
  proof_depth=$(jq -r '.depth' <<<"$proof")
  if [[ ! -f "$semantics" || ! -f "$specification" ]]; then
    echo "error: missing local proof fixture for $name" >&2
    exit 2
  fi
  if [[ "$name" == imp ]]; then
    reference_require_git_pin IMP "$imp_checkout" "$IMP_REFERENCE_REVISION"
  fi
  semantics_dir=$(dirname "$semantics")
  definition="$work/$name-kompiled"

  echo "[$name] compiling the reference Haskell definition"
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    export K_OPTS="$reference_k_opts"
    reference_cached kompile "$name" --output-root "$definition" --kdep "$kdep" -- \
      "$kompile" "$semantics"       --backend haskell       --main-module "$main_module"       --syntax-module "$syntax_module"       --output-definition "$definition"       --warnings none
  )

  mapfile -t proven_claims < <(jq -r '(.claims // [])[]' <<<"$proof")
  failure_claim=$(jq -r '.["failure-claim"]' <<<"$proof")
  # The k-rust verdict the failure claim must reach: `disproved` for a certified refutation, or
  # `failed` where the manifest entry's `failure-verdict-reason` explains why the claim is not false.
  failure_verdict=$(jq -r '.["failure-verdict"] // "disproved"' <<<"$proof")
  case "$failure_verdict" in
    disproved) ;;
    failed)
      if [[ -z "$(jq -r '.["failure-verdict-reason"] // ""' <<<"$proof")" ]]; then
        echo "error: $name:$failure_claim expects failed without a failure-verdict-reason" >&2
        exit 2
      fi
      ;;
    *)
      echo "error: unknown failure-verdict $failure_verdict for $name:$failure_claim" >&2
      exit 2
      ;;
  esac
  if ((${#proven_claims[@]})); then
    # Reference kprove makes the selected claims available as one proof batch. Keep that batch
    # intact so dependent claims such as IMP's sum-N can use the preceding sum-loop claim.
    reference_claims=$(IFS=,; printf '%s' "${proven_claims[*]}")
    rust_claim_args=()
    for claim in "${proven_claims[@]}"; do
      rust_claim_args+=(--claim "$claim")
    done

    echo "[$name] checking the reference proven verdicts"
    if ! (
      ulimit -v "$reference_memory_kib"
      export GHCRTS=${REFERENCE_GHCRTS--N1}
      export K_OPTS="$reference_k_opts"
      reference_cached kprove "$name:proven" --input "$definition" --kdep "$kdep" -- \
        "$kprove" "$specification" \
        --definition "$definition" \
        --spec-module "$spec_module" \
        --claims "$reference_claims" \
        --depth "$proof_depth" \
        --output none \
        --warnings none \
        -I "$semantics_dir"
    ) >"$work/$name-proven.reference.log" 2>&1; then
      echo "error: reference kprove did not prove every selected claim for $name" >&2
      cat "$work/$name-proven.reference.log" >&2
      exit 1
    fi

    echo "[$name] checking the k-rust proven verdicts"
    if ! (
      ulimit -v "$rust_memory_kib"
      "$krust_gate_binary" \
        kprove "$specification" \
        --main-module "$spec_module" \
        --definition-module "$definition_module" \
        "${rust_claim_args[@]}" \
        --depth "$proof_depth" \
        -I "$semantics_dir" \
        "${krust_gate_reading_args[@]}" \
        --builtin-directory "$k_checkout/k-distribution/include/kframework/builtin"
    ) >"$work/$name-proven.rust.log" 2>&1; then
      echo "error: k-rust did not prove every selected claim for $name" >&2
      cat "$work/$name-proven.rust.log" >&2
      exit 1
    fi
    for claim in "${proven_claims[@]}"; do
      if ! grep -Fq "claim $claim: proven" "$work/$name-proven.rust.log"; then
        echo "error: k-rust did not report the proven verdict for $name:$claim" >&2
        cat "$work/$name-proven.rust.log" >&2
        exit 1
      fi
      echo "[$name:$claim] proven by the reference and k-rust"
    done
  fi

  echo "[$name:$failure_claim] checking the reference refuted verdict"
  if (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    export K_OPTS="$reference_k_opts"
    reference_cached kprove "$name:$failure_claim" --input "$definition" --kdep "$kdep" -- \
      "$kprove" "$specification"       --definition "$definition"       --spec-module "$spec_module"       --claims "$failure_claim"       --depth "$proof_depth"       --output none       --warnings none       -I "$semantics_dir"
  ) >"$work/$name-$failure_claim.reference.log" 2>&1; then
    echo "error: reference kprove unexpectedly proved $name:$failure_claim" >&2
    exit 1
  fi
  if ! grep -Fq "backend terminated because the configuration cannot be"     "$work/$name-$failure_claim.reference.log"; then
    echo "error: reference kprove failed unexpectedly for $name:$failure_claim" >&2
    cat "$work/$name-$failure_claim.reference.log" >&2
    exit 1
  fi

  echo "[$name:$failure_claim] checking the k-rust $failure_verdict verdict"
  if (
    ulimit -v "$rust_memory_kib"
    "$krust_gate_binary" kprove "$specification"       --main-module "$spec_module"       --definition-module "$definition_module"       --claim "$failure_claim"       --depth "$proof_depth"       -I "$semantics_dir"       "${krust_gate_reading_args[@]}"       --builtin-directory "$k_checkout/k-distribution/include/kframework/builtin"
  ) >"$work/$name-$failure_claim.rust.log" 2>&1; then
    echo "error: k-rust unexpectedly proved $name:$failure_claim" >&2
    exit 1
  fi
  if ! grep -Fq "claim $failure_claim: $failure_verdict " "$work/$name-$failure_claim.rust.log"; then
    echo "error: k-rust did not report the $failure_verdict verdict for $name:$failure_claim" >&2
    cat "$work/$name-$failure_claim.rust.log" >&2
    exit 1
  fi
done

reference_cache_finish
echo "reference local proof differential corpus passed"
