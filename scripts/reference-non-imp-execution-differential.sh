#!/usr/bin/env bash
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$workspace/scripts/reference-memory-guard.sh"
reference_use_gate_reading_mode
reference_enter_whole_job "$@"
source "$workspace/scripts/reference-pins.sh"
source "$workspace/scripts/reference-cache.sh"
source "$workspace/scripts/reference-server-port.sh"
k_checkout=${K_CHECKOUT:-"$workspace/k"}
imp_checkout=${IMP_SEMANTICS_CHECKOUT:-"$workspace/imp-semantics"}
kompile=${K_KOMPILE:-}
krun=${K_KRUN:-}
kast=${K_KAST:-}
reference_memory_kib=${REFERENCE_EXECUTION_MEMORY_KIB:-8388608}
rust_memory_kib=${RUST_DIFFERENTIAL_MEMORY_KIB:-6291456}
reference_retries=${REFERENCE_EXECUTION_RETRIES:-3}
reference_k_opts=${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts}
manifest_json=$(
  WORKSPACE="$workspace" K_CHECKOUT="$k_checkout" \
  IMP_SEMANTICS_CHECKOUT="$imp_checkout" \
    "$workspace/scripts/reference-manifest.py"
)

if (($#)); then
  for requested in "$@"; do
    selected_case=$(jq -c --arg name "$requested" \
      '.execution[] | select(.name == $name and ((.requires | index("semantics-support")) == null))' \
      <<<"$manifest_json")
    if [[ -z "$selected_case" ]]; then
      echo "error: unknown runnable local execution case: $requested" >&2
      echo "available cases: $(jq -r '[.execution[] |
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
if [[ -z "$krun" ]]; then
  krun=$(dirname "$kompile")/krun
fi
kast=${kast:-"$(dirname "$kompile")/kast"}
kdep=${K_KDEP:-"$(dirname "$kompile")/kdep"}
kore_parser=${K_KORE_PARSER:-"$(dirname "$kompile")/kore-parser"}
rpc_client=${K_KORE_RPC_CLIENT:-"$(dirname "$kompile")/kore-rpc-client"}
# The Haskell backend's own RPC server: the engine the reference krun runs (kore-exec).
reference_simplifier=$(dirname "$kompile")/kore-rpc
# The simplifier binds this port; 0 (the default) lets the kernel assign a free one, which the
# gate reads back from the server (scripts/reference-server-port.sh).
reference_simplifier_port=${REFERENCE_SIMPLIFIER_PORT:-0}
for tool in "$krun" "$kast"; do
  if [[ ! -x "$tool" ]]; then
    echo "error: missing matching pinned reference executable: $tool" >&2
    exit 2
  fi
done
if [[ ! -d "$k_checkout/k-distribution/include/kframework/builtin" ]]; then
  echo "error: set K_CHECKOUT to the pinned K checkout (default: $workspace/k)" >&2
  exit 2
fi
reference_require_k_version "$kompile"
reference_require_git_pin K "$k_checkout" "$K_REFERENCE_REVISION"

work=$(mktemp -d "${TMPDIR:-/tmp}/k-rust-reference-execution.XXXXXX")
simplifier_pid=
cleanup() {
  stop_reference_simplifier
  if [[ "${REFERENCE_DIFFERENTIAL_KEEP_WORK:-0}" == 1 ]]; then
    echo "differential artifacts retained at: $work"
  else
    find "$work" -depth -delete
  fi
}
trap cleanup EXIT

stop_reference_simplifier() {
  if [[ -n "$simplifier_pid" ]]; then
    kill "$simplifier_pid" 2>/dev/null || true
    wait "$simplifier_pid" 2>/dev/null || true
    simplifier_pid=
  fi
}

# N41: simplify_reference_result RESULT SIMPLIFIED
#   Writes to SIMPLIFIED (KORE JSON) the pattern the reference's own simplifier makes of the
#   reference result RESULT: one `simplify` request to a fresh Haskell backend RPC server on the
#   case's reference definition and main module, without SMT as the oracle runs (N14). The
#   simplification is an equality the reference asserts about its own output, so comparing the
#   port's result against it does not depend on the port. The server session is one request on
#   a fresh server and is not cached (docs/testing.md, "Reference-output cache").
simplify_reference_result() {
  local result=$1
  local simplified=$2
  local stem=${result%.kore}
  for tool in "$kore_parser" "$reference_simplifier" "$rpc_client"; do
    if [[ ! -x "$tool" ]]; then
      echo "error: missing matching pinned reference executable: $tool" >&2
      exit 2
    fi
  done
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=
    reference_cached kore-parser "$(basename "$stem").json" -- \
      "$kore_parser" "$definition/definition.kore" \
      --pattern "$result" \
      --module "$main_module" \
      --print-pattern-json \
      --no-print-definition >"$stem.json"
  )
  if [[ "$reference_simplifier_port" != 0 ]] &&
    (exec 3<>"/dev/tcp/127.0.0.1/$reference_simplifier_port") 2>/dev/null; then
    echo "error: port $reference_simplifier_port is in use; unset REFERENCE_SIMPLIFIER_PORT" >&2
    exit 2
  fi
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    exec "$reference_simplifier" "$definition/definition.kore" \
      --module "$main_module" \
      --smt none \
      --no-bug-report \
      --server-port "$reference_simplifier_port"
  ) >"$stem.simplifier.log" 2>&1 </dev/null &
  simplifier_pid=$!
  if ! reference_wait_for_server_port "$simplifier_pid" "$stem.simplifier.log" \
    "$reference_simplifier_port"; then
    echo "error: the reference simplifier did not listen" >&2
    exit 1
  fi
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=
    exec "$rpc_client" --port "$reference_listening_port" --log-level Error simplify "$stem.json" \
      -o "$stem.simplify-response.json" </dev/null
  )
  stop_reference_simplifier
  if ! jq -e '.result.state' "$stem.simplify-response.json" >"$simplified"; then
    echo "error: the reference simplifier returned no state:" >&2
    cat "$stem.simplify-response.json" >&2
    exit 1
  fi
}

run_reference_krun() {
  local output=$1
  local expected_status=$2
  shift 2
  local attempt status
  for ((attempt = 1; attempt <= reference_retries; attempt++)); do
    set +e
    (
      ulimit -v "$reference_memory_kib"
      export GHCRTS=${REFERENCE_GHCRTS--N1}
      export K_OPTS="$reference_k_opts"
      # The program, the parser script and the definition are the run's inputs; krun reads
      # standard input to its end when the definition declares $STDIN.
      reference_cached krun "$(basename "$output")" --input "$definition" --stdin \
        --env K_KAST --env KAST_DEFINITION --env KAST_PROGRAM_SORT \
        --store-status "$expected_status" -- \
        "$krun" "$@" >"$output"
    )
    status=$?
    set -e
    if ((status == expected_status)); then
      return 0
    fi
    rm -f "$output"
    if ((attempt < reference_retries)); then
      echo "reference krun exited $status instead of $expected_status; retrying ($attempt/$reference_retries)" >&2
    fi
  done
  echo "error: reference krun exited $status instead of $expected_status" >&2
  return 1
}

# The comparator's output is not captured, so the N15 label of a pair whose constraints only
# krust kore-implies equated is in the log of a passing case.
compare_execution() {
  local reference=$1
  local actual=$2
  local definition=$3
  local module=$4
  K_REFERENCE_EXECUTION="$reference" \
    K_RUST_EXECUTION="$actual" \
    K_DIFFERENTIAL_DEFINITION="$definition" \
    K_DIFFERENTIAL_MODULE="$module" \
    compare_artifacts executed_kore_matches_the_reference_backend --nocapture
}

# N26: the port ran plain krust krun (--strategy any, one successor per step); its result must
# be a non-empty sub-multiset of the reference all-strategy result. The comparator prints how
# many reference leaves the port reached, so the test output is not captured.
compare_execution_any() {
  local reference=$1
  local actual=$2
  local definition=$3
  local module=$4
  K_REFERENCE_EXECUTION="$reference" \
    K_RUST_EXECUTION="$actual" \
    K_DIFFERENTIAL_DEFINITION="$definition" \
    K_DIFFERENTIAL_MODULE="$module" \
    K_DIFFERENTIAL_STRATEGY=any \
    compare_artifacts executed_kore_matches_the_reference_backend --nocapture
}

# One comparison, by the comparator test binary built once below.
compare_artifacts() {
  (
    cd "$workspace/crates/k-rust"
    "$reference_comparator" --quiet --ignored --exact "$@"
  )
}

mapfile -t available < <(
  jq -r '.execution[] |
    select((.requires | index("semantics-support")) == null) | .name' <<<"$manifest_json"
)
selected=("${available[@]}")
if (($#)); then
  selected=("$@")
fi

reference_announce_krust_gate_build
(
  ulimit -v "$rust_memory_kib"
  export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
  cargo build --quiet --release "${krust_gate_cargo_args[@]}" --manifest-path "$workspace/Cargo.toml" \
    -p k-rust --bin krust
)
reference_comparator=$(reference_build_comparator "$workspace" "${krust_gate_z3_args[@]}")
reference_cache_begin "$work"
for name in "${selected[@]}"; do
  if ! grep -Fxq "$name" <<<"$(printf '%s\n' "${available[@]}")"; then
    echo "error: unknown runnable local execution case: $name" >&2
    echo "available cases: ${available[*]}" >&2
    exit 2
  fi
  suite=$(jq -c --arg name "$name" '.execution[] | select(.name == $name)' <<<"$manifest_json")
  source=$(jq -r '.source' <<<"$suite")
  main_module=$(jq -r '.["main-module"]' <<<"$suite")
  syntax_module=$(jq -r '.["syntax-module"]' <<<"$suite")
  program_sort=$(jq -r '.sort' <<<"$suite")
  export K_KAST="$kast"
  export KAST_PROGRAM_SORT="$program_sort"
  execution_depth=$(jq -r '.depth' <<<"$suite")
  expected_exit_code=$(jq -r '.["exit-code"] // 0' <<<"$suite")
  mapfile -t configuration_args < <(
    jq -r '(.configuration // [])[] | "-c" + .' <<<"$suite"
  )
  mapfile -t hook_namespaces < <(
    jq -r '(.["hook-namespaces"] // [])[]' <<<"$suite"
  )
  hook_args=()
  if ((${#hook_namespaces[@]})); then
    hook_args=(--hook-namespaces "${hook_namespaces[*]}")
  fi
  # N42: options that change the reference definition, each case with a written reason why its
  # programs cannot reach what they change (scripts/reference-manifest.py requires it).
  mapfile -t reference_kompile_options < <(
    jq -r '(.["reference-kompile-options"] // [])[]' <<<"$suite"
  )
  # N41: a case whose reference results the reference's own simplifier reduces, with the reason.
  reference_simplification_reason=$(jq -r '.["reference-result-simplification-reason"] // ""' <<<"$suite")
  if [[ ! -f "$source" ]]; then
    echo "error: missing $name semantics source: $source" >&2
    exit 2
  fi
  if [[ "$name" == imp ]]; then
    reference_require_git_pin IMP "$imp_checkout" "$IMP_REFERENCE_REVISION"
  fi

  definition="$work/$name-kompiled"
  export KAST_DEFINITION="$definition"
  echo "[$name] compiling the reference Haskell definition"
  if ((${#reference_kompile_options[@]})); then
    echo "[$name] reference kompile options ${reference_kompile_options[*]}: $(jq -r '.["reference-kompile-options-reason"]' <<<"$suite")"
  fi
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    export K_OPTS="$reference_k_opts"
    reference_cached kompile "$name" --output-root "$definition" --kdep "$kdep" -- \
      "$kompile" "$source" \
      --backend haskell \
      --main-module "$main_module" \
      --syntax-module "$syntax_module" \
      --output-definition "$definition" \
      "${hook_args[@]}" \
      "${reference_kompile_options[@]}" \
      --warnings none
  )

  # run_krust_program PROGRAM STEM [ARGUMENT...]
  #   Runs krust krun on PROGRAM as the gate does, in the gate's reading mode with ARGUMENT...
  #   added (the strict run passes krust_gate_strict_reading_args), writing $work/STEM.kore,
  #   $work/STEM.stderr and its readings report $work/STEM.readings.json (KRUST_REPORT_READINGS),
  #   and sets krust_status to its exit status.
  run_krust_program() {
    local program=$1
    local stem=$2
    shift 2
    set +e
    (
      ulimit -v "$rust_memory_kib"
      export KRUST_REPORT_READINGS="$work/$stem.readings.json"
      "$krust_gate_binary" \
        krun "$source" \
        --main-module "$main_module" \
        --sort "$program_sort" \
        "$program" \
        "${configuration_args[@]}" \
        --depth "$execution_depth" \
        --strategy all \
        --io off \
        "${krust_gate_reading_args[@]}" \
        "$@" \
        --builtin-directory "$k_checkout/k-distribution/include/kframework/builtin" \
        </dev/null >"$work/$stem.kore" 2>"$work/$stem.stderr"
    )
    krust_status=$?
    set -e
  }

  # report_krust_readings LABEL STEM
  #   Records the readings the default-mode krust run whose readings report is
  #   $work/STEM.readings.json took (reference_krust_readings) in $work/STEM.readings and prints
  #   them under LABEL.
  report_krust_readings() {
    reference_krust_readings "$work/$2.readings.json" >"$work/$2.readings"
    if [[ -s "$work/$2.readings" ]]; then
      echo "[$1] readings taken: $(paste -sd, "$work/$2.readings" | sed 's/ /=/g')"
    else
      echo "[$1] readings taken: none"
    fi
  }

  # The oracle is the Haskell backend's krun (kore-exec in its default --strategy all:
  # every applicable rule is explored), so krust runs with --strategy all as well; plain
  # krust krun follows one successor per step; see docs/compatibility.md#search-results.
  # Every run below, program, search and any alike, runs both sides with I/O off and an empty
  # standard input: the I/O mode and the standard input are part of the initial configuration
  # of a definition that declares $IO or $STDIN (docs/compatibility.md#backend-scope), so the
  # two results are comparable only when both sides start from the same one; with real I/O the
  # result would also depend on the process's streams, which no case declares. Neither side
  # then blocks on, or consumes, the input of the shell that runs the gate.
  mapfile -t programs < <(jq -r '(.programs // [])[]' <<<"$suite")
  for program in "${programs[@]}"; do
    if [[ ! -f "$program" ]]; then
      echo "error: missing $name program: $program" >&2
      exit 2
    fi
    program_name=$(basename "$program")
    echo "[$name:$program_name] executing with reference krun"
    run_reference_krun "$work/$name-$program_name.reference.kore" \
      "$expected_exit_code" \
      "$program" \
      --definition "$definition" \
      --parser "$workspace/scripts/reference-kast-parser.sh" \
      "${configuration_args[@]}" \
      --depth "$execution_depth" \
      --io off \
      --smt none \
      --output kore </dev/null

    echo "[$name:$program_name] executing with krust krun"
    run_krust_program "$program" "$name-$program_name.rust"
    rust_status=$krust_status
    cat "$work/$name-$program_name.rust.stderr" >&2
    # Gates compare decided answers: the run is in default mode, and the readings it took are
    # recorded from its readings report.
    report_krust_readings "$name:$program_name" "$name-$program_name.rust"

    # A program at which krust stops at a step depending on an undecided parameter of KCore's
    # registry, in either reading mode: krust must halt naming the parameter, and the reference's
    # result is kept as one reading's answer, checked against its committed file and not compared
    # with krust's (scripts/reference-manifest.py validates the entry, N53).
    open_point=$(jq -c --arg program "$program" \
      '(."open-point" // [])[] | select(.program == $program)' <<<"$suite")
    if [[ -n "$open_point" ]]; then
      parameter=$(jq -r '.parameter' <<<"$open_point")
      recorded_reference=$(jq -r '.reference' <<<"$open_point")
      reading=$(jq -r '.reading' <<<"$open_point")
      echo "[$name:$program_name] open-point $parameter: $(jq -r '.reason' <<<"$open_point")"
      if ((rust_status != 1)) ||
        ! grep -qF "open($parameter)" "$work/$name-$program_name.rust.stderr"; then
        echo "error: krust krun exited $rust_status without naming open($parameter)" >&2
        exit 1
      fi
      compare_execution \
        "$recorded_reference" \
        "$work/$name-$program_name.reference.kore" \
        "$definition/definition.kore" \
        "$main_module"
      echo "[$name:$program_name] reference: the reading $reading of $parameter ($recorded_reference)"
      continue
    fi

    # A program the case's decided-readings table lists (N53): the readings the default-mode run
    # took must be exactly the table's rows for it, and a strict run of it, granted only
    # start-counter's reading, must halt naming one of the other parameters; where start-counter
    # is a row, a strict run granted nothing must halt at the start, naming it (both check the
    # strict utility; neither is a comparison). The answer is then compared with the reference's below as at every other program; where the
    # reference's answer is another reading's (reference-reading), the program's oracle-exception
    # holds the two answers and the registry row explains the difference.
    decided_readings=$(jq -r --arg program "$program" \
      '(."decided-reading" // [])[] | select(.program == $program) | "\(.parameter) \(.reading)"' \
      <<<"$suite" | LC_ALL=C sort -u)
    if [[ -n "$decided_readings" ]]; then
      if ! diff -u <(printf '%s\n' "$decided_readings") \
        "$work/$name-$program_name.rust.readings" >&2; then
        echo "error: krust krun took other readings than the decided-readings table lists for $name:$program_name" >&2
        exit 1
      fi
      echo "[$name:$program_name] decided-reading: $(jq -r --arg program "$program" \
        '[(."decided-reading" // [])[] | select(.program == $program) | "\(.parameter)=\(.reading): \(.reason)"] | join("; ")' \
        <<<"$suite")"
      run_krust_program "$program" "$name-$program_name.rust.strict" \
        "${krust_gate_strict_reading_args[@]}"
      strict_named=
      while read -r parameter _; do
        if [[ $parameter != "$krust_gate_strict_granted_parameter" ]] &&
          grep -qF "open($parameter)" "$work/$name-$program_name.rust.strict.stderr"; then
          strict_named=$parameter
        fi
      done <<<"$decided_readings"
      if ((krust_status != 1)) || [[ -z "$strict_named" ]]; then
        cat "$work/$name-$program_name.rust.strict.stderr" >&2
        echo "error: krust krun --strict-readings granted $krust_gate_strict_granted_parameter exited $krust_status without naming open(<parameter>) of another decided-readings row of $name:$program_name" >&2
        exit 1
      fi
      echo "[$name:$program_name] strict run granted $krust_gate_strict_granted_parameter halts at open($strict_named)"
      if grep -qx "$krust_gate_strict_granted_parameter .*" <<<"$decided_readings"; then
        run_krust_program "$program" "$name-$program_name.rust.ungranted" \
          "${krust_gate_ungranted_strict_reading_args[@]}"
        if ((krust_status != 1)) ||
          ! grep -qF "open($krust_gate_strict_granted_parameter)" \
            "$work/$name-$program_name.rust.ungranted.stderr"; then
          cat "$work/$name-$program_name.rust.ungranted.stderr" >&2
          echo "error: krust krun --strict-readings granted nothing exited $krust_status without naming open($krust_gate_strict_granted_parameter) of $name:$program_name" >&2
          exit 1
        fi
        echo "[$name:$program_name] strict run granted nothing halts at open($krust_gate_strict_granted_parameter)"
      fi
    fi

    if ((rust_status != expected_exit_code)); then
      echo "error: krust krun exited $rust_status instead of $expected_exit_code" >&2
      exit 1
    fi

    oracle_exception=$(jq -c --arg program "$program" \
      '(."oracle-exception" // [])[] | select(.program == $program)' <<<"$suite")
    if [[ -n "$oracle_exception" ]]; then
      expected=$(jq -r '.expected' <<<"$oracle_exception")
      recorded_reference=$(jq -r '.reference' <<<"$oracle_exception")
      reason=$(jq -r '.reason' <<<"$oracle_exception")
      echo "[$name:$program_name] oracle-exception: $reason"
      compare_execution \
        "$expected" \
        "$work/$name-$program_name.rust.kore" \
        "$definition/definition.kore" \
        "$main_module"
      compare_execution \
        "$recorded_reference" \
        "$work/$name-$program_name.reference.kore" \
        "$definition/definition.kore" \
        "$main_module"
      if compare_execution \
        "$work/$name-$program_name.reference.kore" \
        "$work/$name-$program_name.rust.kore" \
        "$definition/definition.kore" \
        "$main_module" >/dev/null 2>&1; then
        echo "error: oracle exception for $name:$program_name is no longer needed" >&2
        exit 1
      fi
      if compare_execution \
        "$recorded_reference" \
        "$expected" \
        "$definition/definition.kore" \
        "$main_module" >/dev/null 2>&1; then
        echo "error: committed oracle exception expectations for $name:$program_name are equivalent" >&2
        exit 2
      fi
    elif [[ -n "$reference_simplification_reason" ]]; then
      echo "[$name:$program_name] N41: comparing with the reference result as the reference simplifies it: $reference_simplification_reason"
      if compare_execution \
        "$work/$name-$program_name.reference.kore" \
        "$work/$name-$program_name.rust.kore" \
        "$definition/definition.kore" \
        "$main_module" >/dev/null 2>&1; then
        echo "error: reference result simplification for $name:$program_name is no longer needed" >&2
        exit 1
      fi
      simplify_reference_result "$work/$name-$program_name.reference.kore" \
        "$work/$name-$program_name.reference.simplified.json"
      compare_execution \
        "$work/$name-$program_name.reference.simplified.json" \
        "$work/$name-$program_name.rust.kore" \
        "$definition/definition.kore" \
        "$main_module"
    else
      compare_execution \
        "$work/$name-$program_name.reference.kore" \
        "$work/$name-$program_name.rust.kore" \
        "$definition/definition.kore" \
        "$main_module"
    fi
  done

  mapfile -t searches < <(
    jq -r '(.search // [])[] |
      [.name, .program, .mode, (.depth // ""), (.["result-bound"] // "")] |
      join("\u001f")' <<<"$suite"
  )
  for search in "${searches[@]}"; do
    IFS=$'\x1f' read -r search_name program mode depth result_bound <<<"$search"
    program_name=$(basename "$program")
    depth_args=()
    if [[ -n "$depth" ]]; then
      depth_args=(--depth "$depth")
    fi
    reference_result_bound_args=()
    rust_result_bound_args=()
    if [[ -n "$result_bound" ]]; then
      reference_result_bound_args=(--bound "$result_bound")
      rust_result_bound_args=(--search-bound "$result_bound")
    fi

    echo "[$name:$search_name] searching with reference krun"
    run_reference_krun "$work/$name-$search_name.reference.kore" \
      0 \
      "$program" \
      --definition "$definition" \
      --parser "$workspace/scripts/reference-kast-parser.sh" \
      "${configuration_args[@]}" \
      "$mode" \
      "${depth_args[@]}" \
      "${reference_result_bound_args[@]}" \
      --io off \
      --smt none \
      --output kore </dev/null

    echo "[$name:$search_name] searching with krust krun"
    if ! (
      ulimit -v "$rust_memory_kib"
      export KRUST_REPORT_READINGS="$work/$name-$search_name.rust.readings.json"
      "$krust_gate_binary" \
        krun "$source" \
        --main-module "$main_module" \
        --sort "$program_sort" \
        "$program" \
        "${configuration_args[@]}" \
        "$mode" \
        "${depth_args[@]}" \
        "${rust_result_bound_args[@]}" \
        --strategy all \
        --io off \
        "${krust_gate_reading_args[@]}" \
        --builtin-directory "$k_checkout/k-distribution/include/kframework/builtin" \
        </dev/null >"$work/$name-$search_name.rust.kore" 2>"$work/$name-$search_name.rust.stderr"
    ); then
      cat "$work/$name-$search_name.rust.stderr" >&2
      echo "error: krust krun failed for $name:$search_name" >&2
      exit 1
    fi
    cat "$work/$name-$search_name.rust.stderr" >&2
    report_krust_readings "$name:$search_name" "$name-$search_name.rust"

    compare_execution \
      "$work/$name-$search_name.reference.kore" \
      "$work/$name-$search_name.rust.kore" \
      "$definition/definition.kore" \
      "$main_module"
  done

  # [[execution.any]]: the reference explores every successor (kore-exec --strategy all) while
  # krust follows one (its krun default); see docs/compatibility.md#search-results (N26).
  mapfile -t any_runs < <(
    jq -r '(.any // [])[] | [.name, .program, .depth] | join("\u001f")' <<<"$suite"
  )
  for any_run in "${any_runs[@]}"; do
    IFS=$'\x1f' read -r any_name program depth <<<"$any_run"
    if [[ ! -f "$program" ]]; then
      echo "error: missing $name program: $program" >&2
      exit 2
    fi
    program_name=$(basename "$program")
    echo "[$name:$any_name] executing with reference krun (all successors)"
    run_reference_krun "$work/$name-$any_name.reference.kore" \
      0 \
      "$program" \
      --definition "$definition" \
      --parser "$workspace/scripts/reference-kast-parser.sh" \
      "${configuration_args[@]}" \
      --depth "$depth" \
      --io off \
      --smt none \
      --output kore </dev/null

    echo "[$name:$any_name] executing with krust krun (any strategy)"
    if ! (
      ulimit -v "$rust_memory_kib"
      export KRUST_REPORT_READINGS="$work/$name-$any_name.rust.readings.json"
      "$krust_gate_binary" \
        krun "$source" \
        --main-module "$main_module" \
        --sort "$program_sort" \
        "$program" \
        "${configuration_args[@]}" \
        --depth "$depth" \
        --io off \
        "${krust_gate_reading_args[@]}" \
        --builtin-directory "$k_checkout/k-distribution/include/kframework/builtin" \
        </dev/null >"$work/$name-$any_name.rust.kore" 2>"$work/$name-$any_name.rust.stderr"
    ); then
      cat "$work/$name-$any_name.rust.stderr" >&2
      echo "error: krust krun failed for $name:$any_name" >&2
      exit 1
    fi
    cat "$work/$name-$any_name.rust.stderr" >&2
    report_krust_readings "$name:$any_name" "$name-$any_name.rust"

    compare_execution_any \
      "$work/$name-$any_name.reference.kore" \
      "$work/$name-$any_name.rust.kore" \
      "$definition/definition.kore" \
      "$main_module"
  done
done

reference_cache_finish
echo "reference local execution differential corpus passed"
