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
kore_parser=${K_KORE_PARSER:-}
kore_rpc=${K_KORE_RPC:-}
rpc_client=${K_KORE_RPC_CLIENT:-}
# Each server binds the port its variable names; 0 (the default) lets the kernel assign a free
# one, which the gate reads back from the server (scripts/reference-server-port.sh), so
# concurrent runs never share a server.
reference_port=${REFERENCE_RPC_PORT:-0}
rust_port=${RUST_RPC_PORT:-0}
reference_memory_kib=${REFERENCE_EXECUTION_MEMORY_KIB:-12582912}
rust_memory_kib=${RUST_DIFFERENTIAL_MEMORY_KIB:-6291456}
reference_retries=${REFERENCE_EXECUTION_RETRIES:-3}
reference_k_opts=${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts}
manifest_json=$(
  WORKSPACE="$workspace" K_CHECKOUT="$k_checkout" \
  IMP_SEMANTICS_CHECKOUT="$imp_checkout" \
    "$workspace/scripts/reference-manifest.py"
)

mapfile -t available < <(
  jq -r '.rpc[] |
    select((.requires | index("semantics-support")) == null) | .name' <<<"$manifest_json"
)
if (($# > 1)); then
  echo "usage: reference-rpc-differential.sh [CASE]" >&2
  exit 2
fi
name=${1:-${available[0]:-}}
if ! grep -Fxq "$name" <<<"$(printf '%s\n' "${available[@]}")"; then
  echo "error: unknown runnable local RPC case: $name" >&2
  echo "available cases: ${available[*]}" >&2
  exit 2
fi
rpc=$(jq -c --arg name "$name" '.rpc[] | select(.name == $name)' <<<"$manifest_json")

if [[ -z "$kompile" ]]; then
  kompile=$(command -v kompile || true)
fi
if [[ -z "$kompile" || ! -x "$kompile" ]]; then
  echo "error: set K_KOMPILE to the pinned reference kompile executable" >&2
  exit 2
fi
reference_bin=$(dirname "$kompile")
krun=${krun:-"$reference_bin/krun"}
kast=${kast:-"$reference_bin/kast"}
kore_parser=${kore_parser:-"$reference_bin/kore-parser"}
kore_rpc=${kore_rpc:-"$reference_bin/kore-rpc-booster"}
rpc_client=${rpc_client:-"$reference_bin/kore-rpc-client"}
kdep=${K_KDEP:-"$reference_bin/kdep"}
for tool in "$krun" "$kast" "$kore_parser" "$kore_rpc" "$rpc_client"; do
  if [[ ! -x "$tool" ]]; then
    echo "error: missing matching pinned reference executable: $tool" >&2
    exit 2
  fi
done
reference_require_k_version "$kompile"
reference_require_git_pin K "$k_checkout" "$K_REFERENCE_REVISION"
rpc_flavour=$(
  if grep -q -- '--no-smt' <<<"$("$kore_rpc" --help 2>&1)"; then
    echo booster
  else
    echo legacy
  fi
)
case "$rpc_flavour" in
  booster)
    detected_oracle=kore-rpc-booster
    ;;
  legacy)
    detected_oracle=kore-rpc
    ;;
esac
pinned_oracle=$(jq -r '.oracle' <<<"$rpc")
if [[ "$detected_oracle" != "$pinned_oracle" ]]; then
  echo "error: case $name is pinned to $pinned_oracle; K_KORE_RPC points at $detected_oracle" >&2
  exit 2
fi
semantics=$(jq -r '.source' <<<"$rpc")
program=$(jq -r '.program' <<<"$rpc")
stuck_program=$(jq -r '.["stuck-program"] // empty' <<<"$rpc")
configuration_state=$(jq -r '.["configuration-state"] // empty' <<<"$rpc")
main_module=$(jq -r '.["main-module"]' <<<"$rpc")
syntax_module=$(jq -r '.["syntax-module"]' <<<"$rpc")
program_sort=$(jq -r '.sort // empty' <<<"$rpc")
state_depth=$(jq -r '.["state-depth"] // 1' <<<"$rpc")
mapfile -t configuration_args < <(
  jq -r '(.configuration // [])[] | "-c" + .' <<<"$rpc"
)
if [[ ! -f "$semantics" || ! -f "$program" ]]; then
  echo "error: missing local RPC fixture for $name" >&2
  exit 2
fi
if [[ "$name" != imp && ! -f "$stuck_program" ]]; then
  echo "error: missing stuck-program RPC fixture for $name" >&2
  exit 2
fi
# execute-trivial-configuration sends a committed, already-evaluated configuration, so the
# request reaches the rewriter rather than the initializer functions krun leaves at depth 0.
if jq -e '.responses | index("execute-trivial-configuration")' <<<"$rpc" >/dev/null &&
  [[ ! -f "$configuration_state" ]]; then
  echo "error: execute-trivial-configuration needs a configuration-state fixture for $name" >&2
  exit 2
fi
if [[ "$name" == imp ]]; then
  reference_require_git_pin IMP "$imp_checkout" "$IMP_REFERENCE_REVISION"
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/k-rust-reference-rpc.XXXXXX")
server_pid=
cleanup() {
  if [[ -n "$server_pid" ]]; then
    kill "$server_pid" 2>/dev/null || true
    wait "$server_pid" 2>/dev/null || true
  fi
  if [[ "${REFERENCE_DIFFERENTIAL_KEEP_WORK:-0}" == 1 ]]; then
    echo "RPC artifacts retained at: $work"
  else
    find "$work" -depth -delete
  fi
}
trap cleanup EXIT
reference_cache_begin "$work"

stop_server() {
  if [[ -n "$server_pid" ]]; then
    kill "$server_pid" 2>/dev/null || true
    wait "$server_pid" 2>/dev/null || true
    server_pid=
  fi
}

# wait_for_server REQUESTED: sets server_port to the port the started server listens on.
wait_for_server() {
  reference_wait_for_server_port "$server_pid" "$server_log" "$1"
  server_port=$reference_listening_port
}

send_raw() {
  local port=$1
  local request=$2
  local output=$3
  local response
  exec {rpc_fd}<>"${BASH_TCP_PREFIX:-/dev/tcp}/127.0.0.1/$port"
  printf '%s\n' "$request" >&"$rpc_fd"
  IFS= read -r response <&"$rpc_fd"
  exec {rpc_fd}>&-
  printf '%s\n' "$response" >"$output"
}

run_reference_krun() {
  local output=$1
  shift
  local attempt
  for ((attempt = 1; attempt <= reference_retries; attempt++)); do
    if (
      ulimit -v "$reference_memory_kib"
      export GHCRTS=${REFERENCE_GHCRTS--N1}
      export K_OPTS="$reference_k_opts"
      # The request state is a function of the program and the definition: krun runs with an
      # empty standard input (the cache's default without --stdin), never the caller's.
      reference_cached krun "$name:$(basename "$output")" --input "$work/kompiled" \
        --store-status 0 -- \
        "$krun" "$@" >"$output"
    ); then
      return 0
    fi
    if [[ -e "$output" ]]; then
      find "$output" -delete
    fi
    if ((attempt < reference_retries)); then
      echo "reference krun preprocessing failed; retrying ($attempt/$reference_retries)" >&2
    fi
  done
  return 1
}

generate_state() {
  local input=$1
  local stem=$2
  export K_KAST="$kast"
  export KAST_DEFINITION="$work/kompiled"
  export KAST_PROGRAM_SORT="$program_sort"
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    export K_OPTS="$reference_k_opts"
    # As in run_reference_krun, standard input is empty, not the caller's.
    reference_cached krun "$name:$stem" --input "$work/kompiled" \
      --env K_KAST --env KAST_DEFINITION --env KAST_PROGRAM_SORT -- \
      "$krun" "$input" \
      --definition "$work/kompiled" \
      --parser "$workspace/scripts/reference-kast-parser.sh" \
      "${configuration_args[@]}" \
      --depth "$state_depth" \
      --smt none \
      --output kore >"$work/$stem.kore"
  )
  (
    ulimit -v "$rust_memory_kib"
    export GHCRTS=
    reference_cached kore-parser "$name:$stem.json" -- \
      "$kore_parser" "$work/kompiled/definition.kore" \
      --pattern "$work/$stem.kore" \
      --module "$main_module" \
      --print-pattern-json \
      --no-print-definition >"$work/$stem.json"
  )
}

# Every request goes through the pinned kore-rpc-client or a raw socket, whichever server answers,
# so the whole collection runs as a reference call: in a subshell, under the reference's memory
# bound, with the client's (non-threaded) GHC runtime options.
collect_responses() (
  local port=$1
  local prefix=$2
  ulimit -v "$reference_memory_kib"
  export GHCRTS=
  if [[ "$name" == imp ]]; then
    "$rpc_client" --port "$port" execute "$work/state.json" \
      -O max-depth=1 -o "$work/$prefix-execute.json"
    "$rpc_client" --port "$port" simplify "$work/bool.json" \
      -o "$work/$prefix-simplify.json"
    "$rpc_client" --port "$port" send "$work/implies-request.json" \
      -o "$work/$prefix-implies.json"
    "$rpc_client" --port "$port" get-model "$work/model.json" \
      -o "$work/$prefix-model.json"
    "$rpc_client" --port "$port" send "$work/add-module-request.json" \
      -o "$work/$prefix-add-module.json"
    send_raw "$port" \
      '{"jsonrpc":"2.0","id":"unknown-1","method":"unknown"}' \
      "$work/$prefix-error.json"
    return
  fi
  "$rpc_client" --port "$port" execute "$work/start.json" \
    -O max-depth=1 -o "$work/$prefix-execute-branching.json"
  "$rpc_client" --port "$port" execute "$work/start.json" \
    -O max-depth=1 -o "$work/$prefix-execute-trivial.json"
  "$rpc_client" --port "$port" execute "$work/done.json" \
    -O max-depth=10 -o "$work/$prefix-execute-stuck.json"
  if [[ -n "$configuration_state" ]]; then
    "$rpc_client" --port "$port" execute "$configuration_state" \
      -O max-depth=1 -o "$work/$prefix-execute-trivial-configuration.json"
  fi
  "$rpc_client" --port "$port" simplify "$work/bool.json" \
    -o "$work/$prefix-simplify.json"
  "$rpc_client" --port "$port" send "$work/implies-valid-request.json" \
    -o "$work/$prefix-implies-valid.json"
  "$rpc_client" --port "$port" send "$work/implies-invalid-request.json" \
    -o "$work/$prefix-implies-invalid.json"
  "$rpc_client" --port "$port" send "$work/implies-consequent-universal-request.json" \
    -o "$work/$prefix-implies-consequent-universal.json"
  "$rpc_client" --port "$port" get-model "$work/model-sat.json" \
    -o "$work/$prefix-model-sat.json"
  "$rpc_client" --port "$port" get-model "$work/model-unsat.json" \
    -o "$work/$prefix-model-unsat.json"
  "$rpc_client" --port "$port" send "$work/add-module-request.json" \
    -o "$work/$prefix-add-module.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"unknown-1","method":"unknown"}' \
    "$work/$prefix-error-unknown.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"bad-execute","method":"execute","params":{}}' \
    "$work/$prefix-invalid-execute.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"bad-simplify","method":"simplify","params":{}}' \
    "$work/$prefix-invalid-simplify.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"bad-implies","method":"implies","params":{}}' \
    "$work/$prefix-invalid-implies.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"bad-model","method":"get-model","params":{}}' \
    "$work/$prefix-invalid-get-model.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"bad-module","method":"add-module","params":{}}' \
    "$work/$prefix-invalid-add-module.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"error-add-module-malformed","method":"add-module","params":{"module":"module BROKEN"}}' \
    "$work/$prefix-error-add-module-malformed.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"error-add-module-new-symbol","method":"add-module","params":{"module":"module RPC-NEW-SYMBOL symbol Lblnew{}() : SortGeneratedTopCell{} [] endmodule []"}}' \
    "$work/$prefix-error-add-module-new-symbol.json"
  send_raw "$port" \
    '{"jsonrpc":"2.0","id":"error-execute-bad-symbol","method":"execute","params":{"state":{"format":"KORE","version":1,"term":{"tag":"App","name":"LblNOPE","sorts":[],"args":[]}}}}' \
    "$work/$prefix-error-execute-bad-symbol.json"
  send_raw "$port" '[]' "$work/$prefix-error-empty-batch.json"
  send_raw "$port" \
    '[{"jsonrpc":"2.0","id":"error-cancel-in-batch","method":"cancel"}]' \
    "$work/$prefix-error-cancel-in-batch.json"
  send_raw "$port" \
    "$(jq -c '{
      jsonrpc: "2.0",
      id: "error-implies-top",
      method: "implies",
      params: {
        antecedent: {
          format: "KORE",
          version: 1,
          term: {
            tag: "Top",
            sort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []}
          }
        },
        consequent: .
      }
    }' "$work/start.json")" \
    "$work/$prefix-error-implies-top.json"
)

# N28: a backend error (error.code 1..9) is compared by class: code, message, and each
# detail's error sentence. The context lines are the port's own diagnostics and the term is
# the echoed input, so every detail keeps only its context's JSON type and loses its term.
# Success responses and the JSON-RPC protocol errors (negative codes) pass through unchanged.
normalize_backend_error_class() {
  jq -S 'def by_class: if type == "object"
                       then (if has("context") then .context |= type else . end) | del(.term)
                       else . end;
         if type == "object" and (.error | type) == "object"
            and (.error.code | type) == "number" and .error.code >= 1 and .error.code <= 9
         then .error.data |= (if type == "array" then map(by_class) else by_class end)
         else . end'
}

# N40: the keys of a `rule-substitution` are the variables of the applied rule, each printed with
# the engine's marker that keeps it apart from the state's variables in the one predicate: the
# port escapes its `Rule#` marker (`Rule-hX`), Booster drops the `#` (`RuleX`). Both are mapped
# to `Rule#X`, X the rule variable's name in the definition; the bound values are compared as
# printed.
normalize_rule_substitution_keys() {
  local rule_variable='def rule_variable:
      (if startswith("@") then "@" else "" end) as $at
      | ltrimstr("@") as $name
      | if ($name | startswith("Rule-h")) then
          $at + "Rule#" + ($name | ltrimstr("Rule-h")
            | gsub("-(?<c>[-hba])"; {"-": "-", "h": "#", "b": "!", "a": "@"}[.c]))
        elif ($name | startswith("Rule")) then $at + "Rule#" + ($name | ltrimstr("Rule"))
        else . end;'
  jq "$rule_variable"'
    walk(if type == "object" and has("rule-substitution")
         then .["rule-substitution"] |= walk(
                if type == "object" and .tag == "Equals"
                   and (.first | type) == "object" and (.first.tag == "EVar" or .first.tag == "SVar")
                then .first.name |= rule_variable else . end)
         else . end)'
}

# rpc_readings RESPONSE
#   The readings a default-mode k-rust answer took, from its `readings` extension
#   ({parameter, reading} objects on the result and on each next state): distinct
#   `parameter=reading` pairs joined by commas, or `none`.
rpc_readings() {
  jq -r '[(.result? // {}) | objects | (.readings // []), ((.["next-states"] // []) | .[] | objects | (.readings // []))]
    | add // [] | map("\(.parameter)=\(.reading)") | unique
    | if length == 0 then "none" else join(",") end' "$1"
}

normalize_rpc_response() {
  local response=$1
  local input=$2
  # N27: next-states lists the successors in engine-internal rule order; compare it as a
  # multiset (sorted by canonical JSON, length and every element field kept). jq -S sorts keys
  # only on output, so the sort key canonicalizes them itself.
  # k-rust's `open-point` extension names the parameter at which an `aborted` execute stopped
  # (docs/compatibility.md, "Reading modes"); the reference has no such field, and the answer
  # both sides give is `aborted` with its state, which is still compared. Its `readings`
  # extension lists the readings of decided parameters a default-mode answer took (on the result
  # and on each next state); the gate records them (rpc_readings) and compares the answer.
  local next_states='def canonical: walk(if type == "object" then to_entries | sort_by(.key) | from_entries else . end) | tojson;
    (if (.result? | type) == "object" then del(.result["open-point"]) | del(.result.readings) else . end)
    | (if (.result? | type) == "object" and (.result["next-states"]? | type) == "array"
    then .result["next-states"] |= map(if type == "object" then del(.readings) else . end) else . end)
    | if (.result? | type) == "object" and (.result["next-states"]? | type) == "array"
    then .result["next-states"] |= sort_by(canonical) else . end'
  # N40 runs first: the N27 sort key includes the rule-substitution keys.
  normalize_rule_substitution_keys <"$input" |
  case "$response" in
    error-add-module-malformed)
      jq -S "$next_states | .error.data.error |= type"
      ;;
    error-execute-bad-symbol)
      jq -S "$next_states | .error.data |= map({error: (.error | type)})"
      ;;
    *)
      jq -S "$next_states"
      ;;
  esac | normalize_backend_error_class
}

# N19, equivalence = "simplified-implication": an implies response whose implication payload
# differs from the oracle's is accepted only when the two payloads denote the same patterns.
# Everything but the payload (status, condition, id) must be equal as it stands, except k-rust's
# `readings` extension on the result, which the gate records (rpc_readings) and excludes here as
# normalize_rpc_response does for every other answer; the antecedent
# and the consequent of each side are then simplified by `krust kore-simplify` against the
# reference definition, and the two simplified antecedents, and the two simplified consequents,
# must print identically. Simplification replaces a pattern by an equal one, so identical
# results show that the payloads are equal patterns. The evidence depends on the port's
# simplifier, like C8.
compare_simplified_implication() {
  local reference=$1
  local rust=$2
  local stem=$3
  local side part input
  for input in "$reference" "$rust"; do
    if [[ "$(jq -r '.result.implication.term.tag // empty' "$input")" != Implies ]]; then
      echo "error: $input carries no Implies implication payload to simplify" >&2
      exit 1
    fi
  done
  if ! diff -u \
    <(jq -S 'del(.result.implication, .result.readings)' "$reference") \
    <(jq -S 'del(.result.implication, .result.readings)' "$rust"); then
    echo "error: RPC implies response differs outside the implication payload" >&2
    exit 1
  fi
  for part in first second; do
    for side in reference rust; do
      input=$reference
      if [[ "$side" == rust ]]; then
        input=$rust
      fi
      jq --arg part "$part" \
        '{format: "KORE", version: 1, term: .result.implication.term[$part]}' \
        "$input" >"$stem-$side-$part.json"
      # In the gates' reading mode, as every krust the gate compares: a step depending on a
      # decided parameter takes its default or its policy's pick, and krust lists the readings
      # the simplification took in its readings report; one depending on an undecided parameter
      # stops (exit 1).
      if ! (
        ulimit -v "$rust_memory_kib"
        export KRUST_REPORT_READINGS="$stem-$side-$part.readings.json"
        "$krust_gate_binary" kore-simplify \
          "$work/kompiled/definition.kore" \
          --module "$main_module" \
          --pattern "$stem-$side-$part.json" \
          --output "$stem-$side-$part.simplified.kore" \
          "${krust_gate_reading_args[@]}"
      ) 2>"$stem-$side-$part.simplify.stderr"; then
        cat "$stem-$side-$part.simplify.stderr" >&2
        echo "error: krust kore-simplify of the $side implication $part failed" >&2
        exit 1
      fi
      reference_krust_readings "$stem-$side-$part.readings.json" >"$stem-$side-$part.readings"
      if [[ -s "$stem-$side-$part.readings" ]]; then
        echo "[$name:rpc] krust kore-simplify of the $side implication $part took the readings:"
        sed 's/^/  /' "$stem-$side-$part.readings"
      fi
    done
    if ! diff -u \
      "$stem-reference-$part.simplified.kore" \
      "$stem-rust-$part.simplified.kore"; then
      echo "error: simplified implication $part differs between the oracle and Rust" >&2
      exit 1
    fi
  done
  echo "[$name:rpc] implication payloads equal after krust kore-simplify of both sides"
}

echo "[$name:rpc] compiling the reference Haskell definition"
(
  ulimit -v "$reference_memory_kib"
  export GHCRTS=${REFERENCE_GHCRTS--N1}
  export K_OPTS="$reference_k_opts"
  reference_cached kompile "$name" --output-root "$work/kompiled" --kdep "$kdep" -- \
    "$kompile" "$semantics" \
    --backend haskell \
    --main-module "$main_module" \
    --syntax-module "$syntax_module" \
    --output-definition "$work/kompiled" \
    --warnings none
)
export K_DIFFERENTIAL_DEFINITION="$work/kompiled/definition.kore"
export K_DIFFERENTIAL_MODULE="$main_module"

echo "[$name:rpc] generating request configurations"
if [[ "$name" == imp ]]; then
  run_reference_krun "$work/state.kore" \
    "$program" \
    --definition "$work/kompiled" \
    "${configuration_args[@]}" \
    --depth 0 \
    --smt none \
    --output kore
  (
    ulimit -v "$rust_memory_kib"
    export GHCRTS=
    reference_cached kore-parser "$name:state.json" -- \
      "$kore_parser" "$work/kompiled/definition.kore" \
      --pattern "$work/state.kore" \
      --module "$main_module" \
      --print-pattern-json \
      --no-print-definition >"$work/state.json"
  )
else
  generate_state "$program" "start"
  generate_state "$stuck_program" "done"
fi

jq -n '{
  format: "KORE",
  version: 1,
  term: {
    tag: "DV",
    sort: {tag: "SortApp", name: "SortBool", args: []},
    value: "true"
  }
}' >"$work/bool.json"
if [[ "$name" == imp ]]; then
  jq '{
    jsonrpc: "2.0",
    id: 1,
    method: "implies",
    params: {antecedent: ., consequent: ., "assume-defined": true}
  }' "$work/state.json" >"$work/implies-request.json"
  jq '{
    format: "KORE",
    version: 1,
    term: {
      tag: "Equals",
      argSort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      sort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      first: .term,
      second: .term
    }
  }' "$work/state.json" >"$work/model.json"
else
  jq '{
    jsonrpc: "2.0",
    id: "implies-valid",
    method: "implies",
    params: {antecedent: ., consequent: ., "assume-defined": true}
  }' "$work/start.json" >"$work/implies-valid-request.json"
  jq --slurp '{
    jsonrpc: "2.0",
    id: "implies-invalid",
    method: "implies",
    params: {antecedent: .[1], consequent: .[0], "assume-defined": true}
  }' "$work/start.json" "$work/done.json" >"$work/implies-invalid-request.json"
  # The consequent is the start configuration with the program in the <k> cell (every
  # inj{S, SortKItem} argument) replaced by the variable X:S, which the antecedent does not
  # mention: a consequent-only universal (docs/compatibility.md#rpc-behavior).
  jq '{
    jsonrpc: "2.0",
    id: "implies-consequent-universal",
    method: "implies",
    params: {
      antecedent: .,
      consequent: (.term |= walk(
        if type == "object" and .tag == "App" and .name == "inj"
           and .sorts[1].name == "SortKItem"
        then .args = [{tag: "EVar", name: "VarX", sort: .sorts[0]}]
        else . end)),
      "assume-defined": true
    }
  }' "$work/start.json" >"$work/implies-consequent-universal-request.json"
  if ! jq -e '[.params.consequent | .. | objects | select(.tag == "EVar")] | length > 0' \
    "$work/implies-consequent-universal-request.json" >/dev/null; then
    echo "error: the start configuration of $name has no <k> item to replace by a variable" >&2
    exit 2
  fi
  jq '{
    format: "KORE",
    version: 1,
    term: {
      tag: "Equals",
      argSort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      sort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      first: .term,
      second: .term
    }
  }' "$work/start.json" >"$work/model-sat.json"
  jq --slurp '{
    format: "KORE",
    version: 1,
    term: {
      tag: "Equals",
      argSort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      sort: {tag: "SortApp", name: "SortGeneratedTopCell", args: []},
      first: .[0].term,
      second: .[1].term
    }
  }' "$work/start.json" "$work/done.json" >"$work/model-unsat.json"
fi
jq -n '{
  jsonrpc: "2.0",
  id: "add-module",
  method: "add-module",
  params: {module: "module RPC-EXTRA\nendmodule []", "name-as-id": true}
}' >"$work/add-module-request.json"

# The oracle sessions run uncached: each response depends on every earlier request to the same
# server (add-module changes what later requests see), so only a whole session could be a cache
# entry, and a warm run of this whole gate costs under two CPU seconds.
reference_oracles=("$kore_rpc")
if [[ "${REFERENCE_RPC_ORACLE:-}" == both ]]; then
  reference_oracles=("$reference_bin/kore-rpc-booster" "$reference_bin/kore-rpc")
elif [[ -n "${REFERENCE_RPC_ORACLE:-}" ]]; then
  echo "error: REFERENCE_RPC_ORACLE must be unset or 'both'" >&2
  exit 2
fi
for reference_oracle in "${reference_oracles[@]}"; do
  if [[ ! -x "$reference_oracle" ]]; then
    echo "error: requested RPC oracle is unavailable: $reference_oracle" >&2
    exit 2
  fi
  if grep -q -- '--no-smt' <<<"$("$reference_oracle" --help 2>&1)"; then
    rpc_flavour=booster
    oracle_name=kore-rpc-booster
    smt_off_args=(--no-smt)
    server_extra_args=()
  else
    rpc_flavour=legacy
    oracle_name=kore-rpc
    smt_off_args=(--smt none)
    server_extra_args=(--no-bug-report)
  fi
  echo "[$name:rpc] collecting pinned $oracle_name responses"
  (
    ulimit -v "$reference_memory_kib"
    export GHCRTS=${REFERENCE_GHCRTS--N1}
    exec "$reference_oracle" "$work/kompiled/definition.kore" \
      --module "$main_module" \
      "${smt_off_args[@]}" \
      --server-port "$reference_port" \
      "${server_extra_args[@]}"
  ) >"$work/server-$rpc_flavour.log" 2>&1 &
  server_pid=$!
  server_log="$work/server-$rpc_flavour.log"
  wait_for_server "$reference_port"
  collect_responses "$server_port" "reference-$rpc_flavour"
  stop_server
done

echo "[$name:rpc] building the Rust RPC server"
reference_announce_krust_gate_build
(
  ulimit -v "$rust_memory_kib"
  export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
  cargo build --quiet --release "${krust_gate_cargo_args[@]}" \
    --manifest-path "$workspace/Cargo.toml" -p k-rust --bin krust
)

echo "[$name:rpc] collecting Rust responses"
(
  ulimit -v "$rust_memory_kib"
  exec "$krust_gate_binary" kore-rpc "$work/kompiled/definition.kore" \
    --module "$main_module" \
    --server-port "$rust_port" \
    "${krust_gate_reading_args[@]}"
) >"$work/server.log" 2>&1 &
server_pid=$!
server_log="$work/server.log"
wait_for_server "$rust_port"
collect_responses "$server_port" rust
stop_server

mapfile -t responses < <(jq -r '.responses[]' <<<"$rpc")
for reference_oracle in "${reference_oracles[@]}"; do
  if grep -q -- '--no-smt' <<<"$("$reference_oracle" --help 2>&1)"; then
    rpc_flavour=booster
    oracle_name=kore-rpc-booster
  else
    rpc_flavour=legacy
    oracle_name=kore-rpc
  fi
  for response in "${responses[@]}"; do
    echo "[$name:rpc:$oracle_name:$response] comparing JSON response"
    echo "[$name:rpc:$response] readings taken: $(rpc_readings "$work/rust-$response.json")"
    oracle_exception=$(jq -c --arg oracle "$oracle_name" --arg response "$response" \
      '(."oracle-exception" // [])[] |
       select(.oracle == $oracle and .response == $response)' <<<"$rpc")
    if [[ -n "$oracle_exception" ]]; then
      expected=$(jq -r '.expected' <<<"$oracle_exception")
      recorded_reference=$(jq -r '.reference' <<<"$oracle_exception")
      reason=$(jq -r '.reason' <<<"$oracle_exception")
      echo "[$name:rpc:$oracle_name:$response] oracle-exception: $reason"
      if [[ ! -f "$expected" || ! -f "$recorded_reference" ]]; then
        echo "error: RPC oracle exception for $name:$response needs committed expected and reference files" >&2
        exit 2
      fi
      if diff -q <(jq -S . "$expected") <(jq -S . "$recorded_reference") >/dev/null; then
        echo "error: committed RPC oracle exception expectations for $name:$response are equal" >&2
        exit 2
      fi
      if ! diff -u \
        <(jq -S . "$expected") \
        <(jq -S . "$work/rust-$response.json"); then
        echo "error: Rust RPC response no longer matches the adjudicated expectation for $response" >&2
        exit 1
      fi
      if ! diff -u \
        <(jq -S . "$recorded_reference") \
        <(jq -S . "$work/reference-$rpc_flavour-$response.json"); then
        echo "error: $oracle_name response no longer matches the recorded deviation for $response" >&2
        exit 1
      fi
      if diff -q \
        <(jq -S . "$work/reference-$rpc_flavour-$response.json") \
        <(jq -S . "$work/rust-$response.json") >/dev/null; then
        echo "error: RPC oracle exception for $name:$response is no longer needed" >&2
        exit 1
      fi
      equivalence=$(jq -r '.equivalence // empty' <<<"$oracle_exception")
      case "$equivalence" in
        simplified-implication)
          compare_simplified_implication \
            "$work/reference-$rpc_flavour-$response.json" \
            "$work/rust-$response.json" \
            "$work/$rpc_flavour-$response"
          ;;
        "") ;;
        *)
          echo "error: unknown RPC oracle-exception equivalence for $name:$response: $equivalence" >&2
          exit 2
          ;;
      esac
    elif ! diff -u \
      <(normalize_rpc_response "$response" "$work/reference-$rpc_flavour-$response.json") \
      <(normalize_rpc_response "$response" "$work/rust-$response.json"); then
      echo "error: RPC response differs for $oracle_name:$response" >&2
      exit 1
    fi
  done
done

reference_cache_finish
echo "reference local JSON-RPC differential corpus passed"
