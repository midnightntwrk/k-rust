#!/usr/bin/env bash
# krun --haskell-backend-command adapter for the empty-needle probe.
# Return the branch point to krun and cache one timed execute per successor.
set -eu -o pipefail
source scripts/reference-server-port.sh
definition=$(dirname "$1")/definition.kore
shift
while (($#)); do
  case "$1" in
    --module) module=$2; shift 2 ;;
    --pattern) pattern=$2; shift 2 ;;
    --output) output=$2; shift 2 ;;
    --execute-to-branch) shift ;;
    *) echo "Unexpected kore-exec argument: $1" >&2; exit 2 ;;
  esac
done

bin=$(dirname "$K_KOMPILE")
"$bin/kore-rpc" "$definition" --module "$module" --smt none --no-bug-report --server-port 0 >&2 &
server=$!
trap 'kill "$server" 2>/dev/null || :; wait "$server" 2>/dev/null || :' EXIT
reference_wait_for_server_port "$server" /dev/null 0
exec {rpc}<>"/dev/tcp/127.0.0.1/$reference_listening_port"

# Transfer each newline-delimited JSON-RPC response verbatim. Only the Rust
# binding reads or prints KORE. The branch states are opaque to the transport.
bun -e '
  const native = require(process.env.K_RUST_NAPI);
  const source = await Bun.file(process.argv[1]).text();
  const state = JSON.parse(native.parseKoreNative(source).json);
  console.log(JSON.stringify({jsonrpc: "2.0", id: 0, method: "execute",
    params: {state, "step-timeout": 5000}}));
' "$pattern" >&"$rpc"
IFS= read -r response <&"$rpc"
printf '%s\n' "$response" >"$RPC_CACHE.branch.json"

bun -e '
  const native = require(process.env.K_RUST_NAPI);
  const {result} = await Bun.file(process.argv[1]).json();
  const next = result["next-states"];
  if (result.reason !== "branching" || next.length !== 4)
    throw Error("Expected four pending cases at the branch point");
  if ([result.state, ...next].some(s => s.predicate || s.substitution))
    throw Error("Expected unconditional concrete configurations");
  await Bun.write(process.argv[2], native.printKoreNative(JSON.stringify(result.state.term)));
  console.log(JSON.stringify(next.map((s, i) => ({jsonrpc: "2.0", id: i + 1,
    method: "execute", params: {state: s.term, "step-timeout": 1000}}))));
' "$RPC_CACHE.branch.json" "$output" >&"$rpc"
IFS= read -r response <&"$rpc"
printf '%s\n' "$response" >"$RPC_CACHE.cases.json"
