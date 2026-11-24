#!/usr/bin/env bash
# Runs one reference-K invocation of the GLR probe and caches what it says under runs/NAME/.
#
#   GLR_PROBE_SCRATCH=DIR run.sh NAME [--mem-max SIZE] [--in PATH]... [--derived PATH]... -- CMD ARG...
#
# The command runs with DIR as its working directory, so its arguments are paths relative to DIR
# and no absolute scratch path reaches the command line. CMD is a tool name of k/result/bin
# (kompile, kast, krun) or a path relative to DIR (a generated parser).
# --in PATH: an input, relative to DIR, whose sha256 goes in the key. DIR holds byte copies of
#   the repository files at the same relative paths (krs/..., kcore/...), so a key's path is the
#   repository's.
# --derived PATH: a file the command reads that an earlier invocation built (a parser binary);
#   its sha256 goes in the key too, under "derived".
# --mem-max SIZE: the scope's MemoryMax (default 16G, scripts/reference-memory-guard.sh's
#   job bound), with MemorySwapMax=0.
#
# The JVM heap is bounded by K_OPTS, set from REFERENCE_DIFFERENTIAL_K_OPTS (8 GiB heap), and
# every GHC program by GHCRTS=-M8G. Each run is its own `systemd-run --user --scope`; the scope's
# memory.peak is read once, at exit, from inside it, and GNU time gives the largest process's
# maximum resident size. The run is bounded by GLR_PROBE_TIMEOUT seconds (default 240; exit 124).
#
# Writes runs/NAME/: key.json, command.txt, exit, wall-ms, scope-memory-peak-bytes,
# max-rss-kib, stderr (with the scratch and worktree prefixes written <scratch> and <root>), and
# stdout when under 64 KiB, else stdout.sha256 and stdout.bytes. The full stdout stays at
# DIR/out/NAME.stdout.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../../.." && pwd)
scratch=${GLR_PROBE_SCRATCH:?set GLR_PROBE_SCRATCH}
scratch=$(cd "$scratch" && pwd)
name=$1; shift
mem_max=16G; inputs=(); derived=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do
  case $1 in
    --mem-max) mem_max=$2; shift 2 ;;
    --in) inputs+=("$2"); shift 2 ;;
    --derived) derived+=("$2"); shift 2 ;;
    *) echo "run.sh: unknown option $1" >&2; exit 2 ;;
  esac
done
[ "${1:-}" = -- ] || { echo "run.sh: missing --" >&2; exit 2; }
shift
cmd=("$@")
# An argument `-cNAME=@@PATH` is krun's `-cNAME=VALUE` with VALUE the text of PATH (relative to
# DIR). The key and command.txt keep the `@@PATH` form; PATH must also be an --in.
exec_args=()
for arg in "${cmd[@]:1}"; do
  if [[ $arg =~ ^(-c[A-Za-z0-9_]+=)@@(.+)$ ]]; then
    exec_args+=("${BASH_REMATCH[1]}$(cat "$scratch/${BASH_REMATCH[2]}")")
  else
    exec_args+=("$arg")
  fi
done
tool=${cmd[0]}
kbin=$root/k/result/bin
if [ -x "$kbin/$tool" ]; then
  exe=$kbin/$tool; shown_tool=k/result/bin/$tool
else
  exe=$tool; shown_tool=$tool
fi
gnu_time=$(type -P time) || { echo "run.sh: no GNU time on PATH" >&2; exit 2; }
timeout_s=${GLR_PROBE_TIMEOUT:-240}
k_opts='-Xmx8192m -Xss1m -XX:+UseSerialGC -XX:CompressedClassSpaceSize=128m -XX:MaxMetaspaceSize=256m -XX:ReservedCodeCacheSize=128m -Dscala.concurrent.context.numThreads=2 -Dscala.concurrent.context.maxThreads=2'
export REFERENCE_DIFFERENTIAL_K_OPTS=$k_opts
export K_OPTS=$REFERENCE_DIFFERENTIAL_K_OPTS
export GHCRTS=-M8G

out=$here/runs/$name
mkdir -p "$out" "$scratch/out"
# A JSON object {path: sha256} of the given files under DIR.
hash_object() {
  local p
  for p in "$@"; do printf '%s\0%s\0' "$p" "$(sha256sum "$scratch/$p" | cut -d' ' -f1)"; done |
    jq -c -R -s 'split("\u0000")[:-1] | [range(0; length; 2) as $i | {(.[$i]): .[$i + 1]}] | add // {}'
}
# A JSON array of the arguments, read as NUL-separated text so that no argument is a jq option.
json_array() {
  printf '%s\0' "$@" | jq -c -R -s 'split("\u0000")[:-1]'
}
jq -n \
  --arg version "$(cat "$root/k/result/lib/kframework/version")" \
  --arg store "$(basename "$(readlink -f "$root/k/result")")" \
  --arg k_opts "$K_OPTS" --arg ghcrts "$GHCRTS" --arg mem_max "$mem_max" --argjson timeout "$timeout_s" \
  --argjson command "$(json_array "$shown_tool" "${cmd[@]:1}")" \
  --argjson inputs "$(hash_object ${inputs[@]+"${inputs[@]}"})" \
  --argjson derived "$(hash_object ${derived[@]+"${derived[@]}"})" \
  '{k_pin: ("k-" + $version + "-" + ($store | capture("k-[0-9.]+-(?<c>[0-9a-f]{12})").c)), k_store: $store,
    command: $command, k_opts: $k_opts, ghcrts: $ghcrts, scope_memory_max: $mem_max,
    timeout_seconds: $timeout, inputs: $inputs, derived: $derived}' > "$out/key.json"
sha256sum "$out/key.json" | cut -d' ' -f1 > "$out/key.sha256"
{
  printf 'K_OPTS=%s\nGHCRTS=%s\n' "$K_OPTS" "$GHCRTS"
  printf 'cd <scratch> && %s' "$shown_tool"
  printf ' %q' "${cmd[@]:1}"
  printf '\n'
} > "$out/command.txt"

meta=$scratch/out/$name
rm -f "$meta.exit" "$meta.wall" "$meta.peak" "$meta.time"
cd "$scratch" || exit 2
systemd-run --user --scope --quiet --collect -p "MemoryMax=$mem_max" -p MemorySwapMax=0 \
  --unit="glr-probe-$$-${EPOCHREALTIME//[!0-9]/}" -- \
  bash -c '
    meta=$1; gnu_time=$2; timeout_s=$3; shift 3
    cg=$(sed -n "s/^0:://p" /proc/self/cgroup)
    start=$(date +%s%N)
    nice -n 19 "$gnu_time" -v -o "$meta.time" timeout "$timeout_s" "$@" > "$meta.stdout" 2> "$meta.stderr"
    rc=$?
    end=$(date +%s%N)
    echo $(( (end - start) / 1000000 )) > "$meta.wall"
    cat "/sys/fs/cgroup$cg/memory.peak" > "$meta.peak"
    echo "$rc" > "$meta.exit"
  ' _ "$meta" "$gnu_time" "$timeout_s" "$exe" ${exec_args[@]+"${exec_args[@]}"}
scope_rc=$?
if [ ! -f "$meta.exit" ]; then
  echo "scope ended before the command's exit was recorded (systemd-run status $scope_rc)" > "$meta.exit.note"
  echo "$scope_rc" > "$meta.exit"
fi
cp "$meta.exit" "$out/exit"
cp "$meta.wall" "$out/wall-ms" 2>/dev/null || echo unknown > "$out/wall-ms"
cp "$meta.peak" "$out/scope-memory-peak-bytes" 2>/dev/null || echo unknown > "$out/scope-memory-peak-bytes"
sed -n 's/^\tMaximum resident set size (kbytes): //p' "$meta.time" > "$out/max-rss-kib"
sed -n 's/^\tCommand terminated by signal \(.*\)$/\1/p; s/^Command terminated by signal \(.*\)$/\1/p' "$meta.time" > "$out/signal"
[ -s "$out/signal" ] || rm -f "$out/signal"
# stderr is the tools' diagnostics; only the two directory prefixes are rewritten.
sed -e "s|$scratch|<scratch>|g" -e "s|$root|<root>|g" "$meta.stderr" > "$out/stderr"
rm -f "$out/stdout" "$out/stdout.sha256" "$out/stdout.bytes"
bytes=$(stat -c %s "$meta.stdout")
if [ "$bytes" -lt 65536 ]; then
  cp "$meta.stdout" "$out/stdout"
else
  sha256sum "$meta.stdout" | cut -d' ' -f1 > "$out/stdout.sha256"
  echo "$bytes" > "$out/stdout.bytes"
fi
echo "$name: exit $(cat "$out/exit"), $(cat "$out/wall-ms") ms, scope peak $(cat "$out/scope-memory-peak-bytes") B, max RSS $(cat "$out/max-rss-kib") KiB, stdout $bytes B"
