#!/usr/bin/env bash
# Usage: test/lake-par.sh [MODULE...] (default: KcoreSpec).
# As in lake-serial.sh, each Lake process gets one Lean thread and a 12 GiB scope.
set -efu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1

declare -A remaining=() importers=()
ready=()

# Track both path packages too: on a cold build two KcoreSpec modules can
# share a prerequisite outside KcoreSpec. Ignore imports from the toolchain.
visit() {
  local module=$1 file dep deps count=0
  case ${remaining[$module]-} in
    visiting) echo "import cycle at $module" >&2; exit 1 ;;
    '') ;;
    *) return 0 ;;
  esac
  remaining[$module]=visiting
  file=${module//./\/}.lean
  case $module in
    KcoreTests|KcoreTests.*) file=test/$file ;;
    KoreParser|KoreParser.*) file=../kore-lean/$file ;;
    MatchingLogic|MatchingLogic.*) file=../aml-port/$file ;;
  esac
  # Let Lake report a missing module through the normal failure path.
  if [[ -f $file ]]; then
    deps=$(awk '$1 == "import" && $2 ~ /^(KcoreSpec|KcoreTests|KoreParser|MatchingLogic)(\.|$)/ {print $2}' "$file")
    for dep in $deps; do
      visit "$dep"
      importers[$dep]+=" $module"
      count=$((count + 1))
    done
  fi
  remaining[$module]=$count
  if (( count == 0 )); then ready+=("$module"); fi
}

if (( $# == 0 )); then set -- KcoreSpec; fi
for root in "$@"; do visit "$root"; done

mkdir -p .lake
logs=$(mktemp -d .lake/lake-par.XXXXXXXX)
declare -A running=()
started=()
cleanup() {
  local pid
  # GNU timeout forwards TERM to the whole build process group.
  for pid in "${!running[@]}"; do kill "$pid" 2>/dev/null || :; done
  wait
  rm -rf -- "$logs"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 129' HUP

next=0
while (( next < ${#ready[@]} || ${#running[@]} )); do
  while (( next < ${#ready[@]} )); do
    # Reap completions (including failures) before admitting another build.
    for pid in "${!running[@]}"; do
      kill -0 "$pid" 2>/dev/null || break 2
    done
    # Reserve 16 GiB for the host and allow 4 GiB per concurrent build.
    available=$(LC_ALL=C free -g | awk '$1 == "Mem:" {print $NF}')
    if [[ ! $available =~ ^[0-9]+$ ]]; then
      echo "lake-par: could not read available memory from free -g" >&2
      exit 1
    fi
    if (( available < 16 + 4 * (${#running[@]} + 1) )); then
      if (( ${#running[@]} )); then break; fi
      echo "lake-par: need 20 GiB available, found $available GiB at $(date -Is)" >&2
      exit 75
    fi

    module=${ready[next]}
    started[next]=$SECONDS
    timeout -k 10 3600 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
      lake build "+$module" >"$logs/$next" 2>&1 &
    running[$!]=$next
    next=$((next + 1))
  done

  rc=0
  wait -n -p pid "${!running[@]}" || rc=$?
  index=${running[$pid]}
  unset 'running[$pid]'
  module=${ready[index]}
  elapsed=$((SECONDS - started[index]))
  log=$logs/$index
  if (( rc != 0 )); then
    echo "$module: FAILED ($elapsed s)"
    grep -m30 -E 'error|✖' "$log" || tail -n30 "$log"
    if (( rc == 75 )); then exit 75; fi
    exit 1
  fi
  if grep -Eq "(Built|Building) ${module//./\\.}\b" "$log"; then
    echo "$module: built ($elapsed s)"
  fi
  for importer in ${importers[$module]-}; do
    remaining[$importer]=$((remaining[$importer] - 1))
    if (( remaining[$importer] == 0 )); then ready+=("$importer"); fi
  done
done
echo "all built"
