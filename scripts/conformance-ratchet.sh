#!/usr/bin/env bash
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
helper="$workspace/scripts/conformance/ratchet.py"
measure="$workspace/scripts/conformance/measure.py"
summarize="$workspace/scripts/conformance/summarize.py"
driver=${CONFORMANCE_DRIVER:-"$workspace/scripts/conformance/run.py"}
value_contract_gate=${CONFORMANCE_VALUE_CONTRACT_GATE:-"$workspace/scripts/value-contract-corpus.sh"}
expectations="$workspace/scripts/conformance/expectations.toml"
log=${CONFORMANCE_RATCHET_LOG:-}
runs_dir=${CONFORMANCE_RATCHET_RUNS_DIR:-}
jobs=2
label=
seed=
seed_acceptance=false
audit=false
audit_sequence=
all=false
force=false
dry_run=false
cases=()
stages=()
original_args=("$@")

usage() {
  cat <<'EOF'
usage: scripts/conformance-ratchet.sh --label LABEL (--all | --cases NAME... | --stage STAGE) [OPTIONS]
       scripts/conformance-ratchet.sh --seed RESULTS --label LABEL [OPTIONS]
       scripts/conformance-ratchet.sh --seed-acceptance --label LABEL --log PATH
       scripts/conformance-ratchet.sh --audit [--sequence N] [--log PATH]

Measure selected K regression-new cases, append their per-case ranks to the
standing ratchet, and fail with status 3 if a non-excluded rank decreases
against the previous measurement with the same driver version (a hash of the
driver and its verdict module, verdicts.py beside it) or if any
non-excluded measured case is below its initial measurement floor (its first recorded rank),
whatever the driver version and whether or not this run lowered it.
The versioned accepted_verdict is also a floor, even for a fresh log or driver.
It also fails with status 3 when a step exclusion of a measured case matches no
step of it (a stale exclusion), and reports how many steps each exclusion id excluded.
A measurement then runs the critical-pair corpus gate (scripts/value-contract-corpus.sh) on the
cases of its manifest that it compiled, and fails with that gate's status when it differs.
--seed-acceptance initializes a local log from those recorded verdicts without running tools.
--audit reads the log and expectations, lists every case below its required floor,
and fails with status 3 when one of them is not excluded.

Options:
  --jobs N
  --log PATH          required; standing ratchet log (or CONFORMANCE_RATCHET_LOG)
  --runs-dir PATH     required when measuring (or CONFORMANCE_RATCHET_RUNS_DIR)
  --expectations PATH
  --force
  --dry-run
EOF
}

die() {
  echo "error: $*" >&2
  exit 2
}

require_value() {
  (($# >= 2)) || die "$1 requires a value"
}

while (($#)); do
  case "$1" in
    --label)
      require_value "$@"
      label=$2
      shift 2
      ;;
    --seed)
      require_value "$@"
      seed=$2
      shift 2
      ;;
    --seed-acceptance)
      seed_acceptance=true
      shift
      ;;
    --cases)
      shift
      (($#)) || die "--cases requires at least one case"
      before=${#cases[@]}
      while (($#)) && [[ "$1" != --* ]]; do
        cases+=("$1")
        shift
      done
      ((${#cases[@]} > before)) || die "--cases requires at least one case"
      ;;
    --stage)
      require_value "$@"
      stages+=("$2")
      shift 2
      ;;
    --all)
      all=true
      shift
      ;;
    --audit)
      audit=true
      shift
      ;;
    --sequence)
      require_value "$@"
      audit_sequence=$2
      shift 2
      ;;
    --jobs)
      require_value "$@"
      jobs=$2
      shift 2
      ;;
    --log)
      require_value "$@"
      log=$2
      shift 2
      ;;
    --runs-dir)
      require_value "$@"
      runs_dir=$2
      shift 2
      ;;
    --expectations)
      require_value "$@"
      expectations=$2
      shift 2
      ;;
    --force)
      force=true
      shift
      ;;
    --dry-run)
      dry_run=true
      shift
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      die "unknown argument: $1"
      ;;
  esac
done

[[ -n "$log" ]] || die "--log is required (or set CONFORMANCE_RATCHET_LOG)"

if [[ "$audit" == true ]]; then
  [[ -z "$label" && -z "$seed" && "$seed_acceptance" == false && "$all" == false && ${#cases[@]} -eq 0 && ${#stages[@]} -eq 0 ]] || \
    die "--audit cannot be combined with a label, a seed, or a run selection"
  [[ -f "$helper" ]] || die "missing ratchet helper: $helper"
  [[ -f "$log" ]] || die "missing ratchet log: $log"
  command -v python3 >/dev/null || die "python3 is required"
  audit_args=(--log "$log" --expectations "$expectations")
  if [[ -n "$audit_sequence" ]]; then
    [[ "$audit_sequence" =~ ^[0-9]+$ ]] || die "--sequence must be a non-negative integer"
    audit_args+=(--sequence "$audit_sequence")
  fi
  exec python3 "$helper" audit "${audit_args[@]}"
fi

[[ -n "$label" ]] || die "--label is required"
[[ "$label" != *$'\n'* ]] || die "--label must be one line"
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || die "--jobs must be a positive integer"
[[ -f "$helper" ]] || die "missing ratchet helper: $helper"
[[ -f "$expectations" ]] || die "missing expectations: $expectations"
command -v python3 >/dev/null || die "python3 is required"

lock=
cleanup() {
  if [[ -n "$lock" ]]; then
    rmdir "$lock" 2>/dev/null || true
  fi
}
trap cleanup EXIT

acquire_lock() {
  lock="${log}.lock"
  mkdir -p "$(dirname "$log")"
  if ! mkdir "$lock" 2>/dev/null; then
    die "ratchet log is locked by another run: $lock"
  fi
}

if [[ -n "$seed" || "$seed_acceptance" == true ]]; then
  [[ "$all" == false && ${#cases[@]} -eq 0 && ${#stages[@]} -eq 0 ]] || \
    die "--seed cannot be combined with a run selection"
  seed_args=()
  if [[ -n "$seed" ]]; then
    [[ "$seed_acceptance" == false ]] || die "--seed and --seed-acceptance are mutually exclusive"
    [[ -f "$seed" ]] || die "missing seed results: $seed"
    seed_args=(--results "$seed")
  fi
  acquire_lock
  exec_status=0
  python3 "$helper" seed \
    "${seed_args[@]}" \
    --expectations "$expectations" \
    --log "$log" \
    --label "$label" || exec_status=$?
  exit "$exec_status"
fi

if [[ "$all" == false && ${#cases[@]} -eq 0 && ${#stages[@]} -eq 0 ]]; then
  die "select cases with --all, --cases, or --stage"
fi
[[ -n "$runs_dir" ]] || die "--runs-dir is required (or set CONFORMANCE_RATCHET_RUNS_DIR)"

selection_args=(--expectations "$expectations")
if [[ "$all" == true ]]; then
  selection_args+=(--all)
fi
if ((${#cases[@]})); then
  selection_args+=(--cases "${cases[@]}")
fi
for stage in "${stages[@]}"; do
  selection_args+=(--stage "$stage")
done
mapfile -t selected < <(python3 "$helper" select "${selection_args[@]}")
((${#selected[@]})) || die "the selection contains no conformance cases"

selection=all
if [[ "$all" == false ]]; then
  selection="cases=$(IFS=,; echo "${cases[*]}");stages=$(IFS=,; echo "${stages[*]}")"
fi

[[ -x "$driver" ]] || die "conformance driver is not executable: $driver"
[[ -f "$measure" ]] || die "missing measurement helper: $measure"
[[ -f "$summarize" ]] || die "missing summary helper: $summarize"
command -v jq >/dev/null || die "jq is required"
command -v sha256sum >/dev/null || die "sha256sum is required"

source "$workspace/scripts/reference-memory-guard.sh"
reference_enter_whole_job "${original_args[@]}"
source "$workspace/scripts/reference-pins.sh"

custom_driver=false
if [[ -n "${CONFORMANCE_DRIVER:-}" ]]; then
  custom_driver=true
fi
kompile=${K_KOMPILE:-"$workspace/k/result/bin/kompile"}
kore_parser=${K_KORE_PARSER:-"$(dirname "$kompile")/kore-parser"}
k_bin=$(dirname "$kompile")
k_checkout=${K_CHECKOUT:-"$workspace/k"}
if [[ "$custom_driver" == false || "${REFERENCE_DIFFERENTIAL_ALLOW_UNPINNED:-0}" != 1 ]]; then
  [[ -x "$kompile" ]] || die "set K_KOMPILE to the pinned reference kompile executable"
  [[ -x "$kore_parser" ]] || die "set K_KORE_PARSER to the matching pinned kore-parser executable"
  reference_require_k_version "$kompile"
  reference_require_git_pin K "$k_checkout" "$K_REFERENCE_REVISION"
fi

# The reference-output cache (scripts/reference_cache.py) replays a reference recipe whose inputs
# are unchanged; krust and every comparison still run. It is chosen only after the pin checks
# above. A key that misses an input would replay a stale result; the maximum entry age bounds
# that, and so does a fixed cadence: every fourth measured --all run against one log recomputes
# and compares each entry it would replay (verify) unless REFERENCE_CACHE says otherwise.
reference_cache_mode=$(python3 "$workspace/scripts/reference_cache.py" mode | cut -f1)
if [[ -z "${REFERENCE_CACHE:-}" && "$reference_cache_mode" == on && "$all" == true && -f "$log" ]]; then
  measured_all_runs=$(python3 -c '
import sys, tomllib
with open(sys.argv[1], "rb") as source:
    runs = tomllib.load(source).get("run", [])
print(sum(1 for run in runs if run.get("selection") == "all" and run.get("sequence", 0) > 0))
' "$log")
  if (((measured_all_runs + 1) % 4 == 0)); then
    reference_cache_mode=verify
    echo "[conformance] measured --all run $((measured_all_runs + 1)) of this log verifies the reference cache (every fourth)"
  fi
fi
echo "[conformance] reference cache: $reference_cache_mode"

if [[ "$all" == true ]]; then
  if command -v agent-self >/dev/null; then
    echo "[conformance] memory envelope before the all-case run"
    agent-self
  fi
  if [[ "${CONFORMANCE_HEAVY_JOB_ACTIVE:-0}" == 1 && "$force" == false ]]; then
    die "another heavy job is declared active; retry alone or pass --force after checking agent-self"
  fi
fi

krust=${CONFORMANCE_KRUST:-}
if [[ -z "$krust" ]]; then
  command -v cargo >/dev/null || die "cargo is required to build krust"
  echo "[conformance] building the release krust binary"
  reference_announce_krust_gate_build
  cargo build --quiet --release "${krust_gate_cargo_args[@]}" \
    --manifest-path "$workspace/Cargo.toml" -p k-rust --bin krust
  krust=$krust_gate_binary
fi
[[ -x "$krust" ]] || die "krust executable is not executable: $krust"

test_binary=${CONFORMANCE_TEST_BINARY:-}
if [[ -z "$test_binary" ]]; then
  # Release, beside the gate krust: a definition.kore mismatch report on a large definition
  # took minutes with the workspace and its dependencies unoptimized (opt-level 0 throughout) and
  # ran into the driver's comparator timeout.
  echo "[conformance] building the release reference comparison test binary"
  test_binary=$(reference_build_comparator "$workspace" --release "${krust_gate_cargo_args[@]}")
fi
[[ -x "$test_binary" ]] || die "reference comparison test binary is not executable: $test_binary"

driver_version=${CONFORMANCE_DRIVER_VERSION:-}
if [[ -z "$driver_version" ]]; then
  # run.py computes every case verdict through verdicts.py beside it, so the version covers both;
  # a driver with no verdict module beside it is versioned by its own content.
  driver_sources=("$driver")
  if [[ -f "$(dirname "$driver")/verdicts.py" ]]; then
    driver_sources+=("$(dirname "$driver")/verdicts.py")
  fi
  driver_version=$(cat "${driver_sources[@]}" | git -C "$workspace" hash-object --stdin)
fi
krust_sha256=$(sha256sum "$krust" | awk '{print $1}')
test_binary_sha256=$(sha256sum "$test_binary" | awk '{print $1}')
workspace_revision=$(git -C "$workspace" rev-parse HEAD)

if [[ "$dry_run" == true ]]; then
  printf '[conformance] would run %d case(s):' "${#selected[@]}"
  printf ' %s' "${selected[@]}"
  printf '\n'
  exit 0
fi

acquire_lock
[[ -f "$log" ]] || die "seed entry 0 before running: $log"
sequence=$(python3 "$helper" next-sequence --log "$log")
label_slug=$(sed 's/[^A-Za-z0-9._-]/-/g' <<<"$label")
[[ -n "$label_slug" ]] || die "--label must contain a path-safe character"
mkdir -p "$runs_dir"
run_dir="$runs_dir/$sequence-$label_slug"
if ! mkdir "$run_dir" 2>/dev/null; then
  die "run artifact directory already exists: $run_dir"
fi
results="$run_dir/results.toml"
logs="$run_dir/logs"
mkdir "$logs"
export REFERENCE_CACHE_LOG=${REFERENCE_CACHE_LOG:-"$run_dir/reference-cache.jsonl"}

# The latest case seconds of earlier runs order this run longest first (scripts/conformance/run.py).
mapfile -t previous_results < <(python3 - "$runs_dir" <<'PY'
import pathlib, re, sys
runs = []
for path in pathlib.Path(sys.argv[1]).glob("*/results.toml"):
    match = re.match(r"([0-9]+)-", path.parent.name)
    if match:
        runs.append((int(match.group(1)), str(path)))
for _, path in sorted(runs)[-5:]:
    print(path)
PY
)
previous_results_args=()
for previous in "${previous_results[@]}"; do
  previous_results_args+=(--previous-results "$previous")
done

driver_args=(
  --workspace "$workspace"
  --k-bin "$k_bin"
  --krust "$krust"
  --test-binary "$test_binary"
  --kore-parser "$kore_parser"
  --work-tree "${CONFORMANCE_WORK_TREE:-/tmp/k-rust-conformance/k-distribution}"
  --results "$results"
  --logs "$logs"
  --expectations "$expectations"
  --jobs "$jobs"
  --reference-cache "$reference_cache_mode"
  --memory-guard "$reference_job_guard_kind"
  "${previous_results_args[@]}"
  --cases "${selected[@]}"
)
# Gates compare decided answers: every krust run and proof the driver spawns reads KCore's
# parameters in the default mode, so a step depending on a decided parameter takes its default
# reading, and a step depending on an undecided one still stops there, naming open(<parameter>)
# (krust reads KRUST_READING_MODE when no --strict-readings is given; the driver passes the
# environment on). Exported so that an inherited KRUST_READING_MODE=strict does not make the gate
# strict again. The readings taken are recorded below from the readings reports: KRUST_REPORT_READINGS
# names a directory, in which each krust run, proof and simplification the driver spawns writes a
# report of its own, `<command>-<process id>.json` (k_rust::backend::readings), so the driver's
# parallel krust processes do not overwrite each other's.
export KRUST_READING_MODE=default
readings_dir="$run_dir/readings"
mkdir -p "$readings_dir"
export KRUST_REPORT_READINGS="$readings_dir"
driver_command=("$driver")
if [[ "$driver" == *.py ]]; then
  driver_command=(python3 "$driver")
fi

echo "[conformance] measuring ${#selected[@]} case(s) into $run_dir"
set +e
python3 "$measure" --log "$run_dir/driver" -- \
  "${driver_command[@]}" "${driver_args[@]}"
driver_status=$?
set -e
if [[ -f "$run_dir/driver.stdout" ]]; then
  cat "$run_dir/driver.stdout"
fi
if ((driver_status != 0)); then
  cat "$run_dir/driver.stderr" >&2
  echo "error: conformance driver exited $driver_status; ratchet log was not changed" >&2
  exit "$driver_status"
fi
[[ -f "$results" ]] || die "conformance driver did not produce results: $results"

python3 "$summarize" "$results" "$run_dir/summary.md"

# The readings the run's krust executions took, recorded from the readings reports in
# $readings_dir (a JSON array of {"parameter", "reading", "entry"} per krust process), one
# `<report>\t<parameter>\t<reading>` line per distinct pair, `<report>` the report's file name. A
# report names its krust process, not the driver's step log, which the driver alone knows. It
# reads JSON of registry identifiers only; nothing of K or KORE is read. A failure here only loses
# the record, never the run.
python3 - "$readings_dir" "$run_dir/readings.tsv" <<'PY' || echo "warning: the readings of this run were not recorded" >&2
import json, pathlib, sys
reports, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
rows = set()
for path in sorted(reports.glob("*.json")):
    for row in json.loads(path.read_text()):
        rows.add((path.name, row["parameter"], row["reading"]))
out.write_text("".join(f"{report}\t{parameter}\t{reading}\n" for report, parameter, reading in sorted(rows)))
counts = {}
for _, parameter, reading in rows:
    counts[f"{parameter}={reading}"] = counts.get(f"{parameter}={reading}", 0) + 1
summary = ", ".join(f"{pair} ({count})" for pair, count in sorted(counts.items())) or "none"
print(f"[conformance] readings taken (per krust process, {out}): {summary}")
PY
# Every reading recorded names a registry row and one of its readings
# (k_rust_backend::registry_rows::readings_tsv_problems); a reading that names none fails the
# ratchet after the log is appended, as the critical-pair gate does.
readings_status=0
if [[ -f "$run_dir/readings.tsv" ]]; then
  "$krust" check-readings "$run_dir/readings.tsv" || readings_status=$?
fi
wall_seconds=$(sed -n 's/^wall_seconds = //p' "$run_dir/driver.meta.toml")
peak_rss_mib=$(sed -n 's/^peak_rss_mib = //p' "$run_dir/driver.meta.toml")
[[ "$wall_seconds" =~ ^[0-9]+([.][0-9]+)?$ ]] || die "measurement has no wall_seconds"
[[ "$peak_rss_mib" =~ ^[0-9]+$ ]] || die "measurement has no peak_rss_mib"

append_status=0
python3 "$helper" append \
  --results "$results" \
  --expectations "$expectations" \
  --log "$log" \
  --label "$label" \
  --workspace-revision "$workspace_revision" \
  --k-revision "$K_REFERENCE_REVISION" \
  --driver-version "$driver_version" \
  --krust-sha256 "$krust_sha256" \
  --test-binary-sha256 "$test_binary_sha256" \
  --selection "$selection" \
  --jobs "$jobs" \
  --wall-seconds "$wall_seconds" \
  --peak-rss-mib "$peak_rss_mib" \
  --artifacts "$run_dir" || append_status=$?

# The critical-pair corpus gate (V12) reads definitions this driver compiles, so it runs on the
# cases of its manifest that this run compiled, from the same work tree; a difference fails the
# ratchet as a rank below its floor does.
mapfile -t value_contract_cases < <(python3 - "$workspace/scripts/value-contract-corpus.toml" \
  "${selected[@]}" <<'PY'
import sys, tomllib
selected = set(sys.argv[2:])
prefix, suffix = "conformance:tests/regression-new/", "/krust-kompiled/definition.kore"
with open(sys.argv[1], "rb") as manifest:
    for case in tomllib.load(manifest)["case"]:
        definition = case["definition"]
        if (definition.startswith(prefix) and definition.endswith(suffix)
                and definition[len(prefix):-len(suffix)] in selected):
            print(case["name"])
PY
)
value_contract_status=0
if ((${#value_contract_cases[@]})); then
  echo "[conformance] critical-pair corpus (scripts/value-contract-corpus.sh): ${value_contract_cases[*]}"
  "$value_contract_gate" \
    --work-tree "${CONFORMANCE_WORK_TREE:-/tmp/k-rust-conformance/k-distribution}" \
    "${value_contract_cases[@]}" || value_contract_status=$?
fi
if ((append_status != 0)); then
  exit "$append_status"
fi
if ((readings_status != 0)); then
  echo "error: a reading in $run_dir/readings.tsv names no registry row or no reading of its row" >&2
  exit "$readings_status"
fi
exit "$value_contract_status"
