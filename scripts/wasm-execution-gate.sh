#!/usr/bin/env bash
# The WASM execution gate: compile the pinned WASM semantics with krust, run `krust krun` on the
# programs of upstream's tests/simple and `krust kprove` on the specs of upstream's tests/proofs,
# and compare each result with scripts/wasm-execution-gate.toml.
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$workspace/scripts/reference-memory-guard.sh"
reference_use_gate_reading_mode
reference_enter_whole_job "$@"
source "$workspace/scripts/reference-pins.sh"
k_checkout=${K_CHECKOUT:-"$workspace/k"}
wasm_checkout=${WASM_SEMANTICS_CHECKOUT:-"$workspace/wasm-semantics"}
manifest="$workspace/scripts/wasm-execution-gate.toml"
success_configuration="$workspace/scripts/wasm-execution-gate.success.kore"
program_timeout=${WASM_EXECUTION_GATE_PROGRAM_TIMEOUT_SECONDS:-30}
proof_timeout=${WASM_EXECUTION_GATE_PROOF_TIMEOUT_SECONDS:-60}
work=
update=false

usage() {
  cat <<'EOF'
usage: scripts/wasm-execution-gate.sh [--work DIR] [--update] [CASE...]

Compile the pinned WASM semantics (test.md, WASM-TEST) with krust, run `krust krun` on each
program of wasm-semantics/tests/simple and `krust kprove` on each spec of
wasm-semantics/tests/proofs, and compare the results with scripts/wasm-execution-gate.toml.
A CASE is a manifest name (`simple/arithmetic`, `proofs/loops`); without one, every case runs.
Exit status 3 when a result differs, 2 on a usage or setup error.

A program's result is its exit status, its standard error, and its standard output: either
`success`, the final configuration of a passing upstream test as krust renders it
(scripts/wasm-execution-gate.success.kore), or the SHA-256 of another output. A proof's result
is its exit status, its standard error, and its verdict: the lines of standard output indented
by at most two spaces (each claim's status and state counts, and where a failed claim stopped);
a proof that fails also records the SHA-256 of its whole standard output, which holds the
configuration each failed claim stopped on. A recorded result other than success states its
reason as `known_failure`, and a success has none; the gate checks this before it compiles
(exit 2), and --update drops the reason of a case that now succeeds.

krust is $KRUST_BIN when set, otherwise the gate binary built as the reference gates build it
(KRUST_GATE_Z3, KRUST_GATE_TARGET_DIR, KRUST_GATE_INVARIANT_CHECKS). The checkouts are
$WASM_SEMANTICS_CHECKOUT and $K_CHECKOUT (default: the workspace's wasm-semantics and k), at
the pins of scripts/reference-differential.toml. Each program runs under a
$WASM_EXECUTION_GATE_PROGRAM_TIMEOUT_SECONDS limit (default 30), each proof under
$WASM_EXECUTION_GATE_PROOF_TIMEOUT_SECONDS (default 60).

  --work DIR   keep the compiled definition and every output in DIR (default: a temporary
               directory, removed on exit unless a result differs)
  --update     rewrite the selected cases' expected results in the manifest from this run
EOF
}

die() {
  echo "error: $*" >&2
  exit 2
}

cases=()
while (($#)); do
  case "$1" in
    --work) work=${2:?}; shift 2 ;;
    --update) update=true; shift ;;
    -h | --help) usage; exit 0 ;;
    -*) usage >&2; die "unknown argument $1" ;;
    *) cases+=("$1"); shift ;;
  esac
done

[[ "$program_timeout" =~ ^[1-9][0-9]*$ ]] || die "WASM_EXECUTION_GATE_PROGRAM_TIMEOUT_SECONDS must be positive"
[[ "$proof_timeout" =~ ^[1-9][0-9]*$ ]] || die "WASM_EXECUTION_GATE_PROOF_TIMEOUT_SECONDS must be positive"
semantics="$wasm_checkout/pykwasm/src/pykwasm/kdist/wasm-semantics"
builtin="$k_checkout/k-distribution/include/kframework/builtin"
[[ -f "$semantics/test.md" ]] || die "no WASM semantics at $wasm_checkout (set WASM_SEMANTICS_CHECKOUT)"
[[ -d "$builtin" ]] || die "no K builtin directory at $k_checkout (set K_CHECKOUT)"
reference_require_git_pin WASM "$wasm_checkout" "$WASM_REFERENCE_REVISION"
reference_require_git_pin K "$k_checkout" "$K_REFERENCE_REVISION"

# report MODE [CASE...]
#   The manifest step. MODE `check` checks that every recorded result other than success states
#   its reason (`known_failure`) and that no success carries one; `compare` checks that and
#   compares the selected cases' outputs in $work with the manifest (exit 3 on a difference);
#   `update` rewrites the selected cases' results from $work and checks the rewritten manifest.
report() {
  python3 - "$manifest" "$success_configuration" "$work" "$@" <<'EOF'
import difflib, hashlib, json, re, sys, tomllib
from pathlib import Path

manifest_path, success_path, work = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
mode, selected = sys.argv[4], sys.argv[5:]
text = manifest_path.read_text()
loaded = tomllib.loads(text)
success = success_path.read_bytes()
cases = [("program", case) for case in loaded["program"]] + [("proof", case) for case in loaded["proof"]]
selected = set(selected or [case["name"] for _, case in cases])


RESULT_KEYS = ("exit", "stderr", "stdout", "verdict")

# Gates compare decided answers: krust runs in the default reading mode (the memory guard exports
# KRUST_READING_MODE=default) and lists the readings of KCore's parameters it took in its readings
# report, `<case>.readings.json` (KRUST_REPORT_READINGS: a JSON array of
# {"parameter", "reading", "entry"}), which is printed per case. A decided reading warns of
# nothing; a reading no registry choice takes still warns, once per run or per proof of a claim,
# and that warning is taken out of the compared standard error, since the report records it. This
# reads JSON and krust's own diagnostic text, which name registry identifiers only; nothing of K
# or KORE is read.
READING_WARNING = re.compile(
    r"^warning: .*? took the reading ([a-z0-9-]+) of the open parameter ([a-z0-9-]+)[,;].*(?:\n|$)",
    re.MULTILINE,
)


def succeeded(kind, result):
    """A program succeeds when it exits 0 with the configuration upstream's passing tests reach,
    a proof when it exits 0, which it does when every claim is proven."""
    if kind == "program":
        return result.get("exit") == 0 and result.get("stdout") == "success"
    return result.get("exit") == 0


def reason_errors(entries):
    """A recorded result other than success says why in `known_failure` (an upstream list of
    failing tests, or a FOLLOWUPS item), so that a defect cannot look like a known failure; a
    success has nothing to explain."""
    errors = []
    for kind, case in entries:
        reason = case.get("known_failure")
        if succeeded(kind, case):
            if reason is not None:
                errors.append(f"{case['name']}: records success, so it carries no known_failure")
        elif not (isinstance(reason, str) and reason.strip()):
            errors.append(f"{case['name']}: records a result other than success without a "
                          "known_failure reason")
    return errors


def fail_on(errors):
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        sys.exit(2)


fail_on(reason_errors(cases))
if mode == "check":
    sys.exit(0)


def digest(stdout):
    return f"sha256:{hashlib.sha256(stdout).hexdigest()} ({len(stdout)} bytes)"


def measure(kind, name):
    def output(suffix):
        return (work / (name.replace("/", "-") + suffix)).read_bytes()

    stdout = output(".stdout")
    stderr = output(".stderr").decode()
    try:
        rows = json.loads(output(".readings.json"))
        readings = ", ".join(sorted({f"{row['parameter']}={row['reading']}" for row in rows})) or "none"
    except FileNotFoundError:
        # A run the case's timeout stopped writes no report.
        readings = "unknown (no readings report)"
    result = {"exit": int(output(".exit")), "stderr": READING_WARNING.sub("", stderr)}
    print(f"{name}: readings taken: {readings}")
    if kind == "program":
        result["stdout"] = "success" if stdout == success else digest(stdout)
    else:
        lines = stdout.decode().splitlines()
        result["verdict"] = "".join(line + "\n" for line in lines if re.match(r"^ {0,2}\S", line))
        # The verdict says where a failed claim stopped but not on which configuration; the
        # digest of the whole output pins that too.
        if result["exit"] != 0:
            result["stdout"] = digest(stdout)
    seconds = int(output(".milliseconds")) / 1000
    return result, stdout, seconds


def toml_string(value):
    if "\n" in value:
        return '"""\n' + value.replace("\\", "\\\\").replace('"""', '\\"""') + '"""'
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


if mode == "update":
    header = []
    for line in text.splitlines(keepends=True):
        if not line.startswith("#"):
            break
        header.append(line)
    out = header
    updated = []
    for kind, case in cases:
        if case["name"] in selected:
            kept = {key: value for key, value in case.items() if key not in RESULT_KEYS}
            case = kept | measure(kind, case["name"])[0]
            if succeeded(kind, case) and "known_failure" in case:
                print(f"{case['name']}: now success; dropped known_failure {case.pop('known_failure')!r}")
        updated.append((kind, case))
        out.append(f"\n[[{kind}]]\n")
        for key, value in case.items():
            out.append(f"{key} = {value if isinstance(value, int) else toml_string(value)}\n")
    manifest_path.write_text("".join(out))
    print(f"updated {len(selected)} cases in {manifest_path}")
    fail_on(reason_errors(updated))
    sys.exit(0)

differences = 0
for kind, case in cases:
    name = case["name"]
    if name not in selected:
        continue
    measured, stdout, seconds = measure(kind, name)
    differing = [key for key in RESULT_KEYS
                 if (key in measured or key in case) and measured.get(key) != case.get(key)]
    if not differing:
        if kind == "program":
            shown = measured["stdout"]
        else:
            statuses = re.findall(r"^claim .*?: (\w+)", measured["verdict"], re.MULTILINE)
            shown = ", ".join(f"{statuses.count(s)} {s}" for s in sorted(set(statuses)))
        known = f"; known failure: {case['known_failure']}" if "known_failure" in case else ""
        print(f"{name}: ok, exit {measured['exit']}, {shown} ({seconds:.1f} s){known}")
        continue
    differences += 1
    print(f"{name}: DIFFERS ({seconds:.1f} s)")
    if "known_failure" in case:
        print(f"  recorded as a known failure: {case['known_failure']}")
    if measured["exit"] == 124:
        print("  timed out")
    for key in differing:
        expected, actual = str(case.get(key, "(absent)")), str(measured.get(key, "(absent)"))
        if "\n" in expected + actual or len(expected + actual) > 100:
            print(f"  {key}:")
            for line in difflib.unified_diff(expected.splitlines(), actual.splitlines(),
                                             "expected", "measured", lineterm="", n=1):
                print(f"    {line}")
        else:
            print(f"  {key}: expected {expected}, measured {actual}")
    if (kind == "program" and case.get("stdout") == "success" and measured["stdout"] != "success"
            and stdout):
        diff = list(difflib.unified_diff(success.decode().splitlines(), stdout.decode().splitlines(),
                                         "success", "measured", lineterm="", n=1))
        for line in diff[:40]:
            print(f"    {line}")
        if len(diff) > 40:
            print(f"    ... {len(diff) - 40} more diff lines")
print(f"{len(selected) - differences} of {len(selected)} cases as recorded")
sys.exit(3 if differences else 0)
EOF
}

report check || exit 2

# One line per selected case: kind, name, and for a proof its two modules.
entries=$(python3 - "$manifest" "${cases[@]}" <<'EOF'
import sys, tomllib
with open(sys.argv[1], "rb") as manifest:
    loaded = tomllib.load(manifest)
known = {case["name"]: ("program", case) for case in loaded["program"]}
known |= {case["name"]: ("proof", case) for case in loaded["proof"]}
selected = sys.argv[2:] or list(known)
unknown = [name for name in selected if name not in known]
if unknown:
    sys.exit(f"error: unknown case {' '.join(unknown)}; cases: {' '.join(known)}")
for name in selected:
    kind, case = known[name]
    print("\t".join([kind, name, case.get("module", ""), case.get("definition_module", "")]))
EOF
) || exit 2

if [[ -n "${KRUST_BIN:-}" ]]; then
  krust=$KRUST_BIN
else
  reference_announce_krust_gate_build
  cargo build --quiet --release "${krust_gate_cargo_args[@]}" --manifest-path "$workspace/Cargo.toml" \
    -p k-rust --bin krust
  krust=$krust_gate_binary
fi
[[ -x "$krust" ]] || die "no krust executable at $krust"

# Created only once the setup has succeeded, so that a setup error leaves nothing behind.
if [[ -z "$work" ]]; then
  work=$(mktemp -d "${TMPDIR:-/tmp}/k-rust-wasm-execution.XXXXXX")
  remove_work=true
else
  mkdir -p "$work"
  work=$(cd "$work" && pwd)
  remove_work=false
fi

# Runs one case: TIMEOUT NAME ARGUMENT..., with standard input closed so that a definition that
# reads $STDIN gets end of file instead of the caller's terminal or pipe.
run_case() {
  local limit=$1 name=$2 output="$work/${2//\//-}"
  local started finished status=0
  shift 2
  started=$(date +%s%N)
  rm -f "$output.readings.json"
  KRUST_REPORT_READINGS="$output.readings.json" \
    timeout -s INT -k 10 "$limit" "$krust" "$@" </dev/null >"$output.stdout" 2>"$output.stderr" || status=$?
  finished=$(date +%s%N)
  echo "$status" >"$output.exit"
  echo $(((finished - started) / 1000000)) >"$output.milliseconds"
}

# The programs are sentences of the test language, whose grammar is WASM-TEST-SYNTAX. Each
# proof compiles its own spec module in process.
if grep -q '^program' <<<"$entries"; then
  echo "[wasm] compiling test.md (WASM-TEST) with $krust"
  "$krust" kcompile "$semantics/test.md" --main-module WASM-TEST --syntax-module WASM-TEST-SYNTAX \
    --backend rust --output-directory "$work/definition" --builtin-directory "$builtin" \
    </dev/null >"$work/kcompile.log" 2>&1 \
    || die "compiling WASM failed; see $work/kcompile.log"
fi

while IFS=$'\t' read -r kind name module definition_module; do
  case "$kind" in
    program)
      run_case "$program_timeout" "$name" krun --definition "$work/definition" --sort Stmts \
        "${krust_gate_reading_args[@]}" \
        "$wasm_checkout/tests/$name.wast"
      ;;
    proof)
      run_case "$proof_timeout" "$name" kprove "$wasm_checkout/tests/$name-spec.k" \
        --main-module "$module" --definition-module "$definition_module" -I "$semantics" \
        "${krust_gate_reading_args[@]}" \
        --builtin-directory "$builtin"
      ;;
  esac
done <<<"$entries"

status=0
report "$([[ "$update" == true ]] && echo update || echo compare)" "${cases[@]}" || status=$?

if ((status == 0)) && [[ "$remove_work" == true ]]; then
  find "$work" -depth -delete
elif ((status != 0)); then
  echo "outputs kept in $work"
fi
exit "$status"
