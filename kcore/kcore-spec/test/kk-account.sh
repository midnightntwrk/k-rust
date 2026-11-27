#!/usr/bin/env bash
# Row KORE in K, read (DONE-0 C10 part 1, and the list of reading notes C9 part 1 asks of a row):
# `kcore account` on ref-kk's text, the text test/kk-kompile.toml records (its `text`, whose SHA-256
# test/kk-kompile.sh checks against the record), kompiled from krs/semantics/kore/kore.k.
# 2026-11-27: the catalogue deleted that encoded source. The account reads the committed examples/ref-kk text.
# Exit 1 when any of these does not hold of the account:
#   - no sentence classified refused, no stage refusal, no read sentence left unaccounted, no
#     refusal by the account;
#   - `parse: ok; wf true; failing: []` and `coreOK: true; failing: []`.
# No expected file: the conditions above are the criterion's, not a recorded run's output.
# Prints the readings the text uses: the reading notes (sentences classified `read NOTE`, the
# connective readings, and the counts of the readings no sentence is classified as:
# ruleRightDefined, keyFunctionAsMember, equationPriority, owiseAsPriority,
# owiseDisjunctNarrower), then the inert and unread classes, as test/imp-account.sh does for row imp.
# Run after `lake build kcore`; `kcore` under a 12 GiB memory scope, one thread.
# Usage: test/kk-account.sh   (from anywhere)
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
KORE=$(python3 -I -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["text"])' test/kk-kompile.toml) \
  || { echo "kk-account: no \`text\` in test/kk-kompile.toml"; exit 1; }
[ -f "$KORE" ] || { echo "kk-account: no text $KORE"; exit 1; }
[ -x .lake/build/bin/kcore ] || { echo "kk-account: no .lake/build/bin/kcore (lake build kcore)"; exit 2; }
out=$(mktemp); trap 'rm -f "$out"' EXIT
LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
  timeout 600 .lake/build/bin/kcore account "$KORE" > "$out" 2>&1 || { echo "kk-account: kcore account failed"; tail -3 "$out"; exit 1; }
fail=0
need() { grep -qxF -- "$1" "$out" || { echo "kk-account: missing line: $1"; fail=1; }; }
need "stage refusals (of sentences classified read): 0"
need "read and not accounted for: 0"
need "refused by the account: 0"
need "parse: ok; wf true; failing: []"
need "coreOK: true; failing: []"
if grep -qE '^  [0-9]+ refused' "$out"; then echo "kk-account: sentences classified refused:"; grep -E '^  [0-9]+ refused' "$out"; fail=1; fi

echo "account of $KORE: $(grep -m1 '^user module' "$out")"
echo "reading notes the text uses:"
grep -E '^  [0-9]+ read [a-zA-Z]+ ' "$out" | sed 's/^ */  /'
sed -n '/^connective readings per sentence/p' "$out" | sed 's/^/  /'
grep -E '\((ruleRightDefined|keyFunctionAsMember|equationPriority|owiseAsPriority|owiseDisjunctNarrower)\)' "$out" \
  | sed -E 's/^(.*) \(([A-Za-z]+)\): ([0-9]+)$/  \2: \3  (\1)/'
echo "inert and unread classes:"
grep -E '^  [0-9]+ (inert|unread) ' "$out" | sed 's/^ */  /'
[ $fail -eq 0 ] && echo "kk-account: ok (refuses nothing; parse ok, wf true, coreOK true)" || echo "kk-account: FAIL"
exit $fail
