#!/usr/bin/env bash
# A missing place refuses no sentence (ticket KCORE-LOCATION). Two texts of KRS's native KORE, whose
# user sentences carry `Source` and no `Location`: test/place/peano.kore
# (docs-site/lean-examples/peano as KRS emitted it, 2026-11-22) and test/place/sources.kore
# (krs-cli tests/source_comments.rs after KRS's SPANS round 1: a context's cool rule applies
# `isKResult` of the user's sort KResult). Each is read in the variants of test/place/variants.py:
#   asis, located (a `Location` beside each `Source`, nested in the module's), repeated (one
#   `Location` repeated on every sentence), placeless (no `Source` anywhere: sorts, KResult's among
#   them, symbols and rules written without any place), loconly (a `Location` and no `Source` on
#   every user sentence), twoloc (one sort written with two
#   `Location`s: a place that cannot be written back, refused at the declaration).
# For each, one line: the text, the variant, `kcore roundtrip`'s verdict (`exact`: `emit` gives the
# text back up to sentence order, the tie's `Reordered`), the account's parse line, and the refusals
# (stage refusals and sentences classified refused, as `reason(head)`), compared with
# test/place/expected.txt. Where peano's lines say `exact`, `parse: ok; wf true` and no refusal, a
# missing, nested or repeated place refuses nothing there. sources' refusals are not about place
# (`anywhere` on an equation; without any `Source`, the symbol it heads is read through the
# generated sentences' arm), listed in the expected file as they stand.
# Run after `lake build kcore`. Usage: test/place-optional.sh [--write]
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
[ -x .lake/build/bin/kcore ] || { echo "place-optional: no .lake/build/bin/kcore (lake build kcore)"; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
run() { LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 600 .lake/build/bin/kcore "$@"; }
for w in peano sources; do
  python3 -I test/place/variants.py "test/place/$w.kore" "$T/$w" || exit 2
  for v in asis located repeated placeless loconly twoloc; do
    f="$T/$w/$v.kore"
    run account "$f" > "$T/acc" 2>&1
    run roundtrip "$f" > "$T/rt" 2>&1
    verdict=$(head -1 "$T/rt" | awk '{print $1}')
    parse=$(grep -m1 '^parse:' "$T/acc" | sed 's/; failing.*//')
    refs=$( { grep -E '^      sentence [0-9]+ \(' "$T/acc" | sed -E 's/^      sentence [0-9]+ \(([^)]*)\): ([A-Za-z]+).*/\2(\1)/'
              grep -E '^  [0-9]+ refused [A-Za-z]+' "$T/acc" | sed -E 's/^  [0-9]+ refused ([A-Za-z]+).*/\1(classified)/'; } | sort -u | tr '\n' ' ')
    echo "$w $v $verdict | ${parse:-no parse line} | ${refs:-none}"
  done
done > "$T/out"
if [ "${1:-}" = --write ]; then cp "$T/out" test/place/expected.txt; cat "$T/out"; exit 0; fi
if diff -u test/place/expected.txt "$T/out"; then echo "place-optional: ok ($(wc -l < "$T/out") variants as expected)"
else echo "place-optional: FAIL (above)"; exit 1; fi
