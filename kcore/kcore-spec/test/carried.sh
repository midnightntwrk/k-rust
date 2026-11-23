#!/usr/bin/env bash
# The sentences a definition carries as written (Presentation.carried, KcoreSpec/Carried.lean): a
# claim, a lemma `emit` does not write from its own data, a macro symbol's declaration and its
# `functional` axiom, which no part of Γ reads and `emit` writes back unchanged, so the tie's
# `Reordered defn.emit kore` holds of a text that holds them. On test/place/peano.kore (KRS's native KORE of peano, which round-trips
# exactly) with sentences added (test/carried/variants.py):
#   carried    the four forms: `kcore roundtrip` exact, wf true, the account's carried line;
#              `kcore gen --tie` passes its precheck (the package is written, not built)
#   unplaced   the lemma without a `Source`, and kinst with a K installation's builtin file's: carried
#              all the same (a place states nothing; the reader takes a lemma by its content), so
#              each round-trips exactly and passes the precheck as `carried` does
#   extra      a second copy of a selector-inverse lemma of the text, which `emit` writes from its
#              own data (beside its projection's selector-domain axiom) and so does not carry: the
#              text holds a sentence `emit` does not write back while every emitted sentence is in
#              the text; `kcore gen --tie` refuses ("emit is not the KORE up to order"), naming the
#              text's sentence
#   valueless  a macro symbol's `functional` axiom whose result sort has no value: carried and of no
#              carried form, so wf fails at the presentation
# One block per variant, compared with test/carried/expected.txt. Run after `lake build kcore`.
# Usage: test/carried.sh [--write]
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
[ -x .lake/build/bin/kcore ] || { echo "carried: no .lake/build/bin/kcore (lake build kcore)"; exit 2; }
T=.lake/carried-test; rm -rf "$T"; mkdir -p "$T"
run() { LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 600 .lake/build/bin/kcore "$@"; }
python3 -I test/carried/variants.py test/place/peano.kore "$T" || exit 2
for v in carried unplaced kinst extra valueless; do
  f="$T/$v.kore"
  echo "== $v"
  run roundtrip "$f" 2>&1 | head -1 | sed -E "s#$T/##; s#: .*##"
  run account "$f" > "$T/$v.acc" 2>&1
  grep -E '^parse:|^sentences carried as written' "$T/$v.acc" | sed 's/; failing: \[\(.\{0,120\}\).*/; failing: [\1/'
  run gen "$f" "$T/gen-$v" CarriedTest --tie > "$T/$v.gen" 2>&1
  echo "gen --tie exit $?"
  grep -E 'emit is not the KORE|not emitted:|not in the text:' "$T/$v.gen" | sed -E "s#$T/##; s#(.{200}).*#\1 …#"
done > "$T/out"
if [ "${1:-}" = --write ]; then cp "$T/out" test/carried/expected.txt; cat "$T/out"; exit 0; fi
if diff -u test/carried/expected.txt "$T/out"; then echo "carried: ok (5 variants as expected)"
else echo "carried: FAIL (above)"; exit 1; fi
