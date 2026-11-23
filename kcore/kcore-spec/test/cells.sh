#!/usr/bin/env bash
# The cells' initial values and the functions the reader makes of them (ticket CELLS). Three texts of
# KRS's native KORE, as KRS emitted them at 4d4d6ab53 (2026-11-22):
#   test/cells/sources-raw.kore    krs-cli tests/source_comments.rs with its `raw_k!` sentence: the
#     `<k>` cell starts as `$PGM ~> go(seed(0))`. Its initializer holds more than the projected
#     `$PGM`, so it is read as a function with the text's equation, and `emit` writes that equation
#     back, and its claim with the carried sentences (`Presentation.carried`): the round trip is
#     `exact`.
#   test/cells/shared-memory.kore  krs/tests/configuration-cells/packages/shared-memory: `<k>` under
#     the cell collection `<core>*`; its initializer, a function, applies `#unboxKConfigValue`, read
#     as a function with the text's equation (`wf true`). The round trip differs by the cell
#     collection's sentences, which `emit` does not write; the collection's definedness lemma is a
#     lemma `emit` does not write from its own data, so it is carried and written back.
#   test/cells/native-claims.kore  krs/tests/native-claims: a rule applies `project:Int`, whose
#     selector-domain axiom is the clause `project:Int(K) = project:Int(K) ensures false`; the
#     termination decider names no fact for it.
# And two variants of sources-raw:
#   noclaim  without its claim, the text's last sentence: the round trip is `exact`, so `emit` gives
#     back the initializer with its tail and every other sentence;
#   envvar   with `$PGM` renamed `$ENV`: no cell holds `$PGM`, and the cell's value projects a
#     configuration variable to a sort whose projection the definition does not number, so the
#     reader holds no term for it and refuses the initializer's equation (`generatedEquation`),
#     where it once wrote `\top` for the value.
# For each, one line: the text, `kcore roundtrip`'s verdict with the classes of the text's
# sentences not emitted, the account's parse line, the refusals (as test/place-optional.sh prints
# them), and the facts `kcore gen --wf` leaves named (`namedFacts` of the package's FnHyp.lean; `-`
# where the text is refused), compared with test/cells/expected.txt.
# Run after `lake build kcore`. Usage: test/cells.sh [--write]
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
[ -x .lake/build/bin/kcore ] || { echo "cells: no .lake/build/bin/kcore (lake build kcore)"; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
run() { LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 600 .lake/build/bin/kcore "$@"; }
sed 's/"\$PGM"/"$ENV"/g' test/cells/sources-raw.kore > "$T/envvar.kore"
awk '/^  claim\{\}/ { skip = 1 } /^endmodule/ { skip = 0 } !skip' test/cells/sources-raw.kore > "$T/noclaim.kore"
grep -q '^  claim{}' "$T/noclaim.kore" && { echo "cells: the claim was not removed"; exit 2; }
for w in sources-raw:test/cells/sources-raw.kore noclaim:"$T/noclaim.kore" envvar:"$T/envvar.kore" shared-memory:test/cells/shared-memory.kore \
    native-claims:test/cells/native-claims.kore; do
  n=${w%%:*}; f=${w#*:}
  run account "$f" > "$T/acc" 2>&1
  run roundtrip "$f" > "$T/rt" 2>&1
  verdict=$(head -1 "$T/rt" | awk '{print $1}')
  miss=$(head -1 "$T/rt" | sed -nE 's/.* sentences of the text not emitted \(([^)]*)\), ([0-9]+) emitted sentences not in the text.*/not emitted: \1; emitted, not in the text: \2/p')
  parse=$(grep -m1 '^parse:' "$T/acc" | sed 's/; failing.*//')
  refs=$( { grep -E '^      sentence [0-9]+ \(' "$T/acc" | sed -E 's/^      sentence [0-9]+ \(([^)]*)\): ([A-Za-z]+).*/\2(\1)/'
            grep -E '^  [0-9]+ refused [A-Za-z]+' "$T/acc" | sed -E 's/^  [0-9]+ refused ([A-Za-z]+).*/\1(classified)/'; } | sort -u | tr '\n' ' ')
  rm -rf "$T/pkg"
  if run gen "$f" "$T/pkg" Cells --wf > "$T/gen" 2>&1 && [ -f "$T/pkg/Cells/FnHyp.lean" ]; then
    facts=$(sed -n '/^def namedFacts/,/\]$/p' "$T/pkg/Cells/FnHyp.lean" | grep -o '"[^"]*"' | tr '\n' ' ')
    facts="named: ${facts:-none}"
  else facts="-"; fi
  echo "$n $verdict${miss:+ ($miss)} | ${parse:-no parse line} | ${refs:-none} | $facts"
done > "$T/out"
if [ "${1:-}" = --write ]; then cp "$T/out" test/cells/expected.txt; cat "$T/out"; exit 0; fi
if diff -u test/cells/expected.txt "$T/out"; then echo "cells: ok ($(wc -l < "$T/out") texts as expected)"
else echo "cells: FAIL (above)"; exit 1; fi
