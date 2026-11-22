#!/usr/bin/env bash
# A place decides nothing: two texts that differ only in their `Source` and `Location` attributes
# have one meaning (an attribute is no axiom of Γ_D), so the reader gives them the same verdicts and
# the same reading. Each text below is read as it is and in the variants of test/place/flip.py,
# which strip the user module's places, swap each for one of another kind (none, a user's file, a
# K installation's builtin file, krust's library) with every line moved, or write a K installation's
# `domains.md` everywhere. For each variant, `kcore account` without what names a place
# (test/place/flipnorm.py: origin labels, places in messages, printed sentences) and `kcore
# sem-fields` (the reading: functions, clauses, rules, sorts, constructors, parameters, laws, by
# name and in the reading's order) must equal the text's own.
#
# The texts: KRS's native KORE (test/place/peano.kore and sources.kore, and test/place/krs/*.kore.xz:
# imp, native-claims, shared-memory, sources-raw as krs-4d4d6ab53 emitted them), the KORE in K text
# (ref-kk), kimp's kompiled text (ref-kimp), krust's texts of f2-examples named in
# test/place/flip-texts.txt, and the kompiled fixtures it names (their texts from
# test/constructs/kfix.py's cache, `BUILTIN/` written as a K installation's directory).
# One line per text: its name, the account's parse line and refusals as read (as
# test/place-optional.sh prints them), and `same` or `DIFFERS` per variant; compared with
# test/place/flip-expected.txt. The round trip is not compared: `emit` writes the places the text
# has, so a variant is written back with its own.
# Run after `lake build kcore`. Usage: test/place-flip.sh [--write] [NAME...]
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
[ -x .lake/build/bin/kcore ] || { echo "place-flip: no .lake/build/bin/kcore (lake build kcore)"; exit 2; }
CACHE=${KCORE_KFIX_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/kcore-kfix}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
run() { LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 900 .lake/build/bin/kcore "$@"; }
write=0; only=()
for a in "$@"; do [ "$a" = --write ] && write=1 || only+=("$a"); done
# name and path of each text
texts=()
texts+=("place/peano test/place/peano.kore" "place/sources test/place/sources.kore")
for x in test/place/krs/*.kore.xz; do
  n=$(basename "$x" .kore.xz); xz -dc "$x" > "$T/krs-$n.kore"; texts+=("krs/$n $T/krs-$n.kore")
done
texts+=("ref-kk examples/ref-kk/RefKk/definition.kore" "ref-kimp examples/ref-kimp/RefKimp/definition.kore")
while read -r kind name; do
  case "$kind" in
    ''|'#'*) continue ;;
    text) texts+=("$name $name") ;;
    fixture)
      d=test/constructs/fixtures/$name
      kore=$(python3 -I -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb")).get("kore", ""))' "$d/fixture.toml" 2>/dev/null)
      if [ -n "$kore" ]; then texts+=("$name $kore"); continue; fi
      sha=$(sed -n 's/^definition\.kore sha256: //p' "$d/kompile.txt")
      [ -f "$CACHE/$sha.kore" ] || { echo "place-flip: $name: no cached text $CACHE/$sha.kore (test/constructs/kfix.py run $name)"; exit 2; }
      texts+=("$name $CACHE/$sha.kore") ;;
  esac
done < test/place/flip-texts.txt
summary() {  # the parse line and the refusals of an account
  local parse refs
  parse=$(grep -m1 '^parse:' "$1" | sed 's/; failing.*//')
  refs=$( { grep -E '^      sentence [0-9]+ \(' "$1" | sed -E 's/^      sentence [0-9]+ \(([^)]*)\): ([A-Za-z]+).*/\2(\1)/'
            grep -E '^  [0-9]+ refused [A-Za-z]+' "$1" | sed -E 's/^  [0-9]+ refused ([A-Za-z]+).*/\1(classified)/'; } | sort -u | tr '\n' ' ')
  echo "${parse:-no parse line} | ${refs:-none}"
}
fail=0
for t in "${texts[@]}"; do
  name=${t%% *}; path=${t#* }
  if [ ${#only[@]} -gt 0 ] && ! printf '%s\n' "${only[@]}" | grep -qxF "$name"; then continue; fi
  d="$T/v/$name"; python3 -I test/place/flip.py "$path" "$d" || { echo "$name: variants not written"; fail=1; continue; }
  line="$name"
  for v in asis strip swap kinst; do
    run account "$d/$v.kore" > "$d/$v.acc" 2>&1
    python3 -I test/place/flipnorm.py "$d/$v.acc" > "$d/$v.norm"
    run sem-fields "$d/$v.kore" > "$d/$v.sem" 2>&1
    sed -i "s|$d/$v.kore|TEXT|g" "$d/$v.sem"
    if [ "$v" = asis ]; then line="$line | $(summary "$d/asis.acc") |"; continue; fi
    if cmp -s "$d/asis.norm" "$d/$v.norm" && cmp -s "$d/asis.sem" "$d/$v.sem"; then line="$line $v same"
    else
      line="$line $v DIFFERS"
      { echo "== $name $v"; diff "$d/asis.norm" "$d/$v.norm" | head -20; diff "$d/asis.sem" "$d/$v.sem" | head -10; } >&2
    fi
  done
  echo "$line"
done > "$T/out"
if [ $write = 1 ]; then cp "$T/out" test/place/flip-expected.txt; cat "$T/out"; exit 0; fi
if [ ${#only[@]} -gt 0 ]; then cat "$T/out"; grep -q DIFFERS "$T/out" && exit 1; exit 0; fi
if diff -u test/place/flip-expected.txt "$T/out"; then echo "place-flip: ok ($(wc -l < "$T/out") texts, every variant read as the text)"
else echo "place-flip: FAIL (above)"; exit 1; fi
