#!/usr/bin/env bash
# The generator's packages for the two texts of a `non-executable` equation beside an `[owise]` one
# (`kcore gen --core`), generated into .lake/nonexec-owise (ignored) and built (gen/build.sh: one module
# a process, one thread, 12 GiB memory scope). The kernel facts about the two texts are
# in test/OwiseNonExecutable.lean. The outside-order mutant is in test/NonExecOwiseTie.lean.
# Under in-order, the rank-50 non-executable equation excludes the rank-200 fallback.
# Neither fixture owes the agreement of choose. Both packages certify a model.
# First, each f2-examples text is the fixture's kompiled text: with K's builtin directory written back
# as BUILTIN/ and the fixture's directory as FIXTURE/, its sha256 is the one the fixture's kompile.txt
# records, and `kcore account` of it prints the fixture's account.txt from its `user module` line on.
# Usage: test/nonexec-owise-gen.sh   (from anywhere; the library and `kcore` built first)
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
O=.lake/nonexec-owise; mkdir -p "$O"
fail=0
say() { echo "nonexec-owise-gen: $*"; fail=1; }
BI=/nix/store/18pfm4wc0m4b8phf1x7nwla65iv2s44r-k-7.1.337-4a46d1231473b599c699160132fd6e76a5c46406/include/kframework/builtin
for p in "owisenx e5-owise-nonexec" "owisenxagree e5-owise-nonexec-agree"; do
  set -- $p; X=test/constructs/fixtures/$2
  sha=$(sed -e "s#$BI/#BUILTIN/#g" -e "s#kcore-spec/$X/#FIXTURE/#g" "f2-examples/$1.kompile.kore" | sha256sum | cut -d' ' -f1)
  grep -q "^definition.kore sha256: $sha$" "$X/kompile.txt" || say "$1: not the kompiled text of $2 (sha256 $sha)"
  diff -Z <(.lake/build/bin/kcore account "f2-examples/$1.kompile.kore" 2>&1 | sed -n '/^user module/,$p') \
    <(sed -n '/^user module/,$p' "$X/account.txt" | grep -v '^(exit 0)$') > /dev/null || say "$1: the account differs from $2's"
done
for p in "owisenx NxOwise" "owisenxagree NxOwiseAgree"; do
  set -- $p; t=$1; ns=$2
  rm -rf "$O/$t"
  gen/gen.sh "f2-examples/$t.kompile.kore" "$O/$t" "$ns" --core > "$O/$t.log" 2>&1 \
    || { cat "$O/$t.log"; say "kcore gen --core on $t fails"; continue; }
  F=$O/$t/$ns/FnHyp.lean; A=$O/$t/$ns/FnHyp/Agree.lean
  grep -A1 "theorem agree_named " "$A" | grep -qF "[] :=" || say "$t: agreement of choose is still owed"
  grep -qF "def namedFacts : List String := []" "$F" || say "$t: unexpected named facts"
  grep -q "^theorem obl_nil : Obl" "$F" || say "$t: missing proof of the obligations"
  for n in consistent sound_at complete_at; do
    grep -q "^theorem $n (H : HookParams)" "$F" || say "$t: missing unconditional $n"
  done
done
[ $fail = 0 ] || exit 1
for t in owisenx owisenxagree; do gen/build.sh "$O/$t" > "$O/$t-build.log" 2>&1 || { tail -30 "$O/$t-build.log"; exit 1; }; done
echo "nonexec-owise-gen: both in-order packages certify a model and build: ok"
