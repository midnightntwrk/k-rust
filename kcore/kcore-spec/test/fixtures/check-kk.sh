#!/usr/bin/env bash
# Each tracked kompiled fixture test/fixtures/kk-<id>/definition.kore must be byte-identical to the
# kompile output that krs/semantics/kore/kompiled.toml pins for entry <id> (definition_kore_sha256).
# A KRS re-kompile that moves the identity fails here ("fixture differs"), apart from any pin's count.
# Run from kcore/kcore-spec. Python reads TOML only (plumbing); no KORE is read.
set -euo pipefail
toml=../../krs/semantics/kore/kompiled.toml
rc=0
for d in test/fixtures/kk-*/; do
  id=${d#test/fixtures/kk-}; id=${id%/}
  want=$(python3 -I -c 'import sys,tomllib
e=[x for x in tomllib.load(open(sys.argv[1],"rb"))["entry"] if x["id"]==sys.argv[2]]
print(e[0]["definition_kore_sha256"] if len(e)==1 else "")' "$toml" "$id")
  have=$(sha256sum "$d/definition.kore" | cut -d' ' -f1)
  if [ -z "$want" ]; then echo "fixture kk-$id: no single kompiled.toml entry"; rc=1
  elif [ "$want" != "$have" ]; then echo "fixture kk-$id differs from kompiled.toml ($have, pinned $want)"; rc=1; fi
done
[ $rc = 0 ] && echo "kk fixtures: all match kompiled.toml"
exit $rc
