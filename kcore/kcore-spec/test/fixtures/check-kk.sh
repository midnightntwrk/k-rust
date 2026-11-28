#!/usr/bin/env bash
# Each tracked kompiled fixture test/fixtures/kk-<id>/definition.kore must be byte-identical to the
# Haskell kompile output that krs/semantics/kore/kompiled.toml pins (definition_kore_sha256).
# KRS keys entries by (id, backend), and the kk fixtures come from the Haskell backend.
# A KRS re-kompile that moves the identity fails here ("fixture differs"), apart from any pin's count.
# Run from kcore/kcore-spec. Python reads TOML only (plumbing); no KORE is read.
set -euo pipefail
toml=../../krs/semantics/kore/kompiled.toml
rc=0
for d in test/fixtures/kk-*/; do
  id=${d#test/fixtures/kk-}; id=${id%/}
  want=$(python3 -I -c 'import sys,tomllib
e=[x for x in tomllib.load(open(sys.argv[1],"rb"))["entry"] if x["id"]==sys.argv[2] and x.get("backend")=="haskell"]
print(e[0]["definition_kore_sha256"] if len(e)==1 else "")' "$toml" "$id")
  have=$(sha256sum "$d/definition.kore" | cut -d' ' -f1)
  if [ -z "$want" ]; then echo "fixture kk-$id: no single kompiled.toml entry"; rc=1
  elif [ "$want" != "$have" ]; then echo "fixture kk-$id differs from kompiled.toml ($have, pinned $want)"; rc=1; fi
done
# The native kore.k fixture must be byte-identical to the text of record it was cut from: the row of
# krs/semantics/kore/native/kompiled.toml with id "kore-k" and the key FIXTURE.txt names ("Cache key:"),
# by definition_kore_sha256. The table may hold several kore-k rows (one marked current); the
# fixture follows its own key until KCore re-cuts it. KRS no longer checks this.
ntoml=../../krs/semantics/kore/native/kompiled.toml
nkey=$(sed -n 's/^Cache key: *\([0-9a-f]\{64\}\)$/\1/p' test/fixtures/kore-k-native/FIXTURE.txt)
nwant=$(python3 -I -c 'import sys,tomllib
e=[x for x in tomllib.load(open(sys.argv[1],"rb"))["entry"] if x["id"]=="kore-k" and x.get("key")==sys.argv[2]]
print(e[0]["definition_kore_sha256"] if len(e)==1 else "")' "$ntoml" "$nkey")
nhave=$(sha256sum test/fixtures/kore-k-native/definition.kore | cut -d' ' -f1)
if [ -z "$nkey" ]; then echo "fixture kore-k-native: FIXTURE.txt names no Cache key"; rc=1
elif [ -z "$nwant" ]; then echo "fixture kore-k-native: no single kore-k row with key $nkey in native/kompiled.toml"; rc=1
elif [ "$nwant" != "$nhave" ]; then echo "fixture kore-k-native differs from native/kompiled.toml row $nkey ($nhave, pinned $nwant)"; rc=1; fi
[ $rc = 0 ] && echo "kk fixtures and kore-k-native: all match their kompiled.toml rows"
exit $rc
