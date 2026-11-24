#!/usr/bin/env bash
# The refusal tickets: test/RefusalTickets.lean's checks (every ticket cites a ruling exactly where
# the kind claims one; every kk: id names a catalogue directory), then, for each entry an open kind
# names, that its entry.toml's [ruling] status is "unsettled" (read with tomllib: structured data,
# no KORE). One process under a 12 GiB memory scope, one thread. Usage: test/refusal-tickets.sh
set -euo pipefail
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.34.0
entries=$(LEAN_PATH=$(lake env printenv LEAN_PATH) LEAN_NUM_THREADS=1 systemd-run --user --scope -q \
  -p MemoryMax=12G -p MemorySwapMax=0 timeout 1200 "$TC/bin/lean" -j1 --run test/RefusalTickets.lean)
python3 -I - ../../krs/semantics/kore $entries <<'EOF'
import sys, tomllib, os
root, ids = sys.argv[1], sys.argv[2:]
bad = []
for i in ids:
    p = next((os.path.join(root, d, i, "entry.toml") for d in ("texts", "cases")
              if os.path.isfile(os.path.join(root, d, i, "entry.toml"))), None)
    if p is None:
        bad.append(f"kk:{i}: no entry.toml")
        continue
    with open(p, "rb") as f:
        st = tomllib.load(f).get("ruling", {}).get("status")
    if st != "unsettled":
        bad.append(f"kk:{i}: an open kind's entry is {st!r}, not unsettled")
for b in bad:
    print(b, file=sys.stderr)
print(f"refusal-tickets: {len(ids)} open entries checked, {len(bad)} failures")
sys.exit(1 if bad else 0)
EOF
