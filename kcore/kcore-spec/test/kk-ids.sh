#!/usr/bin/env bash
# The full-id check (L18a): test/KkIds.lean prints every catalogue id KCore emits or stores (one
# process under a 12 GiB memory scope, one thread; KcoreSpec.RefusalKind, which the KcoreSpec library
# does not import, and KcoreSpec.SpecConv must be built: `lake build --no-build` fails on a stale
# one), then test/kkids.py
# checks those and the `kk:` ids written in KCore's Lean sources and in kcore/open-points.toml
# against the catalogue's directories and [[reading]] names, and the registry against its header's
# checks (TOML and the printed list only, no KORE). The findings must be exactly
# test/kk-ids.expected's. Usage: test/kk-ids.sh (KKIDS_FLAGS=--print also prints every finding).
set -euo pipefail
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.34.0
lake build --no-build KcoreSpec.RefusalKind KcoreSpec.SpecConv > /dev/null ||
  { echo "kk-ids: KcoreSpec.RefusalKind or KcoreSpec.SpecConv is not built" >&2; exit 1; }
out=$(mktemp); trap 'rm -f "$out"' EXIT
LEAN_PATH=$(lake env printenv LEAN_PATH) LEAN_NUM_THREADS=1 systemd-run --user --scope -q \
  -p MemoryMax=12G -p MemorySwapMax=0 timeout 1200 "$TC/bin/lean" -j1 --run test/KkIds.lean > "$out"
mapfile -t scanned < <(git ls-files -- ':(glob)*.lean' ':(glob)KcoreSpec/**/*.lean' \
  ':(glob)test/*.lean' ':(glob)test/KcoreTests/**/*.lean' ':(glob)../kore-lean/**/*.lean')
python3 -I test/kkids.py ../../krs/semantics/kore ../open-points.toml "$out" test/kk-ids.expected \
  "${scanned[@]}" ../open-points.toml
test/kk-ids-depart.sh
