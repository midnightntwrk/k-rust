#!/usr/bin/env bash
# RANGEMAP's library data from K's own text: kompile 7.1.337 (default options, --backend haskell)
# of prelude/rangemap-probe.k, a definition that imports DOMAINS, FLOAT and RANGEMAP, into
# .lake/rangemap-probe/ (not committed); then `extract_builtin.mts --add RANGEMAP` on its
# definition.kore, which adds the module's row to KcoreSpec/BuiltinData.lean and its text to
# prelude/builtin.kore and builtin-arg.kore. Usage: prelude/add-rangemap.sh (from anywhere).
# K_KOMPILE names kompile (default: the main k-rust checkout's k/result/bin/kompile; K_RUST names
# that checkout). K_RUST_EMBEDDED_FRONTEND may name a cached krust frontend.json
# containing the embedded RANGEMAP module. Otherwise KRUST builds that probe.
set -eu
K=$(cd "$(dirname "$0")/.." && pwd)
KR=${K_RUST:-$HOME/git/workspaces/starstream-fv/inspirations/midnightntwrk/k-rust}
KOMPILE=${K_KOMPILE:-$KR/k/result/bin/kompile}
O=$K/.lake/rangemap-probe
embedded=${K_RUST_EMBEDDED_FRONTEND:-}
if [ -n "$embedded" ]; then embedded=$(realpath -e -- "$embedded"); fi
mkdir -p "$O"
rm -rf "$O/rmp-kompiled"
cp "$K/prelude/rangemap-probe.k" "$O/rmp.k"
echo "add-rangemap: $(free -g | awk '/^Mem:/ {print $7}') GiB available"
cd "$O"
LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 1800 \
  "$KOMPILE" --backend haskell --emit-json rmp.k -o rmp-kompiled > kompile.log 2>&1 \
  || { echo "add-rangemap: kompile failed"; cat kompile.log; exit 1; }
if [ -z "$embedded" ]; then
  rm -rf "$O/embedded"
  embedded="$O/embedded/frontend.json"
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 1800 \
    "${KRUST:-$KR/target/release/krust}" kcompile --main-module RMP rmp.k -o "$O/embedded"
fi
cd "$K"
K_RUST_NAPI=${K_RUST_NAPI:-$KR/crates/k-rust-napi} bun prelude/extract_builtin.mts --add RANGEMAP \
  "$O/rmp-kompiled/definition.kore" "$embedded"
