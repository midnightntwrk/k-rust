#!/usr/bin/env bash
# HM-60e's browser acceptance of the hook-fn package, in headless Chromium (driver.ts):
# 1. the package's `krs bundle` runs `inc 41` in the browser and ends where `krs run` ends;
# 2. a module the desktop validator refuses (an import) is refused in the browser with its text;
# 3. a hook that never returns ends the run with a stop, and the page's main thread keeps running.
#
# Needs: k-rust-wasm built for the web (`npm run build:wasm` in crates/k-rust-wasm, which writes
# crates/k-rust-wasm/generated), a krs binary (KRS, default <checkout>/target/debug/krs), bun,
# chromium and chromedriver on PATH. Usage: run.sh [WORK_DIR]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=${1:-${TMPDIR:-/tmp}/krs-hook-fn-browser}
krs=${KRS:-$root/target/debug/krs}
export RUSTC_WRAPPER= NO_COLOR=1
mkdir -p "$work"
python3 -I "$here/materialize.py" "$work/pkgs" >/dev/null
args() { echo --manifest-path "$work/pkgs/$1/language/Cargo.toml" --package krs-hook-fn --definition main; }
echo 'inc 41' > "$work/inc.prog"
# The desktop's answers, which the browser must give.
"$krs" run $(args accepted) "$work/inc.prog" --depth 0 --output kore > "$work/inc-initial.kore" 2>/dev/null
"$krs" run $(args accepted) "$work/inc.prog" --output kore > "$work/inc-final.kore" 2>/dev/null
{ "$krs" run $(args importing) "$work/inc.prog" 2>&1 >/dev/null || true; } |
  sed -nE 's/^error\[krs::exec::backend\]: .* is refused: the module is refused: //p' > "$work/desktop-refusal.txt"
[ -s "$work/desktop-refusal.txt" ] || { echo "the desktop did not refuse the importing module" >&2; exit 1; }
for package in accepted importing looping; do
  rm -rf "$work/bundles/$package"
  "$krs" bundle $(args "$package") --k-rust-wasm "$root/crates/k-rust-wasm/generated" --output "$work/bundles/$package" >/dev/null
done
(cd "$root/krs/browser/worker" && bun install --frozen-lockfile >/dev/null)
bun "$here/driver.ts" "$work"
