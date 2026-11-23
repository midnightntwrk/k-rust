#!/usr/bin/env bash
# Builds the `toy_module` example as a hook module and checks it against the module rules of
# docs/hook-module-abi.md, then runs it in node with no imports (smoke.mjs).
#
#   check.sh [OUT_DIR]
#
# Writes OUT_DIR/toy_module.wasm (as built, with its name section) and
# OUT_DIR/toy_module.stripped.wasm (the module a host loads). OUT_DIR defaults to
# hook-module-check/ in the Cargo target directory. Needs cargo with the wasm32-unknown-unknown
# target, wasm-tools and node.
#
# The module profile is the release profile with panic = "abort" (a panic is a trap), fat LTO and
# one codegen unit (what reaches the module is what a call can reach), defined on the command
# line as `hook-module` so that it neither edits nor rebuilds the workspace's release profile.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
target=${CARGO_TARGET_DIR:-$root/target}
mkdir -p "$target"
target=$(cd "$target" && pwd -P)
out=${1:-$target/hook-module-check}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)

# Every machine-specific path remapped to a fixed string (panic locations are data in the
# module), so the module's bytes do not depend on where it was built. Cargo names registry
# sources under CARGO_HOME as given, so both the logical and the physical form are remapped.
cargo_home=$(cd "${CARGO_HOME:-$HOME/.cargo}" && pwd -L)
rustup_home=$(cd "${RUSTUP_HOME:-$HOME/.rustup}" && pwd -L)
cd "$root"
flags=(
  "--remap-path-prefix=$root=/k-rust"
  "--remap-path-prefix=$cargo_home=/cargo"
  "--remap-path-prefix=$(cd "$cargo_home" && pwd -P)=/cargo"
  "--remap-path-prefix=$rustup_home=/rustup"
  "--remap-path-prefix=$(cd "$rustup_home" && pwd -P)=/rustup"
  "--remap-path-prefix=$(rustc --print sysroot)=/rustc-sysroot"
  "--remap-path-prefix=$target=/target"
)
CARGO_ENCODED_RUSTFLAGS=$(IFS=$'\x1f'; printf '%s' "${flags[*]}")
export CARGO_ENCODED_RUSTFLAGS
unset RUSTFLAGS

cargo build -p k-rust-hooks-guest --example toy_module --target wasm32-unknown-unknown \
  --profile hook-module \
  --config 'profile.hook-module.inherits="release"' \
  --config 'profile.hook-module.panic="abort"' \
  --config 'profile.hook-module.lto=true' \
  --config 'profile.hook-module.codegen-units=1' \
  --config 'profile.hook-module.opt-level=3' \
  --config 'profile.hook-module.debug=false' \
  --config 'profile.hook-module.strip="none"'

built=$out/toy_module.wasm
stripped=$out/toy_module.stripped.wasm
cp "$target/wasm32-unknown-unknown/hook-module/examples/toy_module.wasm" "$built"
wasm-tools strip --all "$built" -o "$stripped"

failures=0
ok() { echo "ok   $1"; }
fail() { echo "FAIL $1"; failures=$((failures + 1)); }

# The ABI's closed feature set; floats are not in it.
features=-all,mutable-global,sign-extension,multi-value,bulk-memory,reference-types

# Negative controls: the validator flags must refuse a float.
control=$out/float-control.wasm
wasm-tools parse -o "$control" <<<'(module (func (param f64)))'
if wasm-tools validate --features=-floats "$control" 2>/dev/null; then
  fail "a module with an f64 passes --features=-floats"
else
  ok "a module with an f64 fails --features=-floats"
fi
if wasm-tools validate --features="$features" "$control" 2>/dev/null; then
  fail "a module with an f64 passes the closed feature set"
else
  ok "a module with an f64 fails the closed feature set"
fi

# The built module first, so that a float is named by the name section.
for module in "$built" "$stripped"; do
  if wasm-tools validate --features=-floats "$module"; then
    ok "validate --features=-floats $(basename "$module")"
  else
    fail "validate --features=-floats $(basename "$module")"
  fi
done
if wasm-tools validate --features="$features" "$stripped"; then
  ok "validate --features=$features"
else
  fail "validate --features=$features"
fi

text=$(wasm-tools print "$stripped")
imports=$(grep -c '(import ' <<<"$text" || true)
[[ $imports == 0 ]] && ok "no import ($imports)" || fail "imports: $imports"
grep -q '(start ' <<<"$text" && fail "a start function" || ok "no start function"
customs=$(wasm-tools objdump "$stripped" | grep -ci 'custom' || true)
[[ $customs == 0 ]] && ok "no custom section after strip --all" || fail "custom sections: $customs"
memories=$(grep -c '^  (memory ' <<<"$text" || true)
memory=$(grep '^  (memory ' <<<"$text" || true)
if [[ $memories == 1 && $memory != *shared* && $memory != *i64* ]]; then
  ok "one 32-bit unshared memory: ${memory#  }"
else
  fail "memories: $memory"
fi
grep -q '^  (export "memory" (memory 0))' <<<"$text" && ok "memory exported" || fail "memory not exported"

# Each export's function type, as printed on the function it names.
signature() {
  local index
  index=$(sed -n "s/^  (export \"$1\" (func \([0-9]*\)))$/\1/p" <<<"$text")
  [[ -n $index ]] || return 1
  grep "^  (func (;$index;) " <<<"$text" | sed 's/^  (func (;[0-9]*;) (type [0-9]*) *//'
}
for expected in 'alloc:(param i32) (result i32)' 'dealloc:(param i32 i32)' \
  'manifest:(result i64)' 'evaluate:(param i32 i32) (result i64)'; do
  name=${expected%%:*}
  got=$(signature "$name" || echo missing)
  [[ $got == "${expected#*:}" ]] && ok "export $name: $got" || fail "export $name: $got"
done

echo "     size: $(stat -c %s "$stripped") bytes stripped, $(stat -c %s "$built") as built"
echo "     sha256: $(sha256sum "$stripped" | cut -d' ' -f1)"

node "$here/smoke.mjs" "$stripped" || failures=$((failures + 1))
exit $((failures ? 1 : 0))
