#!/usr/bin/env bash
# Builds KRYPTO's hook module (this crate, for wasm32-unknown-unknown) and checks it against the
# module rules of docs/hook-module-abi.md, then runs it in node with no imports against
# known-answer vectors for every entry (smoke.mjs).
#
#   check.sh [OUT_DIR]
#
# Writes OUT_DIR/krypto.wasm (as built, with its name section) and OUT_DIR/krypto.stripped.wasm
# (the module a host loads, whose SHA-256 is its identity). OUT_DIR defaults to krypto-module/
# in the Cargo target directory. Needs cargo with the wasm32-unknown-unknown target, wasm-tools
# and node. Set KRYPTO_MODULE_VALIDATOR=0 to skip the k-rust-hook-validate check (a native
# build of the validator example).
#
# The recipe is k-rust-hooks-guest's tests/module/check.sh: the release profile with
# panic = "abort" (a panic is a trap), fat LTO and one codegen unit, defined on the command line
# as `hook-module` so that it neither edits nor rebuilds the workspace's release profile; every
# machine-specific path remapped; no compiler cache; then `wasm-tools strip --all`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
target=${CARGO_TARGET_DIR:-$root/target}
mkdir -p "$target"
target=$(cd "$target" && pwd -P)
out=${1:-$target/krypto-module}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)

# Every machine-specific path remapped to a fixed string (panic locations are data in the
# module), so the module's bytes do not depend on where it was built. The workspace root covers
# this crate, the provider and the glue. Cargo names registry sources under CARGO_HOME as given,
# so both the logical and the physical form of each home are remapped.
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
# No compiler cache: a cache hit would hand one checkout another's objects, and would make a
# comparison of two builds vacuous.
(
  CARGO_ENCODED_RUSTFLAGS=$(IFS=$'\x1f'; printf '%s' "${flags[*]}")
  export CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER= CARGO_BUILD_RUSTC_WRAPPER=
  unset RUSTFLAGS
  CARGO_TARGET_DIR=$target cargo build -p k-rust-hooks-krypto-module \
    --target wasm32-unknown-unknown \
    --profile hook-module \
    --config 'profile.hook-module.inherits="release"' \
    --config 'profile.hook-module.panic="abort"' \
    --config 'profile.hook-module.lto=true' \
    --config 'profile.hook-module.codegen-units=1' \
    --config 'profile.hook-module.opt-level=3' \
    --config 'profile.hook-module.debug=false' \
    --config 'profile.hook-module.strip="none"'
)

built=$out/krypto.wasm
stripped=$out/krypto.stripped.wasm
cp "$target/wasm32-unknown-unknown/hook-module/k_rust_hooks_krypto_module.wasm" "$built"
wasm-tools strip --all "$built" -o "$stripped"

failures=0
ok() { echo "ok   $1"; }
fail() { echo "FAIL $1"; failures=$((failures + 1)); }

# The ABI's closed feature set; floats are not in it.
features=-all,mutable-global,sign-extension,multi-value,bulk-memory,reference-types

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

# The remaps leave no build path in the module (panic messages carry source paths).
leaks=$(strings -n 6 "$stripped" | grep -E "$root|$target|$HOME|/home/|/artifacts/|/nix/store/|\.cargo/|\.rustup/" || true)
[[ -z $leaks ]] && ok "no machine-specific path in the module" || fail "machine-specific paths: $leaks"

# The validator's static checks, and its identity of the module (the SHA-256 of its bytes).
if [[ ${KRYPTO_MODULE_VALIDATOR:-1} != 0 ]]; then
  validator=$(cargo run --quiet -p k-rust-hook-validate --example validate -- "$stripped" "$built" || true)
  echo "$validator" | sed 's/^/     validator: /'
  grep -q "^ok      [0-9a-f]\{64\} $stripped$" <<<"$validator" && ok "the validator accepts the stripped module" \
    || fail "the validator refuses the stripped module"
  grep -q "^refused $built: " <<<"$validator" && ok "the validator refuses the unstripped module (custom sections)" \
    || fail "the validator accepts the unstripped module"
fi

echo "     size: $(stat -c %s "$stripped") bytes stripped, $(stat -c %s "$built") as built"
echo "     sha256: $(sha256sum "$stripped" | cut -d' ' -f1)"

node "$here/smoke.mjs" "$stripped" || failures=$((failures + 1))
exit $((failures ? 1 : 0))
