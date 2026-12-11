#!/usr/bin/env bash
# The native flow's document checks, run as one gate (scripts/gates.toml, kore-native-documents).
#
#   krs/semantics/kore/native/check-documents.sh
#
# It builds what the checks load, once per run, into a target directory of its own
# (KORE_NATIVE_TARGET_DIR, by default target/kore-native-documents of this checkout): krust, which
# kcompiles kore.k into a fresh definition directory there, and the k-rust napi binding, a debug
# build staged in a package directory there (`dist/`, `native.js`, the native module), so the
# checkout's own crates/k-rust-napi is left as it is. Then it runs, from krs/semantics/kore:
#   1. tools/expect.ts --check, under bun, and under node when node is on PATH: every case document
#      (kore-k.toml) is the one its stated end and the compiled kore.k give;
#   1b. tools/countopen.ts --self-test and --check, under the same runtimes (STRICTSWEEP): every
#      control's strict end, owed or not (RECFIX2), names t397, t400 and t493 wherever a constructor term's count decides
#      the end (the criterion in its header);
#   2. ../tools/check.ts, under bun: every catalogue entry's entry.toml has the form SCHEMA.md
#      states (its schema and registry causes, section 5), against kcore/open-points.toml; it reads
#      TOML alone and no KORE;
#   3. tools/expect.ts --self-test, under bun: the hypotheses', the [[end]] blocks' and the
#      default-mode end's rules on fixed cases; and tools/expect.ts --canonical, under bun: every
#      finals pattern an end states is its own canonical form under k-rust-kore's
#      orderCollections (CANONICAL_FIXED_POINT);
#   4. tools/premises.ts, under bun: PREMISES.toml against MUTATIONS.toml's mutations; and
#      tools/undescribed.ts --check, under bun: kore.k's undescribed hooks (undClass, evaluated by
#      the compiled kore.k at each of N1's library hooks) are the catalogue's undescribed hooks, and
#      its world-dependent hooks (worldClass) are N1's hooks of class W, the two sets disjoint, both
#      computed from this tree (n1.ts's treeHookSets), not read from N1.json; and
#      tools/keysorder.ts, under bun: no axiom of kore.k's own applies a hook whose order or member
#      the catalogue leaves open (KEYSORDER2: keys_list, values, Set2List, choice), read from the
#      compiled definition through the binding;
#   5. n3/n3.ts --check and ../n1/n1.ts --check, under bun: N3.json is current; n1 runs, and N1.json's staleness is
#      reported, not failed (n1-refresh.sh regenerates it on main as a forward step);
#   6. parse-cases.sh, with KRUST the krust built here: kore-syntax.k parses each of its accept
#      cases and refuses each of its reject cases (decided by its exit status alone).
#   7. tools/rulinghash.ts, under bun: --self-test (the ruling hashes' recipe on its test vectors);
#      --stamps, under each runtime: every STAMPS.toml row names an entry whose narrow ruling hash
#      is still the one its dependent was reviewed at, a Rust file holding the item named, a kore.k
#      label the kcompiled definition carries (through the binding) or a mutation MUTATIONS.toml
#      holds; and --trailers: every commit of HEAD that main does not hold and that moves an
#      entry's narrow ruling hash says so with a `Ruling hash OLD -> NEW` line in its message.
# It prints one line per check and exits 1 when any check fails, 2 when a build fails.
#
# n3 and n1 read the reference kompiles of the catalogue, of native kore.k and of N1's universe
# from the kompiled caches (KK_KOMPILED and KK_KOMPILED_N1, defaults in their READMEs), which no
# commit holds; a missing or mismatched cache entry fails them (their READMEs). Nothing
# here runs reference K.
#
# KRUST_GATE_Z3 selects how both builds acquire Z3, as for the other gates: gh-release (the
# default) builds the default features, whose z3-sys build script downloads the Z3 release;
# system builds `z3-inference` alone, linked to the Z3 the build environment provides
# (`with-z3-static-5.3.3`).
#
# bun and node load the binding's native module with their own C library. A runtime packaged by
# Nix does not search the host's libraries (crates/k-rust-napi/README.md), so a module the host's
# toolchain links does not load in it. For such a runtime set K_RUST_NAPI_NIXPKGS to the nixpkgs
# revision it comes from (a flake reference): the module is then linked with that revision's C
# toolchain, with its glibc and libstdc++ recorded as the module's RUNPATH, as
# crates/k-rust-napi/scripts/build-native-nix.sh links the release module. Each runtime loads the
# binding once before the checks, so a module it cannot load is a build failure, not a check's.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
kore=$(dirname "$here")
workspace=$(cd "$here/../../../.." && pwd)
crate=$workspace/crates/k-rust-napi
target=${KORE_NATIVE_TARGET_DIR:-$workspace/target/kore-native-documents}
if [[ $target != /* ]]; then
  target=$PWD/$target
fi
binding=$target/binding
definition=$target/kore-k-definition
krust=$target/krust/debug/krust

case ${KRUST_GATE_Z3:-gh-release} in
  gh-release)
    krust_z3=()
    napi_z3=()
    ;;
  system)
    krust_z3=(--no-default-features --features cli)
    napi_z3=(--no-default-features --features z3-inference)
    ;;
  *)
    echo "error: KRUST_GATE_Z3 must be gh-release or system" >&2
    exit 2
    ;;
esac
if [[ $# -ne 0 ]]; then
  echo "usage: check-documents.sh (no arguments)" >&2
  exit 2
fi
if ! command -v bun >/dev/null; then
  echo "error: bun is not on PATH" >&2
  exit 2
fi
runtimes=(bun)
if command -v node >/dev/null; then
  runtimes+=(node)
fi

say() {
  echo "[kore-native-documents] $*"
}

build_failed() {
  say "build failed: $1"
  exit 2
}

say "target directory $target (Z3: ${KRUST_GATE_Z3:-gh-release})"
mkdir -p "$target"

say "building krust"
if ! cargo +stable build --locked -p k-rust --bin krust --manifest-path "$workspace/Cargo.toml" \
  --target-dir "$target/krust" "${krust_z3[@]}"; then
  build_failed "krust"
fi

say "kcompiling kore.k"
rm -rf "$definition"
if ! (cd "$here" && "$krust" kcompile kore.k --main-module KORE-NATIVE \
  --syntax-module KORE-NATIVE-SYNTAX -w all --warnings-to-errors -o "$definition"); then
  build_failed "krust kcompile kore.k"
fi

say "building the napi binding (debug)"
rm -rf "$binding"
mkdir -p "$binding"
cp "$crate/package.json" "$crate/package-lock.json" "$crate/tsconfig.json" "$binding/"
cp -R "$crate/typescript" "$binding/typescript"
if ! (cd "$binding" && npm ci --no-audit --no-fund --prefer-offline); then
  build_failed "npm ci"
fi
napi=("$binding/node_modules/.bin/napi" build --platform --manifest-path "$crate/Cargo.toml"
  --package-json-path "$binding/package.json" --target-dir "$target/napi" --output-dir "$binding"
  --js native.js --dts native.d.ts "${napi_z3[@]}")
if [[ -n ${K_RUST_NAPI_NIXPKGS:-} ]]; then
  nixpkgs=$K_RUST_NAPI_NIXPKGS
  if ! glibc=$(nix eval --raw "$nixpkgs#glibc.outPath"); then
    build_failed "nix eval of $nixpkgs's glibc"
  fi
  if ! libstdcxx=$(nix eval --raw "$nixpkgs#stdenv.cc.cc.lib.outPath"); then
    build_failed "nix eval of $nixpkgs's libstdc++"
  fi
  if ! nix build --no-link "$nixpkgs#glibc" "$nixpkgs#stdenv.cc.cc.lib"; then
    build_failed "nix build of $nixpkgs's glibc and libstdc++"
  fi
  if ! (cd "$binding" && nix shell "$nixpkgs#gcc" -c env CC=cc CXX=c++ \
    RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C link-arg=-Wl,-rpath,$glibc/lib:$libstdcxx/lib" \
    "${napi[@]}"); then
    build_failed "napi build with $nixpkgs's toolchain"
  fi
elif ! (cd "$binding" && "${napi[@]}"); then
  build_failed "napi build"
fi
if ! (cd "$binding" && npm run build:typescript); then
  build_failed "the binding's TypeScript"
fi
for runtime in "${runtimes[@]}"; do
  if ! "$runtime" --eval "require('$binding/dist/index.js')"; then
    if [[ -z ${K_RUST_NAPI_NIXPKGS:-} ]]; then
      build_failed "$runtime cannot load the binding; a runtime packaged by Nix needs K_RUST_NAPI_NIXPKGS set to the nixpkgs flake reference it comes from (the setup flake's nixpkgs ref, the argument crates/k-rust-napi/scripts/build-native-nix.sh takes)"
    fi
    build_failed "$runtime cannot load the binding linked with $K_RUST_NAPI_NIXPKGS's toolchain; is it the nixpkgs revision $runtime comes from?"
  fi
done

export K_RUST_NAPI=$binding
cd "$kore"
results=()
failed=0
check() {
  local name=$1 start=$SECONDS status=0
  shift
  say "== $name"
  if "$@"; then
    results+=("$name: pass ($((SECONDS - start)) s)")
  else
    status=$?
    results+=("$name: FAIL, exit $status ($((SECONDS - start)) s)")
    failed=$((failed + 1))
  fi
  say "${results[-1]}"
}

for runtime in "${runtimes[@]}"; do
  check "expect.ts --check ($runtime)" "$runtime" native/tools/expect.ts \
    --binding "$binding/dist/index.js" --definition "$definition" --check
  check "countopen.ts --self-test ($runtime)" "$runtime" native/tools/countopen.ts \
    --binding "$binding/dist/index.js" --self-test
  check "countopen.ts --check ($runtime)" "$runtime" native/tools/countopen.ts \
    --binding "$binding/dist/index.js" --check
done
check "check.ts (bun)" bun tools/check.ts
check "expect.ts --self-test (bun)" bun native/tools/expect.ts \
  --binding "$binding/dist/index.js" --definition "$definition" --self-test
check "expect.ts --canonical (bun)" bun native/tools/expect.ts \
  --binding "$binding/dist/index.js" --definition "$definition" --canonical
check "premises.ts (bun)" bun native/tools/premises.ts
check "undescribed.ts --check (bun)" bun native/tools/undescribed.ts \
  --binding "$binding/dist/index.js" --definition "$definition" --check
check "keysorder.ts (bun)" bun native/tools/keysorder.ts \
  --binding "$binding/dist/index.js" --definition "$definition"
check "n3.ts --check (bun)" bun native/n3/n3.ts --check
check "n1.ts --check (bun)" bun n1/n1.ts --check
check "parse-cases.sh (krust)" env KRUST="$krust" native/parse-cases.sh
check "rulinghash.ts --self-test (bun)" bun native/tools/rulinghash.ts --self-test
for runtime in "${runtimes[@]}"; do
  check "rulinghash.ts --stamps ($runtime)" "$runtime" native/tools/rulinghash.ts --stamps \
    --binding "$binding/dist/index.js" --definition "$definition"
done
check "rulinghash.ts --trailers (bun)" bun native/tools/rulinghash.ts --trailers

say "${#results[@]} checks, $failed failed"
for result in "${results[@]}"; do
  say "  $result"
done
if ((failed)); then
  exit 1
fi
