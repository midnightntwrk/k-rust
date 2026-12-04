#!/usr/bin/env bash
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/k-rust-z3-acquisition.XXXXXX")
trap 'find "$work" -depth -delete' EXIT

fail() {
  echo "error: $*" >&2
  exit 1
}

tree_for() {
  local features=$1
  cargo tree \
    --manifest-path "$workspace/Cargo.toml" \
    -p k-rust \
    --no-default-features \
    --features "$features" \
    --locked \
    -e normal,build \
    --prefix depth \
    --format '{p}|{f}'
}

feature_closure_for() {
  local features=$1
  cargo tree \
    --manifest-path "$workspace/Cargo.toml" \
    -p k-rust \
    --no-default-features \
    --features "$features" \
    --locked \
    -e features \
    -i z3-sys \
    --prefix none \
    --format '{p}|{f}'
}

z3_sys_subtree() {
  awk '
    BEGIN { found = 0 }
    /^[0-9]+z3-sys / && !found {
      match($0, /^[0-9]+/)
      root_depth = substr($0, RSTART, RLENGTH) + 0
      found = 1
      print
      next
    }
    found {
      match($0, /^[0-9]+/)
      depth = substr($0, RSTART, RLENGTH) + 0
      if (depth <= root_depth) exit
      print
    }
    END { if (!found) exit 2 }
  '
}

check_system_mode() {
  local features=$1
  local closure tree subtree
  closure=$(feature_closure_for "$features")
  tree=$(tree_for "$features")
  subtree=$(z3_sys_subtree <<<"$tree") || fail "$features has no resolved z3-sys subtree"

  grep -Eq '^z3 v[^|]+\|$' <<<"$closure" || fail "$features does not select acquisition-free z3"
  grep -Eq '^z3-sys v[^|]+\|$' <<<"$closure" || fail "$features does not select acquisition-free z3-sys"
  if grep -Eq '(gh-release|bundled|vendored|vcpkg)' <<<"$closure"; then
    fail "$features enables a Z3 acquisition feature"
  fi
  if grep -Eq '^[0-9]+(reqwest|zip|z3-src|vcpkg) v' <<<"$subtree"; then
    fail "$features includes an acquisition dependency below z3-sys"
  fi
}

check_default_mode() {
  local closure tree subtree
  closure=$(cargo tree \
    --manifest-path "$workspace/Cargo.toml" \
    -p k-rust \
    --locked \
    -e features \
    -i z3-sys \
    --prefix none \
    --format '{p}|{f}')
  tree=$(cargo tree \
    --manifest-path "$workspace/Cargo.toml" \
    -p k-rust \
    --locked \
    -e normal,build \
    --prefix depth \
    --format '{p}|{f}')
  subtree=$(z3_sys_subtree <<<"$tree") || fail "the default graph has no resolved z3-sys subtree"

  grep -Eq '^z3 v[^|]+\|gh-release$' <<<"$closure" || fail "the default graph does not select z3/gh-release"
  grep -Eq '^z3-sys v[^|]+\|gh-release$' <<<"$closure" || fail "the default graph does not select z3-sys/gh-release"
  grep -Eq '^[0-9]+reqwest v' <<<"$subtree" || fail "the default z3-sys graph has no GitHub download client"
  grep -Eq '^[0-9]+zip v' <<<"$subtree" || fail "the default z3-sys graph has no release archive reader"
}

echo "[graph] checking system-linked library features"
check_system_mode z3-inference

echo "[graph] checking system-linked CLI features"
check_system_mode cli

echo "[graph] checking the default GitHub-release positive control"
check_default_mode

# The runtime steps check which Z3 library the build links and that inference runs against it.
# Neither depends on the optimization level, so their fresh target directory is built entirely
# unoptimized: the dev profile's optimized dependencies would cost several times the CPU time of
# the whole check for nothing it asserts.
unoptimized=(--config profile.dev.opt-level=0 --config 'profile.dev.package."*".opt-level=0')

# The repository's .cargo/config.toml sets Z3_SYS_Z3_VERSION to the release krs links, and z3-sys
# takes it in place of the version it detects. These steps link the system's Z3, whatever its
# release, so they state that release instead.
system_z3=$(pkg-config --modversion z3) || fail "pkg-config finds no system Z3"
export Z3_SYS_Z3_VERSION=$system_z3
echo "[runtime] the system Z3 is $system_z3"

echo "[runtime] exercising Z3 inference against the system library"
# libtest exits 0 when its filter selects nothing, so a renamed test would pass this step without
# running. Select the test by its exact name and require the run to report that one test passing.
runtime_test=inner_rules::z3_prunes_ill_typed_ambiguity_branches
CARGO_TARGET_DIR="$work/target" cargo test \
  "${unoptimized[@]}" \
  --manifest-path "$workspace/Cargo.toml" \
  -p k-rust \
  --test all \
  --no-default-features \
  --features z3-inference \
  --locked \
  -- --exact --color never "$runtime_test" | tee "$work/runtime-test.out"
grep -Fxq "test $runtime_test ... ok" "$work/runtime-test.out" \
  || fail "the Z3 runtime test $runtime_test did not run and pass"
summaries=$(grep -E '^test result: ' "$work/runtime-test.out" || true)
if [[ $(grep -c . <<<"$summaries") -ne 1 ]] \
  || ! grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; [0-9]+ filtered out;' <<<"$summaries"; then
  fail "the Z3 runtime step must run exactly one test, $runtime_test; libtest reported: ${summaries:-no summary}"
fi

echo "[runtime] exercising the system-linked CLI"
inference=$(CARGO_TARGET_DIR="$work/target" cargo run \
  --quiet \
  "${unoptimized[@]}" \
  --manifest-path "$workspace/Cargo.toml" \
  -p k-rust \
  --bin krust \
  --no-default-features \
  --features cli \
  --locked \
  -- kast "$workspace/examples/z3-inference.k" \
  --module Z3-INFERENCE \
  --sort Box \
  --expression 'box(same(1))' \
  --no-prelude)
grep -Fq 'box(same(#token("1","Int")))' <<<"$inference" || fail "the system-linked CLI did not perform Z3 inference"

echo "Z3 acquisition graphs and system-linked runtime passed"
