#!/usr/bin/env bash
# Build the native module for a JavaScript runtime packaged by Nix (such as a Nix `bun`).
#
# A runtime packaged by Nix loads a native module with its own glibc's dynamic loader and does not
# search the host's library directories. A module linked by the host toolchain then fails to load
# there: it names the host's newer glibc symbol versions, and its libstdc++ (needed by Z3) is not
# found. This links the module with the C toolchain of the nixpkgs revision the runtime comes from,
# and records that revision's glibc and libstdc++ directories as the module's RUNPATH.
#
# Usage: build-native-nix.sh NIXPKGS_FLAKE_REF
#   NIXPKGS_FLAKE_REF is the nixpkgs revision of the runtime, e.g. github:NixOS/nixpkgs/<rev>.
# Like `npm run build:native:local`, which it runs, it needs `with-z3-static-5.3.3` on PATH.
# With `bun` on PATH, it fails unless that bun's dynamic loader is the revision's glibc.
set -euo pipefail

nixpkgs=${1:?usage: build-native-nix.sh NIXPKGS_FLAKE_REF}
cd "$(dirname "${BASH_SOURCE[0]}")/.."

glibc=$(nix eval --raw "$nixpkgs#glibc.outPath")
libstdcxx=$(nix eval --raw "$nixpkgs#stdenv.cc.cc.lib.outPath")
nix build --no-link "$nixpkgs#glibc" "$nixpkgs#stdenv.cc.cc.lib"

if bun=$(command -v bun); then
  interpreter=$(readelf --program-headers "$(readlink -f "$bun")" |
    sed -n 's/.*Requesting program interpreter: \(.*\)\]/\1/p')
  if [[ "$interpreter" != "$glibc"/* ]]; then
    echo "error: $bun loads with $interpreter, not $nixpkgs's glibc $glibc" >&2
    exit 1
  fi
fi

exec nix shell "$nixpkgs#gcc" -c env CC=cc CXX=c++ \
  RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C link-arg=-Wl,-rpath,$glibc/lib:$libstdcxx/lib" \
  npm run build:native:local
