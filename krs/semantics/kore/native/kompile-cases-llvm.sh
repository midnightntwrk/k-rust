#!/usr/bin/env bash
# The llvm kompile of the legacy cases (RETIRE-CASES.toml; a8's ruling on the cases' texts,
# 2026-11-28): for each case named (default: every case with a kore.pgm), kompile its def.k for the
# llvm backend under the reference memory guard, cache definition.kore under ../kompiled.toml's rule,
# and write the canonical text the case's native document reads (tools/expect.ts, CASE_TEXTS).
#
#   K_KOMPILE=<main>/k/result/bin/kompile KRS_GATE=<krs-gate> KK_KOMPILED=<cache root> KK_KOMPILE_RUN=<run root> \
#     nice -n 19 native/kompile-cases-llvm.sh [cases/<id> ...]
#
# Per case, by ../kompiled.toml's header: the key is the sha256 of the command line below followed by
# the sha256 of def.k and of pgm, one per line; the run directory is $KK_KOMPILE_RUN/<id>/, holding
# only those two files, refused where it exists, removed afterwards; the cache entry is
# $KK_KOMPILED/<pin>/<key>/ (definition.kore, exit, stdout.txt, stderr.txt), reused where
# it holds `exit`. The canonical text is `krs-gate kore-canonicalize --source-root
# $KK_KOMPILE_RUN/<id> definition.kore cases/<id>/definition.kompile-7.1.337-llvm.kore`
# (the two roots are the machine's, named by ../kompiled.toml's header; the key and the canonical
# text do not depend on them, since the source root is stripped)
# (../SCHEMA.md 1). Each case's row for ../kompiled.toml is printed on stdout; this script edits no
# TOML. The row carries backend = "llvm" and goes beside the case's haskell row: ../kompiled.toml's
# rows are keyed (id, backend), and a lookup by id alone takes the haskell row (its header).
# A run directory is removed only by the invocation that made it. One kompile runs at a time.
# Nothing here reads K or KORE: files are hashed, copied and handed to kompile and krs-gate whole.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../../../../scripts/reference-memory-guard.sh"
reference_enter_whole_job "$@" || exit 2

kompile=${K_KOMPILE:?K_KOMPILE names the pinned kompile}
gate=${KRS_GATE:?KRS_GATE names a krs-gate built from this tree}
export K_OPTS=${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts}
pin=k-7.1.337-4a46d1231473
cache=${KK_KOMPILED:?KK_KOMPILED names the kompiled-text cache root}/$pin
runroot=${KK_KOMPILE_RUN:?KK_KOMPILE_RUN names the directory the run directories go in}
command="kompile def.k --main-module CASE --syntax-module CASE-SYNTAX --backend llvm --enable-search -o llvm"
cd "$here/.." || exit 2
if (($# == 0)); then
  set -- $(for d in cases/*/; do [[ -f "$d/kore.pgm" ]] && echo "${d%/}"; done)
fi
status=0
for dir in "$@"; do
  id=$(basename "$dir")
  sha_def=$(sha256sum "$dir/def.k" | cut -c1-64)
  sha_pgm=$(sha256sum "$dir/pgm" | cut -c1-64)
  key=$(printf '%s\n' "$command" "$sha_def" "$sha_pgm" | sha256sum | cut -c1-64)
  out=$cache/$key
  run=$runroot/$id
  made=0
  if [[ ! -s "$out/exit" ]]; then
    if [[ -e "$run" ]]; then echo "$id: $run exists; one kompile per id at a time" >&2; status=1; continue; fi
    mkdir -p "$run" "$out"; made=1
    cp "$dir/def.k" "$dir/pgm" "$run/"
    (cd "$run" && "$kompile" ${command#kompile }) > "$out/stdout.txt" 2> "$out/stderr.txt"
    rc=$?
    [[ -f "$run/llvm/definition.kore" ]] && cp "$run/llvm/definition.kore" "$out/definition.kore"
    echo "$rc" > "$out/exit"
    echo "$id: kompile exit $rc" >&2
  fi
  rc=$(cat "$out/exit")
  if [[ "$rc" != 0 || ! -f "$out/definition.kore" ]]; then
    echo "$id: kompile exit $rc, no canonical text (see $out/stderr.txt)" >&2
    ((made)) && rm -rf "$run"; status=1; continue
  fi
  if ! "$gate" kore-canonicalize --source-root "$run" "$out/definition.kore" "$dir/definition.kompile-7.1.337-llvm.kore"; then
    echo "$id: kore-canonicalize refused" >&2; status=1
  fi
  ((made)) && rm -rf "$run"
  sha=$(sha256sum "$out/definition.kore" | cut -c1-64)
  printf '\n[[entry]]\nid = "%s"\ndir = "%s"\nkey = "%s"\ncommand = "%s"\nbackend = "llvm"\nfiles = ["def.k", "pgm"]\nfile_sha256 = ["%s", "%s"]\nexit = %s\ndefinition_kore_sha256 = "%s"\n' \
    "$id" "$dir" "$key" "$command" "$sha_def" "$sha_pgm" "$rc" "$sha"
done
exit $status
