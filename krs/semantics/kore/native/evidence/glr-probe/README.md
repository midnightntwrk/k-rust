# GLR probe: the reference leg's parser for native kore.k (WAVE0-PLAN P1)

`VERDICT.md` gives the answer. This file says what the directory holds and how it was produced.

- **`run.sh`** runs one reference-K invocation and caches it under `runs/NAME/`. Its header documents the key, the bounds and the files. The command runs in a scratch directory that holds byte copies of the repository inputs at their repository paths, so every path in a key is relative to the repository root.
- **`runs/NAME/`** is one cache entry per invocation.
  - The entry holds `key.json` (the K pin, the command line, `K_OPTS`, `GHCRTS`, the scope bound, the timeout, and the sha256 of each input and each derived parser), `key.sha256`, `command.txt`, `exit`, `wall-ms`, `scope-memory-peak-bytes`, `max-rss-kib` and `stderr`.
  - It also holds `stdout` when that is under 64 KiB. A larger one is kept as `stdout.sha256` and `stdout.bytes` only: the parsed RefPeano, Colls, RefKk and allbuiltins, and the krun outputs for RefPeano and Colls.
  - `krun-glr-colls-def-inline` never started (E2BIG), so it holds a `note` in place of the measurements.
- **`stubs/stub.k`** is L1's one-line stub. Steps 1 to 4 run against it.
- **`stubs/krun-stub.k`** carries WAVE0-PLAN 1.3's three variables, for step 5.
- **`inputs/`** holds byte copies of `kkkrs` (`26692d5fd`): `krs/semantics/kore-native-krs/evidence/inputs/{small,builtin-names}.kore` (blobs `60069228…`, `b83788b9…`), and that branch's `parse-cases/*.KorePattern` and `*.KoreDefinition`. `t412-module.KoreId` is the module name of t412's text.
  - The spike commit `6b59e5f0d` (`q-kknative`) holds no `.kore` file.
  - **`inputs/small.kore` is an ill-sorted, parse-only input.** At its line 18, the claim's `\left-assoc{}(kseq{}(X:SortK{}, dotk{}(), dotk{}()))` stands for `kseq` applied to a first argument `X:SortK{}` of sort `SortK{}` where `kseq`'s declaration (line 6) asks for `SortKItem{}`, which fails pattern condition 1b (`kk:t412-ill-sorted-application`). The probe only parses it, so its verdict stands. No case may treat it as a valid text. Its bytes are unchanged, since the digests cite them.
- **`def-by-path.sh`** is the krun parser for a `$DEF` given by path: inline text over 128 KiB cannot be one argument (VERDICT.md).
- **`digests.txt`** gives the sha256 of the three generated parsers, of both kompiled `definition.kore` files, and of the binding `compare.ts` loaded.
- **`compare.ts`** reads outputs through the napi binding and prints one JSON line per check. `compare-args.txt` is its argument list, and `compare.{bun,node}.jsonl` its output under each runtime.

## Reproducing

From a worktree with the `k` symlink, and `S` a scratch directory holding copies of the inputs at their repository paths:

```sh
E=krs/semantics/kore/native/evidence/glr-probe N=krs/semantics/kore/native
export GLR_PROBE_SCRATCH=$S
$E/run.sh kompile-stub --in $N/kore-syntax.k --in $E/stubs/stub.k -- kompile --no-exc-wrap --backend haskell -w all \
  -I $N --main-module KORE-NATIVE-STUB --syntax-module KORE-NATIVE-SYNTAX -o stub-kompiled $E/stubs/stub.k
$E/run.sh gen-glr-KoreDefinition --in $N/kore-syntax.k --in $E/stubs/stub.k -- kast --no-exc-wrap -d stub-kompiled \
  --gen-glr-parser -m KORE-NATIVE-SYNTAX -s KoreDefinition parsers/KoreDefinition
$E/run.sh glr-KoreDefinition-ref-peano --mem-max 8G --in ... --derived parsers/KoreDefinition -- parsers/KoreDefinition <input>
(cd $S && bun <worktree>/$E/compare.ts <main>/crates/k-rust-napi/k-rust.linux-x64-gnu.node out $(cat <worktree>/$E/compare-args.txt))
```

Every other run's exact command line is in its `runs/NAME/key.json`.
