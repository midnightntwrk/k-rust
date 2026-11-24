# WAVE0-P1 verdict: go

**Verdict: go.** Reference K's Bison GLR parser for `KORE-NATIVE-SYNTAX`, built once by `kast --gen-glr-parser`, parses RefPeano in 6 ms with a scope peak of 6.5 MB. That is well inside the budget (8 GB heap, at most 2 JVMs).

- The parsed term loads through the binding's `parseKoreNative` and holds no `amb` node.
- Its module count, and its count of sentences of each kind, equal the binding's own reading of the text (5 modules; 167 axioms, 52+42 symbols, 12+6 sorts, 4 imports, 3 aliases).
- Reference `krun` takes a separate parser for every input variable, `$PGM` and others alike.
- The whole leg stays reference K: kompile, kast's generated parsers, krun, kore-exec and kore-print.

K pin `k-7.1.337-4a46d1231473`. `kore-syntax.k` sha256 `540b6b87…`. Probe run 2026-11-24 from main `74255515c`. Every number below is from `runs/<name>/` (key.json, exit, wall-ms, scope-memory-peak-bytes, max-rss-kib).

## What was run

| Step | Runs | Result |
|---|---|---|
| 1. Reference kompile, haskell backend, of L1's one-line stub | `kompile-stub` | exit 0, 2.9 s, peak 0.62 GB; 49 "defined but not used" warnings, as L1 found |
| 2. `kast --gen-glr-parser -m KORE-NATIVE-SYNTAX -s SORT OUT` | `gen-glr-{KoreDefinition,KorePattern,KoreId}` | exit 0, about 1 s and about 0.17 GB each. The flag exists as the plan spelled it, and `OUT` is a native executable. kast also copies it into the kompiled directory as `parser_SORT_MODULE` |
| 3. GLR parse | `glr-*` | RefPeano (103 KB): 6 ms, 6.5 MB. t412, t413, small, builtin-names, 3 pattern accepts, 1 KoreId: 1 ms, at most 3.5 MB each. The 7 rejects exit 1 with a Bison syntax error |
| 3b. Scale, beyond the brief (native, a few ms each) | `glr-KoreDefinition-{colls,ref-kk,allbuiltins}` | Colls (268 KB): 21 ms, 14 MB. RefKk (1.07 MB): 44 ms, 32 MB. allbuiltins (1.25 MB, 3633 axioms in one module): 63 ms, 43 MB. All three load amb-free, and their counts agree with the binding's reading |
| 4. Earley `kast --output kore` on the small inputs | `earley-*` | 0.7-2.5 s, 0.15-0.17 GB each. Exit 0 on the 8 accepts, 113 on the 7 rejects |
| 4. GLR against Earley, as terms (`compare.ts`, bun 1.4.5 and node 26.12.0 agree) | `compare.{bun,node}.jsonl` | All 8 accepts are the same term (equal KORE JSON from `parseKoreNative`), and all 7 rejects are refused by both. Negative control: t412 and t413 read as different terms |
| 5. krun per-variable parsers, on a stub with `$DEF:KoreDefinition`, `$PGM:KorePattern`, `$MODULE:KoreId` | `krun-*` | below |

**GLR against Earley: no difference** on any small input. Each Earley stdout is 1 byte shorter than GLR's (presumably the final newline). The texts were never compared; the binding reads both as the same term.

## Per-variable krun parsers: they work

- `krun -cDEF=<text> -pDEF=parsers/KoreDefinition -cPGM=<text> -pPGM=parsers/KorePattern -cMODULE=<text> -pMODULE=parsers/KoreId` (`krun-glr-all-c`): exit 0, 0.40 s, peak 0.22 GB.
  - The `-v` trace shows each GLR binary run on its variable's temp file.
- `$PGM` can also be given positionally with `--parser parsers/KorePattern` (`krun-glr-all-positional`): exit 0, and the same final term.
- With no `-p` (default `kparse`, Earley) the final configuration is the same term (`krun-default-parsers`, 5.1 s).
  - A variable other than `$PGM` is then parsed with `--sort S --module <main module>`, not the syntax module.
- The value of `-pNAME=VALUE` is one word: the path of an executable, called with the temp file holding `-cNAME`'s text.
  - `-pDEF="parsers/KoreDefinition --verbose"` exits 127, "No such file or directory" (`krun-parser-with-argument`).
  - A parser that needs arguments needs a wrapper script.
- `-p` is honoured, not ignored: `-pMODULE=parsers/KorePattern` on a KoreId exits 1 with that parser's syntax error (`krun-wrong-parser-MODULE`).
- `-cNAME=VALUE` takes the text itself, not a file name: krun writes VALUE to a temp file. So a `$DEF` given inline is one command-line argument, and Linux bounds that at 128 KiB (MAX_ARG_STRLEN).
  - RefPeano's 103 KB fits.
  - Colls (268 KB) inline fails before anything runs: execve gives E2BIG (`krun-glr-colls-def-inline`, see its `note`).
  - The working route is `-cDEF=<path>` with `-pDEF=def-by-path.sh`, a three-line wrapper that execs the GLR parser on the path krun hands it (`krun-glr-colls-def-by-path`). Result: exit 0, 1.68 s, scope peak 1.53 GB, largest process 1.02 GB. The final configuration has 88769 nodes, the GLR term's 88714 plus the same 55.
  - Only `$PGM` can also be given positionally. krun passes a positional file to the parser by path (`krun-glr-all-positional`'s trace), so that route has no size limit.
- The parsers were built from the rule-free stub and used unchanged under the krun stub's definition: their KORE names only `KORE-NATIVE-SYNTAX`'s sorts and symbols.
- **RefPeano end to end** (`krun-glr-all-ref-peano`, RefPeano as `$DEF`): exit 0, 0.71 s, scope peak 1.04 GB, largest process 0.97 GB.
  - The final configuration (23 MB of kore-print text) has 31061 nodes: the GLR term's 31006, plus the same 55 nodes of cells, `$PGM` and `$MODULE` that t412's run adds (184 = 129 + 55).

## Budget

- **JVMs:** one at a time throughout. `K_OPTS = REFERENCE_DIFFERENTIAL_K_OPTS` is the guard's default with `-Xmx8192m`.
- **Scopes:** each run had its own `systemd-run --user --scope`, `MemoryMax=16G` (8G for the native parsers) and `MemorySwapMax=0`. `memory.peak` was read once, at exit.
- **Memory:** `free -g` showed 53-59 GiB available before each batch.
- **Haskell backend:** bounded by `GHCRTS=-M8G` in the environment.
  - kore-exec 0.1.155 is built with full RTS options: `GHCRTS="-M8G -s"` prints GC statistics, and an unknown RTS flag is refused.
  - `--haskell-backend-command` cannot carry `+RTS … -RTS`, because krun runs its value as one quoted word.
- **No run reached any bound**, so nothing answered `exhausted`. Earley was not run on RefPeano: step 4 is small-only, and GLR settled the verdict.

## Limits not reached here (unverified)

- Bison's GLR stack is bounded by `kast --bison-stack-max-depth`, default 10000.
  - 3633 sentences in one module parsed.
  - A module with many more sentences, or much deeper nesting, may answer "memory exhausted" at that depth. That would be a parser-depth bound, not the heap budget.
- K's manual warns that Bison GLR can take exponential space on ambiguous grammars. No input here produced an `amb`.
- The krun leg grows with `$DEF` even with no rules.
  - Scope peak: 0.22 GB at t412 (129 nodes), 1.04 GB at RefPeano (31006 nodes), 1.53 GB at Colls (88714 nodes).
  - krun's `--output kore` text grows faster still: 14 KB, 23 MB, 154 MB.
  - Which process grows (kore-exec, or the kore-print JVM) was not isolated. Nothing larger than Colls was run through krun.
  - So this probe shows that the parser scales. It does not show that the whole leg does on slice 2's inputs.
- **The other per-variable mechanism.** kparse runs `<kompiled>/parser_<sort>_<module>` when that file exists (`bin-unwrapped/kparse` lines 194-196). `kast --gen-glr-parser` copies its parser there under that name.
  - So a kompiled directory holding these files makes krun's default (no `-p`) parse use GLR for that sort and module.
  - Watch for this in Earley controls. Here, the `earley-*` runs called kast directly (JVM-sized RSS), and `krun-default-parsers` used the krun stub's directory, which holds no `parser_*` file.
  - `kompile --gen-glr-bison-parser` with a `parser="VAR, MODULE"` cell attribute is the documented way to produce them at kompile time. It was not run.
