# Hook reference fixtures

These cases pin builtin hook results and documented [hook oracle deviations](../../../../../../docs/compatibility.md#hook-specification-exceptions).

[evidence-probes.k](evidence-probes.k) numbers the 37 observations for the K 7.1.337 run (`4a46d123`).
The [LLVM stderr](evidence-probes.llvm.err) contains observations 01–32 before the interpreter aborts.
The [Haskell stderr](evidence-probes.haskell.err) records 01–06, 33, 35 and 37 in the last configuration before the missing `STRING.rfind` hook terminates kore-exec.
Both main runs produced empty stdout.

The [LLVM exception probe](evidence-exceptions.k) runs only 33–37, each in a separate child of the same interpreter.
Its [stderr](evidence-exceptions.llvm.err) labels each exception and its [stdout](evidence-exceptions.llvm.out) contains the corresponding raw Linux wait status.

The [empty-needle probe](evidence-empty-needle.k) measures three counts and five replacements.
[LLVM stdout](evidence-empty-needle.llvm.out) follows the order in its rule.
[Haskell stdout](evidence-empty-needle.haskell.out) gives `replace` with limits 1, 2 and 3, then `replaceFirst`.
The [krun adapter](evidence-empty-needle-rpc.sh) uses one plain Haskell `kore-rpc` process, captures the [branch point](evidence-empty-needle.haskell.branch.json), and submits its four successors together with a one-second step timeout per successor.
The [raw batch response](evidence-empty-needle.haskell.cases.json) retains each timeout and its last configuration.

## KCore registry measurements

The K 7.1.337 batch (`4a46d123`) numbers 40 inputs.
The stdout captures label each invocation with its input and exit status, including kompile refusals and runs with empty stdout.
The stderr captures label only invocations that emitted diagnostics.
The text after each label preserves the command's output, with absolute tool and temporary paths replaced by `<k-install>` and `<scratch>` paths.
Each program ran in a fresh interpreter. [LLVM stdout](evidence-kkreg-batch.llvm.out) · [LLVM stderr](evidence-kkreg-batch.llvm.err) · [Haskell stdout](evidence-kkreg-batch.haskell.out) · [Haskell stderr](evidence-kkreg-batch.haskell.err)

**01–08, requires and overloading.** The first three fixtures import the entries' own definitions.
LLVM kompile refused t125 with a missing `Var'Unds'Gen0` and t307 with a missing `VarY`, before any input could run.
On t125, Haskell returned `done` for 1 and −10 and left `go(0)` in the cell.
On t307, `gc(0)` reached `other`. Both `gt(0)` and `gc(1)` reached `done` with the residual condition `true #Equals #Top`.
Haskell final-state search printed the same conditional result for each.
On t332, both backends returned `done(1)` for both 3 and 4. [t125](evidence-kkreg-req-or.k) · [t307](evidence-kkreg-predicate.k) · [t332](evidence-kkreg-overload.k)

**09–29, LLVM floats.** At t90, `String2Float` and a direct Float domain value gave the same results for all four spellings.
`+.5`, `-.5` and `1e3` gave 0.5, −0.5 and 1000. Both forms of `1.0p0x0` aborted at MPFR's precision assertion.
At t142, the integer 5 rounded to 4 in p2x3. In p3x5, the tie at 22 rounded to 24, the non-tie at 21 rounded to 20, and `roundFloat` at 18.0 rounded to 16.
At t470, `"1.0p24"` gave 1 in p24x1. Both `"1.0\x00abc"` and `" 1.0"` gave 1 in binary64.
`"+NaN"` and `"nan"` gave NaN. Each of `"abc"`, `""`, `"1,5"` and `"inf"` aborted with `Can't convert to float`. [Hook inputs](evidence-kkreg-hooks.k)

**30–40, LLVM JSON, range maps and impure hooks.** At t475, `"null\x00x"` parsed as `null`. The empty string and `"NaN"` both aborted without a JSON diagnostic.
At t469, the empty range element aborted with `Insert empty range in range map`. Choice returned the integer 0 for the map on [0, 2) and aborted with `Cannot choose from an empty range map` for the empty map.
The contiguous equal-valued split had size 1. At t359, removing [5, 7) returned the original binding on [0, 2).
At t468, `newUUID` aborted with `not implemented: STRING.uuid`, `srandInt(1)` left `.K`, and `randInt(5) ==Int randInt(5)` returned `false` in this run. [Hook inputs](evidence-kkreg-hooks.k)

To reproduce, use `kompile FIXTURE -I REPO --backend BACKEND --main-module MAIN --syntax-module SYNTAX -o DIR`, with the repository root as `REPO` and a scratch directory for each output.
For 01–08 both module names are the entry module named in the fixture. For 09–40 they are `EVIDENCE-KKREG-HOOKS` and `EVIDENCE-KKREG-HOOKS-SYNTAX`.
Pass the input from the stdout label in a file to `krun --color off -d DIR FILE`. Haskell uses krun's default `kore-exec`.
For 13–16 the input is the literal KORE program in the label. Add `--parser cat --no-expand-macros` to pass that spelling to LLVM.
For the two Haskell search labels add `--search-final`.
The batch checked for at least 8 GiB available with `free -g` before every invocation and used `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0`. All runs finished within the 60-second run limit.
