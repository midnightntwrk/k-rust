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

## PROBE3 · Float at binary32 and binary64

LLVM 7.1.337 (`4a46d123`), default-mode krust built at `e5188f125f`, and KCore's Lean model were given the same 192 observations each.
The clearest disagreement is at the bounds of a format. LLVM reads a finite number greater than the largest finite value and a positive number smaller than the smallest subnormal, through both a source literal and `String2Float`.
krust's literal reader returns infinity and positive zero. Lean's literal reader declines both inputs.
Where LLVM and krust both computed an inexact arithmetic result, they chose the same nearest-even result, including the upper neighbor in the multiplication and subnormal division ties.
Lean's interpreted arithmetic hooks leave those points open. [Numbered definition](evidence-float3-cases.k) · [Lean evaluations and kernel-checked examples](../../../../../../kcore/kcore-spec/test/FloatProbe3.lean)

Each executor stdout label gives the program and process exit status. Stderr includes only programs that emitted diagnostics. The text under the labels is the command output with local paths redacted to `<scratch>`.
LLVM completed 138 programs and krun exited 255 on the other 54. krust 0.8.0 exited 0 on 71 programs, including six residual applications, and halted with exit 1 on 121.
Lean prints IEEE interchange bits in hexadecimal. In the tables, **none** at an interpreted hook means the fixed model supplies no value at that input. **Parameter** means the named hook has no interpreted entry at all.
The Lean capture also reports the independent literal reader on every string in case 5. A missing evaluator or parameter gives no evidence for a particular spelling or rounding direction.
[LLVM stdout](evidence-float3-cases.llvm.out) · [LLVM stderr](evidence-float3-cases.llvm.err) · [krust stdout](evidence-float3-cases.krust.out) · [krust stderr](evidence-float3-cases.krust.err) · [Lean stdout](evidence-float3-cases.lean.out)

In both tables, `P` is 24 or 53 and `E` is 8 or 11 respectively. Write `B = 2^P`, `u` for the smallest positive subnormal, `L = (2^(P−1)−1)u` for the largest subnormal, `M` for the largest finite value, and `H` for the next power of two after `M` (2^128 or 2^1024).
Cases 103 and 106 use `2B+1`, one unit above the lower neighbor where the spacing is four.
All rows cover both formats unless the cell names one format.

| Case and input | LLVM | krust | Lean | Verdict and kk entry |
|---|---|---|---|---|
| 101–103 · Int2Float of B+1, −(B+1), 2B+1 | B, −B, 2B | B, −B, 2B | none | Convention dispute, concrete rounding versus an open result · t142 |
| 104–106 · roundFloat of the same exact values | B, −B, 2B | Same at binary32. Halts on the p113x15 source for binary64 | none | Same t142 dispute. krust's wider-source result is unmeasured |
| 107–108 · B+1 by addition, (B/2+1) × 3 | B, 3B/2+4 | B, 3B/2+4 | none | Convention dispute, rounding inexact arithmetic · t140 |
| 201–205 · literal u, literal L, minimum normal divided by 2^(P−1), minimum normal minus u, u+u | u, L, u, L, 2u | Same | Same | Agree · t90, t140 |
| 206 · 3u/2 | 2u | 2u | none | Convention dispute, rounding an inexact quotient · t140 |
| 207 · minValueFloat(P,E) | u | Halts on FLOAT.minValue | u | Implementation bug, krust lacks the evaluator at a stated value · t140, domains.md 1603–1604 |
| 301–302 · (±M) × 2 | +∞, −∞ with signs false, true | Same | none | Convention dispute, overflow of an exact mathematical product · t140 |
| 303–306 · (+u)/2, (−u)/2, (+u)/3, (−u)/3 | +0, −0, +0, −0 with signs false, true, false, true | Same | none | Convention dispute, underflow and the sign of its result · t140, t143 |
| 401–412 · unary Float2String | Strings below | Halts on STRING.float2string | Parameter | krust implementation gap at a total hook. Only LLVM supplied a spelling · t471, t290 |
| 401–412 · FloatFormat with `%.0RNe` and `%.1Rf` | Aborts on STRING.floatFormat, krun exits 255 | Halts on STRING.floatFormat, exits 1 | Parameter | Agree on absence of a formatted string. The t472 formatting conventions remain unmeasured |
| 401–412 · String2Float(Float2String(F)) ==K F | true for all 24 operands | Halts at inner STRING.float2string | Parameters | LLVM agrees with the round-trip guarantee · t471 |
| 501–502 · String2Float of decimal M and M+1 | M, M | Halts on STRING.string2float | Parameter. Reader gives M, none | M agrees with the reader. At M+1 the choice of a datum is open · t90, t471 |
| 503, 505 · String2Float of decimal H and of 1e−46 (32) or 1e−325 (64) | Finite H, positive value below u | Halts on STRING.string2float | Parameter. Reader gives none for both | LLVM implementation bug, values outside the format · t90, t140, t471. Controls 521–525 below |
| 504, 518–519 · String2Float of a decimal for u, of 2^63 and of 2^64 | u, 2^63, 2^64 | Halts on STRING.string2float | Parameter. Reader gives u, 2^63, 2^64 | LLVM and reader agree. krust implementation gap on in-syntax inputs · t90, t471 |
| 506, 516–517 · Int2Float of M, 2^63, 2^64 | M, 2^63, 2^64 | Same | Same | Agree · t142 |
| 507–508 · Int2Float of M+1 and H | M, +∞ | Same | none | Convention dispute, inexact conversion and overflow · t142 |
| 509–510, 514–515 · Float2Int of M, u, 2^63, 2^64 | M, 0, 2^63, 2^64 as integers | Same | Parameter | Executors agree · t140, domains.md 1653–1658 |
| 511–513 · Float2Int of +∞, −∞, NaN | Interpreter aborts on each, krun exits 255 | Residual Float2Int, warning, exit 0 | Parameter | Agree on absence of a concrete integer. LLVM's abort fails the total operation in t296 |
| 520 · Int2Float of integer zero | +0 | +0 | none | Convention dispute, sign of the zero produced by conversion · t143 |
| 521–523 · parsed H above M and equal to +∞, Float2Int of parsed H, parsed tiny strictly between 0 and u | (true,false), integer H, (true,true) | Halts on STRING.string2float | No hook result | Confirms LLVM implementation bug in 503 and 505 · t90, t140, t144, t471 |
| 524–525 · same two decimals as 503 and 505, as Float literals | Same out-of-format finite spellings | +∞, +0 | Reader gives none, none | LLVM implementation bug. krust picks valid data at the open points · t90, t140 |
| 526–527 · Float2Int after converting integer M+1 or reading the below-u literal | M, 0 | M, 0 | Parameter, inputs also open | Executors agree on the resulting integers despite the different inputs to 527 · t90, t142 |

**Strings in case 4.** `spell(N,P)` calls the unary hook, `fmt(N,P,S)` calls the binary overload, and `readBack(N,P)` tests the unary string with term equality, including at NaN and negative zero.
The installed K declarations name the hooks `STRING.float2string` and `STRING.floatFormat`. The latter has the symbol `FloatFormat`.
The two MPFR formats are the examples examined in kk:t472-floatformat-mpfr-precision. 85 and 95 tie when printed with one significant digit, and 1.25 ties at one fractional digit.
The LLVM interpreter reports `not implemented: STRING.floatFormat` for all 48 calls. krust reports that it has no evaluator for either overload.

| Case | Operand | LLVM unary, p24x8 | LLVM unary, p53x11 |
|---|---|---|---|
| 401 | 1 | `0.100000000e1f` | `0.10000000000000000e1` |
| 402 | 100 | `0.100000000e3f` | `0.10000000000000000e3` |
| 403 | 1.0e22 | `0.999999978e22f` | `0.10000000000000000e23` |
| 404 | 85 | `0.850000000e2f` | `0.85000000000000000e2` |
| 405 | 95 | `0.950000000e2f` | `0.95000000000000000e2` |
| 406 | 1.25 | `0.125000000e1f` | `0.12500000000000000e1` |
| 407 | u | `0.140129846e-44f` | `0.49406564584124654e-323` |
| 408 | M | `0.340282347e39f` | `0.17976931348623157e309` |
| 409 | NaN | `NaNf` | `NaN` |
| 410 | +∞ | `Infinityf` | `Infinity` |
| 411 | −∞ | `-Infinityf` | `-Infinity` |
| 412 | −0 | `-0.000000000e0f` | `-0.00000000000000000e0` |

**Catalogue scope.** kk:t142-float-inexact-rounding records nearest-even as an LLVM implementation choice. kk:t140-float-ieee-references explains why the arithmetic prose supplies no inexact result.
kk:t143-float-special-operands covers the sign of a zero result. kk:t290-float-literal-neg-zero applies to the written input in 412.
The bounds checks compare operands of the same format. The experiment uses neither mixed-format arithmetic (kk:t145-float-arith-two-formats), a remainder (kk:t146-float-rem-tie), nor a derived operation such as isInfinite (kk:t147-float-defined-ops).
Every string in case 5 is syntactically valid under both readings. kk:t470-string2float-off-syntax concerns other strings. The relevant facts here are the literal's format in kk:t90-float-literal-forms and conversion of a valid spelling in kk:t471-float2string-spelling.
The rounding choice for an out-of-range decimal is open, but every result still belongs to the suffix's format. Cases 521–523 establish the violation using Float comparisons and an integer result.

**krust diagnostics.** In 207 the diagnostic names `float-min-value-off-domain` and says krust declined to read that row. Both inputs are on-domain.
At 511–513 the registry row is `float-to-int-non-finite`. The CLI warns that the result may be incompletely simplified and exits successfully with the application still present.
kk:t296-total-silent-hook requires an integer at these points and leaves its identity to the interpretation. The LLVM exception, the krust residual and the Lean parameter are distinct observations.

**Reproduction.** Compile the numbered definition with the K and krust commands below, using scratch output directories.
For LLVM, check `free -g` for at least 8 GiB available and prefix each kompile and krun invocation with `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0`.
Write each stdout label's program to `INPUT` and run a fresh `krun --color off -d llvm INPUT` for it, including each formatted print and nonfinite conversion.
For krust use the same input with `KRUST_READING_MODE=default krust krun --definition krust-dir --sort Pgm INPUT`. The capture passed the contents of INPUT via `--expression`.
The Lean command runs from `kcore/kcore-spec`.

```sh
kompile evidence-float3-cases.k --backend llvm --main-module EVIDENCE-FLOAT3-CASES --syntax-module EVIDENCE-FLOAT3-CASES-SYNTAX -o llvm
CARGO_TARGET_DIR=<scratch-target> with-z3-static-5.3.3 cargo build --release -p k-rust --no-default-features --features cli --locked
krust kcompile evidence-float3-cases.k --main-module EVIDENCE-FLOAT3-CASES --syntax-module EVIDENCE-FLOAT3-CASES-SYNTAX -o krust-dir
lake env lean test/FloatProbe3.lean
```

## PROBE4 · MInt arithmetic outside the result width

The inputs exercise the five hooks in [t499-mint-result-outside-width](../../../../../../krs/semantics/kore/texts/t499-mint-result-outside-width/entry.toml) on reference K 7.1.337 (`4a46d123`) and default-mode krust built at `80dc6d94f2`.
The [definition](evidence-mint4-cases.k) takes the operands from the program, evaluates the operation, then prints the resulting MInt, `MInt2Unsigned` and `MInt2Signed` of that same word.
The all-ones operands are the unsigned decimal literals `255p8` and `18446744073709551615p64`.
Each stdout label gives the program and its exit status. Each stderr label precedes the diagnostic from that invocation.
[LLVM stdout](evidence-mint4-cases.llvm.out) · [LLVM stderr](evidence-mint4-cases.llvm.err) · [Haskell stdout](evidence-mint4-cases.haskell.out) · [Haskell stderr](evidence-mint4-cases.haskell.err) · [krust stdout](evidence-mint4-cases.krust.out) · [krust stderr](evidence-mint4-cases.krust.err)

Haskell kompile succeeded. On all 17 programs, kore-exec reported `Error: missing hook` for the arithmetic operation in the input, including all five in-range controls.
krun exited 1 with empty stdout on every program. These failures give no evidence for a value or a wrapping convention.

LLVM and krust returned the low eight bits at each out-of-range input (01–08) and agreed on all five in-range controls (09–13).
At 64 bits both wrapped the sum and difference. Only krust returned the low 64 bits for the shift by 64.
The table gives the bits followed by the unsigned and signed readings. At width 64, `Z` is 64 zero bits, `F` is 64 one bits, `I` is 63 zero bits followed by one, and `U` is 18446744073709551615.
The three line numbers locate the LLVM result, the Haskell exit status and the first krust result field in the respective stdout files.

| Case | Input | LLVM bits (unsigned, signed) | Haskell missing hook | krust bits (unsigned, signed) | .out lines LLVM / Haskell / krust |
|---|---|---|---|---|---|
| 01 | `255p8 +MInt 1p8` | `00000000` (0, 0) | MINT.add | same | 3 / 1 / 6 |
| 02 | `64p8 +MInt 64p8` | `10000000` (128, −128) | MINT.add | same | 7 / 2 / 20 |
| 03 | `2p8 -MInt 7p8` | `11111011` (251, −5) | MINT.sub | same | 11 / 3 / 34 |
| 04 | `16p8 *MInt 16p8` | `00000000` (0, 0) | MINT.mul | same | 15 / 4 / 48 |
| 05 | `--MInt 1p8` | `11111111` (255, −1) | MINT.neg | same | 19 / 5 / 62 |
| 06 | `1p8 <<MInt 8p8` | `00000000` (0, 0) | MINT.shl | same | 23 / 6 / 76 |
| 07 | `1p8 <<MInt 9p8` | `00000000` (0, 0) | MINT.shl | same | 27 / 7 / 90 |
| 08 | `128p8 <<MInt 1p8` | `00000000` (0, 0) | MINT.shl | same | 31 / 8 / 104 |
| 09 | `2p8 +MInt 3p8` | `00000101` (5, 5) | MINT.add | same | 35 / 9 / 118 |
| 10 | `7p8 -MInt 2p8` | `00000101` (5, 5) | MINT.sub | same | 39 / 10 / 132 |
| 11 | `3p8 *MInt 5p8` | `00001111` (15, 15) | MINT.mul | same | 43 / 11 / 146 |
| 12 | `--MInt 0p8` | `00000000` (0, 0) | MINT.neg | same | 47 / 12 / 160 |
| 13 | `3p8 <<MInt 2p8` | `00001100` (12, 12) | MINT.shl | same | 51 / 13 / 174 |
| 14 | `18446744073709551615p64 +MInt 1p64` | Z (0, 0) | MINT.add | same | 55 / 14 / 188 |
| 15 | `0p64 -MInt 1p64` | F (U, −1) | MINT.sub | same | 59 / 15 / 202 |
| 16 | `1p64 <<MInt 64p64` | I (1, 1) | MINT.shl | Z (0, 0) | 63 / 16 / 216 |
| 17 | Same shift with literals in the rule | I (1, 1) | MINT.shl | Z (0, 0) | 67 / 17 / 230 |

**Native-width shift.** With the default LLVM build on x86-64, both the program `shl64(1p64,64p64)` and the rule containing the literal expression `1p64 <<MInt 64p64` gave `1p64`.
At `-O2`, the program with runtime operands again gave `1p64`, but the literal expression gave `94012435387464p64` and then `94877822297160p64` in fresh runs of the same compiled definition. Both integer conversions agreed with the MInt on each run.
This is an LLVM defect independent of the catalogue's open choice of a value for an oversized shift. A K function has at most one value at the same arguments. [Runtime operands](evidence-mint4-cases.llvm.out#L71) · [First literal run](evidence-mint4-cases.llvm.out#L75) · [Second literal run](evidence-mint4-cases.llvm.out#L79)

**Reproduction.** Build krust from the repository root with the locked dependencies. Replace `<scratch-target>` with a dedicated absolute build directory and put its `debug` directory on `PATH`.

```sh
CARGO_TARGET_DIR='<scratch-target>' RUSTC_WRAPPER= with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
```

Copy the definition into a scratch directory and run the commands below there with the reference K binaries on `PATH`.
Check `free -g` before each reference kompile and proceed only with at least 20 GiB available.
Run one reference job at a time. For each stdout label, set `program` to its K input and `backend` to the corresponding reference output directory. Start a fresh process for each run.
Cases 18–20 use `llvm-opt` and cases 19–20 use the same program twice.

```bash
ref() { systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 "$@"; }
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export GHCRTS=-N2
modules=(--main-module EVIDENCE-MINT4-CASES --syntax-module EVIDENCE-MINT4-CASES-SYNTAX)
ref kompile evidence-mint4-cases.k --backend llvm "${modules[@]}" -o llvm
ref kompile evidence-mint4-cases.k --backend llvm "${modules[@]}" -O2 -o llvm-opt
ref kompile evidence-mint4-cases.k --backend haskell "${modules[@]}" -o haskell
printf '%s\n' "$program" > INPUT
ref krun --temp-dir . --no-exc-wrap --color off -d "$backend" INPUT
krust kcompile evidence-mint4-cases.k "${modules[@]}" -o krust-dir
KRUST_READING_MODE=default krust krun --definition krust-dir --sort Pgm --expression "$program"
```
