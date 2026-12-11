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

**Catalogue scope.** nearest-even is a reading of kk:t142-float-inexact-rounding (an inexact `Int2Float` or `roundFloat`) and of kk:t804-float-inexact-arithmetic (an inexact `+Float`, `-Float`, `*Float` or `/Float`), and the registry's default at both (float-inexact-conversion, float-inexact-arithmetic-rounding). The LLVM results here are evidence of what one implementation computes, not the reason for that reading.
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
kk:t499-mint-result-outside-width is settled at wrap, so 1p64 <<MInt 64p64 is 0p64, as krust gives and as LLVM itself gives at width 8 (case 06, 1p8 <<MInt 8p8 = 0p8). LLVM's 1p64 at the native width contradicts that answer of its own, and at `-O2` one application gives two values, while a K function has at most one value at the same arguments: a recorded LLVM defect, not a reading. [Runtime operands](evidence-mint4-cases.llvm.out#L71) · [First literal run](evidence-mint4-cases.llvm.out#L75) · [Second literal run](evidence-mint4-cases.llvm.out#L79)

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

## PROBE5 · Float bounds at thin formats

K 7.1.337 (`4a46d12314`) compiled the same definition for LLVM and Haskell. krust 0.8.0 used the CLI build at `1b32ae4e3e` in default reading mode.
`lo(P,E)` calls `minValueFloat(P,E)`, `hi(P,E)` calls `maxValueFloat(P,E)`, and `literal(F)` takes a Float from the input program.
Each stdout label gives the program and exit code. Each stderr label identifies a run that emitted a diagnostic. Local paths use `<scratch-target>`. [Definition](evidence-float5-cases.k) · [LLVM stdout](evidence-float5-cases.llvm.out) · [LLVM stderr](evidence-float5-cases.llvm.err) · [Haskell stdout](evidence-float5-cases.haskell.out) · [Haskell stderr](evidence-float5-cases.haskell.err) · [krust stdout](evidence-float5-cases.krust.out) · [krust stderr](evidence-float5-cases.krust.err)

The table gives minimum / maximum. The integer column gives LLVM's two `Float2Int` results, which krust also produced for the controls.
For every returned bound the precision and exponent width matched the input. At p1x1 LLVM classified the minimum as positive, unequal to zero, infinite and non-NaN, and the maximum as equal to zero, nonpositive, noninfinite and non-NaN.
Every other returned bound compared greater than zero and unequal to zero, with both `isInfinite` and `isNaN` false. The raw results, predicates and integers occur consecutively for each bound in the captures.

| P,E | LLVM min / max | Haskell min / max | krust min / max | Float2Int min / max |
|---|---|---|---|---|
| 1,1 | [`Infinityp1x1`](evidence-float5-cases.llvm.out#L3) ([facts](evidence-float5-cases.llvm.out#L7), [int](evidence-float5-cases.llvm.err#L3)) / [`0.00e0p1x1`](evidence-float5-cases.llvm.out#L12) ([facts](evidence-float5-cases.llvm.out#L16), [int](evidence-float5-cases.llvm.out#L20)) | [missing](evidence-float5-cases.haskell.err#L7) / [missing](evidence-float5-cases.haskell.err#L39) | [two-zero refusal](evidence-float5-cases.krust.err#L2) / [unsupported](evidence-float5-cases.krust.err#L8) | abort / 0 |
| 1,2 | [`0.10e1p1x2`](evidence-float5-cases.llvm.out#L24) ([facts](evidence-float5-cases.llvm.out#L28), [int](evidence-float5-cases.llvm.out#L32)) / [`0.20e1p1x2`](evidence-float5-cases.llvm.out#L36) ([facts](evidence-float5-cases.llvm.out#L40), [int](evidence-float5-cases.llvm.out#L44)) | [missing](evidence-float5-cases.haskell.err#L71) / [missing](evidence-float5-cases.haskell.err#L103) | [unsupported](evidence-float5-cases.krust.err#L14) / [unsupported](evidence-float5-cases.krust.err#L20) | 1 / 2 |
| 2,1 | [`0.10e1p2x1`](evidence-float5-cases.llvm.out#L48) ([facts](evidence-float5-cases.llvm.out#L52), [int](evidence-float5-cases.llvm.out#L56)) / [`0.20e1p2x1`](evidence-float5-cases.llvm.out#L60) ([facts](evidence-float5-cases.llvm.out#L64), [int](evidence-float5-cases.llvm.out#L68)) | [missing](evidence-float5-cases.haskell.err#L135) / [missing](evidence-float5-cases.haskell.err#L167) | [unsupported](evidence-float5-cases.krust.err#L26) / [unsupported](evidence-float5-cases.krust.err#L32) | 1 / 2 |
| 1,3 | [`0.25e0p1x3`](evidence-float5-cases.llvm.out#L72) ([facts](evidence-float5-cases.llvm.out#L76), [int](evidence-float5-cases.llvm.out#L80)) / [`0.80e1p1x3`](evidence-float5-cases.llvm.out#L84) ([facts](evidence-float5-cases.llvm.out#L88), [int](evidence-float5-cases.llvm.out#L92)) | [missing](evidence-float5-cases.haskell.err#L199) / [missing](evidence-float5-cases.haskell.err#L231) | [unsupported](evidence-float5-cases.krust.err#L38) / [unsupported](evidence-float5-cases.krust.err#L44) | 0 / 8 |
| 3,1 | [`0.50e0p3x1`](evidence-float5-cases.llvm.out#L96) ([facts](evidence-float5-cases.llvm.out#L100), [int](evidence-float5-cases.llvm.out#L104)) / [`0.20e1p3x1`](evidence-float5-cases.llvm.out#L108) ([facts](evidence-float5-cases.llvm.out#L112), [int](evidence-float5-cases.llvm.out#L116)) | [missing](evidence-float5-cases.haskell.err#L263) / [missing](evidence-float5-cases.haskell.err#L295) | [unsupported](evidence-float5-cases.krust.err#L50) / [unsupported](evidence-float5-cases.krust.err#L56) | 0 / 2 |
| 2,2 | [`0.50e0p2x2`](evidence-float5-cases.llvm.out#L120) ([facts](evidence-float5-cases.llvm.out#L124), [int](evidence-float5-cases.llvm.out#L128)) / [`0.30e1p2x2`](evidence-float5-cases.llvm.out#L132) ([facts](evidence-float5-cases.llvm.out#L136), [int](evidence-float5-cases.llvm.out#L140)) | [missing](evidence-float5-cases.haskell.err#L327) / [missing](evidence-float5-cases.haskell.err#L359) | [unsupported](evidence-float5-cases.krust.err#L62) / [unsupported](evidence-float5-cases.krust.err#L68) | 0 / 3 |
| 24,8 | [`0.140129846e-44f`](evidence-float5-cases.llvm.out#L144) ([facts](evidence-float5-cases.llvm.out#L148), [int](evidence-float5-cases.llvm.out#L152)) / [`0.340282347e39f`](evidence-float5-cases.llvm.out#L156) ([facts](evidence-float5-cases.llvm.out#L160), [int](evidence-float5-cases.llvm.out#L164)) | [missing](evidence-float5-cases.haskell.err#L391) / [missing](evidence-float5-cases.haskell.err#L423) | [`1.40129846e-45p24x8`](evidence-float5-cases.krust.out#L16) ([facts](evidence-float5-cases.krust.out#L25), [int](evidence-float5-cases.krust.out#L39)) / [`3.40282347e+38p24x8`](evidence-float5-cases.krust.out#L45) ([facts](evidence-float5-cases.krust.out#L54), [int](evidence-float5-cases.krust.out#L70)) | 0 / (2²⁴−1)·2¹⁰⁴ |
| 53,11 | [`0.49406564584124654e-323`](evidence-float5-cases.llvm.out#L168) ([facts](evidence-float5-cases.llvm.out#L172), [int](evidence-float5-cases.llvm.out#L176)) / [`0.17976931348623157e309`](evidence-float5-cases.llvm.out#L180) ([facts](evidence-float5-cases.llvm.out#L184), [int](evidence-float5-cases.llvm.out#L188)) | [missing](evidence-float5-cases.haskell.err#L455) / [missing](evidence-float5-cases.haskell.err#L487) | [`4.9406564584124654e-324p53x11`](evidence-float5-cases.krust.out#L80) ([facts](evidence-float5-cases.krust.out#L91), [int](evidence-float5-cases.krust.out#L105)) / [`1.7976931348623157e+308p53x11`](evidence-float5-cases.krust.out#L112) ([facts](evidence-float5-cases.krust.out#L123), [int](evidence-float5-cases.krust.out#L140)) | 0 / (2⁵³−1)·2⁹⁷¹ |

Haskell's `kore-exec` reported missing hooks `FLOAT.minValue` and `FLOAT.maxValue` at all eight formats, including the controls. krun exited 1 on each.
At p1x1 krust's minimum diagnostic says its finite values are the two zeros and names `float-min-value-off-domain`. The maximum diagnostic says krust computes only binary32 and binary64. The other five small formats hit the same implementation limit at both bounds.
Only the controls produced krust values. In particular, the binary32 and binary64 minima now return the least subnormals measured in PROBE3 case 207.

For the literal inputs, the six facts in order are `>Float` same-format zero, `==Float` that zero, `isInfinite`, `isNaN`, `precisionFloat` and `exponentBitsFloat`.
Haskell accepted and printed each spelling. Each of the seven individual operations failed with a missing hook, including `FLOAT.precision` while evaluating `isInfinite`.
Each linked Haskell stderr group starts with the combined call, followed by separate calls for `Float2Int` and the six facts in order.
krust's input reader refused each literal because a format field was 1.

| Literal | LLVM value | LLVM facts | LLVM Float2Int | Haskell | krust |
|---|---|---|---|---|---|
| `1.0p1x1` | [`0.10e1p1x1`](evidence-float5-cases.llvm.out#L192) | [true, false, true, false, 1, 1](evidence-float5-cases.llvm.out#L196) | [1](evidence-float5-cases.llvm.out#L200) | [`1.0p1x1`](evidence-float5-cases.haskell.out#L19), [missing hooks](evidence-float5-cases.haskell.err#L513) | [literal refused](evidence-float5-cases.krust.err#L74) |
| `0.0p1x1` | [`0.00e0p1x1`](evidence-float5-cases.llvm.out#L204) | [false, true, false, false, 1, 1](evidence-float5-cases.llvm.out#L208) | [0](evidence-float5-cases.llvm.out#L212) | [`0.0p1x1`](evidence-float5-cases.haskell.out#L31), [missing hooks](evidence-float5-cases.haskell.err#L769) | [literal refused](evidence-float5-cases.krust.err#L76) |
| `Infinityp1x1` | [`Infinityp1x1`](evidence-float5-cases.llvm.out#L216) | [true, false, true, false, 1, 1](evidence-float5-cases.llvm.out#L220) | [abort](evidence-float5-cases.llvm.err#L13) | [`Infinityp1x1`](evidence-float5-cases.haskell.out#L43), [missing hooks](evidence-float5-cases.haskell.err#L1025) | [literal refused](evidence-float5-cases.krust.err#L78) |
| `NaNp1x1` | [`NaNp1x1`](evidence-float5-cases.llvm.out#L225) | [false, false, false, true, 1, 1](evidence-float5-cases.llvm.out#L229) | [abort](evidence-float5-cases.llvm.err#L23) | [`NaNp1x1`](evidence-float5-cases.haskell.out#L55), [missing hooks](evidence-float5-cases.haskell.err#L1281) | [literal refused](evidence-float5-cases.krust.err#L80) |

**The p1x1 contradiction.** LLVM's minimum equals the infinity literal, exceeds its maximum and aborts when converted to an integer. Its maximum compares equal to zero and converts to 0. [Minimum comparisons](evidence-float5-cases.llvm.out#L232) · [Minimum conversion](evidence-float5-cases.llvm.err#L3) · [Maximum observations](evidence-float5-cases.llvm.out#L10)
LLVM reads the literal `1.0p1x1` as a positive value strictly between that maximum and the infinity literal, and converts it to integer 1.
Yet `isInfinite` returns true for this same value. Its defining rule in `domains.md` line 1673 compares the operand against the bounds, so the zero maximum explains that answer. [Literal observations](evidence-float5-cases.llvm.out#L190) · [Above maximum](evidence-float5-cases.llvm.out#L242) · [Unequal to infinity](evidence-float5-cases.llvm.out#L246) · [Below infinity](evidence-float5-cases.llvm.out#L250)
Haskell's four printed tokens supply no numeric classification. krust's minimum refusal states the two-zero interpretation, but no successful thin bound or literal observation tests it. [Haskell](evidence-float5-cases.haskell.err#L513) · [krust](evidence-float5-cases.krust.err#L1)
The format fields in these cases are positive. The bounds at p1x1 are left open by [t141](../../../../../../krs/semantics/kore/texts/t141-float-thin-formats/entry.toml). [t442](../../../../../../krs/semantics/kore/texts/t442-float-nonpositive-format-field/entry.toml) concerns zero or negative fields.

**Reproduction.** From the repository root, set `target` to a fresh scratch directory and put the reference K binaries on `PATH`.
Check `free -g` for at least 20 GiB available immediately before each kompile. Compile and run one reference job at a time.
Use the program from each stdout label as `program`. Selector 0 returns the Float, 1 the six facts, and 2 the integer. Selectors 3–8 ask the six questions separately. Selector 9 compares with the computed maximum.

```bash
fixture=crates/k-rust/tests/fixtures/reference/hooks/evidence-float5-cases.k
main=EVIDENCE-FLOAT5-CASES
target='<scratch-target>'
guard=(systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0)

# Run once with backend=llvm and once with backend=haskell.
free -g
"${guard[@]}" kompile "$fixture" --backend "$backend" --main-module "$main" --syntax-module "$main-SYNTAX" -o "$target/$backend"
printf '%s\n' "$program" > "$target/input"
"${guard[@]}" krun --color off -d "$target/$backend" "$target/input"

CARGO_TARGET_DIR="$target" RUSTC_WRAPPER= with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
krust="$target/debug/krust"
"$krust" kcompile "$fixture" --main-module "$main" --syntax-module "$main-SYNTAX" -o "$target/krust"
KRUST_READING_MODE=default "$krust" krun --definition "$target/krust" --sort Pgm --expression "$program"
```

## PROBE6 · Does the width-1 maximum survive arithmetic?

At **both p2x1 and p3x1**, LLVM gives `maxValueFloat(N,1)` (M) and the literal 2.0 the same finite value.
M compares strictly below the same-format infinity, yet adding zero or multiplying by one produces a value equal to that infinity.
These failures of the additive and multiplicative identities establish a defect at the two measured formats using LLVM’s own answers, independently of the subnormal scale one assigns to the width-1 encoding. [Literal specification, domains.md lines 1478–1483](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1478-L1483)

The five flags in capture order are `>Float 0.0`, `<Float Infinity`, `==Float Infinity`, `isInfinite` and `isNaN`, using same-format operands.
Every finite row returned `true, true, false, false, false`. Each infinity row returned `true, false, true, true, false`.
Each “vs M” entry reports the sole true comparison among `<Float`, `==Float` and `>Float`.
The linked capture gives the predicates and conversions immediately after each value.

| Input | LLVM p2x1 | LLVM p3x1 | Float2Int at both | Literal vs M at both |
|---|---|---|---|---|
| M | [`0.20e1p2x1`](evidence-float6-cases.llvm.out#L3) | [`0.20e1p3x1`](evidence-float6-cases.llvm.out#L109) | 2 | |
| M +Float 0.0 | [`Infinityp2x1`](evidence-float6-cases.llvm.out#L15) | [`Infinityp3x1`](evidence-float6-cases.llvm.out#L121) | abort | |
| 2.0 | [`0.20e1p2x1`](evidence-float6-cases.llvm.out#L24) | [`0.20e1p3x1`](evidence-float6-cases.llvm.out#L130) | 2 | == |
| 1.0 | [`0.10e1p2x1`](evidence-float6-cases.llvm.out#L40) | [`0.10e1p3x1`](evidence-float6-cases.llvm.out#L146) | 1 | < |
| 0.5 | [`0.50e0p2x1`](evidence-float6-cases.llvm.out#L56) | [`0.50e0p3x1`](evidence-float6-cases.llvm.out#L162) | 0 | < |
| 0.25 | [`0.25e0p2x1`](evidence-float6-cases.llvm.out#L72) | [`0.25e0p3x1`](evidence-float6-cases.llvm.out#L178) | 0 | < |
| 0.5 +Float 0.5 | [`0.10e1p2x1`](evidence-float6-cases.llvm.out#L88) | [`0.10e1p3x1`](evidence-float6-cases.llvm.out#L194) | 1 | |
| M *Float 1.0 | [`Infinityp2x1`](evidence-float6-cases.llvm.out#L100) | [`Infinityp3x1`](evidence-float6-cases.llvm.out#L206) | abort | |

The four literal comparisons agree with a maximum of 2, and adding the two halves prints the same 1 as the literal with the same predicates and integer conversion.
Converting M to an integer gives 2, but all four conversions of M +Float 0.0 or M *Float 1.0 abort with `[hook_FLOAT_float2int]: Not a finite number` and krun exits 255. [LLVM stderr](evidence-float6-cases.llvm.err#L1)

At **p2x2**, LLVM prints M as `0.30e1p2x2` and literal 2.0 as `0.20e1p2x2`.
They have the finite predicates above, convert to 3 and 2, and only `2.0p2x2 <Float M` is true. [Maximum](evidence-float6-cases.llvm.out#L215) · [Literal](evidence-float6-cases.llvm.out#L227) · [Comparison](evidence-float6-cases.llvm.out#L239)

**krust 0.8.0** at `f817a673c3` in default reading mode refused `FLOAT.maxValue` at all three formats and refused every input literal with exponent width 1.
Those errors give no width-1 value or arithmetic evidence. [p2x1 maximum](evidence-float6-cases.krust.err#L2) · [p2x1 literal](evidence-float6-cases.krust.err#L22) · [p3x1 maximum](evidence-float6-cases.krust.err#L66) · [p3x1 literal](evidence-float6-cases.krust.err#L86) · [p2x2 maximum](evidence-float6-cases.krust.err#L130)
At p2x2 krust printed `2e0p2x2` and returned `false` for `isNaN` when asked separately.
The separate `>Float`, `<Float` and `==Float` calls and `Float2Int` each reported an unsupported hook.
Both `isInfinite` and the comparison with M stopped at `FLOAT.maxValue`. [Literal](evidence-float6-cases.krust.out#L62) · [isNaN](evidence-float6-cases.krust.out#L74) · [Conversion and comparisons](evidence-float6-cases.krust.err#L154)
Haskell was skipped because the same K 7.1.337 release (`4a46d12314`) reported missing FLOAT hooks in PROBE5, including `FLOAT.maxValue` at these formats. [PROBE5 Haskell stderr](evidence-float5-cases.haskell.err#L167)

**Reproduction.** Both implementations compile the [same definition](evidence-float6-cases.k).
Each stdout label gives the input and exit status of a fresh run. [LLVM stdout](evidence-float6-cases.llvm.out) · [krust stdout](evidence-float6-cases.krust.out)
Cases 64–68 ask for the control literal’s five predicates separately because krust stops at the first unsupported hook in the combined call.
In LLVM stderr, local installation and temporary paths use `<scratch-target>`.
From the repository root, put the reference binaries on `PATH` and use a fresh absolute scratch directory.
Check `free -g` immediately before LLVM kompile and proceed with at least 20 GiB available.
Run reference commands one at a time and set `program` to the input from each label.

```bash
target='<scratch-target>'
fixture="$PWD/crates/k-rust/tests/fixtures/reference/hooks/evidence-float6-cases.k"
main=EVIDENCE-FLOAT6-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
guard=(systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0)
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
CARGO_TARGET_DIR="$target" RUSTC_WRAPPER= with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
cd "$target"
free -g
"${guard[@]}" kompile "$fixture" --backend llvm "${modules[@]}" -o llvm
debug/krust kcompile "$fixture" "${modules[@]}" -o krust
printf '%s\n' "$program" > INPUT
"${guard[@]}" krun --temp-dir . --no-exc-wrap --color off -d llvm INPUT
KRUST_READING_MODE=default debug/krust krun --definition krust --sort Pgm --expression "$program"
```

## PROBE7 · Which operand is which at atan2Float and ^Float?

K 7.1.337 (`4a46d12314`) and krust 0.8.0 (`e387c5c523`, default reading mode) compiled the same definition.
Each input is binary64. The raw result, the comparison `result ==Float 0.0` (angles only) and `Float2Int(result *Float 1000000.0)` were requested in separate runs.
The scaled column gives the observed integer. LLVM's conversion calls `mpfr_get_z(result, a->f, MPFR_RNDN)`, which rounds to nearest. [LLVM conversion](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L105-L112)

**Which argument is the ordinate?** The declaration is `atan2Float(Float, Float)` at line 1621 of `domains.md`. The catalogue records both readings of its two unnamed arguments. [Declaration](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1621) · [t532](../../../../../../krs/semantics/kore/texts/t532-float-atan2/entry.toml)

| Arguments | LLVM angle (radians) | LLVM ==Float 0.0 | LLVM scaled | krust |
|---|---|---|---|---|
| (0.0, 1.0) | [0](evidence-order7-cases.llvm.out#L3) | [true](evidence-order7-cases.llvm.out#L7) | [0](evidence-order7-cases.llvm.out#L11) | [unsupported](evidence-order7-cases.krust.err#L2) |
| (1.0, 0.0) | [1.5707963267948966](evidence-order7-cases.llvm.out#L15) | [false](evidence-order7-cases.llvm.out#L19) | [1570796](evidence-order7-cases.llvm.out#L23) | [unsupported](evidence-order7-cases.krust.err#L20) |
| (1.0, 1.0) | [0.78539816339744828](evidence-order7-cases.llvm.out#L27) | [false](evidence-order7-cases.llvm.out#L31) | [785398](evidence-order7-cases.llvm.out#L35) | [unsupported](evidence-order7-cases.krust.err#L38) |
| (0.0, 0.0) | [0](evidence-order7-cases.llvm.out#L39) | [true](evidence-order7-cases.llvm.out#L43) | [0](evidence-order7-cases.llvm.out#L47) | [unsupported](evidence-order7-cases.krust.err#L56) |
| (1.0, 2.0) | [0.46364760900080609](evidence-order7-cases.llvm.out#L51) | [false](evidence-order7-cases.llvm.out#L55) | [463648](evidence-order7-cases.llvm.out#L59) | [unsupported](evidence-order7-cases.krust.err#L74) |
| (2.0, 1.0) | [1.1071487177940904](evidence-order7-cases.llvm.out#L63) | [false](evidence-order7-cases.llvm.out#L67) | [1107149](evidence-order7-cases.llvm.out#L71) | [unsupported](evidence-order7-cases.krust.err#L92) |

LLVM takes the ordinate first. The axis swap changes 0 to π/2, and the off-axis swap changes the angle from about 0.464 to 1.107 radians. The hook calls `mpfr_atan2(result->f, a->f, b->f, MPFR_RNDN)`. [LLVM runtime line 208](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L205-L211)

**Which operand is the base?** Line 1563 of `domains.md` declares `Float "^Float" Float` with hook `FLOAT.pow`. [Declaration](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1563)

| Expression | LLVM power | LLVM scaled | krust |
|---|---|---|---|
| 2.0 ^Float 3.0 | [8](evidence-order7-cases.llvm.out#L75) | [8000000](evidence-order7-cases.llvm.out#L79) | [unsupported](evidence-order7-cases.krust.err#L110) |
| 3.0 ^Float 2.0 | [9](evidence-order7-cases.llvm.out#L83) | [9000000](evidence-order7-cases.llvm.out#L87) | [unsupported](evidence-order7-cases.krust.err#L122) |
| 2.0 ^Float 0.5 | [1.4142135623730951](evidence-order7-cases.llvm.out#L91) | [1414214](evidence-order7-cases.llvm.out#L95) | [unsupported](evidence-order7-cases.krust.err#L134) |

LLVM takes the left operand as the base. Swapping 2 and 3 changes 8 to 9, and the exponent 0.5 gives the binary64 approximation to √2. The hook calls `mpfr_pow(result->f, a->f, b->f, MPFR_RNDN)`. [LLVM runtime line 429](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L426-L432)

**krust** reported an unsupported hook in all 18 angle runs and all six power runs (exit 1), leaving both operand orders undetermined on this backend. [FLOAT.atan2](evidence-order7-cases.krust.err#L2) · [FLOAT.pow](evidence-order7-cases.krust.err#L110)

**Haskell** was skipped for both operations. The pinned `kore-exec` evaluator registry has no FLOAT entry, consistent with PROBE5's missing-hook diagnostics. [Evaluator registry](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin.hs#L91-L104) · [PROBE5 Haskell stderr](evidence-float5-cases.haskell.err#L7)

**Reproduction.** From the repository root, choose a fresh scratch directory under the worktree.
Each stdout label gives the program and exit status for one run. Set `program` to the expression in that label and repeat the two run commands. [Definition](evidence-order7-cases.k) · [LLVM stdout](evidence-order7-cases.llvm.out) · [LLVM stderr](evidence-order7-cases.llvm.err) · [krust stdout](evidence-order7-cases.krust.out) · [krust stderr](evidence-order7-cases.krust.err)

```bash
target=$(mktemp -d "$PWD/.probe7.XXXXXX")
export PATH="$PWD/k/result/bin:$PATH"
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
fixture="$PWD/crates/k-rust/tests/fixtures/reference/hooks/evidence-order7-cases.k"
main=EVIDENCE-ORDER7-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
guard=(systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0)
require_memory() { free -g | awk '{print} /^Mem:/ {enough = ($NF >= 20)} END {exit !enough}'; }
require_memory || exit 1
CARGO_TARGET_DIR="$target/target" RUSTC_WRAPPER= with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
cd "$target"
require_memory || exit 1
"${guard[@]}" kompile "$fixture" --backend llvm "${modules[@]}" -o llvm
krust="$target/target/debug/krust"
"$krust" kcompile "$fixture" "${modules[@]}" -o krust
printf '%s\n' "$program" > INPUT
"${guard[@]}" krun --temp-dir . --no-exc-wrap --color off -d llvm INPUT
KRUST_READING_MODE=default "${guard[@]}" "$krust" krun --definition krust --sort Pgm --expression "$program"
```

## PROBE8 · Does a backend refute X = s(X) at a free constructor?

**Haskell refutes the cycle. krust refutes it during rule unification and retains it in a claim's path condition.**
The definition uses t710's two constructor productions, `z` and `s(T)`, and a single rule, `check(X, X) => found`.
The operation `hold` has no rule, so a claim from `hold(Y)` to `found` isolates whether its guard leaves any initial states.
In t710's *one-step* reading, a model can contain a fixed point of `s`. In its *generated* reading, every element is a finite constructor term and the equation has no solution. [Definition](evidence-occurs8-cases.k) · [t710 readings](../../../../../../krs/semantics/kore/texts/t710-ctor-terms-finite/entry.toml)

Each claim below has target `found` and symbolic `Y:T`.
The two provers report reachability. The two RPC columns report `execute` on the `check` states and `simplify` on the guarded `hold` states, using the left-hand side emitted by reference `kprove`.

| Claim input | Haskell `kprove` (default `kore-exec`) | `kore-rpc-booster` (default proxy) | Same server, `booster-only=true` | krust `kprove` (default reading) |
|---|---|---|---|---|
| [`check(Y, s(Y))`](evidence-occurs8-cases-cycle.k) | [Failed, entire input stuck](evidence-occurs8-cases.haskell.out#L1) | [Stuck at depth 0, no condition](evidence-occurs8-cases.booster.out#L1) | [Aborted at depth 0, uncertain match on `Y = s(Y)`](evidence-occurs8-cases.booster.err#L71) | [Disproved, certified stuck at depth 0, no condition](evidence-occurs8-cases.krust.out#L1) |
| [`hold(Y)` if `Y ==K s(Y)`](evidence-occurs8-cases-requires.k) | [Vacuous `#Top` during initialization](evidence-occurs8-cases.haskell.err#L7) | [`Bottom`](evidence-occurs8-cases.booster.out#L4) | [Kept `hold(Y)` and `true = (Y ==K s(Y))`](evidence-occurs8-cases.booster.out#L19) | [Failed, stuck with `\equals(Y, s(Y))`](evidence-occurs8-cases.krust.out#L10) |
| [`check(Y, z)`](evidence-occurs8-cases-control.k) | [Failed only on `Y ≠ z`](evidence-occurs8-cases.haskell.out#L7) | [Two branches, `found` on `Y = z` and the original input on `Y ≠ z`](evidence-occurs8-cases.booster.out#L7) | [Aborted, uncertain match on `Y = z`](evidence-occurs8-cases.booster.err#L85) | [Failed only on `Y ≠ z`](evidence-occurs8-cases.krust.out#L20) |
| [`check(Y, z)` if `Y ==K z`](evidence-occurs8-cases-enabled.k) | [Proved](evidence-occurs8-cases.haskell.out#L17) | [Reached `found` in one step](evidence-occurs8-cases.booster.out#L10) | [Reached `found` in one step](evidence-occurs8-cases.booster.out#L25) | [Proven in two states](evidence-occurs8-cases.krust.out#L32) |
| [`hold(Y)` if `Y ==K z`](evidence-occurs8-cases-inhabited.k) | [Failed at `hold(z)`](evidence-occurs8-cases.haskell.out#L19) | [`hold(z)`, `Y = z`](evidence-occurs8-cases.booster.out#L13) | [`hold(z)`, `Y = z`](evidence-occurs8-cases.booster.out#L28) | [Failed at `hold(z)`, `Y = z`](evidence-occurs8-cases.krust.out#L34) |

**Haskell.** K 7.1.337 defaults to `kore-exec` 0.1.155. Its one-step search for `found` returns `\bottom` from the cyclic input and a solution from the cycle-free input (the printed equality just carries the generated counter through the match).
Both the rule and guard exhibit the *generated* reading's refutation. [Default command, HaskellKRunOptions.java:20](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/haskell-backend/src/main/java/org/kframework/backend/haskell/HaskellKRunOptions.java#L20) · [Search results](evidence-occurs8-cases.haskell.out#L23)

At the pinned Haskell revision, `nonSimplifiableAbove` carries variable dependencies through a constructor-like symbol. On an element-variable cycle, `normalize` takes the `mixedCtorCycle` branch, whose definition is `mixedCtorCycle _ = empty`.
The unifier `unifyTerms'` checks `normalize finalBindings` and drops the solution in the `Nothing -> empty` branch. [SubstitutionNormalization.hs:268–276](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/SubstitutionNormalization.hs#L268-L276) · [SubstitutionNormalization.hs:66–100](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/SubstitutionNormalization.hs#L66-L100) · [NewUnifier.hs:412–421](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/NewUnifier.hs#L412-L421)

**Booster.** The default proxy exhibits *generated* on both probes. Its log shows the cyclic match abort, `kore-execute-fallback`, and the Kore simplifier changing the guarded state to bottom.
Booster alone leaves the equation open, consistent with *one-step*. Its abort on the solvable control shows that an uncertain match alone settles neither reading.
For a repeated rule variable, `bindVariable` records `addIndeterminate oldTerm term` when the two symbolic bindings may still agree. [Fallback and guard simplification](evidence-occurs8-cases.booster.err#L8) · [Match.hs:789–810](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/booster/library/Booster/Pattern/Match.hs#L789-L810)

**krust.** At `7edd77f50f` (0.8.0), rule unification exhibits *generated*. The guard stays open even with `--allow-vacuous`, so there is no single reading across the two probes.
In `bind`, a successful `rigid_occurrence` check returns `UnificationFailure::VariableRecursion(cycle)`. In substitution extraction, an equation removed from a cyclic set of bindings stays in the remaining constraints. [Vacuity flag rerun](evidence-occurs8-cases.krust.out#L44) · [unification.rs:451–464](../../../../../k-rust-backend/src/unification.rs#L451-L464) · [head.rs:1072–1076](../../../../../k-rust-backend/src/term/head.rs#L1072-L1076) · [substitution.rs:245–283](../../../../../k-rust-backend/src/substitution.rs#L245-L283)

**LLVM.** Its concrete executor cannot pose this symbolic equation. Every ground term it builds is finite, which gives no evidence for either t710 reading.

**Reproduction.** Run from the repository root in Bash. Exit 1 is an expected proof result for the failed claims.
The capture labels give exit codes. Stderr uses fixture basenames and omits the Haskell log timestamps and temporary diff paths and dates. [Haskell stderr](evidence-occurs8-cases.haskell.err) · [krust stderr](evidence-occurs8-cases.krust.err) · [Booster server and client stderr](evidence-occurs8-cases.booster.err)

```bash
target=$(mktemp -d "$PWD/.probe8.XXXXXX")
export PATH="$PWD/k/result/bin:$PATH" KRUST_READING_MODE=default
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
fixture="$PWD/crates/k-rust/tests/fixtures/reference/hooks/evidence-occurs8-cases"
main=EVIDENCE-OCCURS8-CASES
guarded() {
  free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok = ($NF >= 20)} END {exit !ok}' || return 97
  systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 timeout -k 3s 590s "$@"
}
guarded env CARGO_TARGET_DIR="$target/target" RUSTC_WRAPPER= with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked || exit 1
cd "$target" || exit 1
guarded kompile "$fixture.k" --backend haskell --main-module "$main" --syntax-module "$main-SYNTAX" -o haskell || exit 1
for id in cycle requires control enabled inhabited; do
  mkdir "$id"
  guarded kprove "$fixture-$id.k" --definition haskell --spec-module "$main-${id^^}" --debug-warnings --temp-dir "$id" --color off --no-exc-wrap
  guarded target/debug/krust kprove "$fixture-$id.k" --definition-module "$main" --main-module "$main-${id^^}"
  # Extract the first operand of the compiled reachability implication.
  awk '/^  claim\{\}/ {lhs=1; next} lhs && sub(/, weakAlwaysFinally.*/, "") {print; exit} lhs {print}' "$id"/.kprove*/spec.kore > "$id/lhs.kore"
  kore-parser haskell/definition.kore --module "$main" --pattern "$id/lhs.kore" --print-pattern-json > "$id/lhs.json" || exit 1
done
guarded target/debug/krust kprove "$fixture-requires.k" --definition-module "$main" --main-module "$main-REQUIRES" --allow-vacuous
cat > found.kore <<'KORE'
\and{SortGeneratedTopCell{}}(
  Lbl'-LT-'generatedTop'-GT-'{}(
    Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortPgm{},SortKItem{}}(Lblfound{}()),dotk{}())),
    Lbl'-LT-'generatedCounter'-GT-'{}(Count:SortInt{})),
  \top{SortGeneratedTopCell{}}())
KORE
for id in cycle control; do
  guarded kore-exec haskell/definition.kore --module "$main" --pattern "$id/lhs.kore" --search found.kore --searchType ONE
done
```

For RPC, start the server from the same scratch directory on an unused port. Run the client commands there in a second shell with the reference binaries on `PATH`.
Each client exits 0 when it receives a response, including a response with reason `aborted`.

```bash
guarded kore-rpc-booster haskell/definition.kore --module "$main" --server-port 49186 --log-level KoreCalls --log-level Rewrite --log-format oneline
```

```bash
for id in cycle requires control enabled inhabited; do
  method=execute
  case $id in requires|inhabited) method=simplify;; esac
  kore-rpc-client -l Error -p 49186 "$method" "$id/lhs.json"
  kore-rpc-client -l Error -p 49186 "$method" "$id/lhs.json" -O booster-only=true
done
```

## PROBE9 · Does a backend refute X = c(inj(X)) through an injection?

**Haskell and the default Booster proxy refute the injected cycle. Booster alone leaves the equation open. krust refutes it during rule unification and retains it in a claim guard.**

Here `T` is a subsort of `U`, `z : T`, and `s : U → T`.
The repeated-variable rule `check(X, X) => found` must solve `Y = s(inj(Y))` on the cyclic input.
The compiled claim contains `Lblcheck{}(VarY:SortT{},Lbls{}(inj{SortT{}, SortU{}}(VarY:SortT{})))`.
The control replaces only the inner `Y` with `z`, so both inputs exercise the same constructor and injection. [Definition](evidence-occurs9-cases.k) · [Compiled cyclic claim LHS](evidence-occurs9-cases.kore) · [Cycle claim](evidence-occurs9-cases-cycle.k) · [Control claim](evidence-occurs9-cases-control.k)

The table uses K surface notation, where `s(Y)` and `s(z)` include the injection into `U`.
Each claim has target `found`. Since `hold` has no rewrite rule, its guarded claim tests whether the guard leaves an initial state. The RPC runs use the same compiled claim inputs. [Guarded claim](evidence-occurs9-cases-requires.k)

| Backend | `check(Y, s(Y))` | `hold(Y)` requires `Y ==K s(Y)` | Cycle-free `check(Y, s(z))` |
|---|---|---|---|
| Haskell `kprove`, default `kore-exec` | [Failed, entire input stuck](evidence-occurs9-cases.haskell.out#L1). One-step search for `found` returned [`⊥`](evidence-occurs9-cases.haskell.out#L23). | [Vacuously proved at initialization](evidence-occurs9-cases.haskell.err#L7), [`#Top`](evidence-occurs9-cases.haskell.out#L5). | [Failed only on `Y ≠ s(z)`](evidence-occurs9-cases.haskell.out#L7). [Search found a successor](evidence-occurs9-cases.haskell.out#L25). |
| Default `kore-rpc-booster` proxy | [Fell back to Kore](evidence-occurs9-cases.booster.err#L8) and returned [`stuck` at depth 0, no condition](evidence-occurs9-cases.booster.out#L1). | [Simplified to `Bottom`](evidence-occurs9-cases.booster.out#L4). | [Branched to `found` on `Y = s(z)` and to the original input on `Y ≠ s(z)`](evidence-occurs9-cases.booster.out#L7). |
| Same server, `booster-only=true` | [Aborted at depth 0](evidence-occurs9-cases.booster.out#L16). The matcher [left the injected equation undecided](evidence-occurs9-cases.booster.err#L78). | [Retained `hold(Y)` with `true = (Y ==K s(Y))`](evidence-occurs9-cases.booster.out#L19). | [Aborted on the solvable match too](evidence-occurs9-cases.booster.err#L92). |
| krust `kprove`, default reading | [Disproved, certified stuck at depth 0, no condition](evidence-occurs9-cases.krust.out#L1). | [Failed with `\equals(Y, s(inj(Y)))` in the remainder](evidence-occurs9-cases.krust.out#L15), including [with `--allow-vacuous`](evidence-occurs9-cases.krust.out#L64). | [Failed only on `Y ≠ s(z)`](evidence-occurs9-cases.krust.out#L28). |

With `Y ==K s(z)` supplied, both provers proved the `check` claim and both RPC modes reached `found` in one step. [Claim](evidence-occurs9-cases-enabled.k) · [Haskell](evidence-occurs9-cases.haskell.out#L17) · [Default proxy](evidence-occurs9-cases.booster.out#L10) · [Booster only](evidence-occurs9-cases.booster.out#L25) · [krust](evidence-occurs9-cases.krust.out#L47)
The same guard on `hold(Y)` left the inhabited state `hold(s(z))` in all four runs, distinguishing a satisfiable guard from vacuity. [Claim](evidence-occurs9-cases-inhabited.k) · [Haskell](evidence-occurs9-cases.haskell.out#L19) · [Default proxy](evidence-occurs9-cases.booster.out#L13) · [Booster only](evidence-occurs9-cases.booster.out#L28) · [krust](evidence-occurs9-cases.krust.out#L49)

**Haskell.** The injection carries the dependency on `Y` through the cycle test. In `nonSimplifiableAbove`, line 275 explicitly says `InjF _ -> dependencies`, alongside the constructor-like symbol case at lines 272–274.
The resulting element-variable cycle reaches `mixedCtorCycle _ = empty`. `unifyTerms'` drops the solution when `normalize finalBindings` returns `Nothing`. [SubstitutionNormalization.hs:268–276](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/SubstitutionNormalization.hs#L268-L276) · [SubstitutionNormalization.hs:66–100](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/SubstitutionNormalization.hs#L66-L100) · [NewUnifier.hs:418–421](https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Unification/NewUnifier.hs#L418-L421)

**krust.** In `rigid_occurrence`, both a free constructor and an injection enter `occurs_rigidly`.
The walk descends into `s`'s argument and through the injection with `TermKind::Injection { term, .. } => occurs_rigidly(variable, term)`.
Finding `Y` here makes `bind` return `UnificationFailure::VariableRecursion(cycle)`. [head.rs:1072–1076](../../../../../k-rust-backend/src/term/head.rs#L1072-L1076) · [head.rs:1103–1110](../../../../../k-rust-backend/src/term/head.rs#L1103-L1110) · [unification.rs:460–461](../../../../../k-rust-backend/src/unification.rs#L460-L461)

The injection puts this equation outside both t710 readings under paragraph (7). The refutations and the retained guards describe these implementations. [t710 scope](../../../../../../krs/semantics/kore/texts/t710-ctor-terms-finite/entry.toml#L28)

**Reproduction.** Use the PROBE8 commands above with `fixture="$PWD/crates/k-rust/tests/fixtures/reference/hooks/evidence-occurs9-cases"`, `main=EVIDENCE-OCCURS9-CASES`, and a fresh `.probe9.XXXXXX` scratch directory.
Run each command with the same memory check and scope (at least 20 GiB available, 16 GiB limit, zero swap, 590-second timeout with a 3-second kill grace).
The reference is K 7.1.337 with Haskell backend 0.1.155. The krust build is 0.8.0 at `7afd43245d`. For the RPC captures, add `--pretty-print with-injections` to the server command and use a fresh server for each request on an unused port.
The checked-in KORE is the extracted `cycle/lhs.kore`. Stderr uses fixture basenames and omits Haskell log timestamps and temporary diff paths and dates. [Haskell stderr](evidence-occurs9-cases.haskell.err) · [Booster server and client stderr](evidence-occurs9-cases.booster.err) · [krust stderr](evidence-occurs9-cases.krust.err)

## PROBE10 · BYTES MInt signedness and encode/decode at ill-formed input

K 7.1.337 (`4a46d12314`) used LLVM 0.1.140 and Haskell 0.1.155 (default `kore-exec`).
krust 0.8.0 used default reading mode at `18a7a8ed0c`.
Case numbers identify independent programs in the [LLVM stdout](evidence-bytes10-cases.llvm.out), [Haskell stdout](evidence-bytes10-cases.haskell.out) and [krust stdout](evidence-bytes10-cases.krust.out).

### t538 · BYTES MInt signedness

`H = 9223372036854775808p64` represents either 2⁶³ or −2⁶³.
The 64-bit cases distinguish the conversions by the failing bound, the reported number and the path through the evaluator.
A 64-bit high-bit index cannot be in range in these buffers under either reading.
Cases 27–37 use the entry's 8-bit witnesses, including `b200 = Int2Bytes(200,0,BE)`, where only the unsigned reading would succeed at index 150.
The declarations are at `domains.md` lines 2109, 2119, 2133, 2153 and 2185–2186. [Catalogue entry][p10-t538] · [Declarations][p10-mdecl] · [64-bit fixture](evidence-bytes10-cases.mint.k) · [8-bit fixture](evidence-bytes10-cases.mint8.k)

| Hook | High-bit test, width 64 | LLVM diagnostic or value | LLVM control, MInt / Int | Haskell MInt | krust MInt |
|---|---|---|---|---|---|
| `getMInt` | `b"abc"[H]` | Abort, offset 2⁶³, length 3 | `98p64` / `98` | Missing hook | Unsupported |
| `updateMInt` | Index H, then byte H at index 1 | Abort, reports `off=3, len=9223372036854775808`, then invalid byte 2⁶³ | Both `b"aZc"` | Missing hook | Unsupported |
| `substrMInt` | Bounds (H,2), then (0,H) | Abort, start greater than end, then end greater than length 3 | Both `b"ab"` | Missing hook | Unsupported |
| `replaceAtMInt` | Replace one byte at H | Abort, start 2⁶³, destination length 3, source length 1 | Both `b"aZc"` | Missing hook | Unsupported |
| `padLeftMInt` | (length,byte) = (H,256), then (4,H) | Abort on byte 256, then on byte 2⁶³ | Both `b"ZZab"` | Missing hook | Unsupported |
| `padRightMInt` | Same length and byte probes | Abort on byte 256, then on byte 2⁶³ | Both `b"abZZ"` | Missing hook | Unsupported |

**LLVM takes unsigned arguments at width 64.** In `runtime/strings/bytes.cpp` the arguments are `uint64_t`. The bounds are `off >= len(b)` at get/update, `end < start` and `end > input_len` at substr, and `start + len(b2) > len(b)` at replaceAt.
Both pads pass the early length check and report invalid byte 256 when the requested length is H. This observes the length comparison without allocating 2⁶³ bytes.
`CreateTerm.cpp` selects widths 64 and 256 for these hooks. The 8-bit definition failed during LLVM code generation with `BYTES.getMInt: unsupported size 8`.
[Get/update][p10-get] · [Substring][p10-sub] · [Replace][p10-repl] · [Pad right][p10-right] · [Pad left][p10-left] · [Width dispatch][p10-dispatch] · [Diagnostics](evidence-bytes10-cases.llvm.err)

**LLVM update diagnostic defect.** At the same out-of-range index, get reports the offset and length correctly (13), while update swaps them (14). The caller passes `buffer_overflow_update(off, len(b))` to a helper declared `(uint64_t len, uint64_t off)`. [Call][p10-get] · [Formatter][p10-swap]

**LLVM padding defect.** With byte H and requested length 2, both pads returned `b"ab"` (23, 25). With the same byte and length 4 both aborted (20, 22).
Both readings exclude that byte. The early `return b;` precedes the byte check. The equivalent Int calls at length 2 also returned `b"ab"` (24, 26). [Pad right][p10-right] · [Pad left][p10-left]

**Haskell takes neither reading.** At widths 8 and 64 each MInt hook stopped `kore-exec` with `Error: missing hook`. The six low-bit Int controls returned the values in the control column.
`InternalBytes.hs` registers the six Int evaluators and ends with `otherwise = Nothing`. [Evaluator registry][p10-hreg] · [Diagnostics](evidence-bytes10-cases.haskell.err)

**krust takes neither reading.** All six low-bit Int controls evaluated. The MInt calls at both widths stopped with exit 1, naming the unsupported hook. All six MInt names are in `NOT_EVALUATED`. [Registry][p10-rreg] · [Diagnostics](evidence-bytes10-cases.krust.err)

### t541 · decodeBytes on ill-formed whole code units

Each space-separated pair below is one hex byte. The observer reports `lengthString(S)` and `ordChar(substrString(S,I,I+1))` for every position.
Cases 53–57 encode U+FFFD followed by U+0041 as valid input in each encoding. Both evaluating backends returned exactly length 2, code points [65533, 65].
On malformed input, bottom means there is no output string, including when well-formed ASCII follows the malformed prefix. [Entry and maximal-subpart expectations][p10-t541] · [Observer](evidence-bytes10-cases.string.k)

| Encoding | Malformed inputs (one case per comma) | LLVM | Haskell | krust default |
|---|---|---|---|---|
| UTF-8 | `FF`, `C3`, `E2 82`, `C2 41 42`, `E1 80 41`, `F0 80 80 41` | Unsupported | Bottom ×6 | Bottom ×6 |
| UTF-16LE | `00 D8 41 00` | Unsupported | Bottom | Bottom |
| UTF-16BE | `D8 00 00 41` | Unsupported | Bottom | Bottom |
| UTF-32LE | `00 00 11 00` | Unsupported | Bottom | Bottom |
| UTF-32BE | `00 11 00 00` | Unsupported | Bottom | Bottom |

**LLVM gives no reading.** Its frontend excludes `Att.SYMBOLIC()`. The declaration lives in `BYTES-STRING-ENCODE [symbolic]`. Kompile stopped at `Could not find any suitable productions for label decodeBytes`. [Module][p10-codecs] · [Exclusion][p10-excl] · [Compiler diagnostics](evidence-bytes10-cases.llvm.err)

**Haskell takes no-value.** All ten calls evaluated to `#Bottom` (exit 0). Each `Text.decodeUtf*` runs under `tryDecode`, with `Left _ -> Pattern.bottomOf resultSort`. [InternalBytes.hs 281–293][p10-hdec] · [Cases 38–47](evidence-bytes10-cases.haskell.out#L62)

**krust takes no-value in default execution.** All ten calls returned `\bottom{SortGeneratedTopCell{}}()` (exit 0) with an `outside-domain` warning naming `decode-bytes-undecodable`.
The decoder uses `from_utf8(...).ok()`, `String::from_utf16(&units).ok()` or `char::from_u32(...)`, mapping failure to `Bottom(Undefinedness::Undescribed)`. (Since DECPART, 2026-12-05, not re-recorded here: at this partial `decodeBytes` the same failure reads the registry row `decodebytes-ill-formed-input` and a default-mode run records its `no-value`, with no `outside-domain` warning, and a strict run stops there; the files above are krust at `18a7a8ed0c`.) [Dispatch][p10-rdec] · [UTF-16][p10-r16] · [UTF-32][p10-r32] · [Cases 38–47](evidence-bytes10-cases.krust.out#L64)

### t542 · decodeBytes with a trailing partial code unit

| Encoding | Input bytes | LLVM | Haskell | krust default |
|---|---|---|---|---|
| UTF-16LE | `41`, `41 00 41` | Unsupported | Bottom for both | Bottom for both |
| UTF-16BE | `00 41 00` | Unsupported | Bottom | Bottom |
| UTF-32LE | `41 00 00 00 41` | Unsupported | Bottom | Bottom |
| UTF-32BE | `00 00 00 41 00` | Unsupported | Bottom | Bottom |

**LLVM gives no reading.** The same module exclusion prevents compilation for all four names. [Entry][p10-t542] · [Declaration][p10-codecs] · [Exclusion][p10-excl]

**Haskell takes no-value.** Even with a complete U+0041 before the trailing byte, the whole decode evaluated to `#Bottom`. All four strict decoders use the same exception-to-bottom handler. [InternalBytes.hs 283–293][p10-hdec] · [Cases 48–52](evidence-bytes10-cases.haskell.out#L82)

**krust takes no-value in default execution.** The same five programs returned bottom with the `decode-bytes-undecodable` warning. Both decoders test `if !remainder.is_empty() { return None; }` before decoding the whole units. (Since DECPART, 2026-12-05, not re-recorded here: these read the registry row `decodebytes-partial-code-unit` and a default-mode run records its `no-value`, with no warning, and a strict run stops there. Since POSTQ55, a8's ruling Q55 (a2), the entry is settled and the row gone: these give `\bottom` with no reading in both modes.) [bytes.rs 675–679][p10-r16] · [bytes.rs 700–704][p10-r32] · [Cases 48–52](evidence-bytes10-cases.krust.out#L84)

### t543 · encodeBytes on a String holding a surrogate

The entry applies only if the argument String actually contains a surrogate. Cases 58–63 observe the argument before encoding. Both reference runners reject the literal escapes for D800 and DC00 in `kore-expand-macros`. krust rejects both as `invalid String token: invalid Unicode scalar`. [Entry][p10-t543] · [t802][p10-t802] · [KOREScanner.l 147–150][p10-scanner] · [krust literal reader][p10-rlit]

| Encoding | LLVM | Haskell bytes from `chrChar(55296)` (observed U+FFFD) | krust from `chrChar(55296)` | Haskell and krust encoding of `"A"` |
|---|---|---|---|---|
| UTF-8 | Unsupported | `EF BF BD` | Unevaluated | `41` |
| UTF-16LE | Unsupported | `FD FF` | Unevaluated | `41 00` |
| UTF-16BE | Unsupported | `FF FD` | Unevaluated | `00 41` |
| UTF-32LE | Unsupported | `FD FF 00 00` | Unevaluated | `41 00 00 00` |
| UTF-32BE | Unsupported | `00 00 FF FD` | Unevaluated | `00 00 00 41` |

**LLVM gives no reading.** Kompile could not find the `encodeBytes` production. The independent constructor probe aborted with `[hook_STRING_chr]: Ord must be <= 255: 55296` (likewise 56320). [Codec declaration][p10-codecs] · [LLVM exclusion][p10-excl] · [strings.cpp 79–83][p10-lchr] · [Diagnostics](evidence-bytes10-cases.llvm.err)

**Haskell gives no reading on a surrogate String.** `Text.singleton (chr $ fromIntegral _n)` yielded length 1, ordinal 65533 for both D800 and DC00. Each encoder evaluated on that replacement character. Case 79 also returned `41 00 FD FF` for `"A" +String chrChar(56320)` in UTF-16LE. [Character constructor][p10-hchr] · [Encoding dispatch][p10-henc] · [Argument and bytes](evidence-bytes10-cases.haskell.out#L122)

**krust gives no reading on a surrogate String.** `char::from_u32` takes the `Unsupported(Unspecified)` branch at both surrogates. Each `encChr` run retained `encodeBytes(E,chrChar(55296))` and its definedness condition, with exit 0. The literal runs exited 1 before encoding. [Constructor][p10-rchr] · [Encoder][p10-renc] · [Residual application](evidence-bytes10-cases.krust.out#L269)

**Reproduction.** From the repository root, use a fresh scratch directory and select a case from the stdout labels.
The labels give the fixture (`mint`, `mint8`, `codec` or `string`), input and process exit status.
The two failed LLVM compilations have their own labels. [MInt 64](evidence-bytes10-cases.mint.k) · [MInt 8](evidence-bytes10-cases.mint8.k) · [Codecs](evidence-bytes10-cases.codec.k) · [String observer](evidence-bytes10-cases.string.k)
Stderr omits the memory preflight and normalizes local paths, process IDs and Haskell log timestamps. [LLVM stderr](evidence-bytes10-cases.llvm.err) · [Haskell stderr](evidence-bytes10-cases.haskell.err) · [krust stderr](evidence-bytes10-cases.krust.err)

```bash
root=$PWD
scratch=$(mktemp -d "$root/.probe10.XXXXXX")
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-bytes10-cases"
export PATH="$root/k/result/bin:$PATH"
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export KRUST_READING_MODE=default
guarded() (
  free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok = ($NF >= 20)} END {exit !ok}' || exit 125
  ulimit -c 0
  echo 0 > /proc/self/coredump_filter
  exec systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 timeout -k 3s 590s "$@"
)
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4 RUSTC_WRAPPER=
guarded with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
krust="$CARGO_TARGET_DIR/debug/krust"
cd "$scratch"
part=mint
program='getM(b"abc",1p64)'
main=BYTES10-${part^^}
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
printf '%s\n' "$program" > INPUT
for backend in llvm haskell; do
  guarded kompile "$fixture.$part.k" --backend "$backend" "${modules[@]}" -o "$part-$backend" &&
    guarded krun --temp-dir . --no-exc-wrap --color off -d "$part-$backend" INPUT
done
guarded "$krust" kcompile "$fixture.$part.k" "${modules[@]}" -o "$part-krust" &&
  guarded "$krust" krun --definition "$part-krust" --sort Pgm --expression "$program"
```

[p10-t538]: ../../../../../../krs/semantics/kore/texts/t538-bytes-mint-signedness/entry.toml
[p10-t541]: ../../../../../../krs/semantics/kore/texts/t541-decodebytes-ill-formed/entry.toml
[p10-t542]: ../../../../../../krs/semantics/kore/texts/t542-decodebytes-partial-code-unit/entry.toml
[p10-t543]: ../../../../../../krs/semantics/kore/texts/t543-encodebytes-surrogate/entry.toml
[p10-t802]: ../../../../../../krs/semantics/kore/texts/t802-string-surrogate-characters/entry.toml
[p10-mdecl]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L2101-L2186
[p10-codecs]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L2007-L2017
[p10-excl]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/llvm-backend/src/main/java/org/kframework/backend/llvm/LLVMBackend.java#L259-L262
[p10-dispatch]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/codegen/CreateTerm.cpp#L523-L796
[p10-get]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L228-L245
[p10-sub]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L202-L209
[p10-repl]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L263-L270
[p10-left]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L354-L361
[p10-right]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L323-L329
[p10-swap]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L78-L81
[p10-lchr]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L79-L88
[p10-hreg]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/InternalBytes.hs#L545-L562
[p10-hdec]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/InternalBytes.hs#L281-L293
[p10-henc]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/InternalBytes.hs#L303-L311
[p10-hchr]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L379-L387
[p10-rreg]: ../../../../../k-rust-backend/src/builtin/evaluated.rs#L31-L40
[p10-rdec]: ../../../../../k-rust-backend/src/builtin/bytes.rs#L94-L120
[p10-r16]: ../../../../../k-rust-backend/src/builtin/bytes.rs#L675-L688
[p10-r32]: ../../../../../k-rust-backend/src/builtin/bytes.rs#L700-L714
[p10-rchr]: ../../../../../k-rust-backend/src/builtin/string.rs#L693-L708
[p10-renc]: ../../../../../k-rust-backend/src/builtin/bytes.rs#L122-L137
[p10-rlit]: ../../../../../k-rust-domain/src/string.rs#L214-L233
[p10-scanner]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/parser/KOREScanner.l#L147-L150

## PROBE11 · STRING characters above 255

**LLVM observed two positions in `"Ā"`, with ordinals 196 and 128, and rejected the whole string at `ordChar`'s length-one check.**
Its largest single-position ordinal was 255, also the largest argument accepted by `chrChar` in these runs.
The bound seen in PROBE10 cases 62–63 agrees with LLVM's byte representation and its ordinal hook. [LLVM output](evidence-str11-cases.llvm.out) · [LLVM diagnostics](evidence-str11-cases.llvm.err) · [PROBE10 diagnostics](evidence-bytes10-cases.llvm.err)

K 7.1.337 (`4a46d12314`) ran LLVM 0.1.140 and Haskell 0.1.155 (default `kore-exec`). krust 0.8.0 ran at `8931ea9e62` in default reading mode.
Each case is an independent program. For a String result `S`, the fixture returns `S`, `lengthString(S)` and the PROBE10 list of `ordChar(substrString(S,I,I+1))` at every position.
The tables give **length [ordinals]** for String results and the value itself for Int and Bytes results. Exit codes are 0 unless shown. [Fixture](evidence-str11-cases.k) · [PROBE10 observer](evidence-bytes10-cases.string.k) · [LLVM stdout](evidence-str11-cases.llvm.out) · [Haskell stdout](evidence-str11-cases.haskell.out) · [krust stdout](evidence-str11-cases.krust.out)

### What does each literal contain?

| Cases | K source spelling | LLVM | Haskell | krust |
|---|---|---|---|---|
| 1, 2 | `"\u0100"`, `"Ā"` | 2 [196, 128] | 2 [196, 128] | 1 [256] |
| 3 | `"\u00FF"` | 2 [195, 191] | 2 [195, 191] | 1 [255] |
| 4, 22 | `"ÿ"`, `"\xFF"` | 1 [255] | 1 [255] | 1 [255] |
| 5, 6 | `"\u4E2D"`, `"中"` | 3 [228, 184, 173] | 3 [228, 184, 173] | 1 [20013] |
| 7, 8 | `"\U0001F600"`, `"😀"` | 4 [240, 159, 152, 128] | 4 [240, 159, 152, 128] | 1 [128512] |

Both reference runners use the K frontend's String token conversion. It preserves ASCII in an existing escape and writes a verbatim `ÿ` as `\xff`.
Default `krun` expands macros before invoking the backend. The LLVM scanner appends one byte for `\x` and UTF-8 bytes for `\u` and `\U`.
The KORE printer writes nonprintable bytes as separate hex escapes. The Haskell lexer reads each hex escape as a character.
This gives two positions for the literal `"Ā"` even on the Haskell runner. [Token conversion][p11-frontend] · [Escape selection][p11-escape] · [krun][p11-driver] · [Scanner][p11-scanner] · [Printer][p11-printer] · [Haskell lexer][p11-lexer]

### What does ordChar return on the whole literal?

| Case | Operation | LLVM | Haskell | krust |
|---|---|---|---|---|
| 9 | `ordChar("Ā")` | Length-one check aborted (255) | `#Bottom` | 256 |
| 10 | `ordChar("\U0001F600")` | Length-one check aborted (255) | `#Bottom` | 128512 |

### Which arguments to chrChar produce a single character?

| Case | Argument | LLVM | Haskell | krust |
|---|---:|---|---|---|
| 11 | 255 | 1 [255] | 1 [255] | 1 [255] |
| 12 | 256 | Aborted (255) | 1 [256] | 1 [256] |
| 13 | 19968 | Aborted (255) | 1 [19968] | 1 [19968] |
| 14 | 128512 | Aborted (255) | 1 [128512] | 1 [128512] |
| 15 | 1114111 | Aborted (255) | 1 [1114111] | 1 [1114111] |
| 16 | 1114112 | Aborted (255) | `chr` out of range (1) | Bottom |

LLVM reported `[hook_STRING_chr]: Ord must be <= 255` with the supplied integer in cases 12–16. Haskell reported `Prelude.chr: bad argument: 1114112` in case 16. [LLVM stderr](evidence-str11-cases.llvm.err#L15) · [Haskell stderr](evidence-str11-cases.haskell.err#L1)

**LLVM.** `SortString` and `SortBytes` both point to a block header followed by `char data[]`.
`hook_STRING_chr` checks `uord > 255` and creates a length-one token containing the byte. `hook_STRING_ord` requires `len(input) == 1` and returns `data[0]` as an unsigned char.
Concat, length and substring call their BYTES hooks. Find searches the byte buffer and returns the pointer difference. [Layout][p11-layout] · [Sort aliases][p11-types] · [chr and ord][p11-chrord] · [Concat and length][p11-length] · [Substring and find][p11-index]

**Haskell.** The pretty-printer displays `"\xc4\x80"` for both the literal (case 2) and the constructed string (case 12). Inside the evaluator, the former has two positions and the latter has one position with ordinal 256. [Literal](evidence-str11-cases.haskell.out#L5) · [Constructed string](evidence-str11-cases.haskell.out#L41)
`evalChr` applies `Text.singleton (chr $ fromIntegral _n)`. `evalOrd` applies `ord` to the head of a length-one `Text` and returns bottom at other lengths.
Length, slice and find use `Text.length`, `Text.take` / `Text.drop` and a prefix test over `Text.tails`. [chr and ord][p11-hchrord] · [Length, slice and find][p11-hindex] · [Haskell diagnostics](evidence-str11-cases.haskell.err)

**krust.** The literal reader copies verbatim characters and decodes hex escapes to scalars.
Length counts `.chars()`. The constructor checks the upper bound 0x10FFFF and uses `char::from_u32`. The ordinal hook requires exactly one Rust `char` and converts it to `u32`.
At 1114112 the constructor takes the off-range branch and the run ends with an undefined-result warning. [Literal reader][p11-rliteral] · [Length][p11-rlength] · [chr and ord][p11-rchrord] · [Off-range branch][p11-roff] · [krust diagnostics](evidence-str11-cases.krust.err)

### What survives the round trip, indexing and conversion to Bytes?

| Case | Operation | LLVM | Haskell | krust |
|---|---|---|---|---|
| 17 | `chrChar(ordChar("Ā"))` | Aborted in `ordChar` (255) | `#Bottom` | 1 [256] |
| 18 | `"Ā" +String "a"` | 3 [196, 128, 97] | 3 [196, 128, 97] | 2 [256, 97] |
| 19 | `substrString("aĀb",1,2)` | 1 [196] | 1 [196] | 1 [256] |
| 20 | `findString("aĀb","b",0)` | 3 | 3 | 2 |
| 21 | `String2Bytes("Ā")` | `C4 80` | `C4 80` | Unevaluated |

Case 21 gives bytes in hexadecimal. LLVM copies the String buffer. Haskell's `encode8Bit` converts each character below 256 to one byte, here 196 and 128.
krust checks each scalar with `u8::try_from` and leaves the application unevaluated on 256. [LLVM copy][p11-copy] · [Haskell conversion][p11-hbytes] · [8-bit encoder][p11-henc] · [krust conversion][p11-rbytes]

**Reproduction.** From the repository root, use the PROBE10 `guarded` Bash function above (including its `free -g` preflight).
Compile each definition once and run each stdout label's program separately. Stderr omits the memory preflight and normalizes local paths, process IDs and Haskell log timestamps.

```bash
root=$PWD
scratch=$(mktemp -d "$root/.probe11.XXXXXX")
export PATH="$root/k/result/bin:$PATH" KRUST_READING_MODE=default
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export K_KOMPILE="$root/k/result/bin/kompile"
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-str11-cases.k"
main=EVIDENCE-STR11-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4 RUSTC_WRAPPER=
guarded with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
krust="$CARGO_TARGET_DIR/debug/krust"
cd "$scratch"
for backend in llvm haskell; do
  guarded kompile "$fixture" --backend "$backend" "${modules[@]}" -o "string-$backend"
done
guarded "$krust" kcompile "$fixture" "${modules[@]}" -o string-krust
program='literal("\u0100")'
printf '%s\n' "$program" > INPUT
for backend in llvm haskell; do
  guarded krun --temp-dir . --no-exc-wrap --color off -d "string-$backend" INPUT
done
guarded "$krust" krun --definition string-krust --sort Pgm --expression "$program"
```

[p11-layout]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/include/runtime/types.h#L29-L33
[p11-types]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/include/runtime/types.h#L72-L76
[p11-length]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L64-L70
[p11-chrord]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L79-L99
[p11-index]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L101-L120
[p11-copy]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/bytes.cpp#L151-L164
[p11-frontend]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-frontend/src/main/java/org/kframework/backend/kore/ModuleToKORE.java#L2254-L2265
[p11-escape]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-frontend/src/main/java/org/kframework/utils/StringUtil.java#L219-L230
[p11-driver]: https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/src/main/scripts/bin/krun#L570-L578
[p11-scanner]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/parser/KOREScanner.l#L83-L86
[p11-printer]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/ast/AST.cpp#L1440-L1458
[p11-lexer]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Parser/Lexer.x#L293-L315
[p11-hchrord]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L379-L403
[p11-hindex]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L258-L302
[p11-hbytes]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/InternalBytes.hs#L242-L252
[p11-henc]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/Encoding.hs#L46-L64
[p11-rliteral]: ../../../../../k-rust-domain/src/string.rs#L118-L137
[p11-rchrord]: ../../../../../k-rust-backend/src/builtin/string.rs#L687-L725
[p11-roff]: ../../../../../k-rust-backend/src/builtin/string.rs#L668-L676
[p11-rlength]: ../../../../../k-rust-backend/src/builtin/string.rs#L263-L270
[p11-rbytes]: ../../../../../k-rust-backend/src/builtin/bytes.rs#L72-L91

## PROBE12 · Float values between MAX and the rounding midpoint

K 7.1.337 (`4a46d12314`) ran the same definition on LLVM 0.1.140 and default Haskell `kore-exec` 0.1.155. krust 0.8.0 used default reading mode at `31f15c3686`.
For each spelling in A–C the first three programs take a Float literal and the next three apply `String2Float` to the same text.
Within each triple, the programs return four comparisons, `Float2Int(X)`, and `Float2String(X)`, respectively.
The comparisons in capture order are `X ==Float maxValueFloat(P,E)`, `X <Float Infinity`, `X ==Float Infinity`, and `X >Float maxValueFloat(P,E)`, with a same-format infinity literal.
[Definition](evidence-floatband12-cases.k) · [LLVM stdout](evidence-floatband12-cases.llvm.out) · [LLVM stderr](evidence-floatband12-cases.llvm.err) · [krust stdout](evidence-floatband12-cases.krust.out) · [krust stderr](evidence-floatband12-cases.krust.err)

LLVM exited 0 with empty stderr on all 102 programs.
On Haskell, case 001 exited 1 with empty stdout and `Error: missing hook` for `FLOAT.maxValue`. Cases 002–102 were skipped.
The pinned `kore-exec` registry omits FLOAT and its string evaluator omits both Float conversions. [Haskell stdout](evidence-floatband12-cases.haskell.out) · [Haskell stderr](evidence-floatband12-cases.haskell.err) · [Evaluator registry][p12-hreg] · [String evaluator][p12-hstr]

In A and B, krust exited 0 on the literal comparisons and finite integer conversions. The four literals equal to infinity were omitted from the krust integer runs (020, 026, 050, 056).
Every literal spelling call stopped on `STRING.float2string` and every parsed program stopped on `STRING.string2float`, all with exit 1.

For binary32 and binary64, `M` is the integer value of the largest finite Float, `H` is the next power of two (2¹²⁸ or 2¹⁰²⁴), and `T = (M + H)/2`.
PROBE3 cases 503 and 524 supplied H itself through the string and literal readers.
In the value columns, `M` records flags `(true,true,false,false)` and integer M, and `H` records `(false,true,false,true)` and integer H.
`+∞` records `(false,false,true,true)`. Each row gives the literal case numbers first and the `String2Float` case numbers second.

**A · binary32.** `M = 2^128 − 2^104` and `T = 2^128 − 2^103`. Cases 019–024 and 031–036 pass the full decimal integers with `.0f`.
The first three decimals lie between M and T. The fifth lies just above T. [Exact T input](evidence-floatband12-cases.llvm.out#L73) · [Exact M input](evidence-floatband12-cases.llvm.out#L121)

| Cases (literal / parsed) | Decimal input | LLVM value, both | LLVM `Float2String`, both | krust literal |
|---|---|---|---|---|
| 001–003 / 004–006 | `3.4028235e38f` | M | `0.340282347e39f` | M |
| 007–009 / 010–012 | `3.40282347e38f` | M | `0.340282347e39f` | M |
| 013–015 / 016–018 | `3.4028235677973366e38f` | M | `0.340282347e39f` | M |
| 019–021 / 022–024 | Exact T | H | `0.340282367e39f` | +∞ |
| 025–027 / 028–030 | `3.40282357e38f` | H | `0.340282367e39f` | +∞ |
| 031–033 / 034–036 | Exact M | M | `0.340282347e39f` | M |

**B · binary64.** `M = 2^1024 − 2^971` and `T = 2^1024 − 2^970`. Cases 049–054 and 061–066 pass the full decimal integers with `.0`.
The first decimal lies below M, the second between M and T, and the fourth just above T. [Exact T input](evidence-floatband12-cases.llvm.out#L193) · [Exact M input](evidence-floatband12-cases.llvm.out#L241)

| Cases (literal / parsed) | Decimal input | LLVM value, both | LLVM `Float2String`, both | krust literal |
|---|---|---|---|---|
| 037–039 / 040–042 | `1.7976931348623157e308` | M | `0.17976931348623157e309` | M |
| 043–045 / 046–048 | `1.7976931348623158e308` | M | `0.17976931348623157e309` | M |
| 049–051 / 052–054 | Exact T | H | `0.17976931348623159e309` | +∞ |
| 055–057 / 058–060 | `1.797693134862315808e308` | H | `0.17976931348623159e309` | +∞ |
| 061–063 / 064–066 | Exact M | M | `0.17976931348623157e309` | M |

**C · p2x1.** The input grid uses 1, spacing 0.5 and midpoint 1.25. The comparisons use the bound returned by `maxValueFloat(2,1)`, which LLVM spells `0.20e1p2x1` in case 101.
All ten LLVM comparisons returned `(false,true,false,false)`. Cases 085–090 show the separate string and integer results for 1.3. LLVM's `FLOAT.float2int` calls `mpfr_get_z` with `MPFR_RNDN`. [Comparisons and conversions](evidence-floatband12-cases.llvm.out#L265) · [Integer conversion](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L105-L113)

| Cases (literal / parsed) | Decimal input | LLVM `Float2Int`, both | LLVM `Float2String`, both |
|---|---|---|---|
| 067–069 / 070–072 | `1.2p2x1` | 1 | `0.10e1p2x1` |
| 073–075 / 076–078 | `1.24p2x1` | 1 | `0.10e1p2x1` |
| 079–081 / 082–084 | `1.25p2x1` | 1 | `0.10e1p2x1` |
| 085–087 / 088–090 | `1.3p2x1` | 2 | `0.15e1p2x1` |
| 091–093 / 094–096 | `1.0p2x1` | 1 | `0.10e1p2x1` |

krust exited 1 on all 30 programs in C. Each literal program refused the input Float because its exponent width was 1.
In the parsed triples, the comparison refused the `Infinityp2x1` operand at input and the integer and spelling calls stopped on `STRING.string2float`. [krust diagnostics](evidence-floatband12-cases.krust.err)

**D · Spelling the computed maximum.** Each pair first calls `Float2String(M)` and then tests `String2Float(Float2String(M)) ==Float M`, with `M = maxValueFloat(P,E)`.

| Cases (spell / read back) | P,E | LLVM `Float2String(M)` | LLVM `==Float` | krust, both (exit 1) |
|---|---|---|---|---|
| 097 / 098 | 24,8 | `0.340282347e39f` | true | Unsupported `STRING.float2string` |
| 099 / 100 | 53,11 | `0.17976931348623157e309` | true | Unsupported `STRING.float2string` |
| 101 / 102 | 2,1 | `0.20e1p2x1` | true | Unsupported `FLOAT.maxValue` at p2x1 |

**Source.** LLVM's generated input parser calls `init_float` for a Float token. Both `init_float` and `hook_STRING_string2float` call `init_float2`.
It stores the suffix's exponent width in `result->exp`, initializes MPFR at the suffix's precision and calls `mpfr_set_str` in base 10 with `MPFR_RNDN`.
The static Float literal emitter also uses `mpfr_init2` and `mpfr_set_str`. Both readers leave MPFR's current exponent range in effect. [Input parser][p12-input] · [Runtime literal][p12-init] · [String hooks][p12-hooks] · [Shared reader][p12-reader] · [Static literals][p12-static]

The interpreter links MPFR 4.2.1. Its `src/set_str.c` lines 25–34 call `mpfr_strtofr` with the destination, base and rounding mode, then check that the whole string was consumed.
In `src/strtofr.c` the finite conversion calls `mpfr_check_range` on the rounded result (line 918).
LLVM's arithmetic helpers explicitly set MPFR's exponent limits on entry, check the range and subnormalize on exit, then restore the saved limits.
`FLOAT.maxValue` enters that range, sets positive infinity, takes `mpfr_nextbelow` and leaves the range. [MPFR 4.2.1 source][p12-mpfr] · [Range helpers][p12-range] · [Maximum][p12-max]

LLVM's `STRING.float2string` calls `float_to_string`. For finite values it requests base 10, digit count 0 and `MPFR_RNDN` from `mpfr_get_str`, then writes `0.`, the digits, `e`, the returned exponent and the suffix.
The suffix is `f` for binary32, empty for binary64 and `p2x1` for the measured thin format. [String hooks][p12-hooks] · [Printer][p12-print]

krust's literal reader selects binary32 or binary64 from the suffix and passes the decimal body to Rust's `parse::<f32>` or `parse::<f64>` through the return type of `parse_f32` or `parse_f64`.
A format field of 1 returns `UncomputedFormat`. The maximum hook returns `f32::MAX` or `f64::MAX` for the two native formats and declines other positive formats.
`STRING.string2float` and `STRING.float2string` are both listed in `NOT_EVALUATED`. [Literal dispatch][p12-canon] · [Format check][p12-format] · [Native parsing][p12-native] · [Maximum hook][p12-rmax] · [Hook registry][p12-reg]

**Reproduction.** Use the full program from a stdout label as `program`. Each label records the case number and process exit status.
Stderr labels appear only for nonempty diagnostics. The Haskell capture normalizes its log timestamp and temporary run paths as in PROBE10.

```bash
root=$PWD
scratch=$(mktemp -d "$root/.probe12.XXXXXX")
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-floatband12-cases.k"
main=EVIDENCE-FLOATBAND12-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
export PATH="$root/k/result/bin:$PATH" K_KOMPILE="$root/k/result/bin/kompile"
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export KRUST_READING_MODE=default CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4 RUSTC_WRAPPER=
guard=(systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0)
preflight() {
  free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok=($NF >= 20)} END {exit !ok}'
}
"${guard[@]}" with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
krust="$CARGO_TARGET_DIR/debug/krust"
cd "$scratch"
for backend in llvm haskell; do
  preflight && "${guard[@]}" kompile "$fixture" --backend "$backend" "${modules[@]}" -o "$backend" || exit 1
done
preflight && "${guard[@]}" "$krust" kcompile "$fixture" "${modules[@]}" -o krust || exit 1
program='compare(literal(3.4028235e38f),24,8,Infinityf)'
printf '%s\n' "$program" > INPUT
for backend in llvm haskell; do
  "${guard[@]}" krun --temp-dir . --no-exc-wrap --color off -d "$backend" INPUT
done
"${guard[@]}" "$krust" krun --definition krust --sort Pgm --expression "$program"
```

[p12-input]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/codegen/EmitConfigParser.cpp#L573-L584
[p12-init]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/util/ConfigurationParser.cpp#L43-L46
[p12-hooks]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L255-L264
[p12-reader]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L446-L480
[p12-static]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/codegen/CreateStaticTerm.cpp#L208-L248
[p12-mpfr]: https://www.mpfr.org/mpfr-4.2.1/mpfr-4.2.1.tar.xz
[p12-range]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L23-L52
[p12-max]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/arithmetic/float.cpp#L270-L287
[p12-print]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/numeric.cpp#L10-L54
[p12-hreg]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin.hs#L91-L104
[p12-hstr]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L423-L439
[p12-canon]: https://github.com/midnightntwrk/k-rust/blob/31f15c36864157749584061aa985ed61cb300db8/crates/k-rust-domain/src/float/canonical.rs#L99-L109
[p12-format]: https://github.com/midnightntwrk/k-rust/blob/31f15c36864157749584061aa985ed61cb300db8/crates/k-rust-domain/src/float/canonical.rs#L175-L193
[p12-native]: https://github.com/midnightntwrk/k-rust/blob/31f15c36864157749584061aa985ed61cb300db8/crates/k-rust-domain/src/float.rs#L157-L175
[p12-rmax]: https://github.com/midnightntwrk/k-rust/blob/31f15c36864157749584061aa985ed61cb300db8/crates/k-rust-backend/src/builtin/float.rs#L1030-L1046
[p12-reg]: https://github.com/midnightntwrk/k-rust/blob/31f15c36864157749584061aa985ed61cb300db8/crates/k-rust-backend/src/builtin/evaluated.rs#L86-L95

## PROBE13 · STRING above U+00FF at the KORE level

**For both K spellings of Ā, `kompile` wrote `\dv{SortString{}}("\u0100")` in `definition.kore`. Default `krun` passed `\dv{SortString{}}("\xc4\x80")` to both backends.**
Cases 001–003 use the literal as a rule result in the definition and as the argument of `lengthOf` in a program.
The definition captures contain the verbatim axiom lines selected by the binding's source spans. The `krun` captures are copies of the input files named by `--dry-run`. [K fixture](evidence-str13-cases.k) · [LLVM axioms](evidence-str13-cases.kore/definition.llvm.kore) · [Haskell axioms](evidence-str13-cases.kore/definition.haskell.kore) · [Frontend token conversion][p11-frontend] · [Escape selection][p11-escape]

| Case | K source spelling | String literal in both kompiled definitions | String literal in both default `krun` inputs | Parsed code points, definition → input |
|---|---|---|---|---|
| 001 | `"\u0100"` | `"\u0100"` | `"\xc4\x80"` | [256] → [196, 128] |
| 002 | `"Ā"` | `"\u0100"` | `"\xc4\x80"` | [256] → [196, 128] |
| 003 | `"aĀb"` | `"a\u0100b"` | `"a\xc4\x80b"` | [97, 256, 98] → [97, 196, 128, 98] |

In case 002, `kparse` and `krun --no-expand-macros --dry-run` on the LLVM definition both retained `"\u0100"`.
Default `krun` invokes `kore-expand-macros` on the assembled configuration. That tool loads the pattern and prints it even with an empty macro list. Its printer writes each nonprintable byte as a separate hex escape. [Program parser output](evidence-str13-cases.kore/002-kparse.kore) · [Before expansion](evidence-str13-cases.kore/002-before-expand.kore) · [LLVM input](evidence-str13-cases.kore/002-krun-llvm.kore) · [Haskell input](evidence-str13-cases.kore/002-krun-haskell.kore) · [Driver][p11-driver] · [Expander][p13-expand] · [Printer][p11-printer]

**Consequence for every reference run through `krun`.** Any K program run through default `krun` whose String literal holds a character above U+00FF reaches both reference backends as that character's UTF-8 bytes, one code point per byte. The bytes come from `kore-expand-macros`, not from `kompile`, which writes the literal as its code point. So a reference result at such a literal, on LLVM or Haskell, answers a different KORE text than the K program's. It is no evidence on what the K text's String holds. Measure such points on hand-written KORE, as cases 004–013 do, or with `krun --no-expand-macros` where the definition has no macros. Registry row string-code-point-above-255 cites this.

### What do the backends read from the same KORE pattern?

Cases 004–013 bypass `krun`. All three runners use the LLVM kompilation's `definition.kore` and the same ten hand-written top-cell configurations.
The binding read `"\u0100"` as [256], `"a\u0100b"` as [97, 256, 98] and the equality operand `"\xc4\x80"` as [196, 128] before execution. The KORE grammar spells non-ASCII characters with escapes. [Patterns](evidence-str13-cases.kore) · [Bun reader](evidence-str13-cases.inspect.ts) · [Binding output](evidence-str13-cases.binding.out) · [KORE string syntax][p13-syntax]

K 7.1.337 (`4a46d12314`) supplied LLVM 0.1.140 and Haskell `kore-exec` 0.1.155. krust 0.8.0 (`dedcb6d2a8`) ran `kore-exec` in default reading mode.
Within each cell, the first result is for `S = "Ā"` and the second for `S = "aĀb"`. Brackets give the slice's decimal ordinals. [LLVM stdout](evidence-str13-cases.llvm.out) · [Haskell stdout](evidence-str13-cases.haskell.out) · [krust stdout](evidence-str13-cases.krust.out)

| Cases | Operation | LLVM (bytes) | Haskell (code points) | krust (code points) |
|---|---|---|---|---|
| 004 / 009 | `lengthString(S)` | 2 / 4 | 1 / 3 | 1 / 3 |
| 005 / 010 | `ordChar(S)` | abort / abort | 256 / `⊥` | 256 / `⊥` |
| 006 / 011 | `substrString(S,1,2)` | [128] / [196] | [] / [256] | [] / [256] |
| 007 / 012 | `findString(S,"b",0)` | −1 / 3 | −1 / 2 | −1 / 2 |
| 008 / 013 | `S ==String "\xc4\x80"` | true / false | false / false | false / false |

The direct LLVM interpreter terminated with `SIGABRT` (shell status 134) at the length-one check in both ordinal cases. All other processes exited 0. In case 010 Haskell returned bottom with empty stderr and krust returned bottom with an undefined-result warning. [LLVM stderr](evidence-str13-cases.llvm.err) · [Haskell stderr](evidence-str13-cases.haskell.err) · [krust stderr](evidence-str13-cases.krust.err)

**LLVM.** The scanner appends one byte for `\xhh` and UTF-8 bytes for `\uhhhh` or `\Uhhhhhhhh`. Its U+0100 branch produces `C4 80`.
The parser puts the scanner's buffer in a string pattern. For a `\dv`, the configuration loader passes the buffer and its byte length to `get_token`, whose generated code stores the length and copies the bytes into `char data[]`. [Scanner][p13-scanner] · [UTF-8 conversion][p13-utf8] · [Parser][p13-parser] · [Loader][p13-loader] · [Copy][p13-copy] · [Layout][p11-layout]

Length and substring call the BYTES hooks. Ordinal requires one byte and reads it as unsigned. Find returns a byte offset, and equality on these tokens compares lengths and bytes. [Length][p11-length] · [Ordinal][p11-chrord] · [Slice and find][p11-index] · [Equality][p13-eq]

**Haskell.** The lexer decodes the token bytes as UTF-8, then reads each hex escape as one integer and applies `chr`. Thus `\u0100` contributes one character and `\xc4\x80` contributes two.
The parser puts the token in a `StringLiteral` and the String verifier retains its `Text` as `internalStringValue`.
The hooks use `Text.length`, `ord`, `Text.take` / `Text.drop`, a prefix test over `Text.tails` and `(==)`. [Lexer][p13-hlex] · [Unescape][p11-lexer] · [Parser][p13-hparse] · [Internal string][p13-hstring] · [Length, slice and find][p11-hindex] · [Ordinal][p11-hchrord] · [Equality][p13-heq]

**krust.** Length and ordinal iterate Rust `char` values. Slice and find map code-point indices to UTF-8 offsets with `char_indices`. [Length][p11-rlength] · [Ordinal][p11-rchrord] · [Slice][p13-rslice] · [Find][p13-rfind]

**Reproduction.** From the repository root, build the runners under a fresh worktree-local scratch directory. The successful `free -g` preflights reported 42 GiB available for LLVM and 43 GiB for Haskell.

```bash
root=$PWD
scratch=$(mktemp -d "$root/.probe13.XXXXXX")
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases"
export PATH="$root/k/result/bin:$PATH" KRUST_READING_MODE=default
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=3 CARGO_PROFILE_DEV_DEBUG=0 RUSTC_WRAPPER=
with-z3-static-5.3.3 cargo build --locked --no-default-features -p k-rust -p k-rust-napi --features k-rust/cli
cd "$scratch"
main=EVIDENCE-STR13-CASES
for backend in llvm haskell; do
  free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok = ($NF >= 20)} END {exit !ok}' || exit 125
  kompile "$fixture.k" --main-module "$main" --syntax-module "$main-SYNTAX" --backend "$backend" -o "$backend" || exit 1
done
ln "$CARGO_TARGET_DIR/debug/libk_rust_napi.so" probe.node
export PROBE13_NAPI="$scratch/probe.node"
# The host-linked addon and Nix Bun use the host loader for this run.
bun_host=(/usr/lib/ld-linux-x86-64.so.2 --library-path /usr/lib "$(command -v bun)")
for backend in llvm haskell; do
  "${bun_host[@]}" "$fixture.inspect.ts" definition "$backend/definition.kore" "definition.$backend.kore"
done
"${bun_host[@]}" "$fixture.inspect.ts" patterns "$fixture.kore"/0*.kore
```

For case 002, put `lengthOf("Ā")` in `INPUT`. Run `krun --dry-run -d llvm INPUT` and copy the interpreter's first argument. For `-d haskell`, copy the file named by `--pattern`. Cases 001 and 003 use the other source spellings in the first table.
For a direct case, select one of the numbered input files and run the following commands in the scratch directory.

```bash
pattern="$fixture.kore/004-lengthOf.kore"
ulimit -c 0
llvm/interpreter "$pattern" -1 /dev/stdout
kore-exec llvm/definition.kore --module "$main" --pattern "$pattern" --disable-log-timestamps --no-bug-report
"$CARGO_TARGET_DIR/debug/krust" kore-exec llvm/definition.kore --module "$main" --pattern "$pattern"
```

[p13-expand]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/tools/kore-expand-macros/main.cpp#L47-L67
[p13-syntax]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/docs/kore-syntax.md#L17-L78
[p13-scanner]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/parser/KOREScanner.l#L75-L91
[p13-utf8]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/parser/KOREScanner.l#L132-L146
[p13-parser]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/parser/KOREParser.cpp#L325-L329
[p13-loader]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/util/ConfigurationParser.cpp#L138-L146
[p13-copy]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/lib/codegen/EmitConfigParser.cpp#L663-L674
[p13-eq]: https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L48-L57
[p13-hlex]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Parser/Lexer.x#L132-L141
[p13-hparse]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Parser/Parser.y#L221-L225
[p13-hstring]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L201-L217
[p13-heq]: https://github.com/runtimeverification/haskell-backend/blob/38afc81fc9414f1e11e609b01a43a436b613bd2d/kore/src/Kore/Builtin/String.hs#L423-L432
[p13-rslice]: ../../../../../k-rust-backend/src/builtin/string.rs#L181-L197
[p13-rfind]: ../../../../../k-rust-backend/src/builtin/string.rs#L525-L561

## PROBE16 · e5 round 1: count overlap, float exponent, array identity

Each case runs in a fresh interpreter. A second rewrite passes the operands to the count, exponent, equality or range observer, so the observation takes place during execution.
The reference install is K 7.1.337 (`4a46d12314`), with LLVM `f02284f098` and Haskell `38afc81fc9`. [K fixture](evidence-probe16-cases.k)

| Case | Observation | LLVM | Haskell | krust |
|---|---|---|---|---|
| 001 | `countAllOccurrences("aaa", "aa")` | 2 | 1 | 1 |
| 002 | `countAllOccurrences("aaaa", "aa")` | 3 | 2 | 2 |
| 003 | `countAllOccurrences("abab", "ab")` | 2 | 2 | 2 |
| 004 | `exponentFloat(1.0)` | 0 | skipped | missing hook |
| 005 | `exponentFloat(2.0)` | 1 | skipped | missing hook |
| 006 | `exponentFloat(0.5)` | −1 | skipped | missing hook |
| 007 | `exponentFloat(1.0f)` | 0 | skipped | missing hook |
| 008 | `exponentFloat(2.2250738585072014e-308)` (smallest normal binary64) | −1022 | skipped | missing hook |
| 009 | `exponentFloat(4.9406564584124654e-324)` (smallest positive subnormal binary64) | −1023 | skipped | missing hook |
| 010 | `A ==K B` | false | false | false |
| 011 | `B ==K B` | true | true | true |
| 012 | `keys` and `size` after a single range update | {[0, 2)}, 1 | skipped | missing hook |
| 013 | `keys` and `size` after a multiple range update | {[0, 2)}, 1 | skipped | missing hook |

In 001 the two matches start at 0 and 1. LLVM counts both. Haskell and krust resume after the first match. In 003 the matches are disjoint.
In 004–008 LLVM gives the unbiased exponent of each normal input. In 009 it gives one below the minimum normal exponent. The subnormal is outside the catalogue entry's ruling. [Count prose and equations](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1848-L1899) · [Float exponent](../../../../../../krs/semantics/kore/texts/t728-float-exponent/entry.toml)

In 010–011, `A = makeArray(2, 0)` and `B = makeArray(2, 0) [ 0 <- 0 ]`. Both return 0 at indices 0 and 1. The update changes the stored list from empty to a singleton. Case 011 repeats the same written update on both sides. [Array equations](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L166-L177)

In 012, `([0, 1) r|-> 1) [ [1, 2) <- 1 ]` inserts an adjacent range. In 013, `updateRangeMap([0, 1) r|-> 1, [1, 2) r|-> 1)` adds the same pair from a singleton map. Both build the input to the observers without range map concatenation. LLVM reports one range spanning both keys. [RangeMap updates](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L562-L605)

LLVM ran all 13 cases. Haskell ran the five count and array cases. Its Float and RangeMap evaluators are unavailable. Every reference run exited 0 with empty stderr. [LLVM stdout](evidence-probe16-cases.llvm.out) · [LLVM stderr](evidence-probe16-cases.llvm.err) · [Haskell stdout](evidence-probe16-cases.haskell.out) · [Haskell stderr](evidence-probe16-cases.haskell.err)

The available krust 0.8.0 binary (SHA-256 `c9e48035d636dd7afc83fb765fbf056bb79a9cd5e9a1c32db3f7e0afc23ab043`) ran in default mode. It exited 1 on `FLOAT.exponent` in 004–009 and on `RANGEMAP.elementRng` in 012–013, before observing either update. All 13 reading reports were empty. [krust stdout and readings](evidence-probe16-cases.krust.out) · [krust stderr](evidence-probe16-cases.krust.err)

**Reproduction.** From the worktree root, set `R` to the checkout with the pinned `k/result` install and `KRUST` to the binary for the optional krust leg. The measured available memory before compilation was 35 GiB for LLVM, 36 GiB for Haskell and 34 GiB for krust.
The transcripts prefix each line with the case and exit status. Reference stdout uses the single-line KAST rendering.

```bash
export R
export K_KOMPILE="$R/k/result/bin/kompile" PATH="$R/k/result/bin:$PATH"
scratch=$(mktemp -d)
cp crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.k "$scratch/"
cd "$scratch"
cat > guard <<'SH'
set -eu -o pipefail
source "$R/scripts/reference-memory-guard.sh"
reference_enter_whole_job "$@"
export K_OPTS="${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts} -XX:ActiveProcessorCount=2"
export GHCRTS=-N1 KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report'
ulimit -c 0
if [[ $1 == "$K_KOMPILE" || ${2:-} == kcompile ]]; then
  free -g | awk '{print} /^Mem:/ {ok = $7 >= 12} END {exit !ok}' || exit 125
fi
exec "$@"
SH
modules=(--main-module EVIDENCE-PROBE16-CASES --syntax-module EVIDENCE-PROBE16-CASES-SYNTAX)
for backend in llvm haskell; do
  bash guard "$K_KOMPILE" evidence-probe16-cases.k --backend "$backend" "${modules[@]}" -o "$backend" || exit $?
  for n in {1..13}; do
    if [[ $backend == haskell ]] && (( n >= 4 && n <= 9 || n >= 12 )); then continue; fi
    printf 'probe(%d)\n' "$n" > INPUT
    printf '%03d ' "$n"
    bash guard krun --temp-dir . --no-exc-wrap --color off -d "$backend" --output kast INPUT || exit $?
  done
done
if [[ -n ${KRUST:-} ]]; then
  export KRUST_READING_MODE=default
  bash guard "$KRUST" kcompile evidence-probe16-cases.k "${modules[@]}" -o krust || exit $?
  for n in {1..13}; do
    KRUST_REPORT_READINGS="$scratch/krust.$n.json" bash guard "$KRUST" krun \
      --definition krust --sort Pgm --expression "probe($n)" >"krust.$n.out" 2>"krust.$n.err"
    printf '%03d exit %d\n' "$n" "$?"
  done
fi
```

## PROBE15 · `lengthBytes` at result sort `MInt{W}`

`BYTES.lengthMInt` is declared `function, total`.
The BYTES text names widths 64 and 256 and leaves the result unspecified when the length reaches or exceeds 2^W.
The LIST text for `sizeMInt` gives an explicit upper bound of 2^64 − 1.
Catalogue items t538 (1) and t454 (6) discuss the result width. [BYTES declaration and text](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L2200-L2207) · [LIST bound](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1032-L1040) · [t538 (1)][p10-t538] · [t454 (6)](../../../../../../krs/semantics/kore/texts/t454-sort-parametric-hook-signature/entry.toml)

Each width has its own main module in the same K file.
`measure(B)` passes `lengthBytes(B)` to an observer whose argument sort fixes W.
Its result pair is `(MInt2Unsigned(X), MInt2Signed(X))` for that one word X.
`padded(N)` first pads the empty Bytes on the right to N bytes with the Int overload of `padRightBytes`. [K fixture](evidence-lengthbytes15-cases.k)

| Case | W | Program | LLVM | Haskell | krust (default mode) |
|---|---:|---|---|---|---|
| 001 | 64 | `measure(b"")` | (0, 0) | Missing hook | (0, 0) |
| 002 | 64 | `measure(b"a")` | (1, 1) | Missing hook | (1, 1) |
| 003 | 64 | `measure(b"abc")` | (3, 3) | Missing hook | (3, 3) |
| 004 | 8 | `padded(0)` | Compile failure | Missing hook | (0, 0) |
| 005 | 8 | `padded(127)` | Compile failure | Missing hook | (127, 127) |
| 006 | 8 | `padded(128)` | Compile failure | Missing hook | (128, −128) |
| 007 | 8 | `padded(255)` | Compile failure | Missing hook | (255, −1) |
| 008 | 8 | `padded(256)` | Compile failure | Missing hook | Unevaluated |
| 009 | 8 | `padded(300)` | Compile failure | Missing hook | Unevaluated |
| 010 | 256 | `measure(b"abc")` | (3, 3) | Missing hook | (3, 3) |

**LLVM 0.1.140 (K 7.1.337).** Both conversions returned the byte count on all four controls.
At each of widths 8, 16 and 32, code generation aborted with `BYTES.lengthMInt: unsupported size W` for that width.
`llvm-kompile` exited 134 and `kompile` exited 113, before any input ran.
Widths 64 and 256 were measured only below 2^W. [LLVM stdout](evidence-lengthbytes15-cases.llvm.out) · [LLVM stderr](evidence-lengthbytes15-cases.llvm.err)

**Haskell 0.1.155 (K 7.1.337).** Widths 8, 64 and 256 compiled.
Default `kore-exec` reported `Error: missing hook` naming `BYTES.lengthMInt` at the requested width on each of the ten inputs.
Each `krun` exited 1 with empty stdout. [Haskell stdout](evidence-lengthbytes15-cases.haskell.out) · [Haskell stderr](evidence-lengthbytes15-cases.haskell.err)

**krust 0.8.0 at `b0125d473b`.** The unsigned result equalled the byte count on all eight in-range inputs.
At width 8 and lengths 256 and 300, krust exited 0 with the `lengthBytes` application still present under both conversions.
It produced neither a wrapped nor a saturated word, and each run wrote `[]` to its readings report.
The stdout labels include the report from each individual run.
In `bytes.rs`, `length_mint` returns the length as a word when it fits. Its overflow branch returns `Unsupported(Unspecified)`, preserves definedness at defined arguments for the total hook, and sets `point: None`.
No measured pair contradicted itself. [krust stdout and readings](evidence-lengthbytes15-cases.krust.out) · [krust stderr](evidence-lengthbytes15-cases.krust.err) · [length_mint](../../../../../k-rust-backend/src/builtin/bytes.rs#L687-L719)

**Reproduction.** From the repository root, build krust once and select a width and its programs from the table.
`kompile --backend` selects the reference backend and `krun -d` runs that compiled definition.
Run each command separately to reproduce its exit status.

```bash
export PROBE15_ROOT=$PWD
export K_KOMPILE="$PWD/k/result/bin/kompile" PATH="$PWD/k/result/bin:$PATH"
scratch=$(mktemp -d)
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4 CARGO_PROFILE_DEV_DEBUG=0 RUSTC_WRAPPER=
cat > "$scratch/guard" <<'SH'
set -eo pipefail
source "$PROBE15_ROOT/scripts/reference-memory-guard.sh"
reference_enter_whole_job "$@"
free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok=($4 >= 20)} END {exit !ok}' || exit 125
export K_OPTS="$reference_default_k_opts -XX:ActiveProcessorCount=2" KRUST_READING_MODE=default
ulimit -c 0
exec "$@"
SH
guard=(bash "$scratch/guard")
"${guard[@]}" with-z3-static-5.3.3 cargo build -p k-rust --no-default-features --features cli --locked
krust="$CARGO_TARGET_DIR/debug/krust"
fixture="$PWD/crates/k-rust/tests/fixtures/reference/hooks/evidence-lengthbytes15-cases.k"
cd "$scratch"
width=8
program='padded(256)'
modules=(--main-module "LENGTHBYTES15-W$width" --syntax-module LENGTHBYTES15-SYNTAX)
printf '%s\n' "$program" > INPUT

backend=llvm  # Repeat with haskell.
"${guard[@]}" "$K_KOMPILE" "$fixture" --backend "$backend" "${modules[@]}" -o "$backend-$width" &&
  "${guard[@]}" krun --temp-dir . --no-exc-wrap --color off -d "$backend-$width" INPUT

"${guard[@]}" "$krust" kcompile "$fixture" "${modules[@]}" -o "krust-$width" &&
  KRUST_REPORT_READINGS="$scratch/readings.json" "${guard[@]}" "$krust" krun \
    --definition "krust-$width" --sort Pgm --expression "$program"
cat "$scratch/readings.json"
```

## PROBE14 · NaN literal identity

For `float-nan-literal-identity` in `kk:t90-float-literal-forms`, the probe compares two literal occurrences, observes the sign, and counts Set elements and Map keys.
K 7.1.337 (`4a46d12314`) supplied LLVM 0.1.140 and Haskell `kore-exec` 0.1.155. krust 0.8.0 ran in default reading mode at `1550ffd91c`.
Each program `probe(n)` selects one rule. The NaN operands occur in the definition. [K fixture](evidence-nan14-cases.k)

The napi binding found two Float domain values in each labeled equality axiom of both kompilations.
In cases 001, 004 and 007 the operands were identical pairs of `\dv{SortFloat{}}("NaN")`, `\dv{SortFloat{}}("NaNf")` and `\dv{SortFloat{}}("NaNd")`, respectively.
Case 010 retained `"NaNf"` on the left and `"NaNd"` on the right.
The measurements leave the payload bits undetermined. [Binding reader](evidence-nan14-cases.inspect.ts) · [Binding output](evidence-nan14-cases.binding.out) · [LLVM axioms](evidence-nan14-cases.kore/definition.llvm.kore) · [Haskell axioms](evidence-nan14-cases.kore/definition.haskell.kore)

The rule `operand(F) => F` keeps literal Float arithmetic, comparisons and conversions from being evaluated by the Java frontend during kompilation.
For example, the binding verified the nested `FLOAT.sign`, `FLOAT.neg` and `FLOAT.div` calls in case 015 in both definitions.
In the table, `Q` is `0.0 /Float 0.0`, and “negated” uses the `--Float` operator.
`T` and `F` are Boolean results. “Missing” and “unsupported” both record exit 1 with empty stdout. Bottom records a backend result with exit 0.

| Cases | Observation, in case order | LLVM | Haskell | krust |
|---|---|---|---|---|
| 001–003 | `NaN` twice, `==K` / `==Float` / `=/=Float` | T / F / T | T / missing / missing | T / F / T |
| 004–006 | `NaNf` twice (p24x8), same comparisons | T / F / T | T / missing / missing | T / F / T |
| 007–009 | `NaNd` twice (p53x11), same comparisons | T / F / T | T / missing / missing | T / F / T |
| 010 | `NaNf ==K NaNd` | F | F | F |
| 011–013 | `signFloat` of literal / negated literal / absolute literal | F / T / F | missing ×3 | F / F / F |
| 014–015 | `signFloat` of Q / negated Q | F / T | missing ×2 | F / F |
| 016–017 | Q / negated literal, each `==K NaN` | T / T | missing / missing | T / T |
| 018–020 | `Float2String` of literal / negated literal / Q | `"NaN"` ×3 | missing ×3 | unsupported ×3 |
| 021–022 | Size after duplicate `SetItem` concatenation / two insertions with `\|Set` | 1 / 1 | bottom / 1 | bottom / 1 |
| 023–024 | Map after updating key `NaN` to 1 then 2 / size | NaN ↦ 2 / 1 | NaN ↦ 2 / 1 | NaN ↦ 2 / 1 |
| 025–027 | `isNaN` of `NaN` / `NaNf` / `NaNd` | T ×3 | missing ×3 | T ×3 |
| 028–031 | `isNaN` of negated literal / absolute literal / Q / negated Q | T ×4 | missing ×4 | T ×4 |

**LLVM.** Each same-spelling literal pair was `==K`-equal, and both Set constructions held one element.
The quotient and the negated literal each compared equal to the literal under `==K`.
The literal, its absolute value and the quotient had sign false. The negated literal and negated quotient had sign true.
**LLVM equality defect.** Case 017 returned true for `(--Float NaN) ==K NaN`, yet `signFloat` distinguished those operands in cases 012 and 011.
All 31 cases exited 0 with empty stderr. [LLVM stdout](evidence-nan14-cases.llvm.out) · [LLVM stderr](evidence-nan14-cases.llvm.err)

**Haskell.** Each same-spelling literal pair was `==K`-equal. Repeated union held one element, and concatenating duplicate singleton Sets returned `#Bottom`.
The five sign tests and both computed-to-literal comparisons stopped at missing hooks, so they yielded no sign or equality result.
The diagnostics named `FLOAT.eq` for both Float comparison operators, `FLOAT.sign`, `FLOAT.neg`, `FLOAT.abs`, `FLOAT.div`, `STRING.float2string` or `FLOAT.isNaN` at the first missing call in each failed case.
The stderr capture normalizes the temporary input and output paths in the driver command. [Haskell stdout](evidence-nan14-cases.haskell.out) · [Haskell stderr](evidence-nan14-cases.haskell.err)

**krust.** Each same-spelling literal pair was `==K`-equal. Repeated union held one element, and duplicate singleton concatenation returned bottom with an undefined-result warning.
All five signs were false. Both the quotient and the negated literal were `==K`-equal to the literal.
All three string conversions stopped at the unsupported `STRING.float2string` hook. The Map output spelled its single key `NaNp53x11`. [krust stdout](evidence-nan14-cases.krust.out) · [krust stderr](evidence-nan14-cases.krust.err)

**Reproduction.** Run from the worktree root. The preflight uses the GiB in the `free` column of `free -g`.
K 7.1.337's `krun -d` selects the backend recorded by `kompile --backend`.

```bash
root=$PWD
scratch=$(mktemp -d "$root/.probe14.XXXXXX")
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-nan14-cases"
export PATH="$root/k/result/bin:$PATH" K_KOMPILE="$root/k/result/bin/kompile"
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report' KRUST_READING_MODE=default
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4 CARGO_PROFILE_DEV_DEBUG=0 RUSTC_WRAPPER=
run() {
  free -g | awk '{print > "/dev/stderr"} /^Mem:/ {ok=($4 >= 20)} END {exit !ok}' || exit 125
  systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 "$@"
}
run with-z3-static-5.3.3 cargo build --locked --no-default-features -p k-rust -p k-rust-napi --features k-rust/cli || exit 1
cd "$scratch"
main=EVIDENCE-NAN14-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
for backend in llvm haskell; do
  run "$K_KOMPILE" "$fixture.k" --backend "$backend" "${modules[@]}" -o "$backend" || exit 1
done
krust="$CARGO_TARGET_DIR/debug/krust"
run "$krust" kcompile "$fixture.k" "${modules[@]}" -o krust || exit 1
ln "$CARGO_TARGET_DIR/debug/libk_rust_napi.so" probe.node
export PROBE14_NAPI="$scratch/probe.node"
bun_host=(/usr/lib/ld-linux-x86-64.so.2 --library-path /usr/lib "$(command -v bun)")
for backend in llvm haskell; do
  run "${bun_host[@]}" "$fixture.inspect.ts" "$backend/definition.kore" "definition.$backend.kore" || exit 1
done
ulimit -c 0
for ((n=1; n<=31; n++)); do
  program="probe($n)"
  printf '%s\n' "$program" > INPUT
  for backend in llvm haskell; do
    run krun --temp-dir . --no-exc-wrap --color off -d "$backend" INPUT
  done
  run "$krust" krun --definition krust --sort Pgm --expression "$program"
done
```

## PROBE14b · NaN spellings within one format

Each pair occupies three consecutive cases in the K fixture.
The first compares the two literals with `==K`, the second takes the size of `SetItem(a) |Set SetItem(b)`, and the third takes the size of `(.Map [a <- 1]) [b <- 2]`.
Cases 019–025 apply `signFloat` to each spelling through the same `operand(F) => F` rule as PROBE14.
The reference runs used K 7.1.337 (`4a46d12314`), and krust 0.8.0 ran in default reading mode at `d1b4b1389a`. [K fixture](evidence-nan14b-cases.k)

The napi binding found `\dv{SortFloat{}}("NaN")` for the bare literal in the LLVM, Haskell and krust equality axioms.
All three definitions also retained the six suffixed spellings verbatim, including the case of each suffix.
In the same definitions the binding read `\dv{SortInt{}}("53")` and `\dv{SortInt{}}("11")` on the right-hand sides of `precisionFloat(NaN)` and `exponentBitsFloat(NaN)` (026–027), establishing p53x11 (binary64) at kompilation. [Binding reader](evidence-nan14b-cases.inspect.ts) · [Binding output](evidence-nan14b-cases.binding.out) · [LLVM axioms](evidence-nan14b-cases.kore/definition.llvm.kore) · [Haskell axioms](evidence-nan14b-cases.kore/definition.haskell.kore) · [krust axioms](evidence-nan14b-cases.kore/definition.krust.kore)

Each triple gives `==K` / Set size / Map size. T and F denote true and false.
All 68 NaN executions exited 0.

| Cases | Literal pair or sign test | LLVM | Haskell | krust |
|---|---|---|---|---|
| 001–003 | `NaN`, `NaNd` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 004–006 | `NaN`, `NaNp53x11` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |
| 007–009 | `NaNd`, `NaND` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 010–012 | `NaNf`, `NaNp24x8` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 013–015 | `NaNf`, `NaNF` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 016–018 | `NaN`, `NaN` (control) | T / 1 / 1 | T / 1 / 1 | T / 1 / 1 |
| 019–025 | `signFloat` of `NaN`, `NaNd`, `NaNp53x11`, `NaND`, `NaNf`, `NaNp24x8`, `NaNF`, in order | F ×7 | skipped | F ×7 |

**LLVM self-contradiction.** In 001–003 and 007–015, LLVM reported `==K` true and counted two Set elements and two Map keys for the same pair.
Both sizes were one for the bare/explicit-p53 pair and the control. [LLVM stdout](evidence-nan14b-cases.llvm.out) · [LLVM stderr](evidence-nan14b-cases.llvm.err)

**Haskell.** Each different-spelling pair compared unequal and gave two Set elements and two Map keys.
The control compared equal and gave one of each. The run omitted `signFloat` because Haskell lacks the FLOAT evaluator. [Haskell stdout](evidence-nan14b-cases.haskell.out) · [Haskell stderr](evidence-nan14b-cases.haskell.err)

**krust.** Every pair compared equal and gave one Set element and one Map key.
All seven signs were false in default reading mode. Each sign case emitted a warning that the definition leaves `FLOAT.sign` open for NaN (`nan-sign`). [krust stdout](evidence-nan14b-cases.krust.out) · [krust stderr](evidence-nan14b-cases.krust.err)

### Non-NaN spelling controls

Cases 028–051 repeat the three operations on same-format pairs of finite ones and positive infinities.
The finite literals in each pair denote the value 1 in the same format under t90 entry (2), including the mantissas `1.0` and `1.00`. [Float literal formats](https://github.com/runtimeverification/k/blob/4a46d1231473b599c699160132fd6e76a5c46406/k-distribution/include/kframework/builtin/domains.md#L1478-L1490) · [t90 entry](../../../../../../krs/semantics/kore/texts/t90-float-literal-forms/entry.toml)

The napi binding checked both Float domain-value strings in each labeled equality axiom against the spellings in the table. All eight pairs survived verbatim in the LLVM, Haskell and krust definitions.
All 72 control executions exited 0 with empty stderr. The reference toolchain was K 7.1.337, and krust ran in default mode at `bf90823e0a`. [Binding output](evidence-nan14b-cases.binding.out)

| Cases | Literal pair | LLVM | Haskell | krust |
|---|---|---|---|---|
| 028–030 | `1.0`, `1.0d` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |
| 031–033 | `1.0`, `1.0p53x11` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |
| 034–036 | `1.0d`, `1.0D` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |
| 037–039 | `1.0f`, `1.0p24x8` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |
| 040–042 | `Infinity`, `Infinityd` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 043–045 | `Infinityf`, `Infinityp24x8` | T / 2 / 2 | F / 2 / 2 | T / 1 / 1 |
| 046–048 | `1.0`, `1.0` (control) | T / 1 / 1 | T / 1 / 1 | T / 1 / 1 |
| 049–051 | `1.0`, `1.00` | T / 1 / 1 | F / 2 / 2 | T / 1 / 1 |

**LLVM.** All six finite pairs compared equal and gave one Set element and one Map key.
Both infinity pairs showed a self-contradiction. Each compared equal under `==K`, yet the Set and Map each had size two. [LLVM stdout](evidence-nan14b-cases.llvm.out)

**Haskell.** All three operations distinguished every different-spelling pair, including `1.0` and `1.00`. Only the identical-spelling control compared equal and gave one Set element and one Map key.
Across the NaN, finite and infinity pairs tested, all three operations agreed with equality of the compiled Float strings. [Haskell stdout](evidence-nan14b-cases.haskell.out)

**krust.** All eight pairs compared equal and gave one Set element and one Map key. [krust stdout](evidence-nan14b-cases.krust.out)

**Reproduction.** Run from the worktree root. The guard checks the free and available columns before each invocation.

```bash
set -e
export root=$PWD
scratch=$(mktemp -d "$root/.probe14b.XXXXXX")
fixture="$root/crates/k-rust/tests/fixtures/reference/hooks/evidence-nan14b-cases"
export K_KOMPILE=$PWD/k/result/bin/kompile PATH="$PWD/k/result/bin:$PATH"
export KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report' KRUST_READING_MODE=default
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=5 CARGO_PROFILE_DEV_DEBUG=0
cat > "$scratch/guard" <<'GUARD'
set -eu
source "$root/scripts/reference-memory-guard.sh"
reference_enter_whole_job "$@"
free -g | awk '/^Mem:/ {ok=($4 >= 20 && $7 >= 20)} END {exit !ok}' || exit 125
export K_OPTS="${REFERENCE_DIFFERENTIAL_K_OPTS:-$reference_default_k_opts} -XX:ActiveProcessorCount=2"
ulimit -c 0
exec "$@"
GUARD
run() { bash "$scratch/guard" "$@"; }
run with-z3-static-5.3.3 cargo build --locked --no-default-features -p k-rust -p k-rust-napi --features k-rust/cli
cd "$scratch"
main=EVIDENCE-NAN14B-CASES
modules=(--main-module "$main" --syntax-module "$main-SYNTAX")
ln target/debug/libk_rust_napi.so probe.node
export PROBE14B_NAPI="$scratch/probe.node"
bun_host=(/usr/lib/ld-linux-x86-64.so.2 --library-path /usr/lib "$(command -v bun)")
for backend in llvm haskell; do
  run "$K_KOMPILE" "$fixture.k" --backend "$backend" "${modules[@]}" -o "$backend"
  run "${bun_host[@]}" "$fixture.inspect.ts" "$backend/definition.kore" "definition.$backend.kore"
done
krust="$CARGO_TARGET_DIR/debug/krust"
run "$krust" kcompile "$fixture.k" "${modules[@]}" -o krust
run "${bun_host[@]}" "$fixture.inspect.ts" krust/definition.kore definition.krust.kore
for backend in llvm haskell krust; do
  cases=({1..25} {28..51})
  if [[ $backend == haskell ]]; then cases=({1..18} {28..51}); fi
  for n in "${cases[@]}"; do
    program="probe($n)"
    printf '%s\n' "$program" > INPUT
    if [[ $backend == krust ]]; then
      run "$krust" krun --definition krust --sort Pgm --expression "$program"
    else
      run krun --temp-dir . --no-exc-wrap --color off -d "$backend" INPUT
    fi
  done
done
```

## PROBE17 · token-sort elements, replace at overlap, replace at a large count

Each `probe(N)` ran in a fresh interpreter from one compilation per backend. LLVM had 23 GiB available before its successful compilation and Haskell had 15 GiB. The pins are K `4a46d12314`, LLVM `f02284f098` and Haskell `38afc81fc9`. [K fixture](evidence-probe17-cases.k)

| Case | Observation | LLVM | Haskell |
|---|---|---|---|
| 001 | `f ==K key0` | stopped at `f` | residual equality |
| 002 | Set size with `f` and `key0` | stopped at `f` | residual size |
| 003 | Map size with keys `f` and `key0` | stopped at `f` | residual size |
| 004 | `key0 ==K key0` | true | true |
| 005 | `replaceAll("aaa","aa","b")` | `"b"` | `"ba"` |
| 006 | `replace("aaa","aa","b",2)` | `"b"` | `"ba"` |
| 007 | `replaceAll("abab","ab","b")` | `"bb"` | `"bb"` |
| 008 | `replace("a","a","b",18446744073709551616)` | abort in `gs` | `"b"` |
| 009 | `replace("a","a","b",1)` | `"b"` | `"b"` |

Here `f` is the application `unknownKey(0)` of a total function without an equation, and `key0` is a token of its hookless result sort. In 001–003 LLVM printed the uncovered call and exited 113. Haskell warned that the function lacked an evaluator and returned the enclosing expressions with exit 0. Neither interpreter produced a Boolean or a cardinality for these cases. Even a definite inequality against this one token would leave open whether the result was a different token. [Token-sort entry](../../../../../../krs/semantics/kore/texts/t766-token-sort-only-tokens/entry.toml)

In 005–006 the two matches share one character. The equations consume the first match and retain the final `a`. LLVM counts both match offsets when allocating its one-byte result. In 008 the same LLVM hook rejects the count before examining the haystack. Haskell gave the text's String in all five replacement cases. [LLVM implementation](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L284-L337) · [Count conversion](https://github.com/runtimeverification/llvm-backend/blob/f02284f09858cd2b9f310ad0142b3e04054295ec/runtime/strings/strings.cpp#L72-L77)

Each transcript line begins with the case number and the `krun` exit status. Case 008 produced only stderr on LLVM. Paths to the install and temporary files have been scrubbed. [LLVM stdout](evidence-probe17-cases.llvm.out) · [LLVM stderr](evidence-probe17-cases.llvm.err) · [Haskell stdout](evidence-probe17-cases.haskell.out) · [Haskell stderr](evidence-probe17-cases.haskell.err)

To reproduce, use the guarded `kompile` and `krun` invocations in PROBE16 above with `evidence-probe17-cases.k`, modules `EVIDENCE-PROBE17-CASES` and `EVIDENCE-PROBE17-CASES-SYNTAX`, and cases 1 through 9 on each backend. Continue after a nonzero `krun` exit to collect the later cases.

## PROBE18 · BYTES constants: which mark a backend recognises

On K 7.1.337 (`4a46d12314`), Haskell's `kore-exec` recognises the four BYTES constants by the string in their `symbol'Kywd'` attribute. The LLVM interpreter recognises them by their KORE symbol id.
The `go` rule returns three `Bytes2Int` results and one `Int2Bytes` result, so a swap of byte order and a swap of signedness have distinct effects. [K fixture](evidence-probe18-cases.k)

In declaration order (BE, LE, Signed, Unsigned), the original keyword strings are `bigEndianBytes`, `littleEndianBytes`, `signedBytes`, and `unsignedBytes`. Each original id is `Lbl` followed by its keyword.
The renames use `zzEndA`, `zzEndB`, `zzSgnA`, and `zzSgnB`, with the same `Lbl` prefix for ids.
The full variant definitions were omitted because their `Source` attributes carry machine paths. The binding output records their only differences from the corresponding backend original, listing each constant's sort, id and keyword in declaration order. [Binding inspector](evidence-probe18-cases.inspect.ts) · [Binding output](evidence-probe18-cases.binding.out)

The three observed `res` tuples are **original** `(513, -257, 65534, "\x02\x01")`, **endian** `(513, -257, 65534, "\x01\x02")`, and **signedness** `(513, 65279, -2, "\x02\x01")`.
For the first three rows, the two Haskell transcripts are runs on Haskell-compiled and LLVM-compiled definitions, respectively. Both interpreters used the LLVM-compiled definitions for the four swaps.

| Variant | Change | Haskell (`kore-exec`) | LLVM interpreter |
|---|---|---|---|
| `orig`, `ll-orig` | Original declarations | [original](evidence-probe18-hs-orig.out) · [original on ll-orig](evidence-probe18-hsll-orig.out) | [original](evidence-probe18-ll-orig.out) |
| `ids`, `ll-ids` | Rename all four ids | [original](evidence-probe18-hs-ids.out) · [original on ll-ids](evidence-probe18-hsll-ids.out) | [abort, no tag for `LblbigEndianBytes{}`](evidence-probe18-r-ids.err) |
| `kywd`, `ll-kywd` | Rename all four keywords | [abort, concrete `BYTES.int2bytes` failed to reduce](evidence-probe18-hs-kywd.err) · [same abort on ll-kywd](evidence-probe18-hsll-kywd.err) | [original](evidence-probe18-ll-kywd.out) |
| `swapid` | Exchange BE and LE ids | [original](evidence-probe18-hs-swapid.out) | [endian](evidence-probe18-ll-swapid.out) |
| `swapkw` | Exchange BE and LE keywords | [endian](evidence-probe18-hs-swapkw.out) | [original](evidence-probe18-ll-swapkw.out) |
| `sswapid` | Exchange Signed and Unsigned ids | [original](evidence-probe18-hs-sswapid.out) | [signedness](evidence-probe18-ll-sswapid.out) |
| `sswapkw` | Exchange Signed and Unsigned keywords | [signedness](evidence-probe18-hs-sswapkw.out) | [original](evidence-probe18-ll-sswapkw.out) |

**Reproduction.** Copy the K fixture to `endian.k`. For each `backend` in `haskell llvm`, run `kompile endian.k --backend "$backend" --main-module ENDIAN --syntax-module ENDIAN-SYNTAX -o "$backend"`.
Starting from each original `definition.kore`, apply one row's substitution to the parsed definition and print it through the binding. For id changes, substitute simultaneously in symbol declarations and applications. For keyword changes, substitute the string argument of the constant's `symbol'Kywd'` attribute.
Verify the declarations with `PROBE18_NAPI="$binding" bun evidence-probe18-cases.inspect.ts {orig,ids,kywd,swapid,swapkw,sswapid,sswapkw,ll-orig,ll-ids,ll-kywd}.kore` in Bash, with the inspector and variants in the current directory and `binding` set to the prebuilt napi module.

Use the supplied initial pattern as `init.kore` and run `kore-exec "$variant.kore" --module ENDIAN --pattern init.kore`. For LLVM, regenerate the decision tree from each LLVM variant and build its interpreter with `llvm-kompile "$variant.kore" "$dt" main -o "$interp" --`, then run `"$interp" init.kore -1 /dev/stdout`. [Initial pattern](evidence-probe18-init.kore) · [LLVM kompile log](evidence-probe18-ll-kompile.log)
The original Haskell result is also captured from `krun -d haskell --output kore pgm`. The dry run shows the corresponding `kore-exec` invocation. [Program](evidence-probe18-pgm) · [krun output](evidence-probe18-hs-orig-krun.out) · [Dry run](evidence-probe18-hs-dry.out)

The empty captures omitted were `hs-{orig,ids,swapid,swapkw,sswapid,sswapkw}.err`, `hsll-{orig,ids}.err`, `ll-ids.out`, and `r-{orig,kywd,swapid,swapkw,sswapid,sswapkw}.err`. All seven `c-*.log` and seven `m-*.log` files were also empty.

## PROBE19 · JSON2String off JSON's syntax; substitution position and binder middle nonterminals

Each program supplies its operands to a rewrite that calls the hook. Each run starts a fresh interpreter.
The reference install is K 7.1.337 (K `4a46d12314`, LLVM `f02284f098`, Haskell `38afc81fc9`).
The krust runs used the prebuilt 0.8.0 gate binary in default mode (SHA-256 `dc0a4068f4d3cba7d44adc0175424d239d0a56c0f2f74a0f0a784499a7ce7c77`).

**Part A.** The LLVM column gives the exact contents of the String returned by `JSON2String`. In 05 the String has seven characters, including the two quotes around `k`. Cases 06–10 are controls. [JSON fixture](evidence-probe19-json.k) · [JSON catalogue entry](../../../../../../krs/semantics/kore/texts/t795-json2string-non-json-term/entry.toml)

| Program | Argument to `JSON2String` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe19-json-01.pgm) | `Infinity` | [`Infinity`](evidence-probe19-json-01.llvm.out) | [missing hook](evidence-probe19-json-01.haskell.err) | [unsupported hook](evidence-probe19-json-01.krust.err) |
| [02](evidence-probe19-json-02.pgm) | `-Infinity` | [`-Infinity`](evidence-probe19-json-02.llvm.out) | [missing hook](evidence-probe19-json-02.haskell.err) | [unsupported hook](evidence-probe19-json-02.krust.err) |
| [03](evidence-probe19-json-03.pgm) | `NaN` | [`NaN`](evidence-probe19-json-03.llvm.out) | [missing hook](evidence-probe19-json-03.haskell.err) | [unsupported hook](evidence-probe19-json-03.krust.err) |
| [04](evidence-probe19-json-04.pgm) | `Infinityf` | [`Infinity`](evidence-probe19-json-04.llvm.out) | [missing hook](evidence-probe19-json-04.haskell.err) | [unsupported hook](evidence-probe19-json-04.krust.err) |
| [05](evidence-probe19-json-05.pgm) | `"k" : true` | [`"k"true`](evidence-probe19-json-05.llvm.out) | [missing hook](evidence-probe19-json-05.haskell.err) | [unsupported hook](evidence-probe19-json-05.krust.err) |
| [06](evidence-probe19-json-06.pgm) | `1.5` | [`0.15000000000000000e1`](evidence-probe19-json-06.llvm.out) | [missing hook](evidence-probe19-json-06.haskell.err) | [unsupported hook](evidence-probe19-json-06.krust.err) |
| [07](evidence-probe19-json-07.pgm) | `null` | [`null`](evidence-probe19-json-07.llvm.out) | [missing hook](evidence-probe19-json-07.haskell.err) | [unsupported hook](evidence-probe19-json-07.krust.err) |
| [08](evidence-probe19-json-08.pgm) | `{ "k" : true }` | [`{"k":true}`](evidence-probe19-json-08.llvm.out) | [missing hook](evidence-probe19-json-08.haskell.err) | [unsupported hook](evidence-probe19-json-08.krust.err) |
| [09](evidence-probe19-json-09.pgm) | `[ 1, 2 ]` | [`[1,2]`](evidence-probe19-json-09.llvm.out) | [missing hook](evidence-probe19-json-09.haskell.err) | [unsupported hook](evidence-probe19-json-09.krust.err) |
| [10](evidence-probe19-json-10.pgm) | `-0.0` | [`-0.00000000000000000e0`](evidence-probe19-json-10.llvm.out) | [missing hook](evidence-probe19-json-10.haskell.err) | [unsupported hook](evidence-probe19-json-10.krust.err) |

LLVM exited 0 in all ten runs. Haskell exited 1 with `Error: missing hook` for `JSON.json2string`. krust exited 1 with `unsupported hook 'JSON.json2string'` on each concrete argument. The two missing evaluators give no String result, including for the controls.

**Part B.** `one(T,A,B)` evaluates `T[A / B]` at sort `Exp`. `many(T,X,Y)` evaluates `T[X |-> Y]` at that sort with a singleton map. The table preserves each printed variable name. [Substitution fixture](evidence-probe19-subst.k) · [Variable position](../../../../../../krs/semantics/kore/texts/t476-substitution-capture-aware/entry.toml) · [Binder middle nonterminals](../../../../../../krs/semantics/kore/texts/t796-binder-middle-nonterminals/entry.toml)

| Program | Call | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe19-subst-01.pgm) | `x[y / x]` | [`y`](evidence-probe19-subst-01.llvm.out) | [missing hook](evidence-probe19-subst-01.haskell.err) | [`y`](evidence-probe19-subst-01.krust.out) |
| [02](evidence-probe19-subst-02.pgm) | `(lam x . x)[y / x]` | [`lam x . x`](evidence-probe19-subst-02.llvm.out) | [missing hook](evidence-probe19-subst-02.haskell.err) | [`lam x . x`](evidence-probe19-subst-02.krust.out) |
| [03](evidence-probe19-subst-03.pgm) | `(lam z . x)[y / x]` | [`lam z . y`](evidence-probe19-subst-03.llvm.out) | [missing hook](evidence-probe19-subst-03.haskell.err) | [`lam z . y`](evidence-probe19-subst-03.krust.out) |
| [04](evidence-probe19-subst-04.pgm) | `(let x = x in x)[y / x]` | [`let x = y in x`](evidence-probe19-subst-04.llvm.out) | [missing hook](evidence-probe19-subst-04.haskell.err) | [`let x = y in x`](evidence-probe19-subst-04.krust.out) |
| [05](evidence-probe19-subst-05.pgm) | `(let y = x in y)[y / x]` | [`let y = y0 in y`](evidence-probe19-subst-05.llvm.out) | [missing hook](evidence-probe19-subst-05.haskell.err) | [`let y = y in y`](evidence-probe19-subst-05.krust.out) |
| [06](evidence-probe19-subst-06.pgm) | `(let x = x in x)[x \|-> y]` | [link failure](evidence-probe19-subst-06.llvm.kompile.err) | [missing hook](evidence-probe19-subst-06.haskell.err) | [unsupported hook](evidence-probe19-subst-06.krust.err) |

In 01 LLVM and krust returned the argument before the slash in place of the free `x` named after it. In 04 both replaced the middle `x` and retained the final `x`. In 05 LLVM printed `y0` in the middle position, while krust printed `y` there. Both exited 0 in 01–05. krust also wrote a `fresh-name` warning on the four binder runs. [02 stderr](evidence-probe19-subst-02.krust.err) · [03 stderr](evidence-probe19-subst-03.krust.err) · [04 stderr](evidence-probe19-subst-04.krust.err) · [05 stderr](evidence-probe19-subst-05.krust.err)

*Later krust (2026-11-29).* These krust captures are of the 0.8.0 binary named above. Since `45ca4926a1`, krust reads the two registry rows decided from this probe, `binder-middle-variable-position` and `binder-middle-capture` (`crates/k-rust-backend/src/builtin/substitution.rs`). At 05's capture case it recorded `rest` and left the application unevaluated, where the 0.8.0 binary printed `let y = y in y`. KCore's rel51 then dropped `binder-middle-capture` as settled by `kk:t796-binder-middle-nonterminals` (`middle-free`: the middle nonterminal lies outside the bound term, so the inserted `y` stays free). krust again gives `let y = y in y` at 05, recording only `binder-middle-variable-position` and `substitution-variable-position` (`variable-last`), on which the value rests. The captures are kept as measured.

In 06 the LLVM link failed with `undefined symbol: hook_SUBSTITUTION_substMany`. `llvm-kompile` returned 1 and `kompile` exited 113 before an interpreter could run. The fixture places the map rule in a separate module so 01–05 can run. Haskell exited 1 with `Error: missing hook` for `SUBSTITUTION.substOne` in 01–05 and `SUBSTITUTION.substMany` in 06. krust exited 1 on the unsupported `SUBSTITUTION.substMany` in 06. None of the three produced a map-substitution result.

**Reproduction.** Set `R` to the checkout containing the pinned install and `KRUST` to the krust binary. From the worktree root, prepare a scratch directory as below and create the Bash `guard` from PROBE16 in it. The guard checks available memory before each compilation. The reference legs use the parser and initializer from the pinned install, then run the backend directly to capture its exit status.

```bash
export R KRUST K_KOMPILE="$R/k/result/bin/kompile" PATH="$R/k/result/bin:$PATH"
export KRUST_READING_MODE=default
scratch=$(mktemp -d)
cp crates/k-rust/tests/fixtures/reference/hooks/evidence-probe19-*.{k,pgm} "$scratch/"
cd "$scratch"
# Create guard here as in PROBE16.
measure() {
  local part=$1 backend=$2 suffix=${3:-} dir="$1-$2${3:-}"
  local syntax="EVIDENCE-PROBE19-${part^^}" module="EVIDENCE-PROBE19-${part^^}${suffix^^}"
  local args=("evidence-probe19-$part.k" --main-module "$module" --syntax-module "$syntax-SYNTAX" -o "$dir")
  local pgm stem rc cmd
  if [[ $backend == krust ]]; then
    cmd=("$KRUST" kcompile "${args[@]}")
  else
    cmd=("$K_KOMPILE" "${args[@]}" --backend "$backend")
  fi
  bash guard "${cmd[@]}" || return $?
  for pgm in evidence-probe19-"$part"-*.pgm; do
    if [[ $part-$backend == subst-llvm && $pgm == *-06.pgm && -z $suffix ]]; then continue; fi
    if [[ $part-$backend == subst-llvm && -n $suffix && $pgm != *-06.pgm ]]; then continue; fi
    stem="${pgm%.pgm}.$backend"
    if [[ $backend == krust ]]; then
      cmd=("$KRUST" krun --definition "$dir" --sort Pgm "$pgm")
    else
      bash guard kparse --definition "$dir" "$pgm" > "$stem.parsed" || return $?
      bash guard llvm-krun -d "$dir" -c PGM "$stem.parsed" Pgm korefile --dry-run -o "$stem.init" || return $?
      if [[ $backend == llvm ]]; then
        cmd=("$dir/interpreter" "$stem.init" -1 /dev/stdout)
      else
        cmd=(kore-exec "$dir/haskellDefinition.bin" --module "$module" --pattern "$stem.init")
      fi
    fi
    rc=0
    bash guard "${cmd[@]}" > "$stem.out" 2> "$stem.err" || rc=$?
    printf '%s exit %d\n' "$stem" "$rc"
  done
}
for backend in llvm haskell krust; do measure json "$backend"; done
measure subst llvm
measure subst haskell -many
measure subst krust -many
measure subst llvm -many 2> evidence-probe19-subst-06.llvm.kompile.err
```

The omitted empty streams were LLVM stderr for every execution, Haskell stdout for every execution, krust stdout for JSON 01–10 and substitution 06, and krust stderr for substitution 01. All successful compilations had empty stdout and stderr. The failed LLVM compilation had empty stdout.

## PROBE20 · fillList at a negative length; MInt's KORE width marks

The reference install is K 7.1.337 (K `4a46d12314`, LLVM `f02284f098`, Haskell `38afc81fc9`).
The krust runs used the same prebuilt 0.8.0 gate binary as PROBE19 in default mode (SHA-256 `dc0a4068f4d3cba7d44adc0175424d239d0a56c0f2f74a0f0a784499a7ce7c77`).
Exit codes are in parentheses.

**Part A · kk:t799-list-fill-negative-length.** Each program starts a fresh interpreter and calls `fillList(L, index, length, value)` with `L = ListItem(1) ListItem(2)`.
Cases 01–04 are the entry's points. Cases 05–06 are in-range controls and 07–08 are two off-range points from kk:t356-list-off-range. [K fixture](evidence-probe20-fill.k)

| Program | `index, length, value` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe20-fill-01.pgm) | `0, -1, 0` | [length −1](evidence-probe20-fill-01.llvm.err) (134) | [missing hook](evidence-probe20-fill-01.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-01.krust.err) (1) |
| [02](evidence-probe20-fill-02.pgm) | `1, -1, 0` | [length −1](evidence-probe20-fill-02.llvm.err) (134) | [missing hook](evidence-probe20-fill-02.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-02.krust.err) (1) |
| [03](evidence-probe20-fill-03.pgm) | `2, -1, 0` | [length −1](evidence-probe20-fill-03.llvm.err) (134) | [missing hook](evidence-probe20-fill-03.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-03.krust.err) (1) |
| [04](evidence-probe20-fill-04.pgm) | `5, -4, 0` | [length −4](evidence-probe20-fill-04.llvm.err) (134) | [missing hook](evidence-probe20-fill-04.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-04.krust.err) (1) |
| [05](evidence-probe20-fill-05.pgm) | `0, 1, 9` | [`[9, 2]`](evidence-probe20-fill-05.llvm.out) (0) | [missing hook](evidence-probe20-fill-05.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-05.krust.err) (1) |
| [06](evidence-probe20-fill-06.pgm) | `0, 0, 9` | [`[1, 2]`](evidence-probe20-fill-06.llvm.out) (0) | [missing hook](evidence-probe20-fill-06.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-06.krust.err) (1) |
| [07](evidence-probe20-fill-07.pgm) | `-1, 1, 0` | [index −1](evidence-probe20-fill-07.llvm.err) (134) | [missing hook](evidence-probe20-fill-07.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-07.krust.err) (1) |
| [08](evidence-probe20-fill-08.pgm) | `1, 5, 0` | [index out of range](evidence-probe20-fill-08.llvm.err) (134) | [missing hook](evidence-probe20-fill-08.haskell.err) (1) | [unsupported hook](evidence-probe20-fill-08.krust.err) (1) |

In 01–04 LLVM threw `std::invalid_argument` with `[hook_LIST_fill]: Length is too large for fill: -1` (01–03) or `-4` (04).
In 07 it reported `Index is too large for fill: -1`, and in 08 `Index out of range for fill: index=1, length=5, size=2`.
Haskell reported `Error: missing hook` for `LIST.fill` and krust halted at depth 0 with `unsupported hook 'LIST.fill'` even on the two in-range controls. Neither produced a List.

**Part A, follow-up · what LLVM's "too large" check rejects.** Cases 09–13 were run on LLVM only, with the same definition and the same commands as 01–08, to ask whether the throw at a negative length rejects negativity or a number that does not fit the hook's size type. Cases 01 and 08 were rerun first and reproduced their committed captures byte for byte.

| Program | `index, length, value` | LLVM |
|---|---|---|
| [09](evidence-probe20-fill-09.pgm) | `0, 3, 0` | [`[0, 0]`](evidence-probe20-fill-09.llvm.out) (0) |
| [10](evidence-probe20-fill-10.pgm) | `0, 2^63 − 1, 0` | no result: killed at the 4 GiB memory cap (137) |
| [11](evidence-probe20-fill-11.pgm) | `0, 2^64 − 1, 0` | no result: killed at the 4 GiB memory cap (137) |
| [12](evidence-probe20-fill-12.pgm) | `0, 2^64, 0` | [length too large](evidence-probe20-fill-12.llvm.err) (134) |
| [13](evidence-probe20-fill-13.pgm) | `2^64, 1, 0` | [index too large](evidence-probe20-fill-13.llvm.err) (134) |

In 12 LLVM threw `[hook_LIST_fill]: Length is too large for fill: 18446744073709551616`, the message it gives at a length of −1 (01), and in 13 `Index is too large for fill: 18446744073709551616`, the message it gives at an index of −1 (07). At the lengths 2^64 − 1 and 2^63 − 1 it threw nothing and grew without bound: an uncapped first run of 10 held 40 GB after 51 s and was stopped. 10 and 11 were then run under `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 60`, which killed each at the cap. Their stdout and stderr were empty and are omitted. 12 and 13 ran under the same scope without `timeout`. At 09, a length that runs past the list's end, LLVM threw nothing and gave `ListItem(0) ListItem(0)`, where 08 (`1, 5, 0`) threw `Index out of range`.
So the "too large" throw is taken at −1 and at 2^64 alike, and not at 2^64 − 1: it rejects a number outside 0 ≤ n < 2^64, a negative one among them, and does not single out negativity.

**Part B · kk:t800-mint-kore-width.** The `width` program calls `bitwidthMInt(0p64)`.
The `signed255` program calls `MInt2Signed(Int2MInt(255):MInt{64})` (`MINT.integer` followed by `MINT.svalue`).
Its operand is an Int with no MInt literal suffix. The signed result for 255 is −1 at eight bits and 255 at 64 bits. [Width fixture](evidence-probe20-width.k) · [Width program](evidence-probe20-width.pgm) · [Conversion fixture](evidence-probe20-signed255.k) · [Conversion program](evidence-probe20-signed255.pgm)

Each edit starts from that backend's own `definition.kore` for that fixture.
The Bun script edits parsed attributes for (a) and (b). For (c) it renames the declaration and every `Sort64` sort application in the binding's definition JSON, then prints the definition through the binding.
It parses each result again and compares the full definition with the intended edit. The report records the declarations and the number of renamed applications. [Variant generator](evidence-probe20-width.variants.ts) · [Binding report](evidence-probe20-width.binding.out)

| Edit | Declaration before | Declaration after |
|---|---|---|
| a | `sort Sort64{} [nat{}("64")]` | `sort Sort64{} [nat{}("8")]` |
| b | `sort Sort64{} [nat{}("64")]` | `sort Sort64{} []` |
| c | `sort Sort64{} [nat{}("64")]` | `sort SortW{} [nat{}("64")]` |

| Text | Program | LLVM | Haskell | krust |
|---|---|---|---|---|
| orig | `width` | [codegen aborted](evidence-probe20-width-orig.llvm.codegen.err) (134) | [missing `MINT.bitwidth`](evidence-probe20-width-orig.haskell.err) (1) | [64](evidence-probe20-width-orig.krust.out) (0) |
| orig | `signed255` | [255](evidence-probe20-signed255-orig.llvm.out) (0) | [missing `MINT.integer`](evidence-probe20-signed255-orig.haskell.err) (1) | [255](evidence-probe20-signed255-orig.krust.out) (0) |
| a | `width` | [codegen aborted](evidence-probe20-width-a.llvm.codegen.err) (134) | [missing `MINT.bitwidth`](evidence-probe20-width-a.haskell.err) (1) | [64](evidence-probe20-width-a.krust.out) (0) |
| a | `signed255` | [−1](evidence-probe20-signed255-a.llvm.out) (0) | [missing `MINT.integer`](evidence-probe20-signed255-a.haskell.err) (1) | [255](evidence-probe20-signed255-a.krust.out) (0) |
| b | `width` | [matching failed](evidence-probe20-width-b.llvm.match.err) (1) | [missing `MINT.bitwidth`](evidence-probe20-width-b.haskell.err) (1) | [64](evidence-probe20-width-b.krust.out) (0) |
| b | `signed255` | [matching failed](evidence-probe20-signed255-b.llvm.match.err) (1) | [missing `MINT.integer`](evidence-probe20-signed255-b.haskell.err) (1) | [255](evidence-probe20-signed255-b.krust.out) (0) |
| c | `width` | [codegen aborted](evidence-probe20-width-c.llvm.codegen.err) (134) | [missing `MINT.bitwidth`](evidence-probe20-width-c.haskell.err) (1) | [invalid `0p64` at load](evidence-probe20-width-c.krust.err) (1) |
| c | `signed255` | [255](evidence-probe20-signed255-c.llvm.out) (0) | [missing `MINT.integer`](evidence-probe20-signed255-c.haskell.err) (1) | [unevaluated conversion](evidence-probe20-signed255-c.krust.out) (0) |

On `width`, LLVM code generation printed `MINT.bitwidth` and aborted on the original, (a) and (c). The original `kompile` reported `llvm-kompile returned nonzero exit code: 134` and exited 113.
On `signed255`, changing only the `nat` string to `"8"` changed LLVM's result from 255 to −1. Renaming the sort to `SortW` with `nat{}("64")` retained 255.
Removing `nat` stopped LLVM before code generation for both programs. The matching compiler reported `java.util.NoSuchElementException: None.get` in `SortCategory.getBitwidth`.
Haskell loaded the texts and reported a missing hook on both programs in every case, giving no width measurement.
krust returned the same integers for the original, (a) and (b). At (c) it rejected the width literal during module selection because the width sort had no numeral, and returned the concrete `MInt2Signed(Int2MInt(255))` application unevaluated in the suffix-free program.

**Reproduction.** From the worktree root, set `R` to the checkout with the pinned K install, `KRUST` to the gate binary and `PROBE20_NAPI` to the prebuilt napi module.
Run the following in Bash. Each compilation checks for at least 12 GiB available, and each invocation completes before the next one starts.

```bash
export PATH="$R/k/result/bin:$PATH" K_KOMPILE="$R/k/result/bin/kompile"
export KRUST_READING_MODE=default PROBE20_NAPI
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export GHCRTS=-N1 KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report'
ulimit -c 0
scratch=$(mktemp -d)
cp crates/k-rust/tests/fixtures/reference/hooks/evidence-probe20-*.{k,pgm,ts,kore} "$scratch/"
cd "$scratch"
preflight() {
  free -g | awk '{print} /^Mem:/ {ok=$7 >= 12} END {exit !ok}' || exit 125
}
capture() {
  local stem=$1 rc=0
  shift
  "$@" > "$stem.out" 2> "$stem.err" || rc=$?
  printf '%s exit %d\n' "$stem" "$rc"
  return "$rc"
}
for part in fill width signed255; do
  module=EVIDENCE-PROBE20-${part^^}
  for backend in llvm haskell krust; do
    dir=$part-$backend
    args=("evidence-probe20-$part.k" --main-module "$module" --syntax-module "$module-SYNTAX" -o "$dir")
    if [[ $backend == krust ]]; then cmd=("$KRUST" kcompile); else cmd=(kompile --backend "$backend"); fi
    preflight
    capture "$dir.compile" "${cmd[@]}" "${args[@]}" || [[ $dir == width-llvm && $? == 113 ]] || exit 1
  done
done
for backend in llvm haskell krust; do
  dir=fill-$backend
  for pgm in evidence-probe20-fill-*.pgm; do
    stem=${pgm%.pgm}.$backend
    if [[ $backend == krust ]]; then
      cmd=("$KRUST" krun --definition "$dir" --sort Pgm "$pgm")
    else
      kparse --definition "$dir" "$pgm" > "$stem.parsed" || exit 1
      llvm-krun -d "$dir" -c PGM "$stem.parsed" Pgm korefile --dry-run -o "$stem.init" || exit 1
      if [[ $backend == llvm ]]; then cmd=("$dir/interpreter" "$stem.init" -1 /dev/stdout)
      else cmd=(kore-exec "$dir/haskellDefinition.bin" --module EVIDENCE-PROBE20-FILL --pattern "$stem.init"); fi
    fi
    capture "$stem" "${cmd[@]}" || continue
  done
done
```

For Part B, each backend reads the same initial configuration for a given program. The depth-zero command below regenerates it from the program. [Width initial pattern](evidence-probe20-width-init.kore) · [Conversion initial pattern](evidence-probe20-signed255-init.kore)

```bash
for part in width signed255; do
  "$KRUST" krun --definition "$part-krust" --sort Pgm --depth 0 "evidence-probe20-$part.pgm" > "$part.start" || exit 1
  cmp "$part.start" "evidence-probe20-$part-init.kore" || exit 1
  for backend in llvm haskell krust; do
    bun evidence-probe20-width.variants.ts "$part-$backend" || exit 1
  done
done > evidence-probe20-width.binding.out

for variant in orig a b c; do
  for part in width signed255; do
    module=EVIDENCE-PROBE20-${part^^}
    for backend in llvm haskell krust; do
      dir=$part-$backend
      stem=evidence-probe20-$part-$variant.$backend
      def=$dir/$variant.kore
      [[ $variant == orig ]] && def=$dir/definition.kore
      if [[ $backend == llvm ]]; then
        dt=$dir/dt
        interp=$dir/interpreter
        if [[ $variant != orig ]]; then
          dt=$dir/dt-$variant
          interp=$dir/interpreter-$variant
          mkdir -p "$dt"
          preflight
          capture "$stem.match" llvm-kompile-matching "$def" qbaL "$dt" 1/2 || continue
          preflight
          capture "$stem.compile" llvm-kompile "$def" "$dt" main -o "$interp" --
        fi
        if [[ ! -x $interp ]]; then
          preflight
          capture "$stem.codegen" llvm-kompile-codegen "$def" "$dt/dt.yaml" "$dt" --output=unused.ll
          continue
        fi
        cmd=("$interp" "$part.start" -1 /dev/stdout)
      else
        cmd=(kore-exec)
        [[ $backend == krust ]] && cmd=("$KRUST" kore-exec)
        cmd+=("$def" --module "$module" --pattern "$part.start")
      fi
      capture "$stem" "${cmd[@]}" || continue
    done
  done
done
```

In Part A the omitted empty streams were LLVM stdout on 01–04 and 07–08, LLVM stderr on 05–06, and Haskell and krust stdout on all eight programs.
In Part B the omitted empty streams were Haskell stdout on every run, krust stderr on all runs except `width-c` (empty stdout), and LLVM interpreter stderr on every run that reached execution.
All compilation stdout was empty. Successful compilations and successful matching runs had empty stderr, and matching stdout was empty on both failures.
The LLVM compiler wrappers' three nonempty stderr captures for `width` (original, a, c) contain an absolute installation path. The separately captured `llvm-kompile-codegen` stderr is linked in their place. Its stdout was empty in all three runs.
The six original definitions and their edited texts carry machine-local source paths and are omitted.

## PROBE21 · LIST off its indices (kk:t356-list-off-range)

Each of the 48 programs starts a fresh interpreter and calls one of t356's six LIST hooks.
`L2` is `ListItem(1) ListItem(2)` and `L4` is `ListItem(1) ListItem(2) ListItem(3) ListItem(4)`. [K fixture](evidence-probe21-list.k) · [t356 entry](../../../../../../krs/semantics/kore/texts/t356-list-off-range/entry.toml)

The reference install is K 7.1.337. krust is the PROBE20 gate binary, version 0.8.0, in default mode (SHA-256 `dc0a4068f4d3cba7d44adc0175424d239d0a56c0f2f74a0f0a784499a7ce7c77`).
Exit codes are in parentheses. Each run went through a capped wrapper (`probe` below: a user scope with a 4 GiB memory cap, no swap, and a 300 s timeout). Each compilation used the same wrapper with 12 GiB.
In the tables, “bottom” is the complete output pattern `\bottom{SortGeneratedTopCell{}}()`. krust also wrote a no-successor warning to stderr each time it printed bottom.

**`fillList(L, index, length, value)` (`LIST.fill`).** At index zero LLVM clipped each small overrun at the list's end, including the call on `.List` (01, 05, 07, 10).
The program and LLVM stdout in 01 are byte-identical to PROBE20 case 09.
Every tested positive starting index with an overrun threw `Index out of range for fill`.
The negative indices threw `Index is too large for fill`, the same message PROBE20 recorded at index 2^64.
Haskell reported `missing hook` and krust halted at depth 0 with `unsupported hook 'LIST.fill'` on every call, including both controls. [PROBE20 case 09](evidence-probe20-fill-09.llvm.out) · [PROBE20 case 13](evidence-probe20-fill-13.llvm.err)

| Program | `L, index, length, value` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-fill-01.pgm) | `L2, 0, 3, 0` | [`ListItem(0) ListItem(0)`](evidence-probe21-fill-01.llvm.out) (0) | [missing hook](evidence-probe21-fill-01.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-01.krust.err) (1) |
| [02](evidence-probe21-fill-02.pgm) | `L2, 1, 2, 0` | [index out of range](evidence-probe21-fill-02.llvm.err) (134) | [missing hook](evidence-probe21-fill-02.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-02.krust.err) (1) |
| [03](evidence-probe21-fill-03.pgm) | `L2, 1, 3, 0` | [index out of range](evidence-probe21-fill-03.llvm.err) (134) | [missing hook](evidence-probe21-fill-03.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-03.krust.err) (1) |
| [04](evidence-probe21-fill-04.pgm) | `L2, 2, 1, 0` | [index out of range](evidence-probe21-fill-04.llvm.err) (134) | [missing hook](evidence-probe21-fill-04.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-04.krust.err) (1) |
| [05](evidence-probe21-fill-05.pgm) | `L2, 0, 5, 0` | [`ListItem(0) ListItem(0)`](evidence-probe21-fill-05.llvm.out) (0) | [missing hook](evidence-probe21-fill-05.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-05.krust.err) (1) |
| [06](evidence-probe21-fill-06.pgm) | `L4, 2, 3, 0` | [index out of range](evidence-probe21-fill-06.llvm.err) (134) | [missing hook](evidence-probe21-fill-06.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-06.krust.err) (1) |
| [07](evidence-probe21-fill-07.pgm) | `L4, 0, 6, 0` | [`ListItem(0) ListItem(0) ListItem(0) ListItem(0)`](evidence-probe21-fill-07.llvm.out) (0) | [missing hook](evidence-probe21-fill-07.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-07.krust.err) (1) |
| [08](evidence-probe21-fill-08.pgm) | `L4, 3, 2, 0` | [index out of range](evidence-probe21-fill-08.llvm.err) (134) | [missing hook](evidence-probe21-fill-08.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-08.krust.err) (1) |
| [09](evidence-probe21-fill-09.pgm) | `L4, 1, 4, 0` | [index out of range](evidence-probe21-fill-09.llvm.err) (134) | [missing hook](evidence-probe21-fill-09.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-09.krust.err) (1) |
| [10](evidence-probe21-fill-10.pgm) | `.List, 0, 1, 0` | [`.List`](evidence-probe21-fill-10.llvm.out) (0) | [missing hook](evidence-probe21-fill-10.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-10.krust.err) (1) |
| [11](evidence-probe21-fill-11.pgm) | `L2, -2, 1, 0` | [index too large](evidence-probe21-fill-11.llvm.err) (134) | [missing hook](evidence-probe21-fill-11.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-11.krust.err) (1) |
| [12](evidence-probe21-fill-12.pgm) | `L4, -1, 1, 0` | [index too large](evidence-probe21-fill-12.llvm.err) (134) | [missing hook](evidence-probe21-fill-12.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-12.krust.err) (1) |
| [13](evidence-probe21-fill-13.pgm) control | `L4, 1, 2, 0` | [`ListItem(1) ListItem(0) ListItem(0) ListItem(4)`](evidence-probe21-fill-13.llvm.out) (0) | [missing hook](evidence-probe21-fill-13.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-13.krust.err) (1) |
| [14](evidence-probe21-fill-14.pgm) control | `L4, 0, 4, 0` | [`ListItem(0) ListItem(0) ListItem(0) ListItem(0)`](evidence-probe21-fill-14.llvm.out) (0) | [missing hook](evidence-probe21-fill-14.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-14.krust.err) (1) |
| [15](evidence-probe21-fill-15.pgm) | `L2, -1, 1, 0` | [index too large](evidence-probe21-fill-15.llvm.err) (134) | [missing hook](evidence-probe21-fill-15.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-15.krust.err) (1) |
| [16](evidence-probe21-fill-16.pgm) | `L2, -3, 1, 0` | [index too large](evidence-probe21-fill-16.llvm.err) (134) | [missing hook](evidence-probe21-fill-16.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-16.krust.err) (1) |
| [17](evidence-probe21-fill-17.pgm) | `L2, 1, 5, 0` | [index out of range](evidence-probe21-fill-17.llvm.err) (134) | [missing hook](evidence-probe21-fill-17.haskell.err) (1) | [unsupported hook](evidence-probe21-fill-17.krust.err) (1) |

**`updateList(L2, index, src)` (`LIST.updateAll`).** At index zero LLVM kept the first two elements of the three-element source (03). Haskell and krust printed bottom there.
LLVM threw `Index out of range for updateAll` at the two positive small overruns and at 2^64 − 1.
The index drew a size-type message, `Length is too large for updateAll`, at −1, −3 and 2^64.
At 2^64 Haskell returned the index-zero control's list. krust printed bottom at all seven off-range points.

| Program | `index, src` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-updateall-01.pgm) | `1, ListItem(8) ListItem(9)` | [index out of range](evidence-probe21-updateall-01.llvm.err) (134) | [bottom](evidence-probe21-updateall-01.haskell.out) (0) | [bottom](evidence-probe21-updateall-01.krust.out) (0) · [warning](evidence-probe21-updateall-01.krust.err) |
| [02](evidence-probe21-updateall-02.pgm) | `2, ListItem(8)` | [index out of range](evidence-probe21-updateall-02.llvm.err) (134) | [bottom](evidence-probe21-updateall-02.haskell.out) (0) | [bottom](evidence-probe21-updateall-02.krust.out) (0) · [warning](evidence-probe21-updateall-02.krust.err) |
| [03](evidence-probe21-updateall-03.pgm) | `0, ListItem(7) ListItem(8) ListItem(9)` | [`ListItem(7) ListItem(8)`](evidence-probe21-updateall-03.llvm.out) (0) | [bottom](evidence-probe21-updateall-03.haskell.out) (0) | [bottom](evidence-probe21-updateall-03.krust.out) (0) · [warning](evidence-probe21-updateall-03.krust.err) |
| [04](evidence-probe21-updateall-04.pgm) | `-1, ListItem(8)` | [length too large](evidence-probe21-updateall-04.llvm.err) (134) | [bottom](evidence-probe21-updateall-04.haskell.out) (0) | [bottom](evidence-probe21-updateall-04.krust.out) (0) · [warning](evidence-probe21-updateall-04.krust.err) |
| [05](evidence-probe21-updateall-05.pgm) | `-3, ListItem(8)` | [length too large](evidence-probe21-updateall-05.llvm.err) (134) | [bottom](evidence-probe21-updateall-05.haskell.out) (0) | [bottom](evidence-probe21-updateall-05.krust.out) (0) · [warning](evidence-probe21-updateall-05.krust.err) |
| [06](evidence-probe21-updateall-06.pgm) control | `0, ListItem(8)` | [`ListItem(8) ListItem(2)`](evidence-probe21-updateall-06.llvm.out) (0) | [`ListItem(8) ListItem(2)`](evidence-probe21-updateall-06.haskell.out) (0) | [`ListItem(8) ListItem(2)`](evidence-probe21-updateall-06.krust.out) (0) |
| [07](evidence-probe21-updateall-07.pgm) | `2^64 − 1, ListItem(8)` | [index out of range](evidence-probe21-updateall-07.llvm.err) (134) | [bottom](evidence-probe21-updateall-07.haskell.out) (0) | [bottom](evidence-probe21-updateall-07.krust.out) (0) · [warning](evidence-probe21-updateall-07.krust.err) |
| [08](evidence-probe21-updateall-08.pgm) | `2^64, ListItem(8)` | [length too large](evidence-probe21-updateall-08.llvm.err) (134) | [`ListItem(8) ListItem(2)`](evidence-probe21-updateall-08.haskell.out) (0) | [bottom](evidence-probe21-updateall-08.krust.out) (0) · [warning](evidence-probe21-updateall-08.krust.err) |

**`range(L2, front, back)` (`LIST.range`).** LLVM threw `[hook_LIST_range_long]: Index out of range range_long` when the removals summed to three.
With either removal negative it threw `[hook_LIST_range]: Range index too large for range`.
Haskell and krust printed bottom on all four off-range calls. The three backends agreed on the controls.

| Program | `front, back` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-range-01.pgm) | `1, 2` | [index out of range](evidence-probe21-range-01.llvm.err) (134) | [bottom](evidence-probe21-range-01.haskell.out) (0) | [bottom](evidence-probe21-range-01.krust.out) (0) · [warning](evidence-probe21-range-01.krust.err) |
| [02](evidence-probe21-range-02.pgm) | `0, 3` | [index out of range](evidence-probe21-range-02.llvm.err) (134) | [bottom](evidence-probe21-range-02.haskell.out) (0) | [bottom](evidence-probe21-range-02.krust.out) (0) · [warning](evidence-probe21-range-02.krust.err) |
| [03](evidence-probe21-range-03.pgm) | `-1, 0` | [range index too large](evidence-probe21-range-03.llvm.err) (134) | [bottom](evidence-probe21-range-03.haskell.out) (0) | [bottom](evidence-probe21-range-03.krust.out) (0) · [warning](evidence-probe21-range-03.krust.err) |
| [04](evidence-probe21-range-04.pgm) | `0, -1` | [range index too large](evidence-probe21-range-04.llvm.err) (134) | [bottom](evidence-probe21-range-04.haskell.out) (0) | [bottom](evidence-probe21-range-04.krust.out) (0) · [warning](evidence-probe21-range-04.krust.err) |
| [05](evidence-probe21-range-05.pgm) control | `0, 0` | [`ListItem(1) ListItem(2)`](evidence-probe21-range-05.llvm.out) (0) | [`ListItem(1) ListItem(2)`](evidence-probe21-range-05.haskell.out) (0) | [`ListItem(1) ListItem(2)`](evidence-probe21-range-05.krust.out) (0) |
| [06](evidence-probe21-range-06.pgm) control | `1, 1` | [`.List`](evidence-probe21-range-06.llvm.out) (0) | [`.List`](evidence-probe21-range-06.haskell.out) (0) | [`.List`](evidence-probe21-range-06.krust.out) (0) |
| [07](evidence-probe21-range-07.pgm) control | `0, 2` | [`.List`](evidence-probe21-range-07.llvm.out) (0) | [`.List`](evidence-probe21-range-07.haskell.out) (0) | [`.List`](evidence-probe21-range-07.krust.out) (0) |

**`L2[i]` (`LIST.get`).** LLVM threw `std::out_of_range` with `out of range` at 2, −3 and 5. Haskell and krust printed bottom at those indices.
All three backends returned 2 at −1 and 1 at −2.

| Program | `i` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-get-01.pgm) | `2` | [out of range](evidence-probe21-get-01.llvm.err) (134) | [bottom](evidence-probe21-get-01.haskell.out) (0) | [bottom](evidence-probe21-get-01.krust.out) (0) · [warning](evidence-probe21-get-01.krust.err) |
| [02](evidence-probe21-get-02.pgm) | `-3` | [out of range](evidence-probe21-get-02.llvm.err) (134) | [bottom](evidence-probe21-get-02.haskell.out) (0) | [bottom](evidence-probe21-get-02.krust.out) (0) · [warning](evidence-probe21-get-02.krust.err) |
| [03](evidence-probe21-get-03.pgm) | `5` | [out of range](evidence-probe21-get-03.llvm.err) (134) | [bottom](evidence-probe21-get-03.haskell.out) (0) | [bottom](evidence-probe21-get-03.krust.out) (0) · [warning](evidence-probe21-get-03.krust.err) |
| [04](evidence-probe21-get-04.pgm) control | `-1` | [`2`](evidence-probe21-get-04.llvm.out) (0) | [`2`](evidence-probe21-get-04.haskell.out) (0) | [`2`](evidence-probe21-get-04.krust.out) (0) |
| [05](evidence-probe21-get-05.pgm) control | `-2` | [`1`](evidence-probe21-get-05.llvm.out) (0) | [`1`](evidence-probe21-get-05.haskell.out) (0) | [`1`](evidence-probe21-get-05.krust.out) (0) |
| [06](evidence-probe21-get-06.pgm) control | `0` | [`1`](evidence-probe21-get-06.llvm.out) (0) | [`1`](evidence-probe21-get-06.haskell.out) (0) | [`1`](evidence-probe21-get-06.krust.out) (0) |

**`L2[i <- v]` (`LIST.update`).** LLVM threw `Index out of range for update` at 2 and `Length is too large for update` at each negative index, including −1 and −2.
Haskell and krust printed bottom at all four indices. The three backends agreed on the index-zero control.

| Program | `i, v` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-update-01.pgm) | `2, 9` | [index out of range](evidence-probe21-update-01.llvm.err) (134) | [bottom](evidence-probe21-update-01.haskell.out) (0) | [bottom](evidence-probe21-update-01.krust.out) (0) · [warning](evidence-probe21-update-01.krust.err) |
| [02](evidence-probe21-update-02.pgm) | `-1, 9` | [length too large](evidence-probe21-update-02.llvm.err) (134) | [bottom](evidence-probe21-update-02.haskell.out) (0) | [bottom](evidence-probe21-update-02.krust.out) (0) · [warning](evidence-probe21-update-02.krust.err) |
| [03](evidence-probe21-update-03.pgm) | `-2, 9` | [length too large](evidence-probe21-update-03.llvm.err) (134) | [bottom](evidence-probe21-update-03.haskell.out) (0) | [bottom](evidence-probe21-update-03.krust.out) (0) · [warning](evidence-probe21-update-03.krust.err) |
| [04](evidence-probe21-update-04.pgm) | `-3, 9` | [length too large](evidence-probe21-update-04.llvm.err) (134) | [bottom](evidence-probe21-update-04.haskell.out) (0) | [bottom](evidence-probe21-update-04.krust.out) (0) · [warning](evidence-probe21-update-04.krust.err) |
| [05](evidence-probe21-update-05.pgm) control | `0, 9` | [`ListItem(9) ListItem(2)`](evidence-probe21-update-05.llvm.out) (0) | [`ListItem(9) ListItem(2)`](evidence-probe21-update-05.haskell.out) (0) | [`ListItem(9) ListItem(2)`](evidence-probe21-update-05.krust.out) (0) |

**`makeList(length, value)` (`LIST.make`).** LLVM threw `Length is too large for make` at −1 and 2^64. At 2^64 − 1 the 4 GiB cap killed it with both streams empty.
Haskell printed bottom at −1 and 2^64 − 1 and returned `.List` at 2^64.
krust printed bottom at −1. At 2^64 − 1 it wrote 13,234,946,048 bytes to stdout before the 4 GiB cap killed it.
At 2^64 krust halted at depth 1 and reported that the 65-bit length exceeds the 18446744073709551615 items a list counts on this target.

| Program | `length, value` | LLVM | Haskell | krust |
|---|---|---|---|---|
| [01](evidence-probe21-make-01.pgm) | `-1, 0` | [length too large](evidence-probe21-make-01.llvm.err) (134) | [bottom](evidence-probe21-make-01.haskell.out) (0) | [bottom](evidence-probe21-make-01.krust.out) (0) · [warning](evidence-probe21-make-01.krust.err) |
| [02](evidence-probe21-make-02.pgm) control | `0, 0` | [`.List`](evidence-probe21-make-02.llvm.out) (0) | [`.List`](evidence-probe21-make-02.haskell.out) (0) | [`.List`](evidence-probe21-make-02.krust.out) (0) |
| [03](evidence-probe21-make-03.pgm) control | `2, 0` | [`ListItem(0) ListItem(0)`](evidence-probe21-make-03.llvm.out) (0) | [`ListItem(0) ListItem(0)`](evidence-probe21-make-03.haskell.out) (0) | [`ListItem(0) ListItem(0)`](evidence-probe21-make-03.krust.out) (0) |
| [04](evidence-probe21-make-04.pgm) | `2^64 − 1, 0` | [killed at 4 GiB](evidence-probe21-make-04.llvm.status) (137) | [bottom](evidence-probe21-make-04.haskell.out) (0) | [killed at 4 GiB](evidence-probe21-make-04.krust.status) (137) |
| [05](evidence-probe21-make-05.pgm) | `2^64, 0` | [length too large](evidence-probe21-make-05.llvm.err) (134) | [`.List`](evidence-probe21-make-05.haskell.out) (0) | [result too large](evidence-probe21-make-05.krust.err) (1) |

**Reproduction.** From the worktree root, set `R` to the checkout with the pinned K install and `KRUST` to the prebuilt gate binary. Run in Bash.

```bash
set -e
probe() { systemd-run --user --scope -q -p MemoryMax="${PROBE_MEM:-4G}" -p MemorySwapMax=0 timeout "${PROBE_TIMEOUT:-300}" "$@"; }
PROBE=probe
export PATH="$R/k/result/bin:$PATH" K_KOMPILE="$R/k/result/bin/kompile"
export KRUST_READING_MODE=default
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export GHCRTS=-N1 KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report'
unset PROBE_MEM PROBE_TIMEOUT
ulimit -c 0
scratch=$(mktemp -d)
cp crates/k-rust/tests/fixtures/reference/hooks/evidence-probe21-*.{k,pgm} "$scratch/"
cd "$scratch"
module=EVIDENCE-PROBE21-LIST
for backend in llvm haskell krust; do
  free -g | awk '{print} /^Mem:/ {ok=$7 >= 20} END {exit !ok}' || exit 125
  if [[ $backend == krust ]]; then cmd=("$KRUST" kcompile); else cmd=(kompile --backend "$backend"); fi
  PROBE_MEM=12G "$PROBE" "${cmd[@]}" evidence-probe21-list.k --main-module "$module" \
    --syntax-module "$module-SYNTAX" -o "list-$backend"
done
for backend in llvm haskell krust; do
  dir=list-$backend
  for pgm in evidence-probe21-*.pgm; do
    stem=${pgm%.pgm}.$backend
    if [[ $backend == krust ]]; then
      cmd=("$KRUST" krun --definition "$dir" --sort Pgm "$pgm")
    else
      "$PROBE" kparse --definition "$dir" "$pgm" > "$stem.parsed"
      "$PROBE" llvm-krun -d "$dir" -c PGM "$stem.parsed" Pgm korefile --dry-run -o "$stem.init"
      if [[ $backend == llvm ]]; then cmd=("$dir/interpreter" "$stem.init" -1 /dev/stdout)
      else cmd=(kore-exec "$dir/haskellDefinition.bin" --module "$module" --pattern "$stem.init"); fi
    fi
    rc=0
    "$PROBE" "${cmd[@]}" > "$stem.out" 2> "$stem.err" || rc=$?
    printf '%s exit %d\n' "$stem" "$rc"
    if [[ $rc == 137 ]]; then
      { printf 'exit %d\n' "$rc"; stat -c 'stdout bytes %s' "$stem.out"; stat -c 'stderr bytes %s' "$stem.err"; } > "$stem.status"
    fi
  done
done
```

All three compilations exited 0 with empty streams. The linked captures preserve the nonempty execution streams, except for the interrupted krust output on make 04. Its status file records the exit code and both stream sizes, as does the status file for LLVM on the same program. The compiled definitions carry machine-local source paths and are omitted.

## PROBE22 · injective at a function symbol (kk:t801-injective-function-symbol)

**Haskell `kprove` used `injective` on a symbolic equality.** With `f(X) ==K f(Y)` as a guard, it proved a claim requiring `X = Y` only for the marked definition.
It also proved the corresponding claim with `Y` fixed to `c` only for the marked definition.
All three backends accepted both definitions and returned `a` for both `f(a)` and `f(b)`. [Guarded claim](evidence-probe22-cancel-claim.k) · [function remainder](evidence-probe22-cancel-claim.haskell.function.out) · [injective result](evidence-probe22-cancel-claim.haskell.injective.out)

The two K files differ by the attribute `injective` on `f`. Both have rules `f(a) => a` and `f(b) => a` and leave `f(c)` without a rule.
The t801 KORE text on branch `e5-e2` also has an explicit equation equating `f(c)` with bottom. The K fixtures test the missing-rule case.
The rewrite for `g(Z)` has guard `Z ==K f(b)`. A preliminary Haskell compilation of the unmarked definition with `g(f(b))` directly on the rule's left side exited 113 with “Illegal function symbol f on LHS of rule.”
The constructor `hold` has no rewrite rule. Its arguments make any substitution visible in a failed claim. [Function fixture](evidence-probe22-function.k) · [injective fixture](evidence-probe22-injective.k)

The reference install is K 7.1.337. krust is PROBE21's gate binary, version 0.8.0, in default mode (SHA-256 `dc0a4068f4d3cba7d44adc0175424d239d0a56c0f2f74a0f0a784499a7ce7c77`).
Each run used a 4 GiB cap, no swap, and a 300 s timeout. Each compilation used 12 GiB. All six compilations exited 0 with empty streams.
Both variants occupied the same input path at compile time and the closing bracket of the production occupied the same line and column.
For each backend, the napi binding found exactly one extra attribute on `Lblf`, the nullary `injective{}()`. The rest of the declaration matched, and every byte outside its attribute list matched, including the axioms.
The capture prints both declarations for each backend with their common Source directory abbreviated. [Binding check](evidence-probe22-compare.ts) · [declarations](evidence-probe22-declarations.out)

**Concrete programs.** Each program started a fresh executor. Every cell below has identical stdout, stderr and exit code across the two variants. Exit codes are in parentheses.

| Program | LLVM | Haskell | krust |
|---|---|---|---|
| [`f(a)`](evidence-probe22-fa.pgm) | [`a`](evidence-probe22-fa.llvm.out) (0) | [`a`](evidence-probe22-fa.haskell.out) (0) | [`a`](evidence-probe22-fa.krust.out) (0) |
| [`f(b)`](evidence-probe22-fb.pgm) | [`a`](evidence-probe22-fb.llvm.out) (0) | [`a`](evidence-probe22-fb.haskell.out) (0) | [`a`](evidence-probe22-fb.krust.out) (0) |
| [`f(c)`](evidence-probe22-fc.pgm) | [`Lblf{}(Lblc{}())`](evidence-probe22-fc.llvm.out) (113) | [two conditional branches](evidence-probe22-fc.haskell.out) (0) | [two conditional branches](evidence-probe22-fc.krust.out) (0) |
| [`g(f(a))`](evidence-probe22-ga.pgm) | [`ok`](evidence-probe22-ga.llvm.out) (0) | [`ok`](evidence-probe22-ga.haskell.out) (0) | [`ok`](evidence-probe22-ga.krust.out) (0) |
| [`g(f(b))`](evidence-probe22-gb.pgm) | [`ok`](evidence-probe22-gb.llvm.out) (0) | [`ok`](evidence-probe22-gb.haskell.out) (0) | [`ok`](evidence-probe22-gb.krust.out) (0) |
| [`g(f(c))`](evidence-probe22-gc.pgm) | [`Lblf{}(Lblc{}())`](evidence-probe22-gc.llvm.out) (113) | [two conditional branches](evidence-probe22-gc.haskell.out) (0) | [two conditional branches](evidence-probe22-gc.krust.out) (0) |

For the two programs with `c`, LLVM wrote the stuck application to stdout with empty stderr.
Haskell printed an `ok` configuration conditional on the program initializer equalling a configuration with `g(a)`, and the initializer under the negation of the existential match.
krust printed the input and `ok` under opposite conditions. For `f(c)` the test was `g(a) = f(c)`; for `g(f(c))` it was `f(c) = a`.
The six programs exercise concrete inputs on LLVM. The symbolic runs below used Haskell and krust.

**Symbolic claims.** The two `hold` claims with target `ok` expose the remaining state. The next two use the same guards and ask for equal arguments in the target.
Each cell gives the printed result and exit code. “Defined” abbreviates the printed `\ceil` predicate.

| Claim | Haskell, function | Haskell, injective | krust, identical for both |
|---|---|---|---|
| [`g(f(X)) => ok`](evidence-probe22-g-claim.k) | [Stuck, `f(X)` defined and `a ≠ f(X)`](evidence-probe22-g-claim.haskell.out) (1) | Identical (1) | [Stuck, `f(X) ≠ a`](evidence-probe22-g-claim.krust.out) (1) |
| [`g(f(c)) => ok`](evidence-probe22-gc-claim.k) | [Stuck, `f(c)` defined and `a ≠ f(c)`](evidence-probe22-gc-claim.haskell.out) (1) | Identical (1) | [Stuck, `f(c) ≠ a`](evidence-probe22-gc-claim.krust.out) (1) |
| [`hold(X,Y) => ok` if `f(X) ==K f(Y)`](evidence-probe22-eq-claim.k) | [`hold(X,Y)`, `f(X) = f(Y)`](evidence-probe22-eq-claim.haskell.function.out) (1) | [`hold(Y,Y)`](evidence-probe22-eq-claim.haskell.injective.out) (1) | [`hold(X,Y)`, `f(Y)` defined, `f(X) = f(Y)`](evidence-probe22-eq-claim.krust.out) (1) |
| [`hold(X,c) => ok` if `f(X) ==K f(c)`](evidence-probe22-eqc-claim.k) | [`hold(X,c)`, no printed condition](evidence-probe22-eqc-claim.haskell.function.out) (1) | [`hold(c,c)`](evidence-probe22-eqc-claim.haskell.injective.out) (1) | [`hold(X,c)`, `f(c)` defined, `f(X) = f(c)`](evidence-probe22-eqc-claim.krust.out) (1) |
| [`hold(X,Y) => hold(Y,Y)` if `f(X) ==K f(Y)`](evidence-probe22-cancel-claim.k) | [Failed, `X ≠ Y` and `f(X) = f(Y)`](evidence-probe22-cancel-claim.haskell.function.out) (1) | [Proved, `\top`](evidence-probe22-cancel-claim.haskell.injective.out) (0) | [Failed, `Y ≠ X` and the guard remains](evidence-probe22-cancel-claim.krust.out) (1) |
| [`hold(X,c) => hold(c,c)` if `f(X) ==K f(c)`](evidence-probe22-cancelc-claim.k) | [Failed, `X ≠ c`](evidence-probe22-cancelc-claim.haskell.function.out) (1) | [Proved, `\top`](evidence-probe22-cancelc-claim.haskell.injective.out) (0) | [Failed, `c ≠ X` and the guard remains](evidence-probe22-cancelc-claim.krust.out) (1) |

Neither prover printed `X = b` for the `g(f(X))` claim. Both fixtures rewrite `f(b)` to `a`, and the concrete `g` rule also reaches `ok` for `X = a`.
For the four `hold` claims, changing the attribute changed Haskell stdout in all four cases and stderr and exit code in the two proofs that succeeded.
All six krust claim pairs were byte-identical.

**Bare equality as a symbolic start.** For each of the two KORE predicates, `kore-exec` execution without a rewrite-depth limit exited 1 with “Expected function-like term” at `\top`.
At depth zero it returned the input equality (0) and warned that the depth limit was exceeded. Each pair had identical streams and status. [Two-variable input](evidence-probe22-eq.pattern) · [error](evidence-probe22-eq.bare.err) · [depth-zero result](evidence-probe22-eq.depth0.out) · [input with c](evidence-probe22-eqc.pattern) · [error](evidence-probe22-eqc.bare.err) · [depth-zero result](evidence-probe22-eqc.depth0.out)

**Reproduction.** From the worktree root, set `R` to the checkout with the pinned K install and napi binding, and `KRUST` to the gate binary. Run in Bash.
The measurements used the lane's `probe-run.sh` as `PROBE`. The inline wrapper supplies the same user-scope caps.
The comparison records both exit codes and compares stdout and stderr separately. A shared capture holds identical bytes for both variants. A variant suffix identifies a differing nonempty stream. [All pairwise comparisons](evidence-probe22-pairs.status)

```bash
set -eu
probe() { systemd-run --user --scope -q -p MemoryMax="${PROBE_MEM:-4G}" -p MemorySwapMax=0 timeout "${PROBE_TIMEOUT:-300}" "$@"; }
PROBE=probe
unset PROBE_MEM PROBE_TIMEOUT
ulimit -c 0
export PATH="$R/k/result/bin:$PATH" K_KOMPILE="$R/k/result/bin/kompile" KRUST_READING_MODE=default
export PROBE22_NAPI="${PROBE22_NAPI:-$R/crates/k-rust-napi/k-rust.linux-x64-gnu.node}"
export K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:ActiveProcessorCount=2'
export GHCRTS=-N1 KORE_EXEC_OPTS='--disable-log-timestamps --no-bug-report'
F=$PWD/crates/k-rust/tests/fixtures/reference/hooks
scratch=$(mktemp -d)
cd "$scratch"
cp "$F"/evidence-probe22-{*.pgm,*.pattern,*-claim.k} .
module=EVIDENCE-PROBE22
capture() {
  local stem=$1 rc=0
  shift
  "$PROBE" "$@" > "$stem.out" 2> "$stem.err" || rc=$?
  echo "$rc" > "$stem.status"
}
for v in function injective; do
  mkdir "$v"
  cp "$F/evidence-probe22-$v.k" probe22.k
  for b in llvm haskell krust; do
    free -g | awk '{print} /^Mem:/ {ok=$7 >= 20} END {exit !ok}' || exit 125
    if [[ $b == krust ]]; then cmd=("$KRUST" kcompile); else cmd=(kompile --backend "$b"); fi
    PROBE_MEM=12G capture "$v/$b.compile" "${cmd[@]}" probe22.k --main-module "$module" --syntax-module "$module-SYNTAX" -o "$b"
    [[ $(<"$v/$b.compile.status") == 0 ]]
    mv "$b" "$v/"
    dir=$v/$b
    for p in evidence-probe22-*.pgm; do
      stem=$v/${p%.pgm}.$b
      if [[ $b == krust ]]; then
        cmd=("$KRUST" krun --definition "$dir" --sort A "$p")
      else
        "$PROBE" kparse --definition "$dir" "$p" > "$stem.parsed"
        "$PROBE" llvm-krun -d "$dir" -c PGM "$stem.parsed" A korefile --dry-run -o "$stem.init"
        if [[ $b == llvm ]]; then cmd=("$dir/interpreter" "$stem.init" -1 /dev/stdout)
        else cmd=(kore-exec "$dir/haskellDefinition.bin" --module "$module" --pattern "$stem.init"); fi
      fi
      capture "$stem" "${cmd[@]}"
    done
  done
  for q in eq eqc; do
    cmd=(kore-exec "$v/haskell/haskellDefinition.bin" --module "$module" --pattern "evidence-probe22-$q.pattern")
    capture "$v/evidence-probe22-$q.bare" "${cmd[@]}"
    capture "$v/evidence-probe22-$q.depth0" "${cmd[@]}" --depth 0
  done
  for q in g gc eq eqc cancel cancelc; do
    spec=evidence-probe22-$q-claim.k
    stem=$v/${spec%.k}
    KORE_EXEC_OPTS="$KORE_EXEC_OPTS --log-level error" capture "$stem.haskell" kprove "$spec" \
      --definition "$v/haskell" --spec-module "PROBE22-${q^^}" --output kore --color off --warnings none
    capture "$stem.krust" "$KRUST" kprove "$spec" --definition-module "$module" --main-module "PROBE22-${q^^}" --warnings none
  done
done
"$PROBE" bun "$F/evidence-probe22-compare.ts" > declarations.out
cmp declarations.out "$F/evidence-probe22-declarations.out"
for p in function/*.{parsed,init}; do cmp "$p" "injective/${p#function/}"; done
export LC_ALL=C
same() { if cmp -s "$1" "$2"; then echo identical; else echo different; fi; }
{
  echo 'run function-exit injective-exit stdout stderr'
  for s in function/*.status; do
    run=${s#function/}
    run=${run%.status}
    printf '%s %s %s %s %s\n' "${run#evidence-probe22-}" "$(<"$s")" "$(<"injective/$run.status")" \
      "$(same "function/$run.out" "injective/$run.out")" "$(same "function/$run.err" "injective/$run.err")"
  done
} > pairs.status
cmp pairs.status "$F/evidence-probe22-pairs.status"
for s in function/evidence-probe22-*.status; do
  run=${s#function/}
  for v in function injective; do
    for ext in out err; do
      base=${run%.status}
      expected=$F/$base.$ext
      [[ -f $F/$base.$v.$ext ]] && expected=$F/$base.$v.$ext
      [[ -f $expected ]] || expected=/dev/null
      cmp "$v/$base.$ext" "$expected"
    done
  done
done
```

A second run from a fresh scratch directory reproduced every recorded exit code and stream. The compiled definitions carry machine-local source paths and are omitted.

## PROBE23 · String2JSON at t805's points (kk:t805-json-valid-text-edges)

LLVM was measured on 2026-11-30 with K 7.1.337 (`4a46d123`) and llvm-backend 0.1.140. Each sample ran in a fresh interpreter. The fixture passes each input through a total identity function, `s` or `j`, so the frontend cannot fold the call. Haskell has no JSON builtin, and krust does not evaluate `JSON.string2json`, so neither was run. [Fixture](evidence-t805-cases.k) · [LLVM stdout](evidence-t805-cases.llvm.out) · [LLVM stderr](evidence-t805-cases.llvm.err) · [Catalogue entry](../../../../../../krs/semantics/kore/texts/t805-json-valid-text-edges/entry.toml)

Each stdout label gives the sample and krun's exit status. Stderr labels only the samples that wrote to it. Local paths are replaced by `<k-install>` and `<scratch>`.

| Samples | Call | LLVM |
|---|---|---|
| 1–3 | `String2JSON("{\"a\":1,\"a\":2}")`, `JSON2String({ "a" : 1 , "a" : 2 })`, and the round trip | `{ "a" : 1 , "a" : 2 , .JSONs }`, keeping both members in order. Both string results are `"{\"a\":1,\"a\":2}"` |
| 4–5 | `String2JSON("1e400")`, and `JSON2String` of it | abort, exit 255 |
| 6–8 | `String2JSON("\"\\ud800\"")`, `JSON2String` of it, and `lengthString` of it cast to `String` | abort, exit 255 |
| 21–22 | `String2JSON("\"\\udc00\"")` and `lengthString` of it | `"\xed\xb0\x80"`, length 3 |
| 11–12 | Controls `"\"\\u0041\""` and `"\"\\ud800\\udc00\""` | `"A"`, and `"\xf0\x90\x80\x80"` (U+10000 as its four UTF-8 bytes) |
| 9, 10, 20 | `"1e3"`, `"1e308"`, `"1e340"` | `0.72900000000000000e3`, `0.80666443043299347e294`, abort |
| 13–19 | `String2JSON("1e3") ==Float 1000.0`, `Float2String` of it, `"1000.0"`, `"2e3"`, `"1.5"`, `"1000"`, `"9e1"` | `false`, `"0.72900000000000000e3"`, 729, 1458, 1.5555555555555556, Int `1000`, 0.0 |

**Aborts.** Each abort is a SIGABRT of the interpreter. It writes no diagnostic and no result, krun's printer then fails on the empty result file, and krun exits 255. Under gdb, sample 4 aborts in `abort()` called from `hook_JSON_string2json` (`runtime/json/json.cpp:274`), from `apply_rule_179` and `take_steps`. With core dumps enabled, each abort takes over a minute while a core of about 21 GB is written, so the reproduction sets `ulimit -c 0`.

**Lone surrogates.** A lone high surrogate escape is refused (6–8). A lone low surrogate escape is not refused (21–22): the String holds three characters, the bytes 0xED 0xB0 0x80, which are U+DC00 encoded as if it were a scalar value.

**Numbers.** LLVM reads every JSON number written with a fraction or an exponent in base 9: `1e3` and `1000.0` give 9³ = 729, `2e3` gives 1458, `1.5` gives 1 + 5/9, and `9e1` gives 0. `==Float` with 1000.0 is `false` (13), so the value itself differs, not only its printing. An integer without a fraction or exponent is read as an Int in decimal (18). The aborts follow binary64's decimal range: `1e308` returns 9³⁰⁸ and `1e340` aborts.

**Reproduction.** Set `R` to the checkout containing the pinned install. From the worktree root:

```bash
K="$R/k/result/bin"
F=$PWD/crates/k-rust/tests/fixtures/reference/hooks
scratch=$(mktemp -d)
cd "$scratch"
cp "$F/evidence-t805-cases.k" .
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
  "$K/kompile" evidence-t805-cases.k --backend llvm --main-module EVIDENCE-T805 \
  --syntax-module EVIDENCE-T805-SYNTAX -o t805.llvm-kompiled
: > out; : > err
for n in $(seq 1 22); do
  [ "$(free -g | awk '/^Mem:/ {print $7}')" -ge 8 ] || exit 2
  echo "sample($n)" > in.pgm
  ( ulimit -c 0
    timeout -s KILL 60 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
      "$K/krun" --color off -d t805.llvm-kompiled in.pgm > o.txt 2> e.txt )
  r=$?
  echo "# $n sample($n) (exit $r)" >> out
  cat o.txt >> out
  if [ -s e.txt ]; then
    echo "# $n sample($n) (exit $r)" >> err
    sed -e "s#$(readlink -f "$K/..")#<k-install>#g" -e "s#$scratch#<scratch>#g" \
        -e 's#/tmp/\.krun-[A-Za-z0-9-]*#<scratch>#g' -e 's#tmp\.in\.[A-Za-z0-9]*#input.kore#g' e.txt >> err
  fi
done
cmp out "$F/evidence-t805-cases.llvm.out"
diff <(grep -v 'Aborted' err) <(grep -v 'Aborted' "$F/evidence-t805-cases.llvm.err")
```

The `Aborted` lines carry a process id, so the last check leaves them out. The compilation wrote nothing to stdout or stderr.

## PROBE24 · Two priority attributes in either order (kk:t410-two-priority-attributes)

LLVM was measured on 2026-11-30 with K 7.1.337 and llvm-backend 0.1.140, through the native flow's LLVM leg, `krs/semantics/kore/native/adapters/llvm-direct.mts`. That adapter compiles a hand-written KORE text with `llvm-kompile-matching` and `llvm-kompile`, then runs its search interpreter from the start. kompile cannot be used: the K frontend refuses a duplicate attribute, so the text exists only as hand-written KORE. Haskell refuses both texts. Its kore-rpc verifier reports "duplicate attribute: priority" (record32's compare at main abee0a85a2: t410-two-priority-attributes, reference-k-direct, could-not-apply). [Swapped text](evidence-probe24-swapped.kore) · [LLVM answers](evidence-probe24.llvm.out) · [Catalogue entry](../../../../../../krs/semantics/kore/texts/t410-two-priority-attributes/entry.toml)

The two texts are identical except for one axiom's attribute list. At SortS{}, r = a => b carries two priority attributes, and r' = a => c carries none, so its number is 50. The start is a. With r at 40 the end is {b}; with r at 60, r' is tried first and the end is {c}.

| Text | r's attributes | LLVM's end |
|---|---|---|
| `krs/semantics/kore/texts/t410-two-priority-attributes/t410-two-priority-attributes.kore` | `[priority{}("40"), priority{}("60")]` | {b}: r at 40 |
| `evidence-probe24-swapped.kore` | `[priority{}("60"), priority{}("40")]` | {c}: r at 60 |

So LLVM gives the axiom its first-listed priority, not its smaller or larger one. Swapping two attributes changes its answer, although KORE says that "The order of attributes is _never_ significant" (`haskell-backend/docs/kore-syntax.md:229`). The source has a likely cause: llvm-backend's `attribute_set` stores attributes in a `std::map<std::string, ...>` (`include/kllvm/ast/attribute_set.h:32-33`), and `attribute_set::add` inserts with `emplace` (`lib/ast/attribute_set.cpp:79-82`), which keeps the first value for a repeated key. Whether the decision-tree generator reads the same set was not checked.

**Reproduction.** Run from `krs/semantics/kore/native` at a checkout holding the pinned install. `BIND` is a built k-rust napi binding (`k-rust.linux-x64-gnu.node`), and `DEF` is krust's kcompile of `kore.k`, the native flow's definition.

```bash
F=../../../../crates/k-rust/tests/fixtures/reference/hooks
T=../texts/t410-two-priority-attributes
export LLVM_DIRECT_BINDING="$BIND" KORE_K_KRUST_DEFINITION="$DEF" K_KOMPILE="$R/k/result/bin/kompile"
for v in "$T/t410-two-priority-attributes.kore" "$F/evidence-probe24-swapped.kore"; do
  python3 -c 'import json,sys; print(json.dumps({"protocol":"kink-implementation/6","inputs":{"DEF":{"$text":open(sys.argv[1]).read()},"PGM":{"$text":open(sys.argv[2]).read()},"MODULE":{"$text":"T410-TWO-PRIORITY-ATTRIBUTES"}}}))' "$v" "$T/start.kore" \
    | ( ulimit -c 0; bun adapters/llvm-direct.mts )
done
```

Each answer is one JSON line. Its `cells.answer` holds the finals, which are the [LLVM answers](evidence-probe24.llvm.out) without their `#` labels. The adapter wrote nothing to stderr.

## PROBE25 · RangeMap at bounds and keys that are not Int (kk:t467-rangemap-inclusion (6))

LLVM was measured on 2026-11-30 with K 7.1.337 and llvm-backend 0.1.140. Each sample ran in a fresh interpreter. Every bound and key is written through a total identity function, `idk`, so the frontend cannot fold the call. A range is built through the symbol's label, `RangeMap:Range`, by the helper `r`, because the outer parser reads a bracket in a rule body as the start of an attribute list. Haskell has no RANGEMAP builtin (domains.md:474), so it was not run. [Fixture](evidence-t467-nonint.k) · [LLVM stdout](evidence-t467-nonint.llvm.out) · [LLVM stderr](evidence-t467-nonint.llvm.err) · [Catalogue entry](../../../../../../krs/semantics/kore/texts/t467-rangemap-inclusion/entry.toml)

| Samples | Call | LLVM |
|---|---|---|
| 1–2 | `size` of `["a", "z") r\|-> 1`, and `orDefault` at key `"m"` | abort, exit 255 |
| 3 | `size` of `[false, true) r\|-> 1` | abort, exit 255 |
| 4–5 | `size` of `[0, "z") r\|-> 1`, and `5 in_keys` of it | "Insert empty range in range map", then abort, exit 255 |
| 10–12 | `size` of `["a", 5) r\|-> 1`, `3 in_keys` and `-7 in_keys` of it | `1`, `true`, `true` |
| 6–8 | `[0, 10) r\|-> 1` at the key `"m"`: `orDefault 0`, `in_keys`, lookup | `0`, `false`, abort, exit 255 |
| 9 | Control: `[0, 10) r\|-> 1` at the key `5` | `1` |

**Ordering.** The range map orders keys with `hook_KEQUAL_lt` (`include/runtime/header.h:74-76`, `runtime/collections/kelemle.cpp:217-272`), whose comment begins "We arbitrarily impose the following ordering" (line 210). It orders leaves by pointer, strings lexicographically, and symbols by tag and then child by child. It compares only Int children, and every other child kind calls `abort(); // Implement when needed.`. So String and Bool bounds abort (1–3). A String bound and an Int bound compare by the tags of their two injections, which makes `[0, "z")` empty (4–5, `include/runtime/collections/rangemap.h:384`) and `["a", 5)` hold every Int below 5 (10–12). Each abort is a SIGABRT of the interpreter, which writes no result.

**Reproduction.** As for PROBE23, with `evidence-t467-nonint.k`, main module `EVIDENCE-T467-NONINT`, syntax module `EVIDENCE-T467-NONINT-SYNTAX`, output directory `t467.llvm-kompiled`, and samples 1 to 12. The `Aborted` lines' process ids are replaced by `PID`.

## PROBE26 · Bytes literals and the latin1 map (kk:t405-hook-attribute (12), kk:t461-bytes-string-char-map)

[evidence-bytesdv.k](evidence-bytesdv.k) measures what a Bytes literal denotes, and Bytes2String and String2Bytes at t461's points. It was kompiled with K 7.1.337 for each backend (main module `PROBE`, syntax module `PROBE-SYNTAX`) and run with `krun` at `probe(0)` and at `probe(1)` (2026-11-30). The observations are numbered 01-22 in the file's comments.

**probe(0), observations 01-20.** [Haskell](evidence-bytesdv-p0.haskell.out) and [LLVM](evidence-bytesdv-p0.llvm.out) print the same bytes.
- `b"ab"` is the bytes 97 and 98: `Bytes2Int(b"ab", BE, Unsigned)` is 24930, its length 2, and `[0]` and `[1]` are 97 and 98.
- `b"\xff"` is 255. `b"\xff\x00\t"` has length 3, and its `[2]` is 9. `b"\\\""` is 92 and 34.
- Written back, `Int2Bytes(2, 24930, BE)` is `b"ab"`, `Int2Bytes(3, 16711680, BE)` is `b"\xff\x00\x00"`, and `Int2Bytes(1, 0, BE)` is `b"\x00"`.
- `Bytes2String(b"\xc3\xa9")` has length 2, with code points 195 and 169, and `Bytes2String(b"\xff")` is code point 255.
- `String2Bytes("\xe9")` is `b"\xe9"`, of length 1. `String2Bytes("ab")` is `b"ab"`, and `Bytes2String(b"ab")` is `"ab"`.

**probe(1), observations 21-22: `String2Bytes("Ā")`.**
- Haskell stops in `encode8Bit` ("expected 8-bit value, found: 256"; [stderr](evidence-bytesdv-p1.haskell.err), temporary paths shown as `<scratch>`).
- LLVM gives the two bytes `b"\xc4\x80"`, the code point's UTF-8 ([stdout](evidence-bytesdv-p1.llvm.out)).

**The kompiled domain values.** [evidence-bytesdv-dvs.ts](evidence-bytesdv-dvs.ts) reads the Haskell-kompiled `definition.kore` through the napi binding (`parseKoreDefinitionNative`, `sentences()`) and lists each `\dv` at `SortBytes` with the code points of its decoded string. It was run as `bun evidence-bytesdv-dvs.ts <binding>/native.js <dir>/definition.kore SortBytes`, with the binding k-rust-bind/f7df283e4c. [The listing](evidence-bytesdv-dvs.out) shows that kompile writes `b"ab"` as a `\dv` decoding to [97, 98], `b"\xff"` to [255], `b"\xff\x00\t"` to [255, 0, 9], `b"\\\""` to [92, 34] and `b"\xc3\xa9"` to [195, 169].

## PROBE27 · The numeral of Int2String and Base2String (kk:t466-string-int-conversions-off-syntax (9))

[evidence-numeral.k](evidence-numeral.k) measures whether Int2String and Base2String write leading zeros. It was kompiled with K 7.1.337 for each backend (main module `PROBE`, syntax module `PROBE-SYNTAX`) and run with `krun` at `probe(0)` (2026-11-30). The observations are numbered 01-13 in the file's comments. [Haskell](evidence-numeral.haskell.out) and [LLVM](evidence-numeral.llvm.out) print the same bytes, with no leading zero anywhere.
- Int2String gives `"7"`, `"0"` and `"-7"`, then `"123456789012345678901234567890"`, and `"0"` at `-0`.
- Base2String gives `"101"` (5 in radix 2), `"0"` (0 in radix 2), `"ff"` (255 in radix 16), `"-101"` (-5 in radix 2), `"z"` (35 in radix 36) and `"10"` (8 in radix 8).
- `lengthString` is 1 for `Int2String(7)` and 3 for `Base2String(5, 2)`.

## PROBE28 · A domain value whose string names no element of its sort's domain (kk:t815-dv-outside-domain)

Eight hand-written KORE texts, each a module `DVLIT` with one total function `Lbla` and one axiom equating `Lbla{}()` to a `\dv`. They differ only in the `\dv` and its sort's declaration. Each was loaded with `kore-exec` 0.1.155 (K 7.1.337) at the start `Lbla{}()` ([dvlit-start.kore](dvlit-start.kore)), as `kore-exec dvlit-<name>.kore --module DVLIT --pattern dvlit-start.kore --output OUT +RTS -M1g -RTS`, on 2026-11-30. The five refused texts were refused at that heap size. The three accepted texts (control, Float, hasDomainValues) stopped there with "heap overflow", so they were run again at `+RTS -M6g -RTS`, and the table shows that second run. In the table, a refusal is kore-exec's `ErrorVerify` at definition load, exit 1, with the line of its message that names the cause. Process ids are not shown.

| Text | The `\dv` and its sort | kore-exec |
|---|---|---|
| [dvlit-int-7.kore](dvlit-int-7.kore) | control: `"7"` at a sort hooked `INT.Int` | exit 0, `\dv{SortInt{}}("7")` |
| [dvlit-int-7.0.kore](dvlit-int-7.0.kore) | `"7.0"` at `INT.Int` | refused: "Verifying builtin sort 'INT.Int': While parsing domain value: ... unexpected '.' expecting digit or end of input" |
| [dvlit-int-empty.kore](dvlit-int-empty.kore) | `""` at `INT.Int` | refused: "Verifying builtin sort 'INT.Int': ... unexpected end of input expecting '+', '-', or integer" |
| [dvlit-bool-1.kore](dvlit-bool-1.kore) | `"1"` at `BOOL.Bool` | refused: "Verifying builtin sort 'BOOL.Bool': ... unexpected '1' expecting \"false\" or \"true\"" |
| [dvlit-float-f.kore](dvlit-float-f.kore) | `"f"` at `FLOAT.Float` | exit 0, `\dv{SortFloat{}}("f")` |
| [dvlit-bytes-u0100.kore](dvlit-bytes-u0100.kore) | `"Ā"` at `BYTES.Bytes` | refused: "Verifying builtin sort 'BYTES.Bytes': ... unexpected 'Ā' expecting 8-bit value or end of input" |
| [dvlit-nohook.kore](dvlit-nohook.kore) | `"x"` at a sort with no attribute | refused: "Sorts used with domain value must have the hasDomainValues attribute." |
| [dvlit-hdv.kore](dvlit-hdv.kore) | `"x"` at a sort with `hasDomainValues{}()` and no hook | exit 0, `\dv{SortT{}}("x")` |

The kore engine verifies a `\dv` at load by its sort's hook. The messages name the builtin sorts INT.Int, BOOL.Bool and BYTES.Bytes. From the source, `haskell-backend/kore/src/Kore/Builtin/` has modules for Int, Bool and InternalBytes but none for Float, which fits `"f"` being loaded as written. A sort with no `hasDomainValues` attribute holds no `\dv` at all.

LLVM was not measured. `llvm-kompile-matching dvlit-int-7.0.kore qbaL DT 1` writes its decision trees with exit 0. `llvm-kompile dvlit-int-7.0.kore DT main` aborts with `std::out_of_range` (`map::at`), and so does the control `dvlit-int-7.kore`. Since the control aborts the same way, the abort says nothing about the `\dv`: the hand-written text likely lacks something the code generator expects from a kompiled text (not investigated). The booster (`kore-rpc-booster`) was not run.

## PROBE29 · FLOAT.rat2float to nearest (kk:t537-rat2float-nearest, row rat2float-above-range)

[evidence-rat2float.k](evidence-rat2float.k) measures the hook `FLOAT.rat2float` at 21 probes: t537's four points, ties to even at binary32 and binary64 (4), the overflow threshold MAX plus half a unit in its last place and one below it (5), half and three halves of the least subnormal (4), and a tiny negative and 0 (4). It was kompiled with K 7.1.337 for the LLVM backend (main module `R2F`; kompile warned that `R2F-SYNTAX` is missing and used `R2F`) and run with `krun` on an empty program (2026-11-30). Haskell was not run. Each probe is `r(Label, Value, Value ==Float Expected, signFloat(Value))`, and the hook is applied through the variables of the function `c`, so kompile's constant folder, which has no `FLOAT.rat2float`, never meets a ground application. [LLVM stdout](evidence-rat2float.llvm.out) · [LLVM stderr](evidence-rat2float.llvm.err) (empty) · [Catalogue entry](../../../../../../krs/semantics/kore/texts/t537-rat2float-nearest/entry.toml)

All 21 comparisons with the expected value are `true`, and each sign is the expected one.
- t537's points: 1/2 at binary64 is 0.5; 3, 7/4 and 1/3 at binary32 are 3.0f, 1.75f and 0.33333334f.
- Ties go to the even significand: (2^24+1)/2^24 is 1.0f, and (2^24+3)/2^24 is 1 + 2^-22 (`0.100000024e1f`), the even neighbour two floats above 1.0f; likewise at binary64 with 2^53 (1.0 and 1 + 2^-51).
- Overflow: MAX plus half a unit in its last place is `Infinityf` at binary32 and `Infinity` at binary64, and its negation `-Infinityf`. That is overflow-to-infinity, the decided default of row rat2float-above-range. One below the threshold is MAX.
- Underflow: half the least subnormal is `+0`, and three halves of it twice the least subnormal, at both formats.
- Sign of zero: a tiny negative is `-0` at both formats, and 0 is `+0`.

**Reproduction.** Kompile `evidence-rat2float.k` with `--backend llvm` and main module `R2F`, then run `krun` on a one-byte program file.
