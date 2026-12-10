# Silent hook graphs in SchemaFallback

For a registry signature and a tuple of its argument sorts, the silent disjunct of
`Faithful.ΓFallback` emits a graph exactly when `hook f vs = some none` and
`silent f vs = true`. Its right side is the denotation of the supplied hook
parameter's result if that result has the declared sort, and bottom otherwise.
Under the parser's `HookParams.none` every such graph asserts an empty denotation.
`TieCheck.silentBottomAt` also checks ownership of the **whole equality**.
A constant function giving a different well-sorted result changes the graph at
the same point. Quantifying over interpretations of the KORE text does not choose
the parser's hook parameter.

The table enumerates `Hooks.silentTable`. Each row describes **only calls with a
missing fixed hook result**, under the signature and silence tests above. “No row”
means that [open-points.toml](../open-points.toml) has no decided no-value reading
for that case. A named default supports the equality **under that reading**.
The defaults in `TieCount.defaultKeys` do not choose a silent hook graph. For scalar literal arguments `Spec.hookLitAxiom?_silent`
shows that t405 emits no sentence at the point. Its literal convention requires
literal argument and result sorts, which excludes the LIST and RANGEMAP cases.
An independently written sentence can still settle a call in a particular text.

| Fixed hook(s) | Argument region at which the parsed graph asserts bottom | Registry reading at the stated point |
| --- | --- | --- |
| `listGet` | For size K, i < −K or i ≥ K. Negative indices within the list count from the end. | `list-off-range#no-value` |
| `listRange` | Front or back count negative, or their sum > K. | `list-off-range#no-value` |
| `listSet`, `listMake` | Set at i < 0 or i ≥ K. Make with negative length. | `list-off-range#no-value` |
| `listUpdateAll`, `listFill` | Start i < 0 or i + N > K, N the source size or fill length. | `list-off-range#no-value` |
| `listFill` | Negative fill length by itself, e.g. i = 0, N = −1 on the empty list. | No row explicitly covers this additional guard. The registry says “every off-range point”, but its t356 subject specifies i < 0 or i + N > K for fill. |
| `rmConcat`, `rmLookup`, `rmFindRange` | Two range maps overlap. Lookup or find-range asks for a key absent from the map. In particular, a KItem outside Int cannot occur among the keys of a proper range map. | `rangemap-off-domain#no-value` |
| `rmElem` | The range fails to decode as a range constructor with two Int bounds. With two Int bounds a proper interval gives the singleton map, and an empty or reversed interval gives bottom under every hook parameter. | No row for a malformed range. `rangemap-empty-range-element#empty-range-no-value` covers the fixed bottom at Int bounds. |
| `rmUpdate`, `rmRemove`, `rmRemoveAll` | An improper range, including an improper member of the removal set. Removal also misses when a requested proper interval contains no key of the map. | `rangemap-update-improper-range#update-no-value` covers an empty or reversed Int range at the update. The removals there take no row: t717 (2) settles them at the map unchanged (KCore's rel51 dropped `rangemap-remove-improper-range`, decided `rest` before). |
| `intPow`, `intPowMod` | Negative exponent, base other than ±1. For modular power the modulus must be nonzero. | `int-pow-negative#no-value`, `int-powmod-negative#no-value` respectively |
| `stringChr`, `stringOrd` | Number below 0 or above 0x10FFFF, or string length other than one code point. | No row: `kk:t174-chr-off-range` settles no value there, so this silence is weaker than the text. |
| `stringChr` | Surrogate code points U+D800 through U+DFFF. | `string-surrogate-code-points#scalar-values-only` (`kk:t712-chrchar-surrogate`'s readings alias `kk:t802-string-surrogate-characters`'s). |
| `stringReplace` | Negative replacement count, or an empty needle with count greater than the source length. | `replace-negative-count#no-value` and `replace-empty-needle#rest` respectively |
| `stringFind`, `stringFindChar` | Negative start, with a nonempty character set for find-char. Beyond the source length both return −1. | `find-negative-index#rest` |
| `stringRfind`, `stringRfindChar` | Negative start, with a nonempty character set for rfind-char. For rfind-string an empty needle is also silent beyond the source length. | `rfind-below-zero#rest` covers negative starts. See `rfind-direction#at-or-before` and `search-at-length#rest` for the empty-needle endpoint. |
| `string2Bool` | A spelling other than “true” and “false”. | No row |
| `stringCountAll`, `stringReplaceAll` | Empty needle at a total declaration. | `count-empty-needle#rest` and `search-at-length#rest` share an endpoint choice. `quantifiedRestGraphs` supplies the corresponding graph. |
| `bytesReplaceAt` | Empty replacement at a start below zero or past the destination length. Every start in the closed bounds returns the destination for an empty replacement. | `replaceat-empty-off-range#rest` |
| `bytesMemset` | Positive count, nonnegative start and start + count greater than the destination length. | `memset-bounds#no-value` |
| `bytesMemset` | Positive count, run wholly inside the destination (end may equal its length), and value outside [−128,127]. | `memset-value-range#letter` |
| `bytesMemset` | Zero count and value outside [−128,127], at any start. | `memset-empty-value-range#letter` covers starts inside the destination (0 ≤ start < length). At the end or outside the bounds the same tuple is silent, beyond that row's scope. |
| `bytes2Int`, `int2Bytes` | Foreign Endianness or Signedness constructor. For the length-taking Int2Bytes, also a negative length. | `bytes-conversion-added-enum-constructor#described` covers foreign constructors. Bytes2Int has no missing answer at `shapesOK`. |
| `floatRound`, `int2Float`, `floatMaxValue`, `floatMinValue` | Requested precision or exponent-field width ≤ 0. | `float-format-nonpositive-field#no-value` |
| Same four heads, positive target fields | A missing conversion or format extremum. | See `float-inexact-conversion` and `float-min-value-off-domain` for the corresponding points. |
| `floatAdd`, `floatSub`, `floatMul`, `floatDiv`, `floatRem` | Argument or result cases with no fixed answer. Exact zero sums and differences have a fixed sign. Division by a signed zero has a fixed answer. | See `float-arith-mixed-formats`, `float-zero-result-sign`, `float-zero-divisor`, `float-inexact-arithmetic-rounding` and the five `float-rem-*` rows of `kk:t809-float-rem-special-operands`; the quotient tie is `kk:t146-float-rem-tie`'s settled quotient-2. |
| `floatFloor`, `floatCeil`, `floatTrunc` | Either zero, NaN, or an integer result without a fixed encoding. Floor has a fixed answer at either infinity. | `float-floor-infinity#signed-limits` covers that floor case. |
| `floatSqrt`, `floatIsInfinite` | Square root without a represented positive exact root, or an unsuccessful format-specific is-infinite test. | See `float-isinfinite-at-infinity-tokens` for the comparison with the infinity tokens. |
| Any listed head | A well-sorted tuple outside the value shapes described by the relevant ruling, if it passes the exact silence test and misses in the hook table. An arbitrary semantics may admit additional constructors or injections at a hooked sort. | No row for a shape failure alone |

For `bytesMemset`, a negative count or a positive count starting below zero gives fixed bottom for every byte value (`memset-negative-count#no-value`, `bytes-negative-start#no-value`).
At zero count with a value in [−128,127], starts from zero through the destination length return the destination. Starts outside those bounds give fixed bottom (`memset-empty-off-range#description` at the end and `#no-value` outside).
The silence predicate requires a decoded Bytes destination and three decoded Int arguments.
For `bytesReplaceAt` the predicate checks only that the third of three arguments decodes as empty Bytes.

For noncanonical arguments the formal tests above still apply. In particular,
`intPowMod` requires a recognized nonzero integer modulus even to be silent.
At base ±1 the registry selects `integer-power` at negative exponents.
The unit gives 1 except at −1 to an odd exponent, which gives −1.
Modular power takes the truncating remainder by the nonzero modulus, including a defined zero at modulus ±1.
See [Hooks.lean](../kcore-spec/KcoreSpec/Hooks.lean) for the value tests,
including range-map decoding, and [StringDomain.lean](../kcore-spec/KcoreSpec/StringDomain.lean)
for the exact substring and search bounds.

A checked sorted sentence asserting undefinedness can justify an actual empty
graph. `graph_of_literalUndefinedCheck` first bounds the whole application by
its declared result sort, then uses the negated sorted ceil to exclude an
inhabitant there. `not_schemaFallback_of_silentValue` proves the converse
obstruction: a single model of the text with an element in the application
refutes the schema whenever `silentBottomAt` is true.
`unitPower_not_silentBottom` excludes that premise at 1 to the exponent −1 when the hook supplies a fixed answer.

The in-reach `FLOAT.floor` example checks the owned bottom graph at positive zero in format p1x1.
In a model where that application contains an element, `floor_zero_conflict` refutes `SchemaFallback`.
The hooked Float declaration requires opposite infinities to be apart, which excludes the singleton interpretation (`floor_singleton_excluded`).
The example leaves existence of such a model open. [SchemaFallback.lean](../kcore-spec/test/SchemaFallback.lean)
