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
| `rmElem`, `rmUpdate`, `rmRemove`, `rmRemoveAll` | A malformed range, or removal missing every key of a proper range. | `rangemap-empty-range-element` covers element construction with an empty range. |
| `intPow`, `intPowMod` | Negative exponent, base other than ±1. For modular power the modulus must be nonzero. | `int-pow-negative#no-value`, `int-powmod-negative#no-value` respectively |
| `stringChr`, `stringOrd` | Number below 0 or above 0x10FFFF, or string length other than one code point. | `chr-ord-off-range#no-value` |
| `stringChr` | Surrogate code points U+D800 through U+DFFF. | `chrchar-surrogate-number#rest`, with `string-surrogate-code-points#scalar-values-only`. |
| `stringReplace` | Negative replacement count. | `replace-negative-count#no-value` |
| `stringSubstr` | Outside 0 ≤ start ≤ end ≤ length, or an empty range strictly inside the string. | The four `substr-*` rows specify the empty result or the characters in range. |
| `stringFind`, `stringFindChar` | Start outside [0,length], with a nonempty character set in find-char. | See `find-negative-index` and the endpoint choice in `search-at-length`. |
| `stringRfind`, `stringRfindChar` | Start outside [0,length], or disagreement between the two search directions. An empty character set gives −1. | `rfind-direction#at-or-before`, `rfind-below-zero` and `search-at-length` cover their respective points. |
| `string2Int`, `string2Base`, `string2Bool` | Failure to parse signed decimal, failure to parse signed digits in a radix from 2 through 36 (including invalid radix), or a spelling other than “true” and “false”, respectively. | No row |
| `stringCountAll`, `stringReplaceAll` | Empty needle at a total declaration. | `count-empty-needle#rest` and `search-at-length#rest` share an endpoint choice. `quantifiedRestGraphs` supplies the corresponding graph. |
| `bytesMemset` | Count ≥ 1, end = start + count is not a valid index, and the run leaves the buffer. A run contained in the buffer can end at its length. | `memset-bounds#no-value` |
| `bytesMemset` | An otherwise valid run of length ≥ 1 and byte value outside [−128,127]. | `memset-value-range#letter` |
| `bytesMemset` | Start < 0 and end is a valid index. | `bytes-negative-start#no-value` |
| `bytesMemset` | Other rejected tuples, e.g. negative count or a zero-length run rejected because of its index or byte value. | `memset-negative-count`, `memset-empty-off-range` and `memset-empty-value-range` |
| `bytes2Int`, `int2Bytes` | Non-enum argument where BYTES requires Endianness or Signedness. For the length-taking Int2Bytes, also a negative length. | No row. Bytes2Int has no missing answer at `shapesOK`. The no-length Int2Bytes ruling concerns another symbol. |
| `floatRound`, `int2Float`, `floatMaxValue`, `floatMinValue` | Requested precision or exponent-field width ≤ 0. | `float-format-nonpositive-field#no-value` |
| Same four heads, positive target fields | A missing conversion or format extremum. | See `float-inexact-conversion` and `float-min-value-off-domain` for the corresponding points. |
| `floatAdd`, `floatSub`, `floatMul`, `floatDiv`, `floatRem` | Argument or result cases with no fixed answer. Exact zero sums and differences have a fixed sign. Division by a signed zero has a fixed answer. | See `float-arith-mixed-formats`, `float-zero-result-sign`, `float-zero-divisor`, `float-inexact-arithmetic-rounding` and `float-rem-quotient-tie`. |
| `floatAbs` | Either signed zero. Absolute value of infinity and NaN is fixed. Negation is absent from the silent table. | `float-abs-zero#abs-positive-zero` selects a value. |
| `floatFloor`, `floatCeil`, `floatTrunc` | Either zero, NaN, or an integer result without a fixed encoding. Floor has a fixed answer at either infinity. | `float-floor-infinity#signed-limits` covers that floor case. |
| `floatSqrt`, `floatIsInfinite` | Square root without a represented positive exact root, or an unsuccessful format-specific is-infinite test. | See `float-isinfinite-at-infinity-tokens` for the comparison with the infinity tokens. |
| Any listed head | A well-sorted tuple outside the value shapes described by the relevant ruling, if it passes the exact silence test and misses in the hook table. An arbitrary semantics may admit additional constructors or injections at a hooked sort. | No row for a shape failure alone |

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

The in-reach FLOAT.abs example checks the graph at positive zero.
In a model where the application contains an element, `abs_zero_conflict` refutes its owned bottom graph.
The hooked Float declaration requires opposite infinities to be apart, which excludes the former singleton countermodel (`abs_singleton_excluded`).
The example leaves existence of such a model open. [SchemaFallback.lean](../kcore-spec/test/SchemaFallback.lean)
