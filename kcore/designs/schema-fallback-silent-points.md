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
The four `TieCount.defaultKeys` choose constructor no-confusion, functional
attributes, constructors for a sort and applied-rule blocking. None chooses a
silent hook graph. For scalar literal arguments `Spec.hookLitAxiom?_silent`
shows that t405 emits no sentence at the point. Its literal convention requires
literal argument and result sorts, which excludes the LIST and RANGEMAP cases.
An independently written sentence can still settle a call in a particular text.

| Fixed hook(s) | Argument region at which the parsed graph asserts bottom | Decided no-value row or gap |
| --- | --- | --- |
| `listGet` | For size K, i < −K or i ≥ K. Negative indices within the list count from the end. | `list-off-range#no-value` |
| `listRange` | Front or back count negative, or their sum > K. | `list-off-range#no-value` |
| `listSet`, `listMake` | Set at i < 0 or i ≥ K. Make with negative length. | `list-off-range#no-value` |
| `listUpdateAll`, `listFill` | Start i < 0 or i + N > K, N the source size or fill length. | `list-off-range#no-value` |
| `listFill` | Negative fill length by itself, e.g. i = 0, N = −1 on the empty list. | No row explicitly covers this additional guard. The registry says “every off-range point”, but its t356 subject specifies i < 0 or i + N > K for fill. |
| `rmConcat`, `rmLookup`, `rmFindRange` | Two range maps overlap. Lookup or find-range asks for a key absent from the map. In particular, a KItem outside Int cannot occur among the keys of a proper range map. | `rangemap-off-domain#no-value` |
| `rmElem`, `rmUpdate`, `rmRemove`, `rmRemoveAll` | A range fails to denote a proper half-open interval of integers, including a bad member of the set of ranges. Remove, or remove-all, also fails if no part of a requested proper range lies in the input map. | No row |
| `intPow`, `intPowMod` | Negative exponent, base other than ±1. For modular power the modulus must be nonzero. | `int-pow-negative#no-value`, `int-powmod-negative#no-value` respectively |
| `intPow`, `intPowMod` | Same exponent and modulus conditions, base ±1. | No no-value row. Both rows pick `integer-power`: 1 except at −1 to an odd exponent, which gives −1. Modular power takes the truncating remainder by the modulus. Bottom contradicts that reading, including when the remainder is zero. |
| `stringChr`, `stringOrd` | Number below 0 or above 0x10FFFF, or string length other than one code point. | `chr-ord-off-range#no-value` |
| `stringChr` | U+D800 through U+DFFF. These are surrogate code points which the executor cannot put in a Lean string. | No row for surrogates as such. The t174 ruling covers numbers that are no code point. |
| `stringReplace` | Negative replacement count. | `replace-negative-count#no-value` |
| `stringSubstr` | Outside 0 ≤ start ≤ end ≤ length, or an empty range strictly inside the string. | No row |
| `stringFind`, `stringFindChar` | Start outside [0,length], with a nonempty character set in find-char. | No row |
| `stringRfind`, `stringRfindChar` | Outside [0,length], or the needle occurs and its last occurrence is away from the start index. For rfind-char a missing search on any member makes the result missing. An empty character set returns −1 at every index. | No row |
| `string2Int`, `string2Base`, `string2Bool` | Failure to parse signed decimal, failure to parse signed digits in a radix from 2 through 36 (including invalid radix), or a spelling other than “true” and “false”, respectively. | No row |
| `stringCountAll`, `stringReplaceAll` | Empty needle. Both operations have total declarations, as does substring. A requirement that some value exists cannot justify bottom. | No row |
| `bytesMemset` | Count ≥ 1, end = start + count is not a valid index, and the run leaves the buffer. A run contained in the buffer can end at its length. | `memset-bounds#no-value` |
| `bytesMemset` | An otherwise valid run of length ≥ 1 and byte value outside [−128,127]. | `memset-value-range#letter` |
| `bytesMemset` | Start < 0 and end is a valid index. | No decided row. `bytes-negative-start` is explicitly undecided. |
| `bytesMemset` | Other rejected tuples, e.g. negative count or a zero-length run rejected because of its index or byte value. | No row outside the cases above |
| `bytes2Int`, `int2Bytes` | Non-enum argument where BYTES requires Endianness or Signedness. For the length-taking Int2Bytes, also a negative length. | No row. Bytes2Int has no missing answer at `shapesOK`. The no-length Int2Bytes ruling concerns another symbol. |
| `floatRound`, `int2Float`, `floatMaxValue`, `floatMinValue` | Requested precision or exponent-field width ≤ 0. | `float-format-nonpositive-field#no-value` |
| Same four heads, positive target fields | Round and conversion where the format cannot represent the exact nonzero result, zero of unspecified sign, and round of infinity or NaN. Max/min where format (1,1) lacks the extremum. | No row |
| `floatAdd`, `floatSub`, `floatMul`, `floatDiv`, `floatRem` | Different formats, a nonfinite input, a result outside the representable exact values, or a zero result of unspecified sign. Division or remainder by zero, and remainder with a quotient halfway between integers, also fail. Subtraction of two positive zeros has a fixed answer. The same tests apply to the thin formats. | No row |
| `floatNeg`, `floatAbs` | NaN for negation, NaN or either signed zero for absolute value. | No row |
| `floatFloor`, `floatCeil`, `floatTrunc` | A nonfinite operand, either zero, or a rounded integer that is zero or unrepresentable. | No row |
| `floatSqrt`, `floatIsInfinite` | Square root of a negative datum, infinity, NaN, either zero, or a datum whose root the format cannot represent. Is-infinite at format (1,1). | No row |
| Any listed head | A well-sorted tuple outside the value shapes described by the relevant ruling, if it passes the exact silence test and misses in the hook table. An arbitrary semantics may admit additional constructors or injections at a hooked sort. | No row for a shape failure alone |

For noncanonical arguments the formal tests above still apply. In particular,
`intPowMod` requires a recognized nonzero integer modulus even to be silent.
See [Hooks.lean](../kcore-spec/KcoreSpec/Hooks.lean) for the value tests,
including range-map decoding, and [StringDomain.lean](../kcore-spec/KcoreSpec/StringDomain.lean)
for the exact substring and search bounds.

A checked sorted sentence asserting undefinedness can justify an actual empty
graph. `graph_of_literalUndefinedCheck` first bounds the whole application by
its declared result sort, then uses the negated sorted ceil to exclude an
inhabitant there. `not_schemaFallback_of_silentValue` proves the converse
obstruction: a single model of the text with an element in the application
refutes the schema whenever `silentBottomAt` is true. The power witness in
[test/SchemaFallback.lean](../kcore-spec/test/SchemaFallback.lean) uses t405's
singleton integer to turn the selected value 1 into such an element.

The same test proves `abs_zero_not_entailed` using a full model of a module
declaring the hooked Float sort and its in-reach FLOAT.abs function. The carrier
is a singleton, next is empty and every other symbol and every application is
full. All the module’s finite sentences, closures, arities and t405 literal
graphs hold. At positive zero the application has an element, while the parsed
fallback owns its equality to bottom. This supplies a countermodel without a
registry reading or a consistency assumption about any corpus text.
