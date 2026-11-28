# HOOK-PLAN: how native kore.k gives meaning to the library hooks of an object text

This is S2's interface for hooks, family by family (GOAL-DAG node HP). It is to S2 what a catalogue ruling is to S3 and S4: it fixes what kore.k will compute at a hooked symbol, a hooked sort and a `\dv`, and which entry rules each point. It is a plan; no rule of kore.k changes with it.

**Today (H0, H0b, then H1 landed).** kore.k interprets the total INT and BOOL hooks of section 4 (b) in an object text, applied in a right side or the start to their arguments' values by their attributes and at t405 (2)'s signature, and reads a `\dv` of an Int or Bool sort there as a value with t405 (3)'s literal facts (section 4 (e), slice H1; kore.k sections 9 and 11; README.md, "Hooks: H1"). Every other hooked symbol, symbol carrying `hook`, or `\dv` in the rules or the start answers `unsupported(T)`, where T is the construct's own ticket since H0b (kore.k section 10; `native/TICKETS.toml`, family `KK-WAVE0-S2`): for example `KK-WAVE0-S2-HOOK` for another hook, `KK-WAVE0-S2-DV` for a `\dv` of another sort, `KK-WAVE0-S2-ADD-LIT` for INT.add at a text that is no literal. In a premise or a value the answer is `unsupported("KK-EQ-S1")`, INT.add included. The reader keeps each sort's and symbol's hookedness (`srt(Vs, Bool)`, `sym(Vs, As, R, Bool)`, kore.k:517-518) and, since H0, each symbol's and each sort's attribute list, `hook{}("H")` included (`symAttrs`, kore.k:900-906; `sortAttrs`, section 9).

**Rulings this plan follows** (k-rust-a8, 2026-11-26):
- Family order: (1) kore.k's own hooks; (2) INT, BOOL and KEQUAL; (3) MAP, LIST and SET; (4) STRING, BYTES, FLOAT, MINT and BUFFER; (5) the rest, IO and KREFLECTION last.
- IO, KREFLECTION and BUFFER are in the theory. What K states of them (sorts, totality, constants, stated laws) is meaning. StringBuffer is pure, an ordinary library family.
- World- or interpreter-dependent values are silent points. They take no reading. An executor carries an unknown or answers unsupported there, never `open` and never `refused`. (Revised 2026-11-27 for a hook whose results an unsettled entry rules, as kk:t468-rand-uuid-results rules INT.rand, INT.srand and STRING.uuid: strict mode answers `open` on that entry, per SCHEMA.md section 2.4; section 7.)
- Each hook is classed **stated-pure** or **world-dependent**.

All line numbers of `domains.md` and the other builtin files are of K 7.1.337 (`k-distribution/include/kframework/builtin/`), read with the Read tool.

## 1. What a hook means in an object text (the rulings HP rests on)

- **t405 (A).** A symbol declared with `hook{}("H")` is H's operation, at the sorts where K's text states H, whichever keyword declares it. At an argument where K's text states H's value, the theory holds that value, as one element. kk:t405-hook-attribute [ruling.kore] (2) gives the test from the text alone: each argument and result sort is declared with the sort hook of H's domain (`hook{}("INT.Int")` for INT.add), or is `SortKItem{}` or `SortK{}` where K's text states H at KItem or K.
- **t405 (B).** Where K's text states there is no value (`#False`, `#Bottom`, nilpotence), the application denotes nothing. Where K's text says nothing, or leaves the point to the implementations, the attribute states nothing.
- **t296.** A hooked symbol declared total has exactly one value at an undescribed argument, and no sentence names it.
- **t405 (D).** A sort declared with INT.Int, BOOL.Bool, STRING.String, FLOAT.Float or BYTES.Bytes is that domain. Its literal sentences are given in kk:t405-hook-attribute [ruling.kore] (3):
  - each literal is one element;
  - literals of different values are apart;
  - two literals of one value are one element.

  The Int literals are an optional sign and one or more decimal digits, so "7", "07", "+7" and "+007" are one element (reason (11)). Bool has exactly `true` and `false` (reason (13)). A `\dv` of a String sort is its decoded string. K states no value of a Bytes literal (reason (12)). A `\dv` whose decoded string is no literal of its sort has no denotation, and no convention states anything of it. MINT.MInt is not ruled by t405.
- **The key is the attribute.** A convention applies by the hook attribute's string and the declaration's signature, never by a sort or symbol name, and never by which tool wrote the text (t405 [ruling.kore] (1)).
- **The catalogue's hook-value entries** state each operation's values and its undescribed points (`form = "hook-value"`, `hook = [..]`). An undescribed point is ruled per hook, in that hook's own entry.

Five rules for every family follow from these.
1. **Decode by attribute.** kore.k decides that a symbol is H by its own `hook{}("H")` attribute, and that a sort is H's domain by the sort's hook attribute. So the reader must keep a sort's attributes, not only the hooked bit (`srt(..)` today). kore.k already reads a KORE string's text through its own `kstring` (`hook(STRING.token2string)`, kore.k:1033), which t405 (A) gives at any token sort.
2. **Guard every host call by the ruled domain.** kore.k calls a host hook only on arguments where K's text states the value (for `/Int`, a divisor that is not 0). At a stated no-value point the application denotes nothing. At an undescribed point kore.k answers by the entry that rules the point. Where no entry rules it, kore.k answers a ticket. The host's own behaviour at such a point is never the meaning.
3. **Check the signature.** A hooked symbol whose sorts fail t405 (2)'s test is kk:t207-hook-result-sort's point. A sort-parametric hooked symbol at the library's signature (KEQUAL.ite, LIST.getMInt, the MINT hooks) is not t207's. It answers a ticket, `KK-WAVE0-S2-PARAM` today (`native/TICKETS.toml`), until sort parameters are read. How its sort parameter passes t405 (2)'s test is gap G14, settled by kk:t454-sort-parametric-hook-signature (per instance).
4. **Backend remarks are not meaning.** "An exception during concrete execution", "only supported on certain backends" and "only 64-bit and 256-bit MInt" give no value. `#False` and `#Bottom` do (t405 (5)).
5. **Values stay object patterns.** A value in a term is the object pattern in kore.k's canonical form. A host value lives only inside one application: decode the arguments, apply the host hook, encode the result. So the matcher keeps one representation, and the canonical form of an end is fixed in one place.

## 2. The hooks: counts by family

Counted by hook name, sort hooks included, each name once. The rows are from the Read pass over each file. The hook list may later come from N3 (kore.k's compiled text) or from N1's universe kompile, through the binding. Until then, this table is the denominator.

| family | hooks | in | declaration lines |
| --- | --- | --- | --- |
| MAP | 18 | domains.md | 218, 240-393 |
| RANGEMAP | 19 | domains.md | 493-682 |
| SET | 13 | domains.md | 700-804 (11), COLLECTIONS 1069-1070 (2) |
| LIST | 16 | domains.md | 914-1040 |
| BOOL | 10 | domains.md | 1088, 1120-1129 |
| INT | 30 | domains.md | 1209, 1248-1353 |
| FLOAT | 39 | domains.md | 1494-1662 |
| STRING | 32 | domains.md | 1707-1885 (30), ID-COMMON 2295-2296 (2) |
| BUFFER | 4 | domains.md | 1972-1975 |
| BYTES | 26 | domains.md | 2001-2216 |
| KEQUAL | 3 | domains.md | 2325-2330 |
| KREFLECTION | 8 | domains.md | 2380-2393 |
| IO | 20 | domains.md | 2524-2690 (21 productions: IO.traceTerm is on `#trace` and `#traceK`) |
| MINT | 40 | domains.md | 2888-3067 |
| **domains.md** | **278** | | 279 hooked productions |
| K (sort hooks) | 2 | kast.md | 27 (K.K), 38 (K.KItem) |
| FFI | 8 | ffi.md | 85-206 |
| JSON | 2 | json.md | 43, 45 |
| RAT | 13 | rat.md | 35-67 |
| FLOAT (one more) | 1 | rat.md | 226 (FLOAT.rat2float, of `#Rat2Float`) |
| SUBSTITUTION | 2 | substitution.md | 95, 96 |
| KVAR | 1 | substitution.md | 44 (also STRING.string2token again at 51, not a new name) |
| TIMER | 2 | timer.md | 7, 9 |
| UNIFICATION | 7 | unification.k | 6-16 |
| prelude.md | 0 | prelude.md | requires only |
| **all builtin files** | **316 names** | | 318 hooked productions |

- These reproduce the 14 domains.md numbers of the KRS survey of 2026-11-26.
- N3's survey reported 121 hooks declared by kore.k's compiled text. That is the seven modules kore.k imports (kore.k:33-39), plus kore.k's own `kstring`, plus two sort hooks:
  - the seven modules: INT 30, BOOL 10, KEQUAL 3, STRING 30, MAP 18, SET 11 (COLLECTIONS is not imported) and LIST 16, so 118;
  - kore.k's own `kstring` (STRING.token2string, kore.k:1033), making STRING 31 and 119 in all;
  - two sort hooks: FLOAT.Float, which STRING-COMMON imports privately through FLOAT-SYNTAX (domains.md:1714), and MINT.MInt, which LIST imports privately through MINT-SYNTAX (domains.md:911).

  The binding's count is N3's to confirm. Since BYTESSLICE's increment 2 kore.k imports BYTES too (6.2 (a)), so this survey predates it; N3's recount is owed.
- Since MINTSLICE kore.k imports MINT as well. The binding's count over K 7.1.337's kompile of kore.k at MINTSLICE before BYTESSLICE and FLOATSLICE were merged (2026-11-28, eight modules: the seven and MINT; the distinct `hook{}` strings of its sort and symbol sentences, read with `koreSentenceAttributeString`) is 186: INT 30, BOOL 10, KEQUAL 3, STRING 32, MAP 18, SET 11, LIST 16, MINT 39, BYTES 26 and FLOAT 1. BYTES came in with MINT, which imports it for MInt2Bytes and Bytes2MInt. The sort hooks FLOAT.Float and MINT.MInt are among those counts. With BYTES and FLOAT now imported directly (ten modules: the seven, MINT, BYTES and FLOAT, kore.k:33-42), FLOAT's count grows and the 186 is superseded; that recount, and reconciling STRING's 32 and MINT's 39 with section 1's 30 + `kstring` and 40, are N3's to confirm.
- **Per-hook rows** are given for the seven modules kore.k imports (INT, BOOL, KEQUAL, STRING, MAP, SET, LIST) and for COLLECTIONS. The other families are given by count, with their entries and gaps per family. Their world-dependent hooks are named one by one, so every hook's class is still stated (every hook not named W is P).
- Not hooks, though near: `dividesInt`, `isInfinite`, `sqrtFloat`, `=/=Float`, `Bool2String`, `String2Bool`, `Int2Bytes(Int, Endianness, Signedness)`, `sminMInt` and the like, and `#open(path)`. Each is defined by K rules in its module, and an object text carries those rules as its own sentences.

## 3. Family 1: kore.k's own hooks

**What it is.** The hooks kore.k's own axioms apply (N3's "used" set; the survey counted 41). Each one is already a host hook of kore.k's specification run (L4: krust's kcompile of kore.k), so applying it to an object text's values needs no new host hook. Writing a value back does: `STRING.string2token` at KoreString (E1), and for an Int `Int2String` (STRING.int2string), which kore.k does not apply today. Family 1 is a subset of the seven imported modules, whose hooks are listed per hook below: section 4 (INT, BOOL, KEQUAL), section 5 (MAP, SET, LIST) and section 6.1 (STRING).

A partial list of the hooks seen applied, from kore.k:1-1069, which is all this plan read of kore.k:
- STRING: `kstring` (:1033); `substrString` and `lengthString` (:1035); `findString` (:1042); `String2Int` (:1052, behind `digitsOnly`, a guard by the described domain); `==String` and `=/=String` (:221-223, :1040).
- INT, besides those below: `-Int` and `>=Int` (:1035), `<Int` (:1036), `>=Int` (:1042).
- SET: `in` (:260); `_Set_` by juxtaposition, behind `notBool V in Seen` (:261); `|Set` (:371); `<=Set` (:405).
- MAP: update (:473); `in_keys` and lookup (:485-487).
- LIST: `ListItem` and concatenation (:292).
- INT: `+Int` (:525); `==Int` and `=/=Int` (:727-729).
- BOOL: `andBool`, `orBool` and `notBool` (:223, :400, :405).
- KEQUAL: `==K` and `=/=K` (:189, :365).

The rest of the 41 are N3's to list, through the binding. N3's list is over compiled axioms (cells, casts and lookups included), so a reading of kore.k's source would give a rival number; this plan does not count them.

**Plan.** Family 1's hooks get meaning in families 2, 3 and 4 (STRING), by the rows there. It comes first in the order of host calls: a hook of family 1 needs no E-side answer to be applied, since krust already runs it inside kore.k.

**Family 1's first slice, H0.** This is H1's control (section 4 (e)): `+Int` of two Int `\dv`, ending in an Int `\dv`. `+Int` is applied by kore.k (:525). H0 needs the decoder, the literal facts and the write-back, and so it waits on E1 (string2token at KoreString) and on E2 for `Int2String` only. The rest of H1 waits on E2 for each hook kore.k does not apply.

## 4. Family 2: INT, BOOL and KEQUAL

### (a) Value representation

- **Int.** An object `\dv{S}(L)`, where S is declared with `hook{}("INT.Int")` and has no sort parameter, becomes a host Int:
  - `kstring(L)` gives the literal's text;
  - KORE's escapes are decoded (kore-syntax.md:31-77), by kore.k's own decoder (`decodeLit`, built in STRSLICE, section 6.1 (c)); the literal is read from the decoded string (`litOf` through `litDec`, since STRSLICE's fourth lane). Int literals need no escape, but `\dv{S}("\x37")` holds the literal 7 (t405 (11)), and c31-h0b-int-escape ends at that ruled end. A text that is no escape of KORE's (`decBad`, `dvLitEsc`) answers a ticket (`KK-WAVE0-S2-ADD-LIT` at INT.add, `KK-WAVE0-S2-HOOK-LIT` at another hook; `litTicket`), and no program reaches it: kore-syntax.k's KoreString token admits exactly KORE's escapes. A decoded text that is no Int literal, a decoded backslash among them (`intLit`, `escLit`; c266-h1-int-decoded-backslash), answers the same tickets;
  - **expectations where kore.k answers such a ticket** (k-rust-a8, H0b Addendum 1; restated at kink's landing 6). Wherever a KORE end is ruled, the program's expectation carries the ruled finals plus an expectation waiver citing the ruling, with the ticket in its ticket field: a `[[waiver]] check = "expectation"` in FLOW.toml whose `reaches` states what kore.k reaches (the ticket's answer), whose `cites` is the ruling's full id and whose `ticket` is the ticket (control c31-h0b-int-escape carried one, `cites = "kk:t405-hook-attribute"`, whose reason (11) rules finals c(42), `ticket = "KK-WAVE0-S2-ADD-LIT"`, until STRSLICE's fourth lane read its literal and the waiver went). The interim `unsupported` end stays the expectation only where no end is ruled yet (c30's "7.0", c32's "");
  - the decoded string must be a literal of Int: an optional `+` or `-`, then one or more digits (t405 (11)). This is checked before any host call, since `String2Int` off its described domain is unsettled (kk:t466-string-int-conversions-off-syntax, gap G7);
  - `String2Int` then gives the value. Its prose states that it reads this syntax (domains.md:1820-1822).

  The way back is `\dv{S}("<Int2String(I)>")`. Int2String writes the sign only when the integer is negative (domains.md:1822-1823). Whether it writes leading zeros is not settled (kk:t466-string-int-conversions-off-syntax (9): readings no-leading-zeros and rest), so kore.k fixes its one spelling for an Int value itself, the numeral without leading zeros, and names that reading where it takes the spelling as Int2String's value; any spelling of one integer is a literal of the same value (t405 [ruling.kore] (3)). S is the result sort of the hooked symbol that produced the value, a sort that passed (2)'s test, so its hook attribute is INT.Int. Writing the token back needs a host function from String to KoreString: `hook(STRING.string2token)` at KoreString, which t405 (A) gives at any token sort. kore.k does not declare it yet (E1). kore.k must build only strings in KoreString's lexical syntax, which keeps kk:t443-hookless-token-beyond-regex's open point out of reach.
- **Bool.** An object `\dv{S}(L)`, where S is declared with BOOL.Bool, is host `true` or `false` where the decoded string is "true" or "false". Any other string is no literal of Bool (t405 (13)). The way back is `\dv{S}("true")` or `\dv{S}("false")`.
- **A `\dv` with no literal.** Such a `\dv` of Int or Bool ("7.0", "", "True") denotes nothing that K's text states. kore.k holds it as an opaque pattern with no stated fact. The step's existing answers for a missing fact then apply (README "The step", Matching).
- **The facts of a `\dv`.** This is what the matcher needs. By t405 [ruling.kore] (3), each literal of a hooked sort is one value, two literals of different values are apart, and two literals of one value are one element. So `\dv{S}("07")` matches `\dv{S}("7")`. A hooked sort with a constructor of its own is kk:t103-ctor-hooked-sort's question and is not read in slice H1.
- **K and KItem (KEQUAL's sorts).** `==K`, `=/=K` and `#if` take K arguments. In the written text these are `kseq`/`dotk` sequences with `inj` into KItem. t405 (2) names `SortK{}` and `SortKItem{}` directly. kast.md declares them with the sort hooks K.K and K.KItem (kast.md:27, 38), which t405 (D) does not rule (gap G2). kk:t453-k-kitem-sort-hooks rules G2 (settled): on K and KItem the two hooks add no sentence, and t405 (2)'s test reads `SortK{}` and `SortKItem{}` by whole name, the prelude's sorts, which carry no attribute (prelude.kore:2-3). A K value stays an object pattern; no host K value is built.

### (b) Per hook

Columns:
- **total**: the declaration carries `total`;
- **class**: P is stated-pure, W is world-dependent;
- **points K's text leaves**: where the declaration or prose gives no value or none at all;
- **entries**: the catalogue entries that rule those points, or that state the hook's values.

**INT** (domains.md):

| hook | K symbol | line | total | class | points K's text leaves | entries |
| --- | --- | --- | --- | --- | --- | --- |
| INT.Int | sort Int | 1209 | | P | literals (t405 (11)) | t405 D |
| INT.not | `~Int` | 1248 | yes | P | none ("bitwise complement ... in twos-complement", 1227) | t452 |
| INT.pow | `^Int` | 1250 | | P | B < 0 | t202 (unsettled) |
| INT.powmod | `^%Int` | 1251 | | P | C = 0; B < 0 with C not 0 | t203; t208 (unsettled) |
| INT.mul | `*Int` | 1253 | yes | P | none | t237 cites |
| INT.tdiv | `/Int` | 1258 | | P | B = 0: no value (1233-1234) | t31 |
| INT.tmod | `%Int` | 1261 | | P | B = 0: no value | t31 |
| INT.ediv | `divInt` | 1263 | | P | B = 0: no value; rule 1442 | t31 |
| INT.emod | `modInt` | 1264 | | P | B = 0: no value | t31 |
| INT.add | `+Int` | 1266 | yes | P | none | t405 (A's example), t193, t237, t341, t398 |
| INT.sub | `-Int` | 1267 | yes | P | none | t398, t405 [ruling.kore] (3) |
| INT.shr | `>>Int` | 1269 | | P | N < 0: no value (1239-1240) | t200 |
| INT.shl | `<<Int` | 1270 | | P | N < 0: no value (1241-1242) | t200 |
| INT.and | `&Int` | 1272 | yes | P | none ("in twos-complement", 1243) | t452 |
| INT.xor | `xorInt` | 1274 | yes | P | none (1244) | t452 |
| INT.or | `\|Int` | 1276 | yes | P | none (1245) | t452 |
| INT.min | `minInt` | 1284 | yes | P | none; rules 1450-1451 | |
| INT.max | `maxInt` | 1285 | yes | P | none | t12, t398 cite |
| INT.abs | `absInt` | 1293 | yes | P | none | |
| INT.log2 | `log2Int` | 1304 | | P | X <= 0: no value (1298-1301) | t200 |
| INT.bitRange | `bitRangeInt` | 1318 | | P | negative index or length; rule 1438 | t201 |
| INT.signExtendBitRange | `signExtendBitRangeInt` | 1319 | | P | the same; rule 1440 | t201 |
| INT.le | `<=Int` | 1328 | yes | P | none | |
| INT.lt | `<Int` | 1329 | yes | P | none | |
| INT.ge | `>=Int` | 1330 | yes | P | none | |
| INT.gt | `>Int` | 1331 | yes | P | none | |
| INT.eq | `==Int` | 1332 | yes | P | none | |
| INT.ne | `=/=Int` | 1333 | yes | P | none; rule 1453 | |
| INT.rand | `randInt` | 1352 | | W | `impure`; pseudorandom on concrete backends, uninterpreted on symbolic ones (1347-1349) | t468 (unsettled: closure-none, any-member, rest; one value or none per application) |
| INT.srand | `srandInt` | 1353 | | W | `impure`; seeds the generator; the K value it returns is not stated | t468 (the same; a seed is no fact of the theory) |

**BOOL** (domains.md; prose 1104-1113):

| hook | K symbol | line | total | class | points K's text leaves | entries |
| --- | --- | --- | --- | --- | --- | --- |
| BOOL.Bool | sort Bool | 1088 | | P | literals: `true`, `false` only (t405 (13)) | t405 D |
| BOOL.not | `notBool` | 1120 | yes | P | none; rules 1138-1139 | |
| BOOL.and | `andBool` | 1121 | yes | P | none; rules 1141, 1143 | |
| BOOL.andThen | `andThenBool` | 1122 | yes | P | none; rules 1146, 1148 | |
| BOOL.xor | `xorBool` | 1123 | yes | P | none; rules 1151, 1153 | |
| BOOL.or | `orBool` | 1124 | yes | P | none; rules 1155, 1157 | |
| BOOL.orElse | `orElseBool` | 1125 | yes | P | none; rules 1160, 1162 | |
| BOOL.implies | `impliesBool` | 1126 | yes | P | none; rules 1165-1166 | |
| BOOL.eq | `==Bool` | 1128 | yes | P | none | t33 |
| BOOL.ne | `=/=Bool` | 1129 | yes | P | none; rule 1170 | |

- The rules cited are BOOL-COMMON's that are not `[simplification]`. Those that are (for example `B xorBool false`, 1152) are claims, kk:t217-simp-ens. So `true xorBool false` has no rule, and its value is the hook's, by the prose (t405 A).
- `andThenBool` and `orElseBool` short-circuit (1115-1117). That is a remark on evaluation order. Where every argument has a value, their values are those of `andBool` and `orBool`.

**KEQUAL** (domains.md):

| hook | K symbol | line | total | class | points K's text leaves | entries |
| --- | --- | --- | --- | --- | --- | --- |
| KEQUAL.eq | `==K` | 2325 | yes | P | none: true where both arguments denote one element, false where they denote different ones | t32; c39, c132; t453 (its sorts: `SortK{}` by name, settled) |
| KEQUAL.ne | `=/=K` | 2326 | yes | P | none; rule 2355 | t32; t453 (its sorts, settled) |
| KEQUAL.ite | `#if #then #else #fi` | 2330 | yes | P | none; sort-parametric (`{Sort}`); rules 2357-2358 | t32; t195, t335-t338 (own symbol or own hook at other sorts); t454 (the test per instance, settled) |

**`==K` and apartness.** kk:t32-keq-ite settles `==K` as identity of the elements denoted: `(1 |-> 2) (3 |-> 4) ==K (3 |-> 4) (1 |-> 2)` is true. So `false` needs an apart fact, exactly as a failed match does:
- two `\dv` literals of a hooked sort with different values (t405 D);
- written constructor facts;
- one-item K sequences at a projected sort (kk:t231-generated-symbol-definition (2)(b)).

Syntactic difference alone gives no verdict. Where no fact decides, the answer is the one the matcher gives for a missing apart fact, so host `==K` on two object patterns is never the meaning. A collection's keys raise the same trap (section 5).

### (c) S1 gaps in family 2
- **G1.** `~Int`, `&Int`, `xorInt` and `|Int` at negative arguments. The prose says "in twos-complement" of arbitrary-precision integers (domains.md:1227, 1243-1245). Settled by kk:t452-int-bitwise-twos-complement (2026-11-27): no sentence of K's text admits a width-dependent value, `~Int X = -X - 1` and the other three are bitwise over the width-free bits `(X >>Int k) modInt 2`, so H1's guard may widen to every Int.
- **G2.** The sort hooks K.K and K.KItem (kast.md:27, 38) are not among t405 (D)'s domains. t405 (2) names `SortK{}` and `SortKItem{}` by name. Settled by kk:t453-k-kitem-sort-hooks (2026-11-27): on K and KItem the hooks add no sentence, and the test reads `SortK{}` and `SortKItem{}` by whole name, whatever their attributes, so H3 reads KEQUAL's sorts by name, as t405 (2) writes them; a sort of another name with those hooks is not ruled (a ticket).
- **G3.** INT.rand and INT.srand, with STRING.uuid. Unsettled by kk:t468-rand-uuid-results (2026-11-27, at a8's ruling that G3 gets an entry): no sentence names a value, every occurrence of one application at one argument is one value or none (`randInt(5) ==Int randInt(5)` is never false), `impure` is described by no sentence, and a seed is no fact of the theory; readings closure-none, any-member and rest (t13's). If KCore wants the parameter registered, a registry row is owed (R).

### (d) Host dependency
- kore.k already imports INT, BOOL and K-EQUAL (kore.k:33-39), so no new module is needed. What is new is each host hook that a family-2 dispatch would call and that is outside N3's used set. Whether krust's backend implements each, at the values K's text states, is **E-side question E2**. The flow evidences only the hooks kore.k applies today. This plan does not list that difference: N3's used set is the one list of what kore.k applies.
- Every call sits behind rule 2, so a host's off-domain behaviour never reaches an answer.
- Writing a value back needs STRING.string2token at KoreString: **E1** for krust, and for the reference leg (L1: Java frontend and Haskell backend).
- INT.rand and INT.srand are never called (W).

### (e) Order and slices
- **H1** (the first slice; a control kills it). Read the sort hooks INT.Int and BOOL.Bool by attribute. Read `\dv` of those sorts in right sides and the start. Read every total hook of INT and BOOL in a right side or the start, its arguments evaluated to values, through decode, apply and encode. Add the literal facts of t405 [ruling.kore] (3) to the matcher's one-value and apart facts.
  - The smallest control (c39-h1-int-add-02): `go{}() => c{}(+Int(\dv{SortInt{}}("1"), \dv{SortInt{}}("02")))` ends `done(SetItem(c{}(\dv{SortInt{}}("3"))))`.
  - Mutants it kills: INT.add read as INT.sub; the literal "02" read as no literal; the end writer's canonical form dropped (the result written "+3" or "03"; c45-h1-int-bare-literal kills that one at a bare `\dv`).
  - The spelling of an Int value in an end (a8, 2026-11-27). An Int value standing in an end is a value: "03" and "3" write one integer (t405 D), and the end is written in the end writer's canonical form (`intDv`) and compared after it. kk:t466-string-int-conversions-off-syntax's point (9), whether Int2String writes leading zeros, bears only where Int2String's or Base2String's result string is observed (in an end, or in a decision that reads it: a match, `==K`, a requires); no control applies either, so no Int-valued end is open at t466 (INTEG-C's open strict ends of c39 and c45 are withdrawn).
  - Until H1, the hooks of the sorts H1 reads keep their construct tickets of family `KK-WAVE0-S2` (`native/TICKETS.toml`; H0's INT.add aside).
- **H2.** The partial INT hooks, each guarded by its entry's domain: t31, t200, t201 and t203 (C = 0). Off the domain an application has no value, and the existing machinery takes over: an empty right side, t03's fork, and `done(.Set)` at an empty start (kk:t07-undefined-initial-term). The control: `go => c(/Int(\dv("1"), \dv("0")))`.
- **H3.** `\dv` in left sides, matching through the literal facts. Then KEQUAL.eq and KEQUAL.ne by t32, with apart facts. KEQUAL.ite waits for sort parameters.
- **H4.** The unsettled points, t202 (B < 0) and t208. Each is a named silence. Its readings rest, integer-power and no-value can be forked only where every reading runs to its end, and rest leaves an unnamed choice. Until then the answer is a lower bound, `KK-EQ-OPEN-SET-PARTIAL`'s kind, never `open`. Superseded by KD-POW (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27): the registry decides both points (int-pow-negative, int-powmod-negative: integer-power at |A| = 1, no-value elsewhere), and kore.k computes those defaults in every run (kore.k H2, "the decided defaults at INT.pow and INT.powmod"); the two tickets are now what the `-taken` mutations of rest and integer-power answer.

## 5. Family 3: MAP, SET and LIST

### (a) Value representation

**Values are written terms.** An object collection value is a term built from the unit, element and concatenation symbols that carry the hooks: MAP.unit, MAP.element, MAP.concat and their SET and LIST counterparts. kk:t34-collection-values gives the values: finite maps, finite sets, finite sequences. Inside one application, kore.k makes a host Map (key pattern to value pattern), a host Set of patterns, or a host List of patterns. Those hooks are on kore.k's host already (MAP, SET and LIST are imported).

**Keys and members need apart facts.** A host Map or Set compares its keys syntactically, but a key of an object map is an element.
- Two keys are distinct only where an apart fact says so: `\dv` literals of hooked sorts by t405 D, or written constructor facts.
- Two keys are one key where both denote one element and are one pattern, or are literals of one value. kore.k writes `\dv` in its canonical spelling, so the second case reduces to the first.

So kore.k builds a host collection only where every pair of keys (members, for a Set) is decided. An undecided pair is the matcher's missing-fact answer, as for `==K`. The same holds for `SET.in`, `MAP.in_keys` and `LIST.in`.

**Sorts.** Each sort must pass t405 (2)'s test:
- a library-signature sort, whose element is declared at `SortKItem{}`;
- or a cell collection's sort, read as t405 (5) states.

Anything else is kk:t207-hook-result-sort's open point: a text's own sort with other element sorts, a List cell collection, or two Set cell collections with an instance in common.

**The end form (KRS design item D1).** A collection value in a `done` end must be one pattern per value. kink matches an answer up to the AC of the answer's own Sets, not up to renaming, and the patterns inside `done(Set)` must be kore.k's own form of an end, which KRS defines (GOAL-DAG, L0). An object `_Map_` inside a pattern is a term of kore.k's grammar, not a K collection, so no AC is identified there. So kore.k must write one order of a collection's elements. K offers no total order on object patterns, so that order was an open design item for KRS, owed before C1's values stand in an end. It is settled and built: D1-SORT orders each final's Set and Map operands by `../SCHEMA.md` 2.3's order (a convention, not a ruling; kore.k section 13, `endInOrder`), and since INTEG-C a collection value stands in an end as its object term (COLL-VALUE retired) and the ends of a fork's readings are compared in that order (`endsInOrder`; controls c67 to c69 and c83). A collection term stands in an end today only where kore.k reads a one-value fact for each symbol of it: the element's from a written sentence (el's `functional{}()` alone is `kk:t397-functional-attribute-alone`'s point), the concatenation's at disjoint operands from its hook (`kk:t35-set-concat-overlap`, `kk:t36-map-concat`; `kk:t405-hook-attribute` (A)), which a text may not write as a total sentence (k-rust-a8's final ruling, 2026-11-27: it would state a value where the operands share an item) and which `valuesIn` reads since GUARD as a guarded fact, where every pair of the operands' items (keys) is apart by the matcher's facts (`KK-GUARDED-FACT`, `headValueWhy`, kore.k section 12; c67 to c69 and c83 unwaived). The guard has no overlap case: `valuesIn` sees only values the evaluation built and relies on `dec` as the single place that refuses operands with an item (key) in common (GUARD-2), which c110 guards; c111's hookless items, open on t440, stay waived at the gate (`KK-GUARD-HOOKLESS-T440`); `expect.ts --canonical` checks every committed finals end against k-rust-kore's `orderCollections`.

### (b) Per hook

All are stated-pure. The table lists MAP, SET and LIST in domains.md order; a row marked "total" carries `total`.

| hook | line | total | points K's text leaves | entries |
| --- | --- | --- | --- | --- |
| MAP.Map (sort) | 218 | | the values: finite maps | t34, t405 D |
| MAP.concat `_Map_` | 240 | | keys in common: no value (228-229) | t36, t34 |
| MAP.unit `.Map` | 248 | yes | none | t34 |
| MAP.element `_\|->_` | 257 | yes | none | t34 |
| MAP.lookup | 271 | | missing key: no value (267-268) | t37 |
| MAP.lookupOrDefault | 281 | yes | none | |
| MAP.update | 290 | yes | none | |
| MAP.remove | 299 | yes | none | |
| MAP.difference `-Map` | 311 | yes | none (only pairs with the same value are removed, 306-307) | |
| MAP.updateAll `updateMap` | 324 | yes | none | |
| MAP.removeAll | 333 | yes | none | |
| MAP.keys | 341 | yes | none | |
| MAP.keys_list | 349 | | the order | t451 (unsettled) |
| MAP.in_keys | 357 | yes | none | t91 cites |
| MAP.values | 365 | | the order; a value two keys share, once or twice | t451 (unsettled) |
| MAP.size | 373 | yes | none | |
| MAP.inclusion `<=Map` | 383 | yes | "strict subset" (378-380) at equal maps | t455 (settled: inclusion of the pairs, true at equal maps) |
| MAP.choice | 393 | | which key; the empty map | t451 (which key), t206 (the empty map); both unsettled |
| SET.Set (sort) | 700 | | the values: finite sets | t34, t405 D |
| SET.concat `_Set_` | 721 | | an element in common: no value (nilpotent, 706-708); `idem` | t35; c131 (library and cell collection) |
| SET.unit `.Set` | 729 | yes | none | t34 |
| SET.element `SetItem` | 737 | yes | none | t34 |
| SET.union `\|Set` | 748 | yes | none; rule 749 `[concrete]` | |
| SET.intersection | 759 | yes | none | |
| SET.difference `-Set` | 769 | yes | none | |
| SET.in | 777 | yes | none | t205, t297 cite |
| SET.inclusion `<=Set` | 786 | yes | "strict subset" at equal sets | t205 |
| SET.size | 794 | yes | none | |
| SET.choice | 804 | | which element; the empty set | t451 (which element), t206 (the empty set); both unsettled |
| SET.set2list (COLLECTIONS) | 1069 | yes | the order | t451 (unsettled) |
| SET.list2set (COLLECTIONS) | 1070 | yes | none | |
| LIST.List (sort) | 914 | | the values: finite sequences | t34, t405 D |
| LIST.concat `_List_` | 930 | yes | none | t34 |
| LIST.unit `.List` | 938 | yes | none | t34 |
| LIST.element `ListItem` | 946 | yes | none | t34 |
| LIST.push `pushList` | 954 | yes | none; rule 955 | |
| LIST.get | 968 | | an index out of range | t356 (unsettled) |
| LIST.getMInt | 969 | | out of range; MInt widths (a backend remark) | t456 (unsettled); t454 (the test per instance) |
| LIST.update | 978 | | out of range | t356; t238 |
| LIST.updateMInt | 979 | | out of range; an index whose top bit is 1 (no reading of the index stated) | t456 (unsettled); t454 (the test per instance) |
| LIST.make `makeList` | 988 | | a negative length | t356 |
| LIST.updateAll `updateList` | 998 | | index + N > K: "an exception" | t356 |
| LIST.fill `fillList` | 1007 | | out of range | t356 |
| LIST.range | 1017 | | more elements removed than the list has | t356 |
| LIST.in | 1026 | yes | none (an equality: apart facts, (a)) | |
| LIST.size | 1039 | yes | none | |
| LIST.sizeMInt | 1040 | | a size beyond the width's bound (1033-1036) | t456 (unsettled); t454 (the test per instance) |

### (c) S1 gaps in family 3
- **G4.** MAP.inclusion's prose says "strict subset" and adds that only keys bound to the same value count (domains.md:378-380). This is the same wording as SET.inclusion's, which t205 rules. Settled by kk:t455-map-inclusion (2026-11-27): inclusion of the pairs, a key bound to another value counting as absent, and true at two equal maps. RANGEMAP.inclusion has the same wording (G9), settled by kk:t467-rangemap-inclusion.
- **G5.** LIST.getMInt, LIST.updateMInt and LIST.sizeMInt. t356 names only the Int variants. The MInt variants also depend on MInt's values and literals, kk:t427-mint-literal-width's (unsettled); G8, MINT's two Bytes conversions, is settled by kk:t473-mint-bytes-conversion and does not bear on them. Unsettled by kk:t456-list-mint-variants-off-range (2026-11-27): the values are stated at an unsigned index in the list, an update index whose top bit is 0 and a size within the width's unsigned bound, at every width; off the list, at an update index whose top bit is 1 (a point the gap did not name) and beyond the bound the readings are no-value, unsigned-index and rest, the points stated at machine integers (MInt's elements are t427's).

### (d) Host dependency
- **Collection hooks outside N3's used set.** Whether krust supports each is **E2**. COLLECTIONS's set2list and list2set are not imported at all.
- **The MInt variants** need MINT on the host (E4).
- **Choice and order** (MAP.choice, SET.choice, keys_list, values, set2list) are never called for a value. Their points are t451's (which member, the order, values' multiplicity) and t206's (the empty case), so kore.k never takes the host's choice as the meaning.

### (e) Order and slices
- **C1.** Values at the library signature whose keys and members are `\dv` literals of a hooked sort (apart by t405 D), with MAP.lookup and MAP.concat. Controls kill it:
  - a lookup of a present key steps to its value;
  - a missing key gives no value (t37);
  - a concatenation over a shared key gives no value (t36);
  - SET.concat with a common element gives no value (t35).
- **C2.** The total MAP, SET and LIST operations; then LIST.get and its relatives at t356's points, read as named silences.
- **C3, node COLLSLICE (k-rust-a8, graph v100).** Cell collections' sorts, with t207's point answered by its entry. Built in kore.k, except where marked:
  - **The test** is kk:t405-hook-attribute [ruling.kore] (5)'s reader's test, its one statement (`../SCHEMA.md` 2.3 cites it): a sort S hooked MAP.Map or SET.Set is a cell collection's sort when (a) S is the argument sort of a symbol declared with `cell{}()`, and (b) S's `element{}()` symbol is declared at (C) for SET.Set, at (K, C) for MAP.Map, C the result sort of a symbol declared with `cell{}()` and K that symbol's first argument sort. It reads declarations and attributes only, never a sort or symbol name. In kore.k it is `instanceSort` (section 3), over the cell declarations judge keeps in `<attrs>` under `cellsKey` (`cellsIn`).
  - **One predicate, three readers.** c1Sym reads (2)'s test first and, where it fails, `cellSym` (section 12, `c1Or`): the unit at () : S, the concatenation at (S, S) : S and the element at its own (C) or (K, C), each hooked with S's own domain's hook (`cellSig`, `cellSort`). So evaluation (`dec`, `collItems`, the guard of `headValueWhy`) reads a cell collection as the library one. Section 13's writer reads the same `cellSort` beside `nfSort` (`nfKindAt`, SET.concat and MAP.concat only), so a cell collection's value stands in a `done` end in SCHEMA 2.3's normal form: controls c231 (Set) and c232 (Map), whose starts write the items out of order; k-rust-kore's `orderCollections` orders them alike (`expect.ts --canonical`).
  - **t207's point (5)** (two SET cell collections with an instance in common) takes the registry's decided default, hook-carries: no value, as at the library (t35). It is the labelled rule `t207-hook-at-declared-sort` at `crossed`'s `collCellSet` (`concatKind`), apart from the t35 rules library Sets share, with a `native/DEFAULTS.toml` row; dedup and rest are `t207-dedup-taken` and `t207-rest-taken`, both killed by c230. No library Set answer moved (c63, c110, c67 and c83, before and after each step).
  - **t207's point (7)** (a hook K's text does not state at the sort: MAP.lookup or MAP.in_keys at a Map cell collection's sort, a SET hook at a Map cell collection's sort) is not read: `cellSig` fails such a symbol, and the gate answers `KK-WAVE0-S2-HOOK` (krun probes, COLLSLICE). The decided default hook-carries there (the library operation at the declared signature) is not yet built.
  - **kk:t260's point** (a8, 2026-11-27: injection coherence along a subsort chain XCell < XCellSet < KItem, not a no-model): kore.k answers `done(go)` today at such a text with no `inj` or hook, so it does not read the point. The decided default one-cell-collection gets a labelled rule and a DEFAULTS row, and apart a `-taken` mutant with a killer. Where kore.k reads the point is not yet planned (the subsort reader, not section 12's admission).
  - **LIST** (k-rust-a8's order, the first of the remaining hooks): LIST.unit, LIST.element, LIST.concat, LIST.get, LIST.update and LIST.size at the library's signature (cSigOf rows; an Int place is a sort hooked INT.Int, `collInt`), a List value read from its term as the sequence of its items (`dec` at `collList`, a concatenation never crossed), L[I <- V] written as L's own term with the item at I replaced (`replAt`). kk:t356-list-off-range's points (L[I] off the list, L[I <- V] off the list, and L[I <- V] at a negative index within the list's length, (4)) take the registry's decided default no-value: the labelled rules `t356-list-get-off-range`, `t356-list-update-off-range` and `t356-list-update-from-back`, one `native/DEFAULTS.toml` row. Mutants `t356-from-back-update-taken` (killed by c244) and `t356-rest-taken` (killed by c243 and c244); control c242 holds the six hooks' stated values. A List cell collection stays t207's point (`cellSym` fails a LIST hook). The gaps (controls c245 to c249): an index that is no Int literal answers `KK-WAVE0-S2-HOOK-LIT` (c245) and one whose value is no `\dv` `KK-WAVE0-S2-HOOK-ARG` (c246), no end being ruled there; L[I] at 0 <= I < size(L) counts from the front (c247, which kills `c1-list-get-counts-from-one`); a LIST hook a sentence applies answers `KK-WAVE0-S2-HOOK-EQ` under an expectation waiver citing kk:t405-hook-attribute (c248); and a collection operand whose value is a collection term, as a rule's match binds one, is read as that term (`decVal`, `collTermAt`; c249, which kills `c1-collection-value-operand-unread`) and stands as that term where a new value is built from it (`standVal`; c250, which kills `c1-collection-value-stands-as-written`), so a List value built by one step is read and rebuilt by the next. The MInt variants (t456), LIST.make, LIST.updateAll, LIST.fill, LIST.range, LIST.in and LIST.push are not read (the gate's ticket).
  - The remaining hooks (SET.choice, SET.set2list, MAP.choice, MAP.keys_list and the MAP hooks t206, t355, t359 and t456 use, RANGEMAP) are not yet planned per hook here.

## 6. Family 4: STRING, BYTES, FLOAT, MINT and BUFFER

### 6.1 STRING (on kore.k's host; kore.k applies part of it, family 1)

**(a) Value representation.**
- **Decoding.** An object `\dv{S}(L)`, where S is declared with STRING.String, is the string L decodes to under KORE's escapes (t405 (12); kore-syntax.md:41-76, which are K's, domains.md:1692-1703). Built in STRSLICE (`decodeLit`, a decoder in K over host strings, `chrChar` applied at scalar values only), and since its fourth lane read for Int and Bool literals too (section 6.1 (c)).
- **Encoding.** The way back escapes `"`, `\` and the characters KORE's literal syntax excludes, by one fixed choice of escape, so that each string has one spelling.
- **An open point.** Whether the surrogate code points are characters is t405 reason (12)'s open point.

**(b) Per hook.** All are stated-pure except STRING.uuid.

| hook | K symbol | line | total | points K's text leaves | entries |
| --- | --- | --- | --- | --- | --- |
| STRING.String | sort | 1707 | | literals; surrogates | t405 D |
| STRING.concat | `+String` | 1725 | yes | none | t171, t405 cite |
| STRING.length | `lengthString` | 1733 | yes | none | |
| STRING.chr | `chrChar` | 1742 | | off range | t174 (unsettled) |
| STRING.ord | `ordChar` | 1743 | | not one character | t174 (unsettled) |
| STRING.substr | `substrString` | 1758 | yes | invalid indices; an empty range | t170, t171 (unsettled) |
| STRING.find | `findString` | 1768 | | index out of range | t172 (unsettled) |
| STRING.rfind | `rfindString` | 1769 | | the direction; the length; past it and below 0 | t245, t494 (unsettled) |
| STRING.findChar | `findChar` | 1779 | | via findString; rules 1891-1892 | t172 |
| STRING.rfindChar | `rfindChar` | 1780 | | the same; rules 1893-1894 | t245, t494 |
| STRING.float2string | `Float2String` | 1813 | yes | which string: "determined by the backend", round-tripping (1801-1804) | t471 (settled: one unnamed string of Float's syntax, String2Float of it the Float itself; injective) |
| STRING.floatFormat | `Float2String(F, format)` | 1814 | | the result of `mpfr_printf` (1806-1810), stated by reference (SCHEMA 2.2) | t472 (unsettled at one R conversion e, E, f, F, g, G: the mpfr_t's precision, own-precision or rest, on which e and E with no precision written depend, MPFR's own default governing there over N1570's and N3220's 6 by the chain's precedence (a8, 2026-11-27; t472 (4)(b)); MPFR 4.2.2 only read, and its words (rounding, precision, the tie rule at precision zero, non-real values, the handover to printf) settled in the text column for 4.2.2 (a8, 2026-11-27; t472 (4)), the cross-version check not done; flags, width and layout stated by C printf by reference, settled for the versions read where C11 N1570 and C23 N3220 state them alike (C17 N2176 password-protected, unread); open besides the exponent's digit count, two-digit or minimal, and a negative zero's sign, negative-sign or negative-value, where the + flag's wording differs between C11 and C23; pins specs/SPECS.toml); other formats, a, A, b unruled |
| STRING.string2float | `String2Float` | 1815 | | a string that is no Float literal | t470 (unsettled; no-value, rest); strings in one of t90's syntaxes only are t90's |
| STRING.string2int | `String2Int` | 1834 | | a string that is no Int literal | t466 (unsettled) |
| STRING.int2string | `Int2String` | 1835 | yes | leading zeros (no sentence; the sign, 1822-1823, is stated) | t466 (unsettled; no-leading-zeros or rest) |
| STRING.base2string | `Base2String` | 1836 | | a base outside 2..36; a negative integer; the letter case (1830-1831); leading zeros | t466 (unsettled; the case lowercase or uppercase, leading zeros no-leading-zeros, each or rest) |
| STRING.string2base | `String2Base` | 1837 | | a sign; a base outside 2..36; invalid digits | t173 (unsettled; sign and radix); t466 (unsettled; invalid digits) |
| STRING.replaceAll | `replaceAll` | 1852 | yes | none; rule 1917 | |
| STRING.replace | `replace` | 1853 | | Count < 0 (1908-1910) | t175 (unsettled) |
| STRING.replaceFirst | `replaceFirst` | 1854 | yes | none; rules 1901-1905 | t170, t171, t355 cite |
| STRING.countAllOccurrences | `countAllOccurrences` | 1855 | yes | an empty needle | t176 (unsettled) |
| STRING.eq | `==String` | 1865 | yes | none | t33 |
| STRING.ne | `=/=String` | 1866 | yes | none; rule 1867 | |
| STRING.lt | `<String` | 1869 | yes | none | t33 |
| STRING.le, .gt, .ge | `<=String`, `>String`, `>=String` | 1870-1872 | yes | none; rules 1887-1889 | |
| STRING.category | `categoryChar` | 1882 | | deprecated, "only supported on certain outdated backends" (1877-1879); no value described | HOOK-UNDESCRIBED |
| STRING.directionality | `directionalityChar` | 1883 | | the same | HOOK-UNDESCRIBED |
| STRING.uuid (W) | `newUUID` | 1885 | | `impure`; no value stated | t468 (unsettled; every occurrence one string or none) |
| STRING.token2string | `Id2String` and `kstring` | 2295; kore.k:1033 | yes | any token sort (t405 A) | t405, t19, t440 |
| STRING.string2token | `String2Id` | 2296 | yes | a string beyond the sort's regex | t405, t19, t440, t443 (unsettled) |

**(c) Slice STRSLICE (a8, graph v94; kore.k section 11, "STRSLICE").** The first STRING slice, read through H1's table and H2's guarded domains.
- **Reading a `\dv`.** A sort is String's domain by its sort hook `STRING.String` (domainSort). Its `\dv{S}(L)` is the string L decodes to under KORE's lexical syntax alone (kore-syntax.md:17-77): a printable ASCII character U+0020 to U+007E but `"` and `\` stands for itself; `\t \n \f \r \" \\` stand for U+0009, U+000A, U+000C, U+000D, U+0022, U+005C; `\xhh`, `\uhhhh` and `\Uhhhhhhhh` for the code point their hex digits write, either case. An escape of a surrogate or above U+10FFFF, or of another letter, is no escape of KORE's (kore-syntax.md:33-34): the literal is not read (`dvLitEsc`, `KK-WAVE0-S2-DV` where a fact of it is needed). The literal facts are t405 [ruling.kore] (3)'s, on the decoded strings. The decoder is kore.k's own (`decodeLit`), applying chrChar only at scalar values. Int and Bool literals are read from their decoded string too (`litOf` through `litDec`; fourth lane): `\dv{N}("\x37")` is the literal 7, so c31 ends at its ruled end {c(\dv("42"))} and its FLOW.toml expectation waiver is gone; a Bool literal is written back as "true" or "false" (`boolDv`), whatever escapes spelled it; a text that is no escape of KORE's keeps `dvLitEsc` (`KK-WAVE0-S2-ADD-LIT` at INT.add).
- **Writing a value.** One spelling per string (`strDv`), the one the canonical form of a pattern gives (`../SCHEMA.md` 2.3, "The patterns": an end is compared through k-rust's canonical form, and `expect.ts --canonical` holds every finals pattern to be its own): U+0009, U+000A, U+000C, U+000D, U+0022 and U+005C by their letter escapes `\t \n \f \r \" \\`; any other printable ASCII character as itself; every other code point as `\xhh` up to U+00FF, `\uhhhh` up to U+FFFF, `\Uhhhhhhhh` above, lowercase hex digits of that fixed width, built from kore.k's own digits (never Base2String, whose letter case is t466's open point). The canonical form orders a `\dv` by its decoded string (k-rust-kore's `KoreString` compares its stored code points, UTF-8 bytes, not its spelling), so two spellings of one value order alike.
- **Hooks computed, with their signatures** (each argument and result sort by its sort hook): concat (T, T) : T; length (T) : N; eq, ne, lt, le, gt, ge (T, T) : B (by code point); chr (N) : T; ord (T) : N; substr (T, N, N) : T; find (T, T, N) : N; replace (T, T, T, N) : T; countAllOccurrences (T, T) : N; rfind, findChar, rfindChar (T, T, N) : N; replaceAll, replaceFirst (T, T, T) : T; string2int (T) : N, int2string (N) : T, base2string (N, N) : T, string2base (T, N) : N (seventh lane). replace and countAllOccurrences are computed by their library equations (domains.md:1896-1899, 1911-1916), the prefix before an occurrence and the rest after it being described strings, never substrString at an empty range; replaceAll by 1917 (replace at the count), replaceFirst by 1901-1905 (replace at 1), findChar by 1891-1892 (the least of findString at its characters; -1 at the empty search string at every index). rfindString and rfindChar never apply the host's rfind (its direction is t245's point): their positions are found by findString at indices of the haystack, overlapping occurrences each a position (`lastUpTo`, `charLastUpTo`).
- **The points, decided defaults first** (kcore/open-points.toml, read-only; each confirmed there `status = "decided"`):
  - t174, chr-ord-off-range, default no-value: rules `t174-chr-no-value` (a number below 0 or above 0x10FFFF) and `t174-ord-no-value` (a string not of one code point): no value. Alternatives: some-value, `t174-some-value-taken` (answers `KK-WAVE0-S2-STR-UNNAMED`); rest, `t174-rest-taken` (`KK-WAVE0-S2-CHR-ORD`). A surrogate's number is t405 (12)'s point: `KK-WAVE0-S2-STR-SURROGATE`.
  - t175, replace-negative-count, default no-value: rule `t175-replace-no-value`. Alternatives: `t175-some-value-taken` (`-STR-UNNAMED`), `t175-rest-taken` (`KK-WAVE0-S2-REPLACE-NEG`).
  - The BYTES five (t178 description, t179 no-value, t444 length-bound, t445 zero, t450 letter) are decided too and belong to the BYTES slice below.
- **Undecided points: open tickets.** t170 (substr at B > E: `KK-WAVE0-S2-SUBSTR-REVERSED`; mutant `t170-empty-string-taken`, the value ""), t171 (B = E: `-SUBSTR-EMPTY`; `t171-empty-range-taken`, ""), t172 (find at an index at or past the length: `-FIND-PAST`; `t172-not-found-taken`, -1), t176 (count at the empty needle: `-COUNT-EMPTY`; `t176-letter-taken`, its no model named by no settled id, the interim `KK-EQ-NO-MODEL`). No registry row decides any of the four, so none has a labelled rule (a8, 2026-11-28). Where the operation is total (substr, countAllOccurrences) rest states one value no sentence names, which kore.k does not carry, and answers `-STR-UNNAMED`, as t174's some-value does: `t170-rest-taken`, `t171-rest-taken`, `t176-rest-taken`. find is not total, and t172's rest (some value or none) runs to no one end and answers `-FIND-PAST`, the strict answer: an UNMUTATED.toml row. At t171's edges, (0, 0) and (n, n) of a non-empty string, every reading gives "" (t171's reason), which kore.k computes (`substrEdge`). Points no entry rules answer tickets of their own: `-SUBSTR-PAST` (t170 (5)'s silent point), `-SUBSTR-NEG`, `-STR-EMPTY-NEEDLE` (`-FIND-NEG` until KDSTRLAG, now t184's decided rest).
- **The second hooks' points** (fourth lane). Each open point has one rule, shared by every hook that meets it, so a reading taken is one edit with one killer.
  - **Decided by KCore's registry rows (KDSTRLAG; native/DEFAULTS.toml rows since KDSTRDEFS, find-negative-index's since KDSETDEP, tools/check.py's PREMCHECK admitting a settled departure).** A point decided rest leaves the application a residual of unknown definedness (`h2Rest`, carried by `hRest` to `hookApp`, whose `hookRestBy` gives `residual(F, Vs, resUnknown)`, as `[t13-rest]` does at an uncovered function); `hookAtBy` reads the residual mark before the hook is asked again, as `apply` does.
    - t245's direction (rfind-direction, at-or-before): rule `t245-direction-at-or-before` (`rfindDir`, both hooks, every I >= 0): the last occurrence at a position at most I, -1 where none. Past the length a non-empty needle occurs nowhere at or past n, so the direction gives the last occurrence in the haystack: t494 past the length needs no point of its own (c263, c270: {c(2)}, {c(1)}). Mutant `t245-direction-at-or-after-taken`, killed by c260 (("abab", "ab", 3): {c(2)}; taken {c(-1)}), c263, c270 and c275.
    - The length (search-at-length, rest): whether the empty string occurs at index n, one choice fixing findString(S, "", n) and rfindString(S, "", I) at I >= n together (rule `t245-search-at-length-rest`, `searchAtLength`, read by `findAtLength` and `rfindAtLength`), so an interpretation cannot take it one way for find and another for count. At a non-empty needle at n, findString is -1 and rfindString the last occurrence under every reading (c274 {c(-1)}, c275 {c(1)}). Mutants `t245-length-occurs-at-length-taken`, `-not-at-length-taken`, `-un-rebased-offset-taken`, killed by c279-strslice-search-at-length (go => c(fnd("ab", "", 2), rfnd("ab", "", 5)), the two residuals). countAllOccurrences and the replacements at the empty needle are fixed by the same choice and still answer their tickets.
    - t494 below zero (rfind-below-zero, rest): rule `t494-below-zero-rest` (`rfindBelowZero`, both hooks; rfindChar at the empty search string stays -1, 1894). Mutants `t494-below-zero-below-zero-not-found-taken` (-1, the reading bound-at-or-before's value there), `-no-value-taken` and `t494-below-zero-bound-at-or-after-taken` (the last occurrence in the haystack, at the two dispatch rules, `rfindBelowZero` taking no argument), killed by c269 and c271 (the residual).
    - t184, findString below zero (find-negative-index, rest): rule `t184-find-negative-rest` (`findDom`; findChar through it, 1891). Mutants `t184-from-start-taken` (the answer at 0, read at index 0 through `h2From`, so findChar takes its own equation's value at 0) and `t184-no-value-taken`, killed by c268 (fch("ab", "b", -1), the residual; taken {c(1)} and {}).
    - `KK-WAVE0-S2-RFIND-LENGTH` is retired; `-FIND-NEG`, `-RFIND-DIRECTION` and `-RFIND-RANGE` are produced by no rule as written.
  - t172 off the indices: findChar at I at or past the length goes through `findDom`, so `t172-not-found-taken` takes -1 there too.
  - t176 at replaceAll's empty needle (its reason: "shares the point"): through `countDom`, so `t176-letter-taken` and `t176-rest-taken` take it too (c264, killing both).
  - The empty needle at rfindString (at an index) and replaceFirst: `-STR-EMPTY-NEEDLE`, as at findString. t176's reason asserts findString(S, "", 0) = 0 by its occurrence premise, which would decide replaceFirst(S, "", R) = R +String S; t176 is unsettled and rules countAllOccurrences, so that is not read here.
  - The empty search string of findChar and rfindChar: -1 at every haystack and index (1892, 1894).
- **Controls** from c200: c200-strslice-string-values (decoding and the writer, concat and length; {c("aA\n\"\\\xe9", "2")}).
- **Done** (second lane): t174-some-value-taken and t174-rest-taken, killed by c201-strslice-t174-chr-no-value (chr(-1)) and c202-strslice-t174-ord-no-value (ord("ab")), each ending {} under t03's default, as c52; t175-some-value-taken and t175-rest-taken, killed by c203-strslice-t175-replace-no-value (replace at -1, {}); the canonical disagreement at c200, settled by writing the canonical form's spelling (above).
- **Done** (third lane): the mutants of the undecided points, t170-empty-string-taken and t170-rest-taken killed by c204-strslice-t170-substr-reversed (substr at (2, 1)), t171-empty-range-taken and t171-rest-taken by c205-strslice-t171-substr-empty ((1, 1)), t172-not-found-taken by c206-strslice-t172-find-past (find at 5), t176-letter-taken and t176-rest-taken by c207-strslice-t176-count-empty (count at ""), each control ending at its point's ticket; UNMUTATED.toml's kk:t172-find-out-of-range#rest; t171's edges ("" at (0, 0) and (n, n), c208-strslice-t171-substr-edges, {c("", "")}; no other answer of the corpus moved); c209-strslice-escapes, a literal of U+0009, U+000C, U+000D, U+263A and U+1F600, its start and its finals printed by k-rust-kore's printer through the binding from the decoded string ({c(L, 5)}).
- **Done** (fourth lane): rfind, findChar, rfindChar, replaceAll and replaceFirst with their points (above); controls c260-strslice-t245-rfind-direction (`-RFIND-DIRECTION`), c261-strslice-search-values ({c(1, 3, -1, 1, -1, -1)}), c262-strslice-replace-values ({c("xab", "xx", "ba", "abc")}), c263-strslice-t172-rfind-past (`-FIND-PAST`), c264-strslice-t176-replaceall-empty (`-COUNT-EMPTY`); the decoder for Int and Bool literals, c31 at its ruled end. Against the third lane's answers (every native document krun through both kore.k), only c31 moved, to {c(\dv("42"))}, the end its end.toml argues (kk:t405-hook-attribute reason (11): "\x37" decodes to the literal 7); the other 166 kept their answers, and the new controls agree with their documents.
- **Done** (fifth lane): `ordText` (section 13) orders two \dv texts by their decoded strings (`decodeLit`, then `ordStr`, code-point order), as SCHEMA 2.3's order states and k-rust-kore's `KoreString` orders them; before, a text with a backslash stopped the order at `KK-WAVE0-S2-DV`, so an end holding an escaped string inside a Set or Map was never written. `ticketDv` stays where a text does not decode, which no lexed text reaches: kore-syntax.k's KoreString token admits exactly KORE's escapes, so `decBad` (and `dvLitEsc`) is kept for totality only, and `hasEsc`, ordText's one reader, is gone. Control c265-strslice-set-decoded-order: a Set {k("\xe9"), k("z")} written U+00E9 first, the spelling's backslash (U+005C) before z but the decoded U+00E9 after it, ending {r(cat(el(k("z")), el(k("\xe9"))))}, its own canonical form (`expect.ts --canonical`); the kore.k before answers `KK-WAVE0-S2-DV` there. A bad escape at an Int literal is no control: such a text does not lex (above), so it is no program kore.k reads; c266-h1-int-decoded-backslash takes the nearest, a valid escape whose decoded text is no Int literal (`"4\\2"`, the characters 4, U+005C, 2: `dvLitNone`, through `escLit`'s branch at a decoded backslash), ending `KK-WAVE0-S2-ADD-LIT` (at a hook argument `dvLitEsc` and `dvLitNone` give that one ticket; they part only where a fact is needed, `-DV` against `KK-WAVE0-L3-UNSTATED`). The second hooks off their indices and at the empty needle, one control per ticket end: c267-strslice-t172-findchar-past (findChar at the length, `-FIND-PAST`), c268-strslice-findchar-neg, c269-strslice-rfind-neg and c271-strslice-rfindchar-neg (at -1, `-FIND-NEG`, no entry ruling below 0), c270-strslice-t172-rfindchar-past (past the length, `-FIND-PAST`), c272-strslice-rfind-empty-needle and c273-strslice-replacefirst-empty-needle (`-STR-EMPTY-NEEDLE`); the length itself at rfind and rfindChar is left to t245's catalogue lane (a8, 2026-11-28), and findChar's and rfindChar's empty search string, -1 at every index, is c261's. (The claim that c267 and c270 kill `t172-not-found-taken` is withdrawn by the sixth lane: each ends at a ticket, so the kill covers nothing.) Against the fourth lane's answers (every native document krun through both kore.k), no answer moved: 173 kept their answers, as they must, `decodeLit` being the identity on a text with no backslash, so ordText's order moves only where a \dv with a backslash is ordered inside a Set or Map, which no earlier document holds (it would have answered `-DV`); the nine new controls agree with their documents.
- **Done** (sixth lane): rfind's indices after the catalogue's t245 (4) and the new kk:t494-rfind-out-of-range (catalogue branch kdstrcat). One phrase, "first (respectively, last)", serves find and rfind, so the split find 0..n-1, rfind 0..n is no reading: `rfindDom` and `rfindCharDom` read t245's direction at 0 <= I < n only; at I = n they answer `KK-WAVE0-S2-RFIND-LENGTH` (t245 (4)'s length point, at every needle of rfindString and every non-empty search string of rfindChar: under length-past-the-end the length takes t494's readings, whose no-value gives none even where the needle occurs nowhere, so not even -1 is every reading's there); past n and below 0 `KK-WAVE0-S2-RFIND-RANGE` (t494), no longer t172's `findDom`. rfindChar at the empty search string stays -1 at every index (1894). Controls c263, c269, c270 and c271 re-argued from t494 and ending at `-RFIND-RANGE` (their directory names kept); c261's rfnd("abc", "d", 3), at the length, moved inside the string, rfnd("abc", "d", 1), keeping {c(1, 3, -1, 1, -1, -1)}. `t172-not-found-taken`'s prose no longer claims kills by c263, c267 or c270, nor that rfind meets its rule: each of those ended at a ticket. Against the fifth lane's answers (every native document krun through both kore.k) exactly those five controls moved; 177 kept their answers. Comments beside `decBad` and `dvLitEsc`: no lexed text reaches them (kore-syntax.k's KoreString admits exactly KORE's escapes).
- **Done** (seventh lane): controls c274-strslice-t245-rfind-length (rfnd("abc", "d", 3), the needle occurring nowhere at the length) and c275-strslice-t245-rfindchar-length (rfch("ab", "b", 2), through 1893), each argued from t245 (4), length-past-the-end handing the length to t494, whose no-value gives none; both end `KK-WAVE0-S2-RFIND-LENGTH`, kore.k's I = n rules unchanged (their scope waits on the catalogue's answer at n = 0, STRCAT-6). The stale lines that no decoder exists (KK-WAVE0-S2-HOOK-LIT's and KK-WAVE0-S2-DV's prose, section 4 (a)). The conversions (a8: KCore rows, no open end; the registry rows are KCore's to add, DECIDE-CONV): String2Int, Int2String, Base2String and String2Base read at their signatures (`hookSig`), what every reading of t466 and t173 states computed, each point that parts its own ticket (kore.k section 11, `string2IntDom`, `int2StringDom`, `base2StringDom`, `string2BaseDom`; native/TICKETS.toml). String2Int at a string of INT's syntax is its integer (t466 (2), `intLit`); String2Base at a radix in 2 to 36 and a nonempty string of its digits, either case, its integer (t466 (3)), by kore.k's own digit fold (`radixVal`). Leading zeros are a point of the string written, not of the string read: t466 (2) gives String2Int("+007") = 7 and (3) reads any string of the radix's digits, under every reading, while (9) leaves open whether Int2String and Base2String write them. So Int2String answers `-CONV-ZEROS` at every integer, no string being every reading's at any; Base2String tests the radix (`-BASE2STRING-RADIX`, t466 (6)), then the sign (`-BASE2STRING-NEG`, (7)), then a letter digit (`-BASE2STRING-CASE`, (4)), else `-CONV-ZEROS`; String2Base the radix (`-STRING2BASE-RADIX`: t173 states nothing there and no reading of it names the point), then a sign before the radix's digits (`-STRING2BASE-SIGN`, t173), else a string with no digit or another character (`-STRING2BASE-DIGITS`, t466 (8)). Controls c276-strslice-conv-values ({c(7, -12, 255, 5, 35)}: s2i("+007"), s2i("-12"), s2b("FF", 16), s2b("0101", 2), s2b("z", 36)) and c277-strslice-t466-int2string-zeros (i2s(7), `-CONV-ZEROS`). No mutant and no labelled rule: no registry row decides a point of either entry.
- **Left** (next lane): the conversions' -taken mutants and labelled rules, once KCore's DECIDE-CONV rows decide a point; until then a mutant would be killed only against a ticket (a kill that covers nothing). t173 has no reading of String2Base at a radix outside 2 to 36 (a catalogue change, before KCore can add a row for it). The token hooks. (findString at I = n is now the length point's at the empty needle and -1 elsewhere: KDSTRLAG, above.) Left after KDSTRLAG: t185 at 0 <= I < n; the n1 ties; t466's letter case (base2string-letter-case: `base2StringDom` still answers tickets, so its uppercase mutant has no site).
- **BYTES and JSON, later slices.** BYTES is BYTESSLICE (6.2 (c)): kore.k imports it since increment 2, its decided defaults are labelled rules, and a written form of a Bytes value in an end still waits on G10 (D1's kind). JSON (t475) needs the JSON module's import and String2JSON's validity test over RFC 8259 and ECMA-404 (specs/SPECS.toml), JSON2String's one unnamed string answering a silent ticket.

### 6.2 BYTES, FLOAT and MINT (MINT on kore.k's host since MINTSLICE)

**(a) Value representation.** The owner's decision (k-rust-a8, 2026-11-28): FLOAT, MINT and BYTES are imported into kore.k, and kore.k calls the host's hooks for what K's text states and every implementation agrees on, each call behind its domain (rule 2) and inside one application (rule 5). Every catalogue point of the three families is a rule of kore.k's own, citing its entry and registry row, with a mutant per alternative (boundary inputs, special values, literal syntax, out-of-domain inputs). A function is computed in K only where its catalogue entry shows a convention dispute inside it, that entry being the rationale (INT.powmod by t203 is the pattern). A gap on krust's side is a kore.k ticket at that hook while krust is the host, never a reason to compute in K. MINT is imported since MINTSLICE, BYTES since BYTESSLICE's increment 2 and FLOAT since FLOATSLICE's increment 2 (kore.k imports ten modules: section 2's seven, MINT, BYTES and FLOAT).

- **MInt** (MINTSLICE; kore.k section 11, "MINTSLICE"). Not ruled by t405 D; kk:t427-mint-literal-width rules what K's text states of MInt's values and literals.
  - **The sort.** A sort application of one argument whose sort is hooked MINT.MInt is MInt at that instance (t454, per instance). Which width a KORE sort argument writes is not ruled (t454 (6), t427 (4)), so a value's width is its literal's suffix. kdparam's walk of sort-parameter applications takes over the gate's reading of `SortM{W}`; where it reads the width from the sort argument, that width selects the host instance below.
  - **The literals,** checked before any host call: t427 (2)/(3)'s token (an Int literal, p or P, the width's digits), any other string no literal. In range under both readings (0 <= v < 2^(N-1)) the literal is v; elsewhere the registry's decided default `mint-literal-out-of-range` = residue, the labelled rule `t427-mint-literal-residue` (DEFAULTS.toml; mutants `t427-no-value-taken`, `t427-rest-taken`, killed by c340 and c341). A value is held as (N, U), U its unsigned reading, and written back as `"<U>p<N>"`.
  - **The host calls** (rule 5). bitwidth, uvalue, svalue, and, xor, or, eq, ne, the eight comparisons, udiv, urem, sdiv and srem are the host's MINT operations, applied inside one application: Int2MInt(U) at the width, the operation, MInt2Unsigned of an MInt result. The bridge is kept only where MInt2Unsigned of Int2MInt(U) is U, so it rests on MInt2Unsigned's statement (2911-2915), not on Int2MInt's at U >= 2^(N-1). No catalogue entry shows a convention dispute inside these operations, so none is computed in K.
  - **The static-width limit** (an implementation limit of kore.k's, not a point of the theory). The host call needs the width written as a sort: a host MInt is at a sort MInt{N} of kore.k's own text, and a {Width} rule is instantiated only at the sorts written there (krust kcompile reports a parametric rule over MInt{Width} as ambiguous between its instances). kore.k writes 8 (domains.md:2882), 64 and 256 (2931, 2980). a8's ruling (2026-11-28): keep those, and add an instance for every width the kompiled corpus uses. A read-only survey through the binding's sorts (the hooked MINT.MInt sorts' applications and the `\dv`s at them, over the 290 reference-kompiled definitions, the cases' kompiled definitions, the entry texts and the controls) found only the library's `SortWidth` variable in the kompiled definitions, `Sort64` with p64 literals in t427's text and c341, and the controls' p8 literals: no width outside the three. Any other width answers `KK-WAVE0-S2-MINT-HOST-WIDTH`, open work and never coverage, closed by one instance per width, never by a K computation.
  - **The guards,** each before the host call (rule 2): two widths at one sort, `KK-WAVE0-S2-MINT-WIDTH` (t427 (4)); a zero divisor, kk:t441-mint-division-by-zero's decided default `mint-division-by-zero` (policy stated-value-else-none): the labelled rules `t441-mint-rem-zero-dividend` (%uMInt, %sMInt: the dividend) and `t441-mint-div-zero-no-value` (/uMInt, /sMInt: no value), mutants `t441-rest-taken`, `t441-some-value-taken`, `t441-no-value-taken` and `t441-modulus-dividend-taken`, killed by c342 and c343; /sMInt and %sMInt at a negative operand (the host's MInt2Signed), t441's "not ruled here", `KK-WAVE0-S2-MINT-SIGNED-NEG`.
  - **krust's gaps** (e1's E4 inventory): pow, round, sext, smax, smin, umax, umin, MInt2bytes and bytes2MInt are not evaluated by krust's backend. Each is a kore.k ticket of its own at that hook, closing when krust evaluates it (a8, 2026-11-28): `KK-WAVE0-S2-MINT-HOST-UNEVALUATED-POW`, `-SMAX`, `-SMIN`, `-UMAX` and `-UMIN`, which ^MInt and the four min/max answer at their one-width signature; `-ROUND`, `-SEXT`, `-MINT2BYTES` and `-BYTES2MINT` are rows no run answers yet, roundMInt and signExtendMInt (two widths) and the Bytes conversions staying at the gate's `KK-WAVE0-S2-HOOK` until their signatures are read.
  - **Not read yet** (increment 2): +MInt, -MInt, *MInt, ~MInt, --MInt, the shifts and Int2MInt, which krust evaluates; their points (a shift amount at or past the width, for one) get rules of kore.k's own as above.
  - **After e1's rows land:** the staged registry row `list-mint-variants-off-range` (t456) decides LIST.getMInt, updateMInt and sizeMInt off range; it is not on main yet and not cited in DEFAULTS.toml.
- **Bytes.** t405 (12) states no value of a Bytes literal, so a `\dv` a text writes at a BYTES.Bytes sort has no stated element and answers `KK-WAVE0-S2-DV` (gap G10). Values come only from operations (`.Bytes`, `Int2Bytes`, ...). Inside one application a value is a host Bytes (`hBytes`); between steps it is kore.k's own carrier, a `\dv` of its sort spelled as `strDv` spells one character per byte (code point b for byte b), converted with stated hooks only (`Int2Bytes(1, b, LE)` and `+Bytes` in, `lengthBytes` and the lookup at a valid index out), never through String2Bytes or Bytes2String (t461's point). An end that would hold one is not written (`KK-WAVE0-S2-BYTES-END`) until G10 gives a written form of a Bytes value in an end, a KRS design item of D1's kind.
- **Float.** A literal's value is the format's datum (t405 (12), t140, t141). Which strings are literals is open (t90, t290). **Imported (FLOATSLICE increment 2, the owner's decision of 2026-11-28):** kore.k imports FLOAT and calls its host's hooks where K's text states the value and every implementation agrees; every catalogue point is kore.k's own rule, guarded before any host call; K computes a function only where its entry shows a convention dispute inside it; krust's gaps are tickets at their hooks (kore.k, FLOATSLICE).
  - *Reading a literal (rule 5's decode).* kore.k's own reader: the t90 forms (`floatLit`, `fBody`, `fMant`; `KK-WAVE0-S2-FLOAT-FORM` where t90's readings part, a field of 0 among them; `dvLitNone` off both); the format, binary32 or binary64 only (`fFmtTk`; any other, a field of 1 included, `KK-WAVE0-S2-FLOAT-FORMAT`, a krust gap); the rational D * 10^X tested in integers (`fClass`, `fClassQ`): a tie `KK-WAVE0-S2-FLOAT-ROUND`, a magnitude above the largest or below the least value `KK-WAVE0-S2-FLOAT-RANGE` (t90 (3); to cite t90's out-of-range point once the catalogue names it), else the nearest datum, built on the host from integers (`fBuild`: Int2Float of the significand, exact power-of-two scaling). A zero with `-` written: `KK-WAVE0-S2-FLOAT-NEG-ZERO` (t290); with none or `+`, the positive zero (t290's written-sign, staged). NaN and Infinity are held by their format only (`fNaN`, `fInf`).
  - *Why not string2token/token2string at Float.* kink refuses both at a hooked sort (representation clause G-T; the declaration census's rule H), so kore.k neither reads nor spells a literal through the host: it writes a number as its datum's exact decimal expansion (`fDatText`: the exponent by exact comparisons with powers of two, the significand by Float2Int at an exact integer), a zero as `0.0pNxM`. If kink admits them, the host's spelling (17 or 9 digits) needs kore.k's reader at the edges (binary32's largest datum spells above the range, binary64's least below it).
  - *Host calls.* precision, exponentBits, sign, isNaN; neg and abs; le, lt, ge, gt, eq (any two formats, t144 (1); false at a NaN literal before the host, t144 (2)); maxValue; int2float at a nonzero integer that is a datum (`fClassQ`; else `KK-WAVE0-S2-FLOAT-INEXACT`, t142; at 0, `KK-WAVE0-S2-FLOAT-UNNAMED`, t143's zero sign).
  - *kore.k's own labelled rules.* `t143-abs-positive-zero` (writes `0.0pNxM` directly; mutant `t143-abs-zero-rest-taken`, c321); `t143-neg-flip-zero` (its result, a negative zero, is unwritable: its mutant is owed); `t442-float-format-nonpositive-field` (no value at a field of 0 or less of maxValue and int2float; mutants `t442-some-value-taken`, `t442-rest-taken`, c325). t442's scope is a field not positive; a field of 1 is t141's ordinary format.
  - *Guard mutants.* `float-literal-tie-host-read` (c322), `float-literal-range-host-read` (c324), `float-int2float-inexact-host-read` (c327), `float-literal-exponent-unread` (c320). Controls c320-c327.
  - *Staged rows, to wire once e1's land:* t144 ends, t147 ends, t290 written-sign (the reading kore.k already takes at zero literals), t145 some-value, t146 quotient-2; t140's inexact-arithmetic-rounding (a8, 2026-11-28: default nearest-even, its text reading rest) at add, sub, mul, div: exact through the host, inexact by the labelled rule `t140-inexact-arithmetic-rounding` with the mutant `t140-inexact-arithmetic-rounding-rest-taken` (no value) and a control at 0.1 + 0.2 (`fClassQ` gives exactness).
  - *FLOAT4 (2026-11-28):* t90's literal-forms by its decided policy either-form-value (rules `t90-literal-forms-productions`, 1e3, and `t90-literal-forms-prose-form`, -.5; mutants `t90-literal-forms-prose-form-taken`, `t90-literal-forms-productions-taken`; c502, c503; a field of 0 stays `KK-WAVE0-S2-FLOAT-FORM`, no \dv that denotes nothing being carried); a literal below half the least datum is 0, the zero of its written sign (`fcZero`; mutant `float-literal-underflow-range-taken`, c504), so `KK-WAVE0-S2-FLOAT-RANGE` is above the range alone; Int2Float at no datum by t142's decided departure nearest-even, the host's (`t142-inexact-conversion-nearest-even`; mutant `t142-rest-taken`, the residual; c327; `KK-WAVE0-S2-FLOAT-INEXACT` retired); maxValueFloat at a zero value is the unnamed application (`hUnnamed`, `evHookUnnamed`; the former work ticket KK-FLOAT-WRITE-UNNAMED-ZERO, latent behind FLOAT-FORMAT). Controls c500 (the empty text) and c501 (+NaN) answer `KK-WAVE0-S2-HOOK-LIT`.
  - *t142's probe mutants are owed:* down and up, which no implementation shows.
  - *Left.* Tickets, one per hook, at acos, asin, atan, atan2, cos, sin, tan, exp, log, pow, rem, exponent, minValue, rat2float, float2string, string2float, floatFormat, float2int (at NaN or infinity), and minValue and round at t442's field; floor, ceil, trunc, root, add, sub, mul, div, min, max, round, float2int at finite operands; other formats once krust computes them.

**(b) Classes and entries.** All three families are stated-pure.
- **BYTES (26).**
  - Rulings by entry: t177 for what a valid index is (which update, get, substr, replaceAt and memset use); for replaceAt, t178 (the end bound) and t448 (an empty src off the range); for both replaceAt and memset, t447 (a negative start whose end is a valid index); for memset, t449 (the end bound, settled: the description's value), t450 (v outside -128..127), t179 (a run that leaves dest), t459 (count 0 at index < 0 or index >= the length) and t460 (a negative count, any index and v) and t478 (count 0 inside the range); all but t449 unsettled; t180 for int2bytes; t181 for padLeft and padRight; t357 for bytes2int's endianness.
  - memset at count 0 off the range is unsettled by t459 (readings description: dest; no-value; rest), the exception sentence stating nothing and K's text not saying whether the empty run asks a position of dest. memset at a negative count is unsettled by t460 (readings no-value and rest), the description naming no run.
  - bytes2string and string2bytes (2089-2096) are unsettled by t461 (readings latin1 and rest): the sentence that the result "is a copy of the original" states the element-for-element map (a byte b is the code point b) or speaks of storage only; no sentence admits utf8, which is one of rest's interpretations and no reading. Both are total, so a code point above 255 gives String2Bytes one unnamed Bytes under every reading.
  - t444 rules the unsigned negative of Int2BytesNoLen (a K-rule function, not a hook); t445 leaves bytes2int at `.Bytes` open (readings zero and rest); t180 is settled at a negative length.
  - bytes2hex (total) is settled by kk:t477-bytes2hex-letter-case: one String at every Bytes, two digits per byte in order by the words' ordinary sense (the step most open to reversal), the letter case of a to f one value no sentence names (t14's shape), not tied across arguments.
  - memset at count 0 with 0 <= index < the length is ruled by kk:t478-memset-empty-in-range (unsettled): with v within -128..127 the value is dest under every reading; with v outside it, t450's question at count 0 (letter: no value; description: dest; rest).
  - Gaps (G10): encodeBytes and decodeBytes at an unknown encoding or invalid input (2012-2016); memset at count 0 off the range with v outside -128..127 (t459's and t450's questions together), which no entry rules.
  - Gap (G15, a8 2026-11-27): the MInt variants (updateMInt, getMInt, substrMInt, replaceAtMInt, padRightMInt, padLeftMInt, lengthMInt) at widths other than 64 and 256 ("Currently, only 64-bit and 256-bit `MInt` types are supported", a remark of t454 (3)'s kind) and how an MInt index, length or value is read (no BYTES sentence says signed or unsigned), which no entry rules: not G8's (t473 rules MINT's two conversions only). The *MInt variants need MINT.
- **(c) Slice BYTESSLICE, increments 1 and 2** (kore.k, "BYTESSLICE: BYTES values and hooks", after STRSLICE in section 11).
  - **The value (increment 2).** kore.k imports BYTES. Increment 1's host-String representation, and every BYTES hook it computed in K, are gone: inside one application a Bytes value is a host Bytes (`hBytes`), built from the carrier by `textBytes` in `litArg` and written back by `bytesText` in `encodeH` (6.2 (a)). The host's hook gives the value at empty, length, concat, reverse, substr, get, update, replaceAt (inside 0 <= I, I + N < L), int2bytes (N >= 0) and bytes2int (a non-empty Bytes). No function of the family is computed in K: t177 is settled with one reading and only guards the calls; t461's dispute is answered by a ticket at every argument, no value being every reading's.
  - **Literals stay unread.** A `\dv` a text writes at a BYTES.Bytes sort still answers `KK-WAVE0-S2-DV` at the gate: t405 D and reason (12) state no value of a Bytes literal, and `dvRead` is not widened. Values come from `.Bytes` and `Int2Bytes` and the operations over them. Between steps a value stands in the term as kore.k's carrier, read back by `litOf` (`bytesLit`).
  - **krust as the host (e1's E4 inventory).** krust evaluates empty, bytes2string, string2bytes, decodeBytes, encodeBytes, update, get, substr, replaceAt, padRight, padLeft, reverse, length, concat, int2bytes and bytes2int, and leaves unevaluated bytes2hex, memset and the MInt variants (getMInt, lengthMInt, padLeftMInt, padRightMInt, replaceAtMInt, substrMInt, updateMInt); replaceAt's three points, bytes2int(.Bytes), int2bytes at a negative length and string2bytes above 255 it leaves open or unevaluated. kore.k never reaches those: each is a rule of kore.k's own (t178, t447, t448, t445) or a ticket (t180's negative length, t461) decided before any call. Each hook krust does not evaluate has a host ticket of its own (a8's ruling, 2026-11-28), `KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-<HOOK>`, a TICKETS.toml row worded as an implementation limit stated by its condition, open, closing on its own when krust evaluates that hook. memset's value inside its domain is the host's, which krust does not evaluate (its run halts at the application), so kore.k answers `-BYTES-HOST-UNEVALUATED-MEMSET` there (named `KK-WAVE0-S2-MEMSET-HOST` before the shared prefix; control c307, with a FLOW.toml expectation waiver citing t449). bytes2hex is read at its signature (Bytes) : String: t477 (settled) states its value at a Bytes none of whose digits is a to f, the host's, which krust does not evaluate (`-BYTES-HOST-UNEVALUATED-BYTES2HEX`, control c308, {c("1234")} waived to the ticket, citing t477); at a Bytes holding a letter digit the value is one String no sentence names (t477 (4)), `KK-WAVE0-S2-STR-UNNAMED`, decided before any host call (control c309, no waiver). The MInt variants are not read: their signatures need MINT's sorts, sort-parametric (rule 3), so an application answers the gate's `KK-WAVE0-S2-PARAM` (a probe of lengthMInt at SortMInt{SortW64{}}, 2026-11-28; the other six by the same declaration shape, not run); their seven host tickets (GETMINT, LENGTHMINT, PADLEFTMINT, PADRIGHTMINT, REPLACEATMINT, SUBSTRMINT, UPDATEMINT) are TICKETS.toml rows no kore.k rule produces yet, answered at the hook once MINT is read.
  - **No Bytes value in an end (G10).** `canonP` stops at a Bytes `\dv` with `KK-WAVE0-S2-BYTES-END` (c301), so no end writes a value no ruling gives a written form to.
  - **Endianness and Signedness, an interim reading for a ruling.** LE, BE, Signed and Unsigned carry no sort hook. kore.k reads such an argument by the symbol attribute K's text gives each, `symbol'Kywd'{}("littleEndianBytes")` and the like (`kwOf`), never by name, and admits any unparameterized sort at those two places of the signature (`domainSort`'s BYTES.Endianness and BYTES.Signedness rows). t405 (2)'s test speaks of hooked sorts only, so this reading of an unhooked argument by its attribute is a gap for the catalogue (G16, raised here). a8's ruling on G16 (2026-11-28): the identification of LE, BE, Signed and Unsigned becomes a point of kk:t495-bytes-foreign-enum-value (and of t357, its alias), which a catalogue lane adds after e1's registry co-land, t495 being in that land; kore.k's `endOf` and `signOf` then cite it (a TODO naming t495 stands beside them), and until then `KK-WAVE0-S2-BYTES-ENUM` stays as it is. Any other argument there, t357's and t495's foreign value among them, answers `KK-WAVE0-S2-BYTES-ENUM`.
  - **Hooks read:** empty () : B; length (B) : N; concat (B, B) : B; reverse (B) : B; substr (B, N, N) : B, with no value off 0 <= start <= end <= length; get (B, N) : N and update (B, N, N) : B, with no value off a valid index (t177) or, for update, off 0..255; replaceAt (B, N, B) : B; memset (B, N, N, N) : B; padLeft and padRight (B, N, N) : B, with no value at a negative length or a value off 0..255; int2bytes (N, N, E) : B (t180); bytes2int (B, E, G) : N; bytes2hex (B) : S (t477).
  - **kore.k's own rules besides the defaults:** t178's value is the host's substr at 0..I and its concat, never the host's replaceAt there; t478 (2), count 0 inside dest at v within -128..127, is dest as it is (`h2Dest`), every reading's.
  - **Decided defaults, as labelled rules with `native/DEFAULTS.toml` rows:**
    - t178 description, `t178-replaceat-end-bound`;
    - t179 no-value, `t179-memset-bounds`;
    - t447 no-value, `t447-replaceat-negative-start` and `t447-memset-negative-start`;
    - t450 letter, `t450-memset-value-letter`;
    - t445 zero, `t445-bytes2int-zero`.

    Their mutants are `t178-letter-taken`, `t178-rest-taken` (c303), `t179-rest-taken` (c304), `t447-rest-taken` (c305), `t450-description-taken`, `t450-rest-taken` (c306) and `t445-rest-taken` (c302). Each rest mutant answers its point's own ticket (`-REPLACEAT-END`, `-MEMSET-BOUNDS`, `-BYTES-NEG-START`, `-MEMSET-VALUE`, `-BYTES2INT-EMPTY`).
  - **Points with no labelled rule answer tickets:**
    - t448, whose default rest runs to no one end: `-REPLACEAT-EMPTY`;
    - t181: `-PAD-AT-LEAST`;
    - t459, together with the gap at v off the range: `-MEMSET-EMPTY-OFF`;
    - t460: `-MEMSET-NEG-COUNT`;
    - t478 at v off the range: `-MEMSET-EMPTY-VALUE`;
    - t461 at every argument of bytes2string and string2bytes: `-BYTES-STRING-MAP`;
    - t180 at a negative length, one unnamed Bytes: `-BYTES-UNNAMED`.
  - **Controls c300-c307.** c300 holds the stated values, with the carrier read back across a step: {c(2, 65534, -257, 254, 65279, 65031, 510, 16776704, 458752)}; its ninth slot was memset's run ending at the length (65535, t449) in increment 1 and is t478 (2)'s empty run since increment 2, that value being the host's memset. The rest are c301 (G10), c302 (t445, {c(0, 0)}), c303 (t178, {c(258, 2)}), c304-c306 (t179, t447, t450, each {}; t450-description-taken now answers `-BYTES-HOST-UNEVALUATED-MEMSET` there), c307 (t449's value, ruled {c(65535)}, reaching `-BYTES-HOST-UNEVALUATED-MEMSET` under its waiver), c308 (t477's stated value, ruled {c("1234")}, reaching `-BYTES-HOST-UNEVALUATED-BYTES2HEX` under its waiver) and c309 (t477 (4), `KK-WAVE0-S2-STR-UNNAMED`). No mutant at bytes2hex: each side ends at a ticket, so a kill there would cover nothing.
  - **After e1's rows land** (staged in KK-REG release 1, not on main, not cited in DEFAULTS.toml yet): memset-empty-off-range (t459, policy valid-end-else-none: description at index = the length, no-value below 0 and past it), memset-negative-count (t460, no-value), bytes-string-char-map (t461, latin1) and memset-empty-value-range (t478, letter). Each then becomes a labelled rule with a DEFAULTS.toml row and a mutant per alternative, replacing `-MEMSET-EMPTY-OFF`, `-MEMSET-NEG-COUNT`, `-BYTES-STRING-MAP` and `-MEMSET-EMPTY-VALUE`. t461's increment (a8's ruling, 2026-11-28), next once t461's row (latin1) is on main: where krust's String2Bytes and Bytes2String agree with latin1 (every code point at most 255) the value is the host's hook, a guarded host call; above 255 a ticket (one unnamed Bytes); no map in K. With it the rest reading's mutant, the call left a residual at code points at most 255, and a control that kills it.
  - **Not yet read:** the catalogue's Bytes texts. Each writes Bytes literals (`b"abcd"`), so each still answers `-DV` before its point is met, and READINGS-BASELINE's BYTESSLICE rows keep their tickets. The *MInt variants (their host tickets are rows, above), encodeBytes and decodeBytes, and Int2BytesNoLen (no hook) are not read either; bytes2hex is read since the host tickets.
- **FLOAT (39 + rat2float).** t140-t147, t90, t247, t290, t296, t442 and t141. Imported since FLOATSLICE increment 2 (section 6.2 (a), "Float"): the hooks read so far, their guards and their points are listed there. Float2Int(NaN) is t296's unnamed value.
- **MINT (40).**
  - Entries: t427 (values and literals), t441 (division by zero), t454 (settled: the hooks' sort parameter passes t405 (2)'s test per instance, at a `SortMInt{X}` whose X writes a width; which sorts write a width, and which width, is not ruled there).
  - G8: MInt2bytes and bytes2MInt, settled by kk:t473-mint-bytes-conversion (a8, 2026-11-27). At width 256 MInt2Bytes is big-endian: the format clause "in a Big Endian format" (2931, with 2038-2040) states the value, the 32 bytes of the word, most significant first, the length being the entry's weakest step; the support-remark scope was considered and rejected. At a width other than 256 ("Currently we only support ... 256", 2930-2931, a remark that states no value and no absence, t454 (3)), and Bytes2MInt at every width, the value is one no sentence names (both total). bytes2MInt is on HOOK-UNDESCRIBED's list (section 8).

### 6.3 BUFFER (StringBuffer; pure by a8's ruling)

- **(a) Value representation.** STRING-BUFFER-IN-K (`[symbolic]`, domains.md:1954-1966) states the values by rules:
  - `.StringBuffer => ""`;
  - `SB +String S` is the String concatenation;
  - `StringBuffer2String(S) => S`.

  STRING-BUFFER-HOOKED (`[concrete]`, 1968-1976) carries the four hooks. So a StringBuffer value is a host String.
- **(b) Classes.** The four hooks are stated-pure. BUFFER.empty carries `impure` (1973), but a8 rules the family pure, and the in-K rule states its value; this plan follows the ruling and notes the tension. In the text column the attribute is described by no sentence and states nothing (kk:t474-stringbuffer-modules (4)).
- **(c) Gap G11.** Settled by kk:t474-stringbuffer-modules (GGAP-11, 2026-11-27): in a text holding either module, StringBuffer2String of a built buffer is the concatenation of what was appended (`StringBuffer2String((.StringBuffer +String "a") +String "b")` is "ab"), by the paragraph's content descriptions (1945-1951) through the hook attribute and by the in-K rules alike; each production is function and total, so `.StringBuffer` is one element at every occurrence, and `impure` is described by no sentence and states nothing (no reading); two buffers of one content are one element, the paragraph giving the sort axiomatically by the in-K module and the hooked operations as "an efficient implementation of string concatenation" (1941-1943), the entry's step most open to reversal (reversed, that identity is unstated in a text holding the hooked module). Which module a definition holds, `[concrete]` and `[symbolic]` select by the kind of implementation (user_manual.md:3098-3099); a KORE text means the sentences it holds. Not ruled: a text holding both modules; what kompile writes for each (no kompiled text of the library module read); BUFFER at the KORE level (no `[ruling.kore]`).
- **(e) Slice.** BUFFER is read with STRING; G11 is ruled by kk:t474-stringbuffer-modules.

## 7. Family 5: the rest, then IO and KREFLECTION

Classes and entries, by family:
- **RANGEMAP (19), P.**
  - Entries: t355 (concat over overlapping ranges, and lookup and find_range off the domain), t359 (removing an absent range), t360 (patterns refused).
  - Gaps (G9):
    - elementRng at an empty or reversed range: unsettled by kk:t469-rangemap-element-choice-writings (empty-range-unit, empty-range-no-value, rest), with the reading of its attribute injective a point of its own (injective-word, under which empty-range-unit leaves no model; injective-gloss);
    - inclusion's "strict subset": settled by kk:t467-rangemap-inclusion (2026-11-27), inclusion of the keys with their values, the written ranges not counting, true at equal range maps;
    - RANGEMAP.choice, which t451 and t206 name only for Map and Set: unsettled by t469 (a range or a key; at .RangeMap t206's readings);
    - whether a contiguous split writing of one value is the merged range map, which keys, size and find_range observe: unsettled by t469 (merged, as-written, rest), t355 (5) not deciding it.
  - "Not supported by other backends" (474) is a backend remark.
- **RAT (13), P.** The operations are defined by RAT's K rules (rat.md:142-224), with the canonical form at rat.md:89-93. Entries: t239, t240, t242, t358. A host value is a pair of Ints in that canonical form; Rat has no hook and no literal.
- **JSON (2), P.** G12: kk:t475-json-string-conversions (unsettled). JSON2String at each term of the unextended JSON sort is one string no sentence names (json.md:35-37, "can be converted", read as stating a value, one of the entry's two weakest steps; no round trip stated). String2JSON at a string not written in valid JSON is open (no-value, rest). "The actual syntax of JSON" is a reference (a8, 2026-11-27), read in RFC 8259 and ECMA-404's 2nd edition (specs/SPECS.toml): which strings are valid JSON is settled for those versions where both state it ("null" valid; "" and "NaN" not); neither names the term a valid string gives, so String2JSON there is one term no sentence names (json.md:34-35, "you can convert it", the other weakest step), an Int or a Float for a number being a hypothesis. Whether every term has a string of that syntax (an infinite Float, an entry alone) is not ruled, nor is a text extending the JSON sort.
- **SUBSTITUTION (2), P.** G13: kk:t476-substitution-capture-aware (unsettled). Which argument of `T[A / B]` is the KVar no sentence says (variable-last, variable-first, position-rest); at an argument the description does not cover (a non-KVar in the variable's place, a non-KVar map key) open (uncovered-no-value, uncovered-rest). Under every reading, by the ordinary sense of free, bound, capture and atomically (the file defines none; the entry's step (5)(b)): bound occurrences stay, substMany replaces at once, and a prevented capture gives one term no sentence names (t14's shape, a silent point of the theory, not the run's names). The 80-88 paragraph, on the names one implementation assigns when rewriting finishes, is scoped to that implementation and states no value. Whether two terms differing only in a bound variable's name are one element is not ruled (t476 (8)). Both are sort-parametric and `impure` (described by no sentence).
- **KVAR (1), P.** A token sort (substitution.md:44). String2KVar is STRING.string2token at KVar (t405 A).
- **FFI (8), W.** Native addresses and memory (ffi.md:13-18, 135-145).
- **TIMER (2), W.** No value is stated.
- **UNIFICATION (7), W.** These are meta-level over the interpreter's variables, all `impure`.
- **IO (20), last.**
  - W: open, tell, seek, seekEnd, getc, read, putc, write, close, lock, unlock, accept, shutdownWrite, time, system, mkstemp and remove.
  - Stated values with an effect outside the theory: IO.log, IO.logString and IO.traceTerm return `.K` ("Semantically, this operator returns `.K`", domains.md:2663-2665; 2682-2684). They are P in their value.
  - The IOError constructors, `#stdin`, `#stdout` and `#stderr` (rules 2621-2623) and `#open(path)` (rule 2526) are no hooks.
- **KREFLECTION (8), last.**
  - W: configuration, fresh and getenv (each `impure`); kompiledDir, which depends on the build's location; argv, "meaningful only for ... a binary" (2389-2390).
  - printKORE (`#unparseKORE`) is pure, but the printed form is the implementation's.
  - sort and getKLabel: no value is described, so they are HOOK-UNDESCRIBED's.

**How a world-dependent hook is read** (a8's ruling, revised 2026-11-27 to follow SCHEMA.md section 2.4). Where an unsettled entry rules the hook's results, its open point is met as any other: strict mode answers `open` on that entry, and a value comes only in default mode, under a named reading of the registry's default, recorded in the result. For INT.rand, INT.srand and STRING.uuid that entry is kk:t468-rand-uuid-results (one value or none per application; readings closure-none, any-member, rest), so strict mode answers `open` on t468 there; t468 has no registry row yet, and until one is decided default mode answers `open` too. The two cases below are for a world-dependent hook that no unsettled entry rules.
- **Total, or with a stated one-value fact.** The application is an unnamed value: the term itself, as for t14's and t296's silent points. Examples are `#remove` (declared total) and `#time` if a one-value fact is written. Where a match inspects it, `KK-EQ-SILENT` answers.
- **Otherwise.** The answer is `unsupported("KK-HOOK-WORLD")`. Examples are `#read` and `#system`, which are `function` and not total.

**Slices.** Each family first answers a ruled ticket with a control, then its stated part, in the order above. IO and KREFLECTION come last.

## 8. HOOK-UNDESCRIBED: its place

**Origin.** It was queued on 2026-11-25 behind T19-REWORK ("a8/KCore L29"), and stays queued after N1 by the graph-release note.
- Its point is a symbol with `hook{}(H)`, where H is described nowhere in K's text, at an argument that nothing values.
- Its first question is whether t405 (A) ("nothing else is stated of it by the attribute"), t405 (B)'s silent kind and t296 settle it. If they do, it is a reason point appended to t405. If not, it is a new unsettled entry with t405 (B)'s silent readings: a total symbol has one unnamed value; a non-total one, rest.
- KCore's executor asserts bottom there, which contradicts t296 at total symbols.

**Does HP need it first? No.**
- Every hook of HP's first slices (H1-H4, C1-C3) is described in domains.md.
- The hooks it bears on are:
  - STRING.category and STRING.directionality (family 4);
  - KREFLECTION.sort and KREFLECTION.getKLabel (family 5);
  - MINT.bytes2MInt (`Bytes2MInt`, family 4; a8, 2026-11-27): no sentence describes its operation; being total it has one unnamed value at each argument (kk:t473-mint-bytes-conversion (3)), whatever this ticket rules;
  - any hook string in an object text that names no builtin hook. Until it is ruled, kore.k answers that case `unsupported("KK-HOOK-UNDESCRIBED")`, a ticket.
- STRING.uuid (`newUUID`), though no sentence describes it, is not HOOK-UNDESCRIBED's: what its results are is kk:t468-rand-uuid-results's (section 6.1's row; section 7).
- So it stays queued after N1. It must land before the STRING slice reads category and directionality, before kore.k reads bytes2MInt (MINT is imported since MINTSLICE, but bytes2MInt is not read: krust does not evaluate it, and it answers the gate's ticket; section 6.2 (a)), and before family 5's KREFLECTION.
- A note for its lane: t405 [ruling.kore] (2) already ends "A hook K's text states nothing of (an operation no sentence describes) adds nothing". With t296, that may be its first branch (a reason point, no new entry). Its lane decides that.

## 9. The S1 gaps (catalogue work)

| gap | hooks | the point |
| --- | --- | --- |
| G1 | INT.not, and, xor, or | Two's complement at arbitrary precision, at negative arguments: settled by kk:t452-int-bitwise-twos-complement (no width; `~Int X = -X - 1`). |
| G2 | the K.K and K.KItem sort hooks | Not in t405 (D). How KEQUAL's sorts are told: by the attribute, or by name as in t405 (2). Settled by kk:t453-k-kitem-sort-hooks: by whole name, `SortK{}` and `SortKItem{}`, the hooks adding no sentence there; a sort of another name with those hooks is left unruled. |
| G3 | INT.rand, INT.srand, STRING.uuid | World-dependent. Unsettled by kk:t468-rand-uuid-results (closure-none, any-member, rest): one value or none per application, never two at one argument; a registry row if wanted. |
| G4 | MAP.inclusion | "Strict subset" at equal maps; t205 rules only SET's. Settled by kk:t455-map-inclusion: inclusion of the pairs, true at equal maps. |
| G5 | LIST.getMInt, updateMInt, sizeMInt | Out of range, or a size beyond the width; t356 names only the Int variants. Unsettled by kk:t456-list-mint-variants-off-range (no-value, unsigned-index, rest), with an update index whose top bit is 1 among its points. |
| G6 | STRING.float2string, floatFormat, string2float | The spelling the backend chooses (a silent choice with a round-trip law); `mpfr_printf`'s output; a string that is no Float literal. Float2String settled by kk:t471-float2string-spelling (one unnamed string per Float, injective). String2Float off Float's syntax: unsettled by kk:t470-string2float-off-syntax (no-value, rest). floatFormat, stated by reference (SCHEMA 2.2): at one R conversion e, E, f, F, g or G unsettled by kk:t472-floatformat-mpfr-precision (the mpfr_t's precision: own-precision, rest, MPFR's default at e and E with no precision governing over N1570's and N3220's 6, a8; the exponent's digit count: two-digit, minimal; a negative zero's sign, where C11's and C23's + flag differ: negative-sign, negative-value), MPFR 4.2.2's own words settled in the text column for that version, the one read (a8, 2026-11-27), and flags, width and layout stated by C printf by reference, settled for the versions read where C11 N1570 and C23 N3220 state them alike (pins specs/SPECS.toml); left: other formats, the conversions a, A, b, C17's draft N2176 (fetched from open-std.org, password-protected, unread), and the cross-version check of the MPFR passages (no other version read). |
| G7 | STRING.string2int, base2string, string2base | String2Int of a string that is no literal (kore.k guards its own use with `digitsOnly`); Base2String at a base outside 2..36, and its letter case; String2Base at invalid digits (t173 rules its sign and radix). Unsettled by kk:t466-string-int-conversions-off-syntax (no-value, signed, lowercase, uppercase, no-leading-zeros, rest), with Base2String at a negative integer among its points; Base2String's letter case is one choice for every application, lowercase or uppercase; whether Int2String and Base2String write leading zeros is a point of its own. |
| G8 | MINT.MInt2bytes, MINT.bytes2MInt | Widths other than 256. (MInt's values and literals are t427's.) Settled by kk:t473-mint-bytes-conversion (a8, 2026-11-27): at width 256 MInt2Bytes is big-endian, the format clause stating the value, most significant byte first, the 32 bytes of the word (the length the entry's weakest step; the support-remark scope considered and rejected); at a width other than 256, and Bytes2MInt at every width, one value no sentence names (total; "Currently we only support" states no absence, as t454 (3) reads such remarks). Bytes2MInt is HOOK-UNDESCRIBED's. Left: the BYTES MInt variants, G15. |
| G9 | RANGEMAP.elementRng, inclusion, choice | An empty or reversed range; "strict subset"; choice. (Overlap is t355's.) Inclusion settled by kk:t467-rangemap-inclusion: of the keys with their values, true at equal range maps, at Int keys. elementRng, choice and the identity of a split writing with the merged one: unsettled by kk:t469-rangemap-element-choice-writings. |
| G10 | BYTES literals; encodeBytes, decodeBytes, bytes2string, string2bytes, bytes2hex; memset at count 0 and below | No stated value of a Bytes `\dv` (t405 (12)); an unknown encoding or invalid input. Bytes2Hex's letter case: settled by kk:t477-bytes2hex-letter-case (total: one String per Bytes, the case of a to f one value no sentence names; two digits per byte by the ordinary sense of "hexadecimal encoding", the weakest step). The character-to-byte map of bytes2string and string2bytes: unsettled by kk:t461-bytes-string-char-map (latin1 or rest; utf8 is no reading). memset at count 0 off the range: unsettled by kk:t459-memset-empty-off-range; at a negative count: unsettled by kk:t460-memset-negative-count; at count 0 inside the range: kk:t478-memset-empty-in-range (unsettled; dest under every reading with v within -128..127, t450's readings letter, description and rest with v outside). Left: encodeBytes and decodeBytes at an unknown encoding or invalid input; memset at count 0 off the range with v outside -128..127. |
| G11 | BUFFER, all four | Which module a KORE text carries, and that the hooks are the in-K rules' operations. Settled by kk:t474-stringbuffer-modules: StringBuffer2String at a built buffer the concatenation of what was appended, in either module; `.StringBuffer` one element (total; `impure` states nothing, no reading); two buffers of one content one element, the paragraph's "Axiomatically" giving the sort by the in-K module (the step most open to reversal; reversed, unstated in a hooked text). The module attributes select a module by the kind of implementation; a KORE text means the sentences it holds. Left: a text holding both modules; the KORE level. |
| G12 | JSON.json2string, string2json | The spelling; invalid input. Unsettled by kk:t475-json-string-conversions: JSON2String one unnamed string at each term of the unextended sort (t14's shape; "can be converted" a weakest step); String2JSON off valid JSON open (no-value, rest). Valid JSON settled for RFC 8259 and ECMA-404's 2nd edition where both state it (pins rfc8259, ecma-404-2nd in specs/SPECS.toml); neither names the term a valid string gives, so String2JSON there is one unnamed term ("you can convert it" the other weakest step). Left: whether every term has a string of JSON's syntax (an infinite Float, an entry alone); RFC 4627, RFC 7159 and ECMA-404's 1st edition, unread; a text extending the JSON sort. |
| G13 | SUBSTITUTION.substOne, substMany | What is stated up to renaming. Unsettled by kk:t476-substitution-capture-aware: which argument of `T[A / B]` is the KVar (variable-last, variable-first, position-rest); an argument the description does not cover (uncovered-no-value, uncovered-rest); under every reading, by the words' ordinary sense (the entry's step (5)(b)), `(lambda x . x)[y / x]` is `lambda x . x`, `x[x \|-> y y \|-> z]` is `y`, and a prevented capture gives one unnamed term. Left: a binder with more than two nonterminals; an ill-sorted replacement; whether terms differing only in a bound name are one element; the KORE level. |
| G14 | KEQUAL.ite, and every sort-parametric hook at the library's signature | How a sort parameter passes t405 (2)'s test. t32 rules ite's values and gives no KORE-level form for its sort variable; t336 and t337 (a text's own ite symbol or hook) were not read for this plan. Settled by kk:t454-sort-parametric-hook-signature: per instance, where the instance's sorts are an instance of the library declaration's signature, with ite's graph at every instance; the width a KORE `SortMInt` argument writes is left unruled. |
| G15 | BYTES.updateMInt, getMInt, substrMInt, replaceAtMInt, padRightMInt, padLeftMInt, lengthMInt | Widths other than 64 and 256 ("Currently, only 64-bit and 256-bit `MInt` types are supported", a remark of t454 (3)'s kind), and the signedness of an MInt index, length or value, which no BYTES sentence states (a8, 2026-11-27; section 6.2, BYTES). No entry. |
| (queued) | STRING.category, directionality; KREFLECTION.sort, getKLabel; MINT.bytes2MInt; unknown hook strings | HOOK-UNDESCRIBED. |

**How the gaps were found.** Entries were found by `grep -l -F` over every `entry.toml` and `case.toml`, by hook name (`INT.tdiv`) and by K symbol (`String2Int`, `~Int`, `Bytes2String`, ...). Each "none" above means neither search found an entry. Read in full: t405. Read in part (subject and ruling head): t19, t31, t32, t33, t34, t35, t36, t37, t103, t170-t181, t200-t203, t205-t208, t238, t239, t240, t241, t242, t245, t296, t352, t355-t360, t427, t441-t443, c131. Mapped by name only, not read: t12, t91, t104, t140-t147, t193, t195, t232, t237, t247, t261, t290, t297, t298, t335-t338, t340, t341, t398, t90, c39, c132. (c131 matched `~Int`, `&Int` and `|Int` by its quoted text only; its subject is SET.concat's overlap.)

## 10. E-side questions (k-rust, kink, the reference leg)

- **E1.** STRING.string2token at a user token sort (KoreString), needed to write a value back as `\dv`. Does krust support it (frontend and backend), and does the reference leg (Java frontend, Haskell backend)?
- **E2.** For each INT, BOOL, STRING, MAP, SET and LIST hook kore.k does not apply today (sections 4 (d) and 5 (d)): does krust's backend implement it, at the values K's text states, inside the ruled domain? L4, krust's kcompile of kore.k, is the specification run. So a krust hook that is wrong inside the domain would make kore.k's answer wrong, and only the reference leg (L1) would show it.
- **E3.** Strings beyond the first 256 code points (domains.md:1683-1686 is a remark on the implementation). Do krust's `chrChar`, `ordChar`, `substrString` and `lengthString` work by code point up to 0x10FFFF, as the escape decoder needs?
- **E4.** Importing BYTES, FLOAT and MINT into kore.k: does krust's kcompile of kore.k support them, and their hooks (FLOAT at every format, MINT at every width)?
- **E5 (none; a KRS item).** Whether ends identify a collection's orders, or a literal's spellings, is answered by L0: kink matches up to the AC of the answer's Sets only, and KRS defines the patterns' form. So kore.k writes one spelling per literal (section 4 (a)) and one order per collection, design item D1 (section 5 (a)).
- **E6.** Does the reference leg's Haskell backend implement each hook kore.k would newly call, so that L1 can compare? An unimplemented hook there would show as an L1 difference, not a kore.k fault.
