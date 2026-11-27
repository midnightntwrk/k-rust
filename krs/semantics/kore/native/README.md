# Native kore.k: KORE's grammar as a K syntax module

This directory is the base of the native `kore.k`, the rebuild of `../kore.k` in which a case's program is the real `.kore` text, with no encoder (`../README.md`, "Retired").
It holds the grammar and the reader:

- `kore-syntax.k`: module `KORE-NATIVE-SYNTAX`, every production of `haskell-backend/docs/kore-syntax.md` written as K syntax. A program of this module is a KORE text.
- `kore.k`: module `KORE-NATIVE`, the reader (WAVE0-PLAN lanes L2 and L2b, "The reader" below) and the step (lane L3, "The step" below).
- `parse-cases.sh`: `KRUST=…/krust ./parse-cases.sh`. It runs two `krust kast` sessions over `kore-syntax.k`. The first holds 45 one-construct texts, each of which must parse. The second holds 29 texts KORE does not admit, each of which must be refused. It exits 0 only if both hold. The cases are written inline, so there are no separate input files. The gate `kore-native-documents` (`check-documents.sh`) runs it with the krust it builds (PARSEGATE).

## Where it came from

The KK-native spike, branch `q-kknative` at `6b59e5f0d`.
- `kore-syntax.k` is that commit's `krs/semantics/kore-native/kore-syntax.k` (blob `8f15558255858ddfa1a75e48bf4350dccc8d4cb8`) with one comment corrected (KK-FOLLOWUP, the `#Layout` comment at `:24-29`, workaround 1 below); every production is that commit's, byte for byte. The file is now blob `d9708a3a8221da330eec0594a8dab6ca23dc110a`, no longer byte-identical to `6b59e5f0d`.
- `parse-cases.sh` is the two `--batch-case` and `--batch-reject-case` blocks of that commit's `run.sh`, with the same cases. Two things are dropped: the accept count, and the spike's own probes (`kore-native.k`, `kore-names.k`, the sentence-count comparison).

## Workarounds kept from the spike

These are k-rust frontend gaps the spike met. They are k-rust's, and the grammar writes around them as they are.
A k-rust fix of one of them changes the text that writes around it.
1. **`#Layout` alternatives.** When the spike was written, three `|`-separated `#Layout` productions in a user module gave `Error[DuplicateKLabel]`, so `#Layout` is one alternation regex (`kore-syntax.k:30`). Since k-rust `49b42e2ee` a layout production has no generated symbol, so three productions no longer share one label (that commit's message; not tried here); the one regex is kept.
2. **Regex escapes.** A k-rust regex reads only `\n`, `\r` and `\t` as escapes: `\f` is the letter f, and `\x0b` is three characters. So the whitespace class is the range `\n-\r` (line 30), and the token regexes use bracket classes rather than escapes.
3. **The default layout is looser than KORE's.** It also takes U+0085, U+2028 and U+2029 as whitespace. The module declares KORE's own `#Layout`, and the reject case `u2028-layout` holds it to that.
4. **`endmodule` and `claim` end a K sentence inside open brackets.** This leaves no trace in `kore-syntax.k`, but it constrains the rules over it: a rule writes a module or a claim by its symbol (`` `kore'Module`(..) ``), not in KORE's concrete syntax.
5. **String-token precedence.** At equal precedence every `"…"` of a rule scans as `KoreString`, not as K's `String`. `KoreString` keeps `prec(-1)` (line 44).

The spike's findings 6 (KORE names in rule text read as K variables) and 7 (program-parse speed) are not grammar workarounds. WAVE0-PLAN P2 and R4 carry finding 6.

## The interface (normative; L0-K9, 2026-11-26)

This section is what a consumer of a native run builds against: the flow's legs, KCore's executor (K5) and K9's fixed-point statement.
It states the interface of the compiled text of record, `kompiled.toml`'s current `kore-k` row (the one whose key is the file's top-level `current`): the reference kompile of `kore.k` and `kore-syntax.k`, keyed as that file keys it.
The retired korek encoder (`../README.md`, "Retired") is no part of it.

### (a) The encoding

A case is a KORE text, a start pattern, the name of the module whose theory is read, and the hypotheses its end is taken under (DD-S1, design (a) of `D-DEFAULT-ENDS`, accepted by k-rust-a8 2026-11-27).
It enters as kore.k's configuration declares it:

```k
<k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>
<readings> $READINGS:KorePattern </readings>
```

- Each input is `kore-syntax.k`'s parse of its text at its sort, in module `KORE-NATIVE-SYNTAX`.
  - In the reference leg this is the GLR parser of that sort: `kompiled.toml`'s `kore-k-parser-*` rows, given to krun as `-pNAME`. `$PGM` and `$READINGS` share the `KorePattern` row.
  - In the specification it is the program parser of krust's kcompile of `kore.k`, reading each `{"$text": ..}` input of a case document (`kore-k.toml`: `DEF` the `.kore` file, `PGM` `start.kore`, `MODULE` the module's name, `READINGS` the hypotheses).
- **`$READINGS`** is a set of named hypotheses, each `kk:<entry>#<reading>`, with the reading one of the entry's `[[reading]]` names: that reading of the entry's open point is assumed. At an entry of several open points a hypothesis is `kk:<entry>/<point>#<reading>`, the reading assumed at that point, one its `points` lists (`../SCHEMA.md` 2.4, "Reading ids"). It is written as the KORE pattern `readings{}("kk:..", ..)`, one string literal per hypothesis, so the `KorePattern` parser reads it and no grammar is added. `readings{}()`, the empty set, is the strict run, and its answer is the one kore.k gave before `$READINGS`. The answer cell holds the end under the given hypotheses: one run per assignment, and no run computes two. Which reading is a default is not in kore.k (NORTH-STAR): the entry's `[default]` states it, and the document's author writes the reading as a hypothesis. The exception is KDEFAULTS (k-rust-a8's ruling, 2026-11-27: a run with no hypotheses is the decision): at its decided points kore.k computes the registry's decided default in every run, the strict run included, each choice one rule, so that an alternative reading is a mutation of that rule (MUTATIONS.toml's `-taken` mutations). The decided points are `kk:t202-int-pow-negative` and `kk:t208-int-powmod-negative` (H2, "the decided defaults at INT.pow and INT.powmod"); `kk:t410-two-priority-attributes` and `kk:t424-rewrite-owise-beside-another-priority` (KD-PRIO; (d), "The decided defaults of a rule's number"; each choice one labelled rule; no hypothesis of either entry is read); `kk:t03-applied-rule-blocks` (section 8, `blocksDefault`) and `kk:t425-eq-owise-beside-another-priority` (`eqNumber`, `eqDecidedNum`); and `kk:t464-total-attribute-alone` (parameter total-attribute-meaning, default at-least-one), `kk:t493-injective-attribute-alone` (parameter injective-attribute-meaning, default unique-output) `kk:t396-ctor-attribute-alone` (parameter constructor-attribute-meaning, default constructors-for-sort), and, since KD-DECIDE4, `kk:t214-eq-nonexec-owise` (parameter equation-nonexecutable-beside-owise, default in-order: rule `t214-in-order`, `nonExecInOrder`, section 7) and `kk:t13-fn-no-equation` (parameter function-application-without-equation, default rest: rule `t13-rest`, section 7) ("The decided defaults of KD-DECIDE4", below) (section 3, "the decided defaults": `totalAtLeastOne`, read by `someIn` at `\ceil` and an empty side; `injectiveOneValue`, read by `oneValueWhy`; `injectiveOneWay`, false, read by `oneWayWhy`; rules `t396-one-way` and `t396-apart`, `ctorOneWay` and `ctorApart`, read by `oneWayWhy` and `apartWhy`). kore.k reads the hypotheses of its read-table, `READINGS.toml` (slice 1: `kk:t03-applied-rule-blocks`'s two readings, and the three defaults' hypotheses, `kk:t464-total-attribute-alone#at-least-one`, `kk:t493-injective-attribute-alone#unique-output` and `kk:t396-ctor-attribute-alone#constructors-for-sort`, each of which assumes what the strict run already computes); an input holding any other hypothesis, or two readings of one open point, is refused before the text is read (`KK-READINGS-UNREAD`, `KK-READINGS-INADMISSIBLE`, kore.k section 14), never run with a hypothesis ignored. `$READINGS` is a fourth configuration variable; `start` keeps its three arguments.
  - Both are parses by the one grammar, so a text has the same term on both sides; the reference leg's identity check (below, "Symbol identity") makes sure both name its symbols alike.
- **What the parse keeps.** Every production of `kore-syntax.k`, as written:
  - the definition's attributes, the modules in order, and each module's sentences in order, each by its kind (a `hooked-` form is a sentence kind of its own);
  - each attribute list in its order, each attribute an application pattern;
  - sorts: a bare name is a sort variable, `N{..}` a sort application, with its arguments;
  - names as tokens, by their exact text. Every identifier is one token sort, `KoreId`, and its role (sort, symbol, variable, module) is its position. A symbol written with a leading backslash is a `KoreSlashId`, and a set variable's `@` name a `KoreSetVarId`;
  - string literals as `KoreString` tokens with their quotes and escapes as written, not decoded: `"A"` and `"\x41"` are two terms;
  - connectives and sugar as written: `\left-assoc` and `\right-assoc` are not expanded, an `\and` holds its operand list as written.
- **What it drops.** KORE's layout (whitespace and comments, `kore-syntax.k:30`) and source positions; nothing else.
- **What it does not check.** The validity conditions of `kore-syntax.md:299-331`. A text that does not parse has no run; a text that parses and fails a condition is refused by kore.k ("The reader", below).
- `$MODULE` is one `KoreId` token, the module's name.

### (b) The start configuration

Two forms, one normative:
1. **Normative:** `initGeneratedTopCell` applied to the Map of `$DEF`, `$PGM`, `$MODULE` and `$READINGS` to their parses, evaluated through the initializers' equations, which are in the theory by `kk:t231-generated-symbol-definition` [ruling.kore] (5). This is what K's text states: the cells are initialized from the configuration variables (t231 [ruling] (1)).
2. **Derived fixture:** the initialized ground top cell, the value of (1) under those equations, before the first rewrite.
   - It is equal to (1) in the theory by those equations; that equality is checked when the fixture is produced. It is what KCore's start reader takes until it reads initializers: that reader refuses `LblinitGeneratedTopCell`.
   - By kore.k's configuration it holds `<k> start(D, P, M) </k>` with D, P and M the first three parses, `<readings> H </readings>` with H the parse of `$READINGS`, and every other cell of `<kore>` at its declared initial value: `<start>` `.K`, `<sorts>` `.Map`, `<symbols>` `.Map`, `<rules>` `.List`, `<stated>` `.List`, `<missing>` `.Set`, `<attrs>` `.Map`, `<answer>` `.K`; inside the generated top cell, beside the generated counter. No rule rewrites `<readings>`, so the final configuration carries the hypotheses its end was taken under. The fixture cut before DD-S1 has no `<readings>` cell, and is re-cut from the new text of record.
   - Its exact KORE term (the injections, the generated cells, the parses) is printed by the pinned reference toolchain from the text of record. That fixture is a lane of its own and is not produced here.

**Who writes `$READINGS`.** `tools/expect.ts` writes it into every case document, as `READINGS = "<the pattern>"` under `[inputs]`, the pattern built as typed KORE JSON and printed by the binding (`printKore`), then read back at `KorePattern` by kore.k's grammar:
- an entry (`../texts/`) and a malformed program bind `readings{}()`, the strict run;
- a control states its ends in its `end.toml` as one or more `[[end]]` blocks (below); each block is its own document, binding the block's hypotheses.

**A control's `end.toml`** (INTEG-B, the final shape; k-rust-a8 via e1, 2026-11-27). Top-level keys `module`, `argument` and `end`, and optionally `module_absent = true` (below). `end` is an array of tables, written as `[[end]]` blocks:

```toml
[[end]]
open = "kk:t03-applied-rule-blocks"

[[end]]
readings = ["kk:t03-applied-rule-blocks#applied-blocks"]
finals = []
```

- Each block holds exactly one end key of `[ruling.kore].end`'s form (`finals`, `open`, `nomodel`, `refused`, `unsupported`) and optionally `readings`, a list of hypothesis ids. A list that names an id twice is refused: readings are a set.
- Exactly one block is **strict**: no `readings` key, or an empty list. No two blocks name one set of readings (compared as sets, whatever the order written).
- A plain `[end]` table, and `readings` outside a block, are refused (expect.ts exit 2). `malformed/*/end.toml` keeps its plain `[end]`: it states one strict end and is outside this directory.
- **Documents.** The strict block's is `kore-k.toml`, so a strict program keeps its id. A block with readings has `kore-k.<R>.toml`, where R is its hypotheses' read-table rows, each written `<entry>.<reading>` from the row's two fields (never cut out of an id), or `<entry>.<point>.<reading>` at an entry of several points, `<point>` the one of the reading's `points` the row's point composes (so rest at two of t143's points gives two names), sorted and joined by `+`: c75's applied-blocks block is `kore-k.t03-applied-rule-blocks.applied-blocks.toml`. FLOW.toml matches the two names by two `[[program]]` patterns. The strict block's document binds `readings{}()`; a block's binds `readings{}(..)` of its ids in code-unit order.
- `argument` is one per control and argues every block's end, each from the statements of the readings it is taken under; each document carries it as its comment.
- **`module_absent = true`** (MAINMOD): the request names a module the text does not have, `kk:t462-requested-module-absent`'s question. expect.ts then checks that `module` is none of the text's modules (the module check inverted, never skipped) and that every block's end is `refused = "kk:t462-requested-module-absent"`. t462's own entry directory gets no document (`REQUEST_IN_A_CONTROL`): its request names a module its text does not have, which only a control's `module` can state; its request is `controls/c82-mainmod-t462-module-absent`. kore.k answers `refused("kk:t462-requested-module-absent")` there since INTEG-E ("The theory of `$MODULE`"); t463's start that is no valid pattern still answers `unsupported("KK-WAVE0-L2")`, which FLOW.toml waives ("The step").

expect.ts looks each id up whole in the read-table `READINGS.toml`, which lists each hypothesis kore.k reads with its entry, its reading and its open point (`point`, a whole name stated in the table, never derived from the id). It checks each row against its entry: the id is `kk:` + entry + `#` + reading, composed from the two fields, and the reading is one of the entry's `[[reading]]` names. At an entry of several points (its default is `[[default]]`, or a reading has `points`), the point is entry + `/` + p for a p of the reading's `points`, and the id is `kk:` + entry + `/` + p + `#` + reading; a reading of no point there has no row. Then a block's readings are **inadmissible** where:
- an id is of no row (unknown, a `kk:t411-rewrite-free-set-variable` reading among them): a hypothesis is never passed and ignored; or
- two ids are of one open point (at most one reading per point, k-rust-a8 with KCore, 2026-11-27).

An inadmissible block is not run and has no document. A block whose end is `unsupported = "KK-READINGS-INADMISSIBLE"` states that, and is named on stdout as refused (`c79-dd-t03-inadmissible`'s second block); any other end beside inadmissible readings, or that end beside admissible ones, makes expect.ts write nothing (exit 2). `--check` names any `kore-k.toml` or `kore-k.*.toml` that no block writes as unwritten.
- `expect.ts --self-test` checks these rules and the blocks' shape on fixed cases, and the default-mode end's rules below; its fixtures that compare finals need `--binding` and `--definition`, which `check-documents.sh` gives it.

**The default-mode end** (a8's ruling (D), 2026-11-27). Under ruling (A) kore.k's no-hypothesis run answers each decided point's default. So an entry with a `[default]` (or `[[default]]`) and a `[ruling.kore.default_end]` has its `kore-k.toml` (`readings{}()`) written from default_end, and its comment says so (`DEFAULT_MODE_DOCUMENT`); an entry without a default keeps its strict `[ruling.kore].end`. The strict end stays the text column, compared by `tools/check.py`, not by kink. default_end is a checked restatement: where it is stated under one reading of the entry's own default (its `reading`, or the pick of its `policy` that `readings` names), expect.ts compares it with that reading's structured end, by meaning through the binding, and a mismatch fails `--check` (and makes a write write nothing), naming the entry, the default and both ends (`DEFAULT_END_RESTATES`, `ENDS_AGREE`). No reading states a structured end yet: the comparand, `[reading.end]` in the form of `[ruling.kore].end`, is proposed and not in `../SCHEMA.md`, so every such entry is named `unchecked` until it is ruled. `tools/check.py` reports a decided entry with an open end and no default_end as `pending default_end`, not a fault (t410, t424 and t425 on main, whose documents stay strict while kore.k answers open there).

A check of the table's ids and points against KCore's reading map is pending: KCore emits no TOML or JSON form of that map yet.

The L0-K9 change (below, (e)) touched kore.k's declared-end functions only: the configuration, the initializers and every rule of the run are the same as in the text of key `3058e50c…`, from which KCore's L33 fixture (`kcore/kcore-spec/test/fixtures/kore-k-native`) was cut. The text of record is now the new key, and a fixture that certifies it is cut from it. `kompiled.toml` keeps the `3058e50c…` rows beside the current ones, and KCore's `check-kk.sh` compares the fixture with the row of the key its `FIXTURE.txt` names.

### (c) The end form

A run ends where the answer cell holds an answer; the declared ends (FLOW.toml `[[end]]`) read that cell alone. A run that stops with no answer is of no class.
The answer is one term of sort `Answer` (kore.k's head), each constructor a symbol of that name:

| answer | content |
| --- | --- |
| `done(Fs)` | `Fs` a K `Set` (`.Set`, `SetItem`, `_Set_`) of `KorePattern` terms, the final configurations |
| `open(S)` | `S` a K `Set` of `String`s, each a full catalogue id |
| `nomodel(Id)` | `Id` a `String`, the settled entry's full id |
| `refused(Id)` | `Id` a `String`, the full id of the entry that rules the text invalid, or that refuses a request a valid text cannot answer (`../SCHEMA.md` 2.3, `refused`, widened by k-rust-a8's MAINMOD ruling (a); `kk:t462-requested-module-absent`, `kk:t463-start-not-valid-pattern`) |
| `unsupported(T)` | `T` a `String`, a ticket name |

`openAt(S)` never reaches the cell (`outAnswer`).

**The patterns inside `done(Fs)`:**
- **As K terms.** Each item of `Fs` is `SetItem(P)` with P a term of `kore-syntax.k` at sort `KorePattern`. An application is `kore'App`(F, Ss, Ps): F a `KoreSymbolId` (a `KoreId` token, or a `KoreSlashId` token for a backslashed name), Ss a `KoreSorts` list (`kore'Sorts`, `.KoreSorts`), Ps a `KorePatterns` list (`kore'Patterns`, `.KorePatterns`) (`kore-syntax.k:47-59`). These are the K labels kink and KCore compare. How the K term is written in KORE (its injections, its symbols' KORE names) is the fixture lane's, (b).
- **Terms only, ground.** The start must be ground (`groundChecked`), and a rule whose right side has a variable its left side lacks is not read (`allFormed`: `freeVars(R) <=Set freeVars(L)`), so every term the step reaches is ground. No final holds a variable, so variable naming is no part of the form and no renaming is involved.
- **Applications, no sorts written.** Each final is a tree of `kore'App`(F, `.KoreSorts`, args), whose leaves may also be Int and Bool domain values (H0 and H1, below):
  - a rule's left side is read only as such a tree of plain symbols (`ctorTerm`: no sort parameters, not hooked, no `function` or `hook` attribute);
  - an unnamed value is built as `kore'App`(F, `.KoreSorts`, Vs) (`unnamedValue`);
  - an Int value is built as `\dv{R}("<Int2String(I)>")` (`intDv`), `kore'Dv`(R, a `KoreString` token holding its quotes), R the result sort written in the declaration of the hooked symbol that produced it ("Hooks: H0", below), or the sort of a literal written in a right side, rewritten to that spelling (`dvValue`, "Hooks: H1");
  - a Bool value is `\dv{R}("true")` or `\dv{R}("false")`, built by `boolDv` at a hook's result sort or written so in a right side ("Hooks: H1"). A `\dv` of an Int or Bool sort that holds no literal stays as written, and stands in a final only where it is not stepped from (a start no rule applies to): stepping to it needs its one-value fact, which nothing states. These are the only domain values a final holds, and the only places a sort is written in one;
  - the rest is from "The step" and "Equations" (below), not checked rule by rule here: a right side's or a value's application with sort parameters, `\dv` of another sort, a string literal as a pattern and a hooked symbol other than H1's are unsupported (each its construct's ticket of family `KK-WAVE0-S2`, "Construct tickets: H0b" and "Hooks: H1" below; `KK-EQ-S1`).

  So no injection (`inj{..}`, which has sort parameters) appears, and no domain value but Int and Bool values, apart from a start no rule applies to, which stands as written (c80, "A start no rule applies to", below). Symbols are named by their KORE identifiers, as tokens. A final's sort is not written in it: it is the start's sort, as every term the step reaches is.
- **Values evaluated.** Each right side and the start are evaluated innermost first (`kk:t10-fn-innermost`): by the equation axioms, by the INT and BOOL hooks kore.k reads (H0 to H2, sections 9 and 11; the value written back as a `\dv`), and by C1's collection hooks (section 12). So a function application stands in a final only as the unnamed value, an application whose one-value fact is written and whose value no sentence names (`kk:t14-total-no-equation`'s shape, "The silent point" below; control c25), or as a collection value: the unit, element and concatenation term, each element's arguments evaluated, in the canonical order of section 13 (since INTEG-C; controls c67 to c69, c83). Each stands only where its one-value facts are known: every symbol of the term needs its one-value sentence (`valuesIn`), never its `functional{}()` alone, except a concatenation. A concatenation's one value at disjoint operands is its hook's (`kk:t35-set-concat-overlap`, `kk:t36-map-concat`; `kk:t405-hook-attribute` (A)), and a text may not write it as a total sentence, which would state one value where the operands share an item and leave the text with no model (k-rust-a8's final ruling, 2026-11-27). Since GUARD `valuesIn` reads it as a guarded fact (`KK-GUARDED-FACT`, `headValueWhy`, section 12): where no written sentence states it, a SET.concat or MAP.concat term at t405 (2)'s signature has one value where every pair of its operands' items (keys) is apart by the matcher's facts (a written apart or one-way fact, H1's literals of different values); an undecided pair answers its own missing fact or open point; an operand no collection term leaves `KK-WAVE0-L3-UNSTATED`. Overlap is not the guard's case: `valuesIn` sees only values the evaluation built, and relies on `dec` as the single place that refuses a concatenation whose operands share an item (key), which gets no value before any term stands (GUARD-2, k-rust-a8's ruling of 2026-11-27). c67 to c69 and c83 hold their ordered finals; c110 (operands with an item in common, finals none) guards dec's refusal, and c111 (hookless literals, open on t440) stays waived: the gate answers `KK-WAVE0-S2-DV` before any pair is crossed (`KK-GUARD-HOOKLESS-T440`).
- **A start no rule applies to** is final as written, whatever it denotes (`kk:t06-final-configuration`): c80-h1-unhooked-sortint's final is a `\dv` of a sort with no domain hook, the one final that holds a `\dv` of another sort than Int or Bool, and the one whose `\dv` is not in the writer's canonical spelling (no literal sentence applies to it). kore.k's gate answers `unsupported("KK-WAVE0-S2-DV")` there today (FLOW.toml waives it).
- **No conditions.** Where an end would carry a condition (`kk:t423-unstated-fact-conditional-end`'s kind, or an inspected unnamed value), kore.k answers `unsupported(..)` instead (`KK-WAVE0-L3-UNSTATED`, `KK-EQ-SILENT`, and `KK-EQ-OPEN-SET-PARTIAL` or `KK-EQ-ENDS-UNDECIDED` where such an end blocks a comparison). `tools/expect.ts` leaves a program whose stated end is conditioned unwritten (`CONDITIONED_END_WAITS`).

**Stability.** As a term, one finals end has one form:
- each final is the syntactic tree the run built;
- a final reached twice is held once (the seen set and the `Set`);
- a name has one token spelling;
- where a fork's readings end alike, `constEnds` keeps the first reading's end. Two finals ends are alike only where every final of each matches one of the other (`sameEnds`, `covers`, `elemIn`), and a match of two ground terms holds only where they are one term (section 4). So the end kept is the same `Set` whichever reading ran first. Each reading's end is compared as it is written, each final in the canonical form (`endsInOrder`, before `endsOf`; INTEG-C): a collection value stands as its object term in the order it was built (section 12, since COLL-VALUE's retirement), so one Set reached in two operand orders is one final, not two terms a match cannot tell the same (control c83-sameends-set-orders, mutation `ends-compared-before-order`).

Two things vary only with the spelling, not the term:
- the order of a `Set`'s items, in `done` and in `open`;
- the spelling of a `String` token (`open`, `nomodel`, `refused`, `unsupported`), where escapes could spell one string two ways.

kink compares `done(Set)` as a ground term up to the `Set`'s structure and reads Strings to their values, so neither varies its verdict. For anyone who compares ends outside kink (KCore's emitter among them): compare the terms, never the printed text. Where one order of a collection's items is needed, it is the catalogue's convention for the element order of a comm collection (`../SCHEMA.md` 2.3, "The patterns"), and each String is printed without escapes.

**One end that is not stable: no model across readings (a finding of L0-K9; the fix is proposed, not made, and is a lane of its own).**
- `sameEnds` counts any two no-model ends as the same end: `noModelEnd` (no entry states it; answered `unsupported("KK-EQ-NO-MODEL")`) and `noModelEndAt(Id)` (answered `nomodel(Id)`), and two `noModelEndAt` of different ids.
- `constEnds` then keeps the first reading's end, so where the readings of one fork end in no model by different routes, the answer depends on the order the readings ran.
- No program of the flow is known to reach it.
- **Proposed:** combine no-model ends by a rule that does not read the order, for example `nomodel(Id)` of the least id where any reading names a settled entry, and `KK-EQ-NO-MODEL` only where none does. That is a kore.k change, not made here.

### (d) Readings: the end under named hypotheses (design (a), accepted; slice 1, DD-S1)

**The ruling** (k-rust-a8, 2026-11-27, on `draft-personal/krs-notation/designs/D-DEFAULT-ENDS.md`): of the three designs (the assignment as an input, a table of ends per assignment in a cell, the combination composed by the expectation side), the first. The assignment of readings is the fourth input, `$READINGS` ((a)), held in `<readings>`, which no rule rewrites ((b)). The answer cell holds the end under that assignment; the strict run is the empty set, and its answer is the one before `$READINGS`. One run takes one assignment, and a set holding two readings of one open point is refused (`KK-READINGS-INADMISSIBLE`). The registry never enters kore.k, save its decided defaults (KDEFAULTS; "The decided defaults" and "The decided defaults of a rule's number", below): a document names the readings it assumes, and kore.k computes what the written text gives under them. The set of ends across assignments is enumerated outside kore.k, one program per assignment.

**The decided defaults** (KDEFAULTS, k-rust-a8's ruling, 2026-11-27). Four open points of section 3 are among the exceptions to "the registry never enters kore.k" (the others: t410 and t424, "The decided defaults of a rule's number", below; t202, t208, t03 and t425, kore.k section 14): at `kk:t464-total-attribute-alone`, `kk:t493-injective-attribute-alone`, `kk:t396-ctor-attribute-alone` and `kk:t397-functional-attribute-alone` kore.k computes the registry's decided default in every run (section 3, "the decided defaults"; (a)). Under t464's at-least-one, `total{}()` on a symbol without `function{}()` states `\ceil(f(X))` at every argument, existence and never one value (`totalAtLeastOne`, read by `someIn`/`someHead` at `ceilOf` and `sameSets`, never by `oneValueWhy`). Under t493's unique-output, `injective{}()` states the functional pattern (introduction-to-matching-logic.tex:960-964), one value at every argument (`injectiveOneValue`, read by `oneValueWhy`), and no one-way fact (`injectiveOneWay` is false, so `oneWayWhy` answers as for a symbol with no attribute). Under t397's functional-axiom, `functional{}()` states the same pattern, one value at every argument, where no one-value sentence is written and `injectiveOneValue` does not already give it (`oneValueWhy`'s rule labelled `t397-functional-attribute-meaning`, which answered `openAt` of t397 before). Under t396's constructors-for-sort, `constructor{}()` states the no confusion of its symbol with itself and with the sort's other symbols that carry it, whatever sentences stand (rules `t396-one-way` and `t396-apart`: `ctorOneWay`, read by `oneWayWhy`, and `ctorApart`, read by `apartWhy`); its no junk is read by no rule. So a strict run's end at each point is the default's end, and the document of the default's hypothesis, where kore.k reads one, states the same end. The other readings (t464's states-nothing; t493's attribute-only and injectivity-axiom; t397's stated-laws-only; t396's stated-laws-only) are no hypotheses kore.k reads (`KK-READINGS-UNREAD`); each is a mutation of its rule (`t464-states-nothing-taken`, `t493-attribute-only-taken`, `t493-injectivity-axiom-taken`, `t397-stated-laws-only-taken`, which c131 kills, `t396-stated-laws-only-taken` at rule `t396-one-way`, which c125 kills, and `t396-stated-laws-only-apart-taken` at rule `t396-apart`, which parts only on a text with no model under the default, an end kore.k computes under neither, so FLOW.toml waives it, ticket NOMODEL, until kore.k detects no model under the decided defaults; a8's ruling, graph v85, split stated-laws-only's two edits). t396's no-confusion parts from the default only on no junk, which no rule reads, so no in-place edit of kore.k expresses it: it has no mutation (MUTATIONS.toml's header, "A reading with no mutation") and is no hypothesis read. t397's default has no hypothesis in `READINGS.toml`.

**t400's decided default** (KD-T400, k-rust-a8's ruling (A), 2026-11-27: kore.k's no-hypothesis run is the decision). `kk:t400-ctor-functional` (parameter constructor-term-value-count, default one-value) is no attribute's meaning but a reader's test over the written text ([ruling.kore] (3), `ctorSelected`): a symbol declared by a symbol sentence (not hooked, not an alias), with a result sort other than `SortK{}`, whose attributes hold none of `function{}()`, `sortInjection{}()`, `anywhere{}()`, `macro{}()`, `macro-rec{}()`, `alias{}()` (written `alias'Kywd'{}()`, `alias` being a keyword of KORE) and `alias-rec{}()`. Under one-value each such symbol has its one-value sentence, written or not ((4)): `oneValueStated`'s rule labelled `t400-constructor-term-value-count`, the first part of `oneValueWhy`'s guard, read before `injectiveOneValue` and t397's rule. Before KD-T400 kore.k gave such a symbol one value only where the sentence was written or t493's or t397's default gave it, else `KK-WAVE0-L3-UNSTATED`. at-least-one is no hypothesis kore.k reads; it is the mutation `t400-at-least-one-taken` (the labelled rule gives one value only where it is written and the test does not select the symbol, the written sentence's at-most part being an erratum under that reading; `someIn` reads a selected symbol's existence), which c84 kills. Over the 162 kink documents at a4561f3f66 the change moves one answer, c84's. A plain symbol now has its one value, so the controls that killed `t397-stated-laws-only-taken` (c126), `t493-attribute-only-taken` and the one-value half of `t493-injectivity-axiom-taken` (c114), and `t464-states-nothing-taken` (c115) no longer tell those readings apart; c131, c132 and c134, each the same text with the symbol also carrying `anywhere{}()`, which the test leaves out, kill them. t400 has no hypothesis in `READINGS.toml`.

**The decided defaults of KD-DECIDE4** (KCore's DECIDE4 rows, 2026-11-27; k-rust-a8's ruling (A): kore.k's no-hypothesis run is the decision). Four registry rows were decided; kore.k computes two of them, each by one labelled rule that `DEFAULTS.toml` cites, and reads no hypothesis of either entry.
- `kk:t214-eq-nonexec-owise`, default in-order (rule `t214-in-order`: `nonExecInOrder()` is true, so `valued` walks every equation, a non-executable one numbered as any). The fork on `pNonExec` is gone, and with it `execNeed`, `execNeedBy`, `anyNonExec`, `inOrder` and `eqNonExec`; `ordered`'s outside branch stays, reached only by the mutation `t214-outside-order-taken` (killed by c16: {b} against no model, `KK-EQ-NO-MODEL`), as `t397-functional-uncovered` stands for its alternative. `eq-nonexec-in-order`, which took the reading now computed, is removed.
- `kk:t13-fn-no-equation`, default rest (rule `t13-rest`, uncoveredBy's last rule). Under rest the application is, per interpretation, none or one element, so the end of a run that reaches it is conditioned on its definedness and on which element it is; until a conditioned pattern's normal form is ruled the answer is the conditioned-end interim, `silentAnswer()`, `KK-EQ-SILENT` (`openAt` of t13, `KK-EQ-OPEN-SET-PARTIAL`, before; `fnNoEquation` is removed). The alternatives are `t13-closure-none-taken` (no value; renamed from `eq-closure-none-taken`) and `t13-any-member-taken` (the unnamed application; it replaces `unnamed-value-without-one-value-fact`), killed by c13 and by c136-kd4-t13-uninspected, whose start f(c) no left side inspects, so that any-member's end is the exact {f(c)}.
- Programs whose answer moved (the moved-answer diff over all 166 documents, krun of kore.k before and after, compared by the binding's `kastFirstDifference`): c13 and c24, `KK-EQ-OPEN-SET-PARTIAL` to `KK-EQ-SILENT`; c16, `open(kk:t214-eq-nonexec-owise)` to {b}. Each `end.toml` is re-argued from the strict ruling and the default. c11-fn-no-equation's `default_end`, open on t13 before, is restated under rest as the same interim.
- `kk:t447-replaceat-memset-negative-start` (default no-value) and `kk:t448-replaceat-empty-off-range` (default rest) carry their `[default]` tables but no rule: kore.k reads no BYTES hook (no `\dv` of a Bytes sort, no BYTES operation in `hookSig`/`hookValue`; every such application answers `KK-WAVE0-S2-HOOK` or another construct ticket before a value exists), so their points are never met, and neither has a `DEFAULTS.toml` row or a mutation until a BYTES hook slice reads replaceAtBytes and memsetBytes.

**The decided defaults of KDROWS3** (KCore's registry rows for t407, t409 and t411; k-rust-a8's ruling (A), graph v95: kore.k's no-hypothesis run is the decision, and a kore.k answer that is not the registry's default is a disagreement, not a ticket).
- `kk:t409-priority-not-numeral` (parameter priority-not-a-numeral, default unstated), at an equation axiom. An attribute indicating a priority that states no natural number gives the equation a natural number no sentence names, fixed by each interpretation. `numReadings`'s rule `t409-unstated` gives one number of each class of the order against f's other numbers, and 0, so that an equation with no sibling still has one; unread-is-50's 50 (200 beside `owise{}()`) and as-integer's integer, which the fork ran as readings before, are gone from it. The classes are interpretations of one reading, so their ends combine as one theory's (`endsOf`'s rule `t409-unstated-ends`, `unstatedEnds`): a class under which the run reaches no model holds no model of the text and is left out; the others' common end is the end; where two differ the end is conditioned on the number, and the answer is the conditioned-end interim, `silentAnswer()`, `KK-EQ-SILENT`, as at t13's rest; where every class reaches no model, no model, as before. The alternatives are the mutations `t409-unread-is-50-taken` and `t409-as-integer-taken`, edits of rule `t409-unstated`, both killed by c21 (`KK-EQ-NO-MODEL` and {b} against the default's `KK-EQ-SILENT`); they are ROWS3KK's two mutants (kdinteg), written against the labelled rule. `asIntOf` stays, read only by `t409-as-integer-taken`, as `mostOf` is by the t410 mutations.
- t409 at a rewrite axiom: not yet. `prepareAt` still answers `open(kk:t409-priority-not-numeral)` where another rewrite axiom stands at the start's sort (`badBears`): kore.k does not fork on a rule's number, so it cannot run unstated's classes there, and which programs' ends agree across them is not computed. That is the remaining kore.k-vs-registry disagreement at t409.
- `kk:t411-rewrite-free-set-variable` (default model-condition): not computed. Under model-condition the axiom is a rule of the step at some valuation of its set variable, so the step must match a left side holding a set variable, and kore.k's sides read element variables only (`allFormed`, `ctorTerm`); the end is also no finals set, the successors b(n) and possibly others b(m). `prepareAt` still answers `open(kk:t411-rewrite-free-set-variable)` (`anySetVar`), before the gate that would name the construct.
- `kk:t407-overload-uncovered` (policy meet-closed-family, picks overload-equal and overload-equal-covered-only): not computed. No rule of kore.k reads `symbol-overload{}()`, an overload family's coverage or the meet test over its sorts; a written no-confusion axiom between two of a family's symbols is read as an apart fact at every argument (section 3, `factOf`), and the overload axiom, an equality of two constructor-like applications, as no fact. No program of the flow has an overload family (not confirmed by a run).
- Programs whose answer moved (the moved-answer diff over all native documents, krun of kore.k before and after, compared by the binding's `kastFirstDifference`): c21, `open(kk:t409-priority-not-numeral)` to `unsupported("KK-EQ-SILENT")`, its `end.toml` re-argued.
- **The tie** (k-rust-a8's ruling, KDROWS3). Equations of one number that apply at one argument are each an axiom, and axioms conjoin: where f(Vs) = Qi and f(Vs) = Qj both hold, every model makes Qi's and Qj's value sets one set. `memberVals` took their union, and now takes them together (`meetEv`): two empty sets are the empty value; an empty set beside a term that denotes an element is no model, answered as `twoValues` answers two apart elements (`evNoModel`, the interim `KK-EQ-NO-MODEL`; `sameSets` reads the term's existence, and a missing fact gives its answer); two non-empty sets are put together and read by `oneOf`, where function{}()'s bound and the conjunction ask the same. `outside` (t214's outside-order, reached only by `t214-outside-order-taken`) takes a non-executable equation's value beside the walk's the same way; that mutant still ends `KK-EQ-NO-MODEL` at c16, killed. No mutation's find touches `memberVals`, `unionEv` or `outside`. Moved answers over all 169 documents: none of the 167 before; c180-tie-empty-beside-value (\bottom beside b, both 50) answers `KK-EQ-NO-MODEL`, where the union gave {b}; its near miss c181-tie-empty-beside-empty (\bottom beside a false ensures) keeps {} under both.
- **Unreachable end combinations removed** (KDROWS3). A fork's parameter is built in one place, `numNeedBy`, from `numOpen`, so it is always t409's `pNum`, and a second open number is unsupported (`pAnyNum`), so no fork nests and no run's end is `openEnd`. Every fork's ends go through rule `t409-unstated-ends`, which reaches `endsBy` only where some class ends in no end or every class reaches no model, and `constEnds` only in the second case, where `allSame` is `cmpSame`. So `constEnds` at `cmpDiffer` (open of the parameter's entry), `endsBy`'s three branches at one or more open ends and `openSetOf` were reached by no run, and are deleted. Moved answers with them removed (169 documents, kastFirstDifference): none. `openEnd` and `endAnswer`'s rule for it stay, because the mutation `open-wherever-a-parameter-forks` writes `openEnd(SetItem(entryOf(Pm)))`; its find, `constEnds` at `cmpSame`, is unchanged, and under it c128 and c129 still answer `open(kk:t409-priority-not-numeral)`, killed. Also unreached by the same argument, and kept: `endsOf`'s `[owise]` rule (an open point's readings, which no parameter forks on now), and the `openEnds` tests in `unstatedEnds`.
- **c21's `KK-EQ-SILENT` is not accepted** (k-rust-a8's ruling, KDROWS3). The priority number is no element of any model: it picks which theory the text is, so no conditioned pattern tells the classes apart. Where the classes disagree on an application's value, common-value-else-rest applies at that application: there is no common value, so the application stays unevaluated and the end holds it as a pattern (../SCHEMA.md 2.3, "A value the text names none of"); where every class agrees, the end is the common value, as rule `t409-unstated-ends` has it. Where the run goes on to inspect that residual's value (a rule whose match depends on b against c), the end is conditioned on a term fact, which waits on the normal-form ruling: a KD gap meanwhile. kore.k still answers `KK-EQ-SILENT` at c21 (its `end.toml` unchanged); it moves with the residual value below.
- **The residual value: design, not built** (for rule `t409-unstated-ends` and rule `t13-rest` alike).
  - *Where it is decided.* At the application, not at the run's end. `numNeedBy` now returns `evNeeds` and the whole run forks (`fork`, `branch`, `endsOf`). Instead it evaluates `valued` once per class of `numReadings` (each under `withParam`) and combines the class values there: a class whose value is no model (`evNoModel`, `evNoModelAt`) is left out; the live classes' common value is the value; where two differ, the residual; where every class is no model, no model, with `keptEnd`'s id rule (NOMODEL) applied to the classes' ids; a class that stops gives its stop, as `worseEv` combines.
  - *The live classes.* A class with no model at one application holds no model of the text, so it is out at every later application too. The live set is carried in the readings `Sg` (for example `pNum(I, Id) |-> ListItem(n1) ListItem(n2) ..`), narrowed at each application, and read by `eqNumber` through each class in turn. Each class is then a theory the whole run is under, and the combination at each application agrees with the run-level one wherever no residual stands.
  - *The form.* A term of the value sets, beside `unnamedValue(F, Vs)` (t14's unnamed value): the application `F(Vs)` itself, marked in the context as a residual with its definedness. t409's residual is defined (one element in every model: each live class gives one element); t13's rest is not known to be defined (each interpretation gives none or one), so rule `t13-rest` would return that residual where it now returns `evStop(silentAnswer())`.
  - *Where it must differ from a named value.* Each reader of one-element or definedness: `stepped`'s `termsValuesWhy` (a successor; defined passes, undefined is the gap), `onlyValue` and `twoValues` (a residual beside another term: neither apart nor matched), `ceilOf` (`\ceil`: defined holds, undefined is the gap), `sameSets` and `sameTerms` (an `\equals` side), the matcher (`mergeSub`, `match`: a residual against a constructor pattern is the inspection, the KD gap; a variable binds it), `valuesIn`/`headValueWhy` (no one-value fact of F is read for it), and the end comparison and writer (`elemIn`, `finalsCmp`, `endInOrder`: the final is the pattern F(Vs)).
  - *The cases.* Programs that fork on t409 at an equation: c21, c128 and c129. c128 and c129 reach no model in every class at f(a), unchanged. c21's classes disagree at f(a) (b below 50, no model at 50, c above), so f(a) is a defined residual; d => f(a) is the only rule and nothing inspects f(a), so c21's end would be {f(a)}, the pattern, and `t409-unread-is-50-taken` (`KK-EQ-NO-MODEL`) and `t409-as-integer-taken` ({b}) would be killed against it. No document today inspects a t409 residual (none in the KD-gap position). For t13's rest the programs now ending `KK-EQ-SILENT` by rule `t13-rest` (c13, c24, c136 and the catalogue's c11-fn-no-equation) are to be sorted by whether they inspect the residual.
- **The residual value: built for t13's rest** (KDROWS3b). `residual(F, Vs, D)` (beside `unnamedValue`) returns `evNeeds(pResid(F(Vs)), ListItem(D))`: a fork of one reading, the one way an evaluation passes a fact up into the readings `Sg` the rest of the run is under, so the mark is made by rule `t13-rest`'s own right side and never derived from F's facts. `D` is `resUnknown` (t13) or `resDefined(Ls)` (the live classes' values; built for no default yet). `apply` gives the marked application itself; `endsOf`'s rule for `pResid` takes the one reading's end. Readers: `stepped` reads it by `stepValuesWhy` (an unknown residual passes under applied-blocks, since the successor holding it denotes nothing exactly where the rule yields nothing; under undefined-rhs-does-not-block it is `silentAnswer()`); every other reader reads it as an application with no one-value fact, so a left side matched against it (`unnamedApart`), a `\ceil`, an `\equals` and an equation's argument fall to their gap or ticket, never to a value. Moved answers (169 documents, `kastFirstDifference`): c136, `KK-EQ-SILENT` to {f(c)}. c13 and c24 still answer `KK-EQ-SILENT` (the matcher's gap); their `end.toml` state the W1 conditioned ends `\and(f(c), \not(d))` and `\and(f(a), \not(d))` (CONDNF, branch kdcondnf, not yet integrated here) and their documents wait (`CONDITIONED_END_WAITS`). New control c182-t13-residual-in-successor (d => e(f(c)), end {e(f(c))}) kills `t13-any-member-taken` (`KK-WAVE0-L3-UNSTATED`) and, with c136, `t13-closure-none-taken` ({}). A t409 residual must carry the live classes' values: c21's next state f(a) is matched against d's left side, and only b and c being apart from d decides it; a residual whose candidates all part from a left side is apart, anything else the gap.
- **The residual value: built for t409 at an equation** (KDROWS3c; k-rust-a8's ruling for t409 at an equation). `numNeedBy` no longer forks on `pNum`. It evaluates `valued` once per class of `numReadings` (`classVals`, each under `withParam`) and combines the classes at the application (`classesAt`, `classesLive`, `classesBy`). Rule `t409-unstated-ends`, which `DEFAULTS.toml` cites, is now `classesLive`'s deciding rule. The combination: a class that forks gives its fork; no-model classes are left out, and where every class is no model the value is no model with NOMODEL's id (`keptEnd`); a live class's stop is the stop (`worseEv`); the live classes are marked in the readings by a fork of one reading, `pNarrow(I, Id, Ds)`, which sets `pLive(I, Id)` and `pAnyNum` (a second open number is still KK-EQ-S1), wherever they are unmarked or fewer than the marked ones; then one common term is the value, and two that differ give `residual(F, Vs, resDefined(Ls))` (every live class one element) or `resUnknown` (some live class none). `Ds` are the left-out classes' no-model ends: where the run under the live classes also ends in no model, `endsOf`'s `pNarrow` rule combines them by `keptEnd`, left-out classes first, so c129 keeps NOMODEL's interim. The reader (`residResults`, at `explore`): a configuration that is itself a `resDefined(Ls)` residual is apart from a left side apart from every value of `Ls`, and otherwise keeps the matcher's undecided verdict; a residual inside a configuration's argument is the gap as before. Moved answers (168 documents; c13 and c24 have none, `CONDITIONED_END_WAITS`; `kastFirstDifference` against head's outputs): c21, `KK-EQ-SILENT` to {f(a)}, its `end.toml` re-argued; t409's reading is recorded in its argument only, since this branch's `[[end]]` admits one key. Kills, one krun each: `t409-unread-is-50-taken` (c21, `KK-EQ-NO-MODEL`), `t409-as-integer-taken` (c21, {b}), `nomodel-first-reading-id` and `nomodel-some-settled-id-answers` (c129, `nomodel(kk:t12-eq-priority-owise)`), `nomodel-fork-drops-settled-id` (c128, `KK-EQ-NO-MODEL`). `open-wherever-a-parameter-forks` is re-homed to `classesAt`'s every-class-no-model rule (its old find, `constEnds` at `cmpSame`, is reached by no run) and killed by c128 (`open(kk:t409-priority-not-numeral)`); c129 no longer kills it. Reached by no run and not yet deleted: `endsOf`'s `pNum` rule, `unstatedEnds`, `unstatedBy` and `modelEnds`, and, with no fork of several readings left, `endsOf`'s `[owise]`, `endsBy`, `constEnds`, `allSame` with its comparison, and `openEnd`. The diff above was taken with them in place. c11-fn-no-equation (catalogue): no native document runs kore.k on it here. Its `default_end` `KK-EQ-SILENT` restates what rule `t13-rest` answered before KDROWS3b. Under the residual, half(3) is a `resUnknown` residual inside P's b(half(3)), which `stepped` passes under applied-blocks and which no left side inspects (a against b is apart at the head). By c136's and c182's argument the end would then be finals [P], with the \ceil(half(3)) condition carried by the pattern itself. That `default_end` is branch kdcondnf's.
- **t409 at a rewrite axiom: the scope for a8.** Under unstated a rule of t409's form has a number no sentence names, and against a sibling rule at the start's sort its order varies over the classes; a8 reads an unordered choice between rules as a nondeterministic step, both successors sources of ends. kore.k needs: `prepareAt` to stop answering `open(kk:t409-priority-not-numeral)` at `badBears`; a number for such a rule that is ordered against no other (`ruleNum`, which now gives `spanOf`'s 50), so that `leastMatched` and `stepEv` take the successors of the t409 rule and of each rule it may precede or follow at that term together, as rules of one number; and the t03 point (`stepEmpty`, `blocksDefault`) read for that set. No fork is needed: the successors are one step's.

**What kore.k reads in slice 1** (section 14). The hypotheses `kk:t03-applied-rule-blocks#applied-blocks` and `kk:t03-applied-rule-blocks#undefined-rhs-does-not-block`, and the decided defaults' `kk:t464-total-attribute-alone#at-least-one`, `kk:t493-injective-attribute-alone#unique-output` and `kk:t396-ctor-attribute-alone#constructors-for-sort`, by whole-value equality. Before the text is read (`start`), `readingsCheck` refuses any other hypothesis or form (`KK-READINGS-UNREAD`) and two readings of one point (`KK-READINGS-INADMISSIBLE`), and no step runs. Otherwise `readingsMap` turns them into the readings the step begins with (`prepared(ready(..))`): `pBlocks |-> true` for applied-blocks, `pBlocks |-> false` for the other; a default's hypothesis fixes its point's parameter (`pTotalAttr`, `pInjectiveAttr`, `pCtorAttr`), which no fork reads, so its run is the strict run. The guards at t03's point (`stepAt` at `stepEmpty`) already skip a fork where `Sg` fixes `pBlocks` and take its reading, so with a t03 hypothesis no fork is made there. A parameter no hypothesis fixes forks as below. expect.ts refuses both kinds of refused input before any run ((b), "Who writes `$READINGS`"), so no document of the flow reaches section 14's tickets.

**No t466 hypothesis** (INTEG-C added `kk:t466-string-int-conversions-off-syntax#no-leading-zeros`; INTEG-D removed it by a8's ruling of 2026-11-27). t466's point (9), whether Int2String writes leading zeros, bears only where Int2String's or Base2String's result string is observed: in an end, or in a decision that reads the string (a match, `==K`, a requires). An Int value standing in an end is a value: `"03"` and `"3"` write one integer (`kk:t405-hook-attribute` [ruling] (D)), and the end writes it in the end writer's canonical form (`intDv`, (c)), ends being compared after that form. No program of the flow applies either conversion, so no end is open at t466: c39-h1-int-add-02 and c45-h1-int-bare-literal are back to their strict finals ends, with no reading block and no waiver, and the read-table, section 14 and TICKETS hold no t466 row. Their mutants `int-literal-leading-zero-unread` (the literal read) and `int-literal-kept-as-written` (the writer's canonical form) are killed by the strict documents. Whether a `\dv` text with leading zeros written in a definition or a request is accepted and denotes its integer is an open point of its own (TICKETS.toml, the note after `KK-READINGS-INADMISSIBLE`).

**Controls** (`controls/c75-*`, `c77-*`, `c79-*`, each argued in its `end.toml`, one `[[end]]` block per assignment, (b)): c75 is c12's text, its strict block c12's `open("kk:t03-applied-rule-blocks")` and one block under each t03 reading, ending {} and {d}; c77 is c11's text, where the point is never met, ending c11's {b} in its strict block and under each t03 reading; c79 is c12's text, its strict block c12's end and a block with both readings, which expect.ts refuses (`KK-READINGS-INADMISSIBLE`), so that block has no document. (DD-S1 wrote c76 and c78 as controls of their own; INTEG-B folded them into c75 and c77, and their ids stay unused, as c70 and c74 do; c80 is reserved.) Mutations (premise `readings`): `dd-assume-ignored` (the hypotheses never read) and `dd-assume-t03-swapped` (the two readings swapped), each killed by c75's two reading documents.

**Not in slice 1.** t425's pick at `numNeed` (slice 2), t396's and t397's facts (later), `[ruling.kore.default_end].readings` of case entries, a policy's per-instance pick where it differs between two instances of one text (it has no catalogue spelling), and hypotheses discharged where an input is written (t439's `start-counter`, which needs kink's /6 to reach a record). The reference leg's answers carry kink-implementation/6's `readings`: the ids of `$READINGS`, the hypotheses its run was taken under (`adapters/reference-k-kore-k.mts`, "Readings").

**The decided defaults of a rule's number** (KD-PRIO, KDEFAULTS, k-rust-a8's ruling, 2026-11-27). `kk:t410-two-priority-attributes` (parameter rule-with-two-priorities, default priority-smaller) and `kk:t424-rewrite-owise-beside-another-priority` (parameter rule-owise-beside-priority, policy least-candidate, picks priority-attribute and priority-owise) are decided, and kore.k computes the decision in every run, the strict run included (kore.k section 2, `ruleNum`, each choice one rule whose comment cites its row and reading id): an axiom stating two or more numbers runs at the least, owise{}() beside them included (t424 (6)); owise{}() beside one number n runs at n below 200 and at 200 above. Where either point bears at the start's sort, `prepareAt` answered `open(..)` before; it now runs. Programs whose answer moved: texts/t410-two-priority-attributes and texts/t424-rewrite-owise-beside-another-priority (their strict documents still state the entries' open `[ruling.kore.end]`; expect.ts writes no default-mode end), and c6 and c38, whose `end.toml` now state {b}. No hypothesis of either entry is read; the alternatives are mutations (`t410-priority-larger-taken`, `t424-priority-attribute-taken`, `t424-priority-owise-taken`). KD-T400 extended t410's default to equation axioms (eqDecidedNum's rule `t410-priority-default-equation`, kore.k section 6; mutation `t410-equation-priority-larger-taken`, killed by c9) and retired `KK-WAVE0-S2-PRIO-PAIR`: two axioms of the forms whose candidates order each other, with no single number between, answered that ticket while each default was read as stated of one axiom; each default is stated of every axiom of its form, so each such axiom has its default's number and the step runs there too (`native/controls/c133-kd400-prio-pair`, the one program that answered the ticket, now ends in the defaults' end).

**The fork machinery, unchanged by slice 1.**
- The readings are a Map, `Sg`, carried as an argument of the step's items (`begin`, `explore`, `judged`, `stepAt`, `stepped`). It starts as the readings `$READINGS` fixes (`prepared(ready(..))`, `readingsMap`): `.Map` for the strict run.
- At a point where a parameter may bear and `Sg` holds no reading of it, the run forks: `fork(Pm, Rds, St)` runs the state under each reading in turn (`withReading` sets `Pm |-> R`), `branch` collects each reading's `RunEnd` in a List, and `endsOf` combines them into one `RunEnd`, the one place that decides `open` (section 8). A fork inside a branch is combined before the outer one.
- The parameters are `pNum(I, Id)` and `pBlocks` (`pNonExec`, t214's fork, is gone since KD-DECIDE4: the registry decides t214, in-order, and `valued` computes it, rule `t214-in-order`):
  - `pNum(I, Id)` is the number of the equation at place I, with Int readings (`numReadings`). Under t409's form they are one number per class of the order against f's other numbers, and 0: since KDROWS3 the decided default unstated's classes alone (rule `t409-unstated`), whose ends `endsOf`'s rule `t409-unstated-ends` combines as one reading's interpretations. t425's form and t410's on an equation are no longer forked (`numOpen`): the registry decides both, and `eqDecidedNum` gives the default's number (section 6; KDEFAULTS, KD-T400).
  - `pBlocks` has Bool readings: true is applied-blocks.
- The rewrite axioms' open points (t409, t411 on rules) are not forked at all: `prepareAt` answers `open(..)` directly, and no reading is run. t410's and t424's are no longer open (KD-PRIO, "The decided defaults of a rule's number", below): `ruleNum` gives the registry's default.

So in a strict run the answer cell holds the combination only, and which end belongs to which assignment is lost at each `endsOf`; the end under one assignment is the answer of the run whose `$READINGS` names it. The table of ends per assignment in a cell of its own (design (b)) was not chosen: no catalogue field states the whole tree, and selecting its default leaf would need a view kink refuses on a K flow, or the registry in kore.k. It stays the route to strict exactness at the rule-level points, a later change.

### (e) The L0 vocabulary

The catalogue's ends (`../tools/check.py` `END_KEYS`: finals, open, nomodel, refused, unsupported; `../SCHEMA.md` 2.3), with the budget's `exhausted`, each map onto one declared end (FLOW.toml `[[end]]`) and one answer of the reference leg under `kink-implementation/6`:

| L0 end | kore.k's answer | declared end | /5 answer | NORTH-STAR |
| --- | --- | --- | --- | --- |
| `finals` | `done(Fs)` | `answerFinished` | `final`, `cells.answer` the content | coverage |
| `open` | `open(S)` | `answerFinished` | `final` | coverage (a named silence) |
| `nomodel` | `nomodel(Id)` | `answerFinished` | `final` | coverage |
| `refused` | `refused(Id)` | `answerRefused`, reason `answerReason` = Id | `rejected`, `refused = {end = "answerRefused", reason = Id}` | coverage (a ruled refusal) |
| `unsupported` | `unsupported(T)` | `answerUnsupported`, reason `answerReason` = T | `rejected`, `refused = {end = "answerUnsupported", reason = T}` | open, never coverage |
| `exhausted` | none: the run took its whole budget | none | `exhausted`, with its reason | no verdict (kink: unanswered where the view is required) |

- A finals end is written by `tools/expect.ts` as `done` of the patterns, each read at `KorePattern` by kore.k's grammar through the binding, and kink compares it with the answer cell as a term. The catalogue may also state finals in a canonical form (`finals_canonical`, `../tools/check.py` `RULING_KEYS`); the flow reads `finals`.
- An open end is a set of entry ids, one or several, held once each.
- `refused` covers an invalid text and, since MAINMOD, a request a valid text cannot answer (`kk:t462-requested-module-absent`, answered by kore.k; `kk:t463-start-not-valid-pattern`, still waived at `KK-WAVE0-L2`): both are `answerRefused` with the entry's id as reason.
- `refused` and `unsupported` are told apart by their declared end, not by the reason's form (`kk:` against a ticket name). kink judges a refusal that names the other refused end `different` (own_vocabulary.rs, `judge_refusal`). Before L0-K9 both answers had the one end `answerRefused`, and only the reason's namespace parted them.
- `unavailable` (the leg not set up on the host) and a failed run are no ends.

## Checks at landing (2026-11-24, main `fda11df14`)

The stub is one line, in a scratch directory beside nothing else:

```k
requires "kore-syntax.k" module KORE-NATIVE-STUB imports KORE-NATIVE-SYNTAX endmodule
```

The krust used was a release build of main `fda11df14`, from `cargo +stable build --release -p k-rust --bin krust --no-default-features --features cli --locked` under `with-z3-static-5.3.3`.

- **`krust kcompile stub.k -I <this dir> --main-module KORE-NATIVE-STUB --syntax-module KORE-NATIVE-SYNTAX`**
  - With `-w all --warnings-to-errors`: exit 1, with 48 `Error[UnusedSymbol]`. That is every `symbol(..)` production (42) and the unit of each `List`/`NeList` (6).
    - The stub has no rules, and krust counts a symbol as used only where a sentence of the definition names it (`crates/k-rust/src/definition/checks/labels.rs`). So a rule-free stub over a grammar with labelled productions cannot pass this flag pair.
    - Marking the productions `unused` would make the grammar state something false of the `kore.k` built over it, so the grammar is unchanged.
  - With `-w all`: exit 0. The only warnings are those 48 `UnusedSymbol`.
  - With `--warnings-to-errors` at the normal level: exit 0.
  - Consequence for L2: under `-w all --warnings-to-errors`, every labelled production of this module must be named by some sentence of `kore.k`, or carry `unused` with a stated reason. Labels declared at one source location count as used together, so naming a list's cons or its unit covers both.
- **`parse-cases.sh`**: exit 0. Both batches hold: 45 parsed, 29 refused. As negative controls, a valid text given as a reject case exits 1, and an invalid one given as an accept case exits 1.
- **Reference kompile**, K 7.1.337, run from the stub's directory (`<main>` is the checkout holding the `k` symlink):

  ```sh
  ulimit -v 25165824
  K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:CompressedClassSpaceSize=128m -XX:MaxMetaspaceSize=256m -XX:ReservedCodeCacheSize=128m -Dscala.concurrent.context.numThreads=2 -Dscala.concurrent.context.maxThreads=2' \
    <main>/k/result/bin/kompile --backend haskell -w all -I <this dir> \
    --main-module KORE-NATIVE-STUB --syntax-module KORE-NATIVE-SYNTAX -o <scratch>/ref-kompiled stub.k
  ```

  - `K_OPTS` is `scripts/reference-memory-guard.sh`'s `reference_default_k_opts`, and the `ulimit` is its RLIMIT_AS fallback.
  - Exit 0, 5.62 s wall, 346408 KB maximum resident (GNU time).
  - It gave 49 warnings, each "Symbol … defined but not used": the same 48 symbol names as krust's (the lists compared), plus `_KORE-NATIVE-SYNTAX_#Layout`, which krust does not report.
  - It was not run with `--warnings-to-errors`.

## The reader

`kore.k` reads four inputs: `configuration <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>` and, since DD-S1, `<readings> $READINGS:KorePattern </readings>` ("The interface", (a) and (d)).
`$MODULE` names the module whose theory is read.
Its cells are `start`, `sorts`, `symbols`, `rules`, `stated`, `missing`, `attrs` (each symbol's and, since H0, each sort's attributes, by name, which the step reads), `answer` and `readings`.

### Validity, over the whole text (L2b)

The reader checks every validity condition of `haskell-backend/docs/kore-syntax.md:299-331` over the whole definition, each module in its own scope: its own declarations and those in scope through its imports (`:320`), whether or not `$MODULE` imports it.
A text that fails one is not a valid KORE definition, and `kore.k` refuses it with the entry that rules the condition, `refused("kk:<id>")`, and no other field.
Each entry's statement says, case by case, whether the text would otherwise have a meaning: no meaning, argued, or the definite theory the invalid text would have. The refusal is the same either way (`../SCHEMA.md`, form `invalid`).

| condition (kore-syntax.md) | entry | meaning the invalid text would have |
| --- | --- | --- |
| definition 1a, a sort variable used and not in the sentence's list (`:304`) | `kk:t418-variable-binding` | none |
| definition 1b, a sort variable twice in a sentence's list (`:305`) | `kk:t414-duplicate-declaration` | definite |
| definition 2a, a symbol's or alias's sort parameters not distinct (`:307`) | `kk:t414-duplicate-declaration` | none |
| definition 2b, a symbol's or alias's argument or result sort with no declaration in scope (`:308`) | `kk:t416-undeclared-in-scope` | none |
| definition 3, a sort, symbol or alias declared twice (`:309`) | `kk:t414-duplicate-declaration` | definite where the declarations are the same, none where they differ |
| definition 3, a name shared between categories (`:309`) | `kk:t414-duplicate-declaration` | definite |
| definition 4a to 4d, an alias sentence (`:310-314`) | `kk:t419-alias-sentence` (4c: the right side's sort; that it is a valid pattern is the pattern conditions') | none |
| definition 5, two modules of one name (`:315`) | `kk:t414-duplicate-declaration` | none |
| definition 6a, an import of a module not earlier: undefined (`:317`) | `kk:t415-import-order` | none |
| definition 6a, an import of a later module or of the module itself (`:317`) | `kk:t415-import-order` | definite |
| definition 6b, an import after another sentence (`:318`) | `kk:t415-import-order` | definite |
| pattern 1a, 1b, 2, 4 (`:325-328`, `:330`), in an axiom, a claim, an alias's right side | `kk:t412-ill-sorted-application` | none |
| pattern 3, a symbol, alias or sort used with no declaration in scope (`:329`) | `kk:t417-undeclared-use` | none |
| pattern 5, a binder's variable at another sort than a free occurrence in its body (`:331`) | `kk:t418-variable-binding` | definite |

Every condition of the list is a validity condition by its text; none is only informative.
Pattern 3's "declared before being used" is read as declared in scope, not earlier in the text (`kk:t417-undeclared-use` (2), from `:320` and `:321`).
Pattern 5 is read of a binder and the occurrences free in its body (`:331`, "In any binder"); two occurrences `X:SortA{}` and `X:SortB{}` that no binder of `X` encloses are two variables and fail nothing, so such an axiom is valid (scratch `toplevel-two-sorts`, `unsupported("KK-WAVE0-L3")`).
One more condition is the string literal grammar's, not this list's: a literal writes a character outside printable ASCII only as an escape (`kore-syntax.md:17-29`). krust's validity names its failure `RawCharacterInLiteral` and refuses the text by `kk:t492-raw-non-ascii-literal`, before every entry above, the text's theory definite (t492 (2), (5)). kore.k does not read it: `KoreString` refuses such a text before the reader runs, so it has no run, until `KK-READER-RAW-LITERAL` ("Interim tickets", below).

**The order.** Where a text fails several conditions, the answer names the first of
`kk:t414-duplicate-declaration` > `kk:t418-variable-binding` > `kk:t415-import-order` > `kk:t416-undeclared-in-scope` > `kk:t417-undeclared-use` > `kk:t412-ill-sorted-application` > `kk:t419-alias-sentence`.
Each condition is decided only on a text that meets the conditions it presupposes:
- every later condition reads a name's declaration, or the binding of a variable, which is one only when names are unique (t414);
- t418 reads neither a declaration nor a scope; it is a property of one sentence and comes after the definition-wide t414;
- a module's scope is computed through its imports and is determined only when each import names an earlier module of the text (t415), and which module that is, only when module names are unique (t414);
- t416 and t417 read the declarations in scope; t417 reads the declarations of the symbols a pattern applies, whose sorts t416 checks;
- pattern conditions 1, 2 and 4 read "its declaration", which t417 asks for (t412 after t417);
- an alias's right side has a sort to compare with the declared one only when it is a valid pattern (t419 after t417 and t412).
Within one entry the cases its statement argues to have no meaning come before those that would have a definite theory, so that a fault of form only never stands in place of one of meaning within an entry; the answer is the entry's id either way.
The order does not depend on the order of sentences or of modules.

### The theory of `$MODULE`

Reached only for a valid text.
- **Scope.** `$MODULE` and its imports, transitively. Each module is read once. A `$MODULE` that no module of the text has goes in `<missing>` and answers `refused("kk:t462-requested-module-absent")` (settled, its ruled end refused naming itself; `../SCHEMA.md` 2.3, `refused`, widened by k-rust-a8's MAINMOD ruling (a); control `c82-mainmod-t462-module-absent`). Until INTEG-E it answered the ticket `KK-WAVE0-L2`. Within the reader that ticket still carries the missing name to the verdict (`partial`), so a construct's ticket met in the text comes first, as before: a construct not read leaves the text's validity unknown, and t462 rules a valid text. `KK-WAVE0-L2` is a ticket name, not a catalogue id; its one answer left is a start that is no valid pattern ("The step").
- **Signature by name.** Sort, symbol and alias declarations, `hooked-` forms included and marked, in Maps keyed by the name's token. Every name has one declaration, the text having met t414.
- **The answer.** A construct not read answers its own ticket ("Construct tickets: H0b", below), anywhere in the text but an alias's right side: `\mu` or `\nu` `KK-WAVE0-S2-FIXPOINT`, `\left-assoc` or `\right-assoc` `KK-WAVE0-S2-ASSOC`, a string literal as a pattern `KK-WAVE0-S2-STRING`, a claim sentence `KK-WAVE0-S2-CLAIM`. In an alias's right side, applied or not, the first three leave definition condition 4c undecided, so the text may be invalid, and it answers `unsupported("KK-VALIDITY-UNDECIDED-4C")` instead, a validity ticket that sorts before every `KK-WAVE0` ticket (KK-ALIAS-2; "Aliases: KK-ALIAS", below); before KK-ALIAS-2 the construct's own ticket stood there, at the right side's head only. Since KK-ALIAS an alias sentence alone does not bear, and an alias applied is read by its meaning ("Aliases: KK-ALIAS"); before it, an alias sentence or an alias applied answered `KK-WAVE0-S2-ALIAS`. Of two such tickets met in one text the lesser by String order is answered, and any of them before `KK-WAVE0-L2` (`&&C`), so the answer does not depend on the order of sentences. Otherwise the text's rewrite axioms are held in `<rules>` with their attributes, and its other axioms in `<stated>`, and the step runs ("The step", below). Of the stated axioms the step reads the facts, the equation axioms and the equalities that are no equation axioms ("Equations", below); the others are stated and unread.

### The step (L3)

From the start `$PGM`, under the theory of `$MODULE`, kore.k answers `done(Fs)`, `open(S)`, `nomodel("kk:<id>")` or `unsupported(T)`. Before the step, in order: a text that fails a validity condition is refused by its entry ("Validity"); a construct not read answers its ticket; a `$MODULE` no module has is refused by `kk:t462-requested-module-absent` ("The theory of `$MODULE`"); a start that is no valid pattern answers `KK-WAVE0-L2` (below).
`open(S)` holds the Set `S` of the ids of the open points whose readings give different ends (`../SCHEMA.md` 2.3, `open`), one id or several, as K Strings: `open(SetItem("kk:<id>"))` for one. `nomodel(Id)` says the theory has no model at a point the run reaches, by the settled entry `Id`.
`done(Fs)` says: in every model of the theory, the final configurations reachable from the elements of the start are exactly the elements of the patterns of `Fs`, each one a configuration no rule applies to (`kk:t06-final-configuration`). A start whose every run is endless (`a => a`) gives `done(.Set)`.

- **Rules.** The rewrite axioms of `$MODULE`'s scope at the start's sort. A rule of another sort is no competitor and steps no element of the start's sort (`kk:t02-step-successors` (2)). Every term the step reaches is of the start's sort. A written axiom that is not a rewrite axiom is no rule and no competitor, `\implies(.., \next(..))` included (t02 (2), last bullets).
- **Numbers, t02 (1).**
  - `priority{}("N")` with N digits only is N in decimal, so "060" is 60. `owise{}()` is 200, and a rule with neither attribute is 50.
  - Marks that state one number give that number: "40" with "040", or `owise{}()` with `priority{}("200")`.
  - Marks that state two or more numbers leave the number open among them; each stated number is a candidate. `owise{}()` beside priority attributes stating two or more numbers adds its 200 to theirs (t410's form); beside one number n other than 200 it gives the two candidates n and 200 (t424's form). The registry's decided defaults choose one (KD-PRIO; `ruleNum`, kore.k section 2): t410's priority-smaller, the least candidate; t424's least-candidate policy, n below 200 (priority-attribute) and 200 above (priority-owise).
  - A rule applies only where no rule of a smaller number at its sort applies. At a term, the successors are the results of the matching rules of the least number.
- **Open points at the start's sort**, in this order. Each is open only where it bears at that sort, a sentence of the sort whose form varies with the point; there it leaves the closure at that sort open, and with it the successors of every term of the sort. The readings of each are the axiom's candidate numbers only: none of t409, t410 and t424 has `not-a-rule`. Since KD-PRIO (KDEFAULTS, k-rust-a8's ruling of 2026-11-27) t410's and t424's points, which the registry decides, are no end kore.k reaches: where they bear the rule has the default's number and the checks go on.
  1. `kk:t409-priority-not-numeral`: a priority attribute of another form. This covers not digits only (`"x1"`, `"-1"`, `""`), no argument or several, an argument that is no string literal, and sort parameters. It bears where another rewrite axiom stands at the sort: its candidates (50, the integer the attribute states, and every number under `unstated`) lie on both sides of every other number. Alone at its sort its guard is `\bottom` under every candidate, and the step runs with 50, one candidate, which gives the one run any candidate gives. t409 comes first because t410's form presupposes digits-only arguments.
  2. `kk:t410-two-priority-attributes`: priority attributes stating two or more numbers, N1 the least and N2 the largest. It bears where another rewrite axiom of the sort has a number q with N1 <= q <= N2, the order of the two then differing between the candidates; there the rule runs at N1, the default priority-smaller (parameter rule-with-two-priorities; `ruleNum`'s rule citing `kk:t410-two-priority-attributes#priority-smaller`), where kore.k answered `open` before KD-PRIO. The form alone at its sort, or beside numbers outside [N1, N2] only, steps as any candidate would. "40" with "040" states one number and is not t410's point.
  3. `kk:t424-rewrite-owise-beside-another-priority`: `owise{}()` beside priority attributes stating one number n other than 200. It bears as t410 does, over [min(n, 200), max(n, 200)]; there the rule runs at min(n, 200), the policy least-candidate (parameter rule-owise-beside-priority; `ruleNum`'s two rules citing `#priority-attribute` below 200 and `#priority-owise` above), where kore.k answered `open` before KD-PRIO.
  4. Two rules of those forms whose candidates order each other, with no single number in an interval: no stop since KD-T400. Both entries rule one axiom of a form at a sort, and neither rules whether two such axioms' numbers vary together; but each decided default is stated of every axiom of its form, so each of the two has its default's number, their order is fixed, and the step runs. Before KD-T400 this answered `unsupported("KK-WAVE0-S2-PRIO-PAIR")`, a ticket now retired (TICKETS.toml); `controls/c133-kd400-prio-pair` holds such a pair.
  5. `kk:t411-rewrite-free-set-variable`: a rule with a free set variable. Its open guard is that of each rule of a larger number, which reads the numbers, so it comes after every rule has one (`ruleNum`'s).

  Where 1 does not stop the run, the step gives each rule `ruleNum`'s number. Where no other axiom's candidate lies in the interval of a rule of t410's or t424's form, every number of that interval orders the same way against every other number of the sort, and the step reads numbers only through that order, so any candidate gives that end; where one does (2, 3 and 4), the end is the defaults'.
  Such a rule at another sort changes nothing (scratch `t409-other-sort`, `setvar-other-sort`).
- **Matching.** Ground terms are matched against left sides with element variables. Non-linear left sides are included, and a side may be written `\and{S}(P, \top{S}())`.
  Each verdict other than a syntactic match rests on facts about the symbols:
  - **One value:** the start that steps, each result and a twice-matched subterm each denote one element.
  - **Apart:** two head symbols build no common element.
  - **One way:** a symbol is injective.

  A fact holds where the text writes its sentence, in the kompiled forms the entries quote (t397 basis kore.txt:47; t396 basis kore.txt:16-17, 23). These sentences are facts, never rules. A sentence states what it states whatever the attributes carry (t396 reason (3)).
  Beside the written sentences, t400's reader's test states one value at every symbol it selects, a plain symbol among them (`kk:t400-ctor-functional`'s one-value: `oneValueStated`'s rule `t400-constructor-term-value-count`; (d) "t400's decided default"), and four attributes state a fact by the registry's decided defaults (KDEFAULTS, (d) "The decided defaults"; kore.k section 3): `injective{}()` gives its symbol one value and no one-way fact (`kk:t493-injective-attribute-alone`'s unique-output: `injectiveOneValue`, `injectiveOneWay` false); `functional{}()` gives its symbol one value (`kk:t397-functional-attribute-alone`'s functional-axiom: `oneValueWhy`'s rule `t397-functional-attribute-meaning`); `total{}()` on a symbol without `function{}()` gives each application at least one value, read only where `\ceil` or an empty side asks existence, never as one value (`kk:t464-total-attribute-alone`'s at-least-one: `totalAtLeastOne`); and `constructor{}()` makes its symbol one way, and two different symbols that both carry it apart, whatever sentences stand (`kk:t396-ctor-attribute-alone`'s constructors-for-sort: rules `t396-one-way` and `t396-apart`, `ctorOneWay` and `ctorApart`, read by `oneWayWhy` and `apartWhy`). apartWhy is asked only of the heads at one place of a match, which are of one sort, and t396 states distinctness within one result sort (its reason (6)). At a symbol that also carries `unit{}()` the facts hold as well; there, with the unit law, the default leaves no model, or one only where the sort has one element (t396 [ruling.kore] (4)), which kore.k does not decide ("Not decided", below). No rule reads t396's no junk. Before KDEFAULTS a step that needed apart or one way from `constructor{}()` alone met t396's point and answered `unsupported("KK-EQ-OPEN-SET-PARTIAL")`; no program of the flow declared such a symbol, and `native/controls/c124-kdefaults-t396-ctor-facts` now pins the default. Likewise, before KDEFAULTS a step that needed one value from `functional{}()` alone met t397's point, a named silence answered `unsupported("KK-EQ-OPEN-SET-PARTIAL")` (an `open` of the one id before the equation slice's fix round); no program of the flow ended there, and `native/controls/c126-kdefaults-t397-functional-value` now pins the default (and c131, where t400's test does not select the symbol, kills its alternative).
  Where a needed fact is not written and no default states it:
  - the answer is `unsupported("KK-WAVE0-L3-UNSTATED")`. No reading of t397 states the one value where the symbol carries no `functional{}()` (t397 (4)), t400 speaks of no symbol its test leaves out (a hooked symbol, the result sort `SortK{}`, or one of its seven attributes), and no reading of t396 states apart or one way where the symbols do not carry `constructor{}()` (t396 (6)). The name is a ticket, not a catalogue id, and what it covers differs by fact:
    - **apart:** `kk:t423-unstated-fact-conditional-end` rules the end. It is one finals list whose patterns carry the missing fact as a condition (the start inside the rule's left side, or outside it), the same in every model, though what the list denotes varies. kore.k does not compute such a list. Until the normal form of a conditioned pattern is ruled, every executor answers `unsupported` where a conditioned end is due (`../SCHEMA.md` 2.3, "The patterns"), so the ticket is the interim answer here.
    - **one way:** the same split, on whether the symbol is injective, is a proposal no entry rules.
    - **one value:** t423 (7) rules that a text leaving a result's one value unstated has no end of that kind, and no entry rules what it has.

  A term of a sort that no rule has is final whatever its symbols state. So t413's text, which has no rewrite axiom, gives `done(SetItem(Lbla{}()))` with no fact. Neither t396's nor t397's point is met there.
- **Result restriction, t02 (3).** A rule's right side is evaluated ("Equations", below), and every result that has a value is required to denote one element; where that is not known, the answer is the missing fact's. A right side whose value is empty gives no successor there. Where some rule of the least matching number gives a value, App' is the same under both of `kk:t03-applied-rule-blocks`'s readings: the rules that give none add nothing under applied-blocks, and have failed under undefined-rhs-does-not-block while that number still has an applying rule. Where no rule of that number gives a value, t03's point is met: under applied-blocks the term has no successor and is no final configuration (a rule applies to it, `kk:t06-final-configuration`; `../SCHEMA.md` 2.3), and under undefined-rhs-does-not-block the rules of the next number that match it are tried, the term final where none does. The run forks there ("Readings and ends", below).
- **Search.** Deterministic: one term at a time, each term once, and the finals collected in a K `Set` of `KorePattern`.
- **Unsupported, the construct tickets of family `KK-WAVE0-S2`** ("Construct tickets: H0b", below).
  - In the rules or the start: a rewrite axiom whose sort holds a sort variable, anywhere in scope (`KK-WAVE0-S2-SORTVAR`); an application with sort parameters (`-PARAM`); a hooked symbol or one carrying `hook`, in a left side (`-HOOK-LHS`) or elsewhere (`-HOOK`); a symbol carrying `function` in a rule's left side (`-FN-LHS`; a right side and the start may apply one, "Equations"); `\dv`, in a left side (`-DV-LHS`) or of a sort that is no Int or Bool domain elsewhere (`-DV`); a requires or another side form (`-SIDE`); a right-side variable the left side lacks (`-RHS-VAR`); and a non-ground start (`-NONGROUND`). The exceptions are H0's and H1's: a total INT or BOOL hook at its signature, and a `\dv` of an Int or Bool sort, in a right side or the start ("Hooks: H0" and "Hooks: H1", below).
  - In a rule's attributes: `simplification` or `anywhere`, `owise` of another form than `owise{}()`, and a priority string with an escape (`KK-WAVE0-S2-ATTR`).
  - The gate (`allFormed` over the rules, `fnTerm` at the start) still decides as one Bool; on its false branch alone, `rulesGate` and `rhsGate` (section 10) walk the same forms and name the construct met, the lesser ticket where several are met, so the ticket does not depend on the order of the rules or of a term's arguments.
- **Unsupported, `KK-WAVE0-L2`:** a start that is no valid pattern of the theory. `kk:t463-start-not-valid-pattern` (settled, MAINMOD) now rules it refused, naming the entry; kore.k does not answer that yet, and FLOW.toml waives t463's document at the ticket (open: the start's check answering `refused("kk:t463-start-not-valid-pattern")`).
- **Not decided:** whether the theory has a model (WAVE0-PLAN Q13), except at an application the run evaluates ("Equations", no model). Every verdict is a consequence of the theory, so it holds in each model.

### Equations (KORE-K-EQUATIONS slice 1)

kore.k sections 6 to 8. A rule's right side and the start may apply function symbols; the value of an application is what the equation axioms state under `kk:t12-eq-priority-owise` [ruling.kore]'s priority restriction of equations.

- **Equation axioms (section 6).** Exactly t12's form as written: `\implies{R}(P, \equals{S,R}(f{}(T1..Tn), Q))`, f's application the first operand, P any pattern (`\top` among them), f a symbol with no sort parameters carrying `function{}()`, and no `simplification` attribute. A simplification axiom is a claim (`kk:t217-simp-ens`): left out before its marks are read, since `marksOf` reads `simplification` as unread. Equation axioms stay in `<stated>`; `factsOf` reads none as a fact.
- **Equalities that are no equation axioms** (t12, 3rd bullet): a bare `\equals(f(..), Q)` or `\equals(Q, f(..))`, and a mirrored `\equals(Q, f(..))` under `\implies(P, ..)`, are sentences as written: neither restricted nor ranked, each states that f's application and Q have one value set where it applies. Beside a different value of the restricted equations the end is `nomodel("kk:t12-eq-priority-owise")`; where no equation applies, the equality's value is the value.
- **Numbers.** Read from the marks as a rule's are: `numOf`, `marksOf` and `numOfMarks` are shared, so a mutation on them reaches equations too (`owise-200-not-a-candidate-beside-two`). The t410 and t424 `-taken` mutations edit `ruleNum` (KD-PRIO), which numbers rewrite axioms alone; an equation's number is `eqDecidedNum`'s, whose rules are edited by `t410-equation-priority-larger-taken` (rule `t410-priority-default-equation`, KD-T400) and the two t425 `-taken` mutations (rule `t425-least-candidate-owise-pair`).
- **The value (section 7, `apply`).** At ground values each of which must denote one element, M is the set of f's equation axioms whose written premise holds under some matching. The walk judges the equations in increasing number and stops at the first number with a member: past it an equation states nothing, whatever its premise denotes (its conjunct `\not(A_p)` is empty there), as `kk:c46-prio-nonterm-requires` settles for rules. Every member of that number states its value; their values, once each, are one element at most (`function{}()`'s bound): two apart values are no model, and a missing apart fact gives its answer. A one-value fact with no value is no model (`kk:t190-eq-ens-total`). An application re-entered while it is evaluated, under a context or through a premise, is `unsupported("KK-EQ-CYCLE")`; a right side that is exactly an application being evaluated fixes no value and adds nothing (`kk:t13-fn-no-equation` (6)).
- **Premises** are judged by evaluation, to holds, fails or no verdict: `\top`, `\bottom`, `\and`, `\or`, `\not`, `\implies`; `\equals` (the two value sets equal, so an undefined side fails against a value, `kk:c14-fn-undef-requires`); `\in`, which binds where it stands as a conjunct; `\ceil`; `\floor` of a predicate; `\exists` where an `\in` conjunct binds its variable. A failing conjunct decides an `\and` and a holding disjunct an `\or`.
- **Right sides:** a term over bound variables; `\bottom` (empty, `kk:t128-eq-rhs-bottom`); `\and` of a term and a predicate, the ensures (`kk:t15-eq-ensures`: an equation whose ensures fails still applies and blocks); `\or`, the union. An argument that denotes nothing makes its application denote nothing (`kk:t10-fn-innermost`).
- **The start** is evaluated first; one that denotes nothing gives `done(.Set)` (`kk:t07-undefined-initial-term`). A left side applying a function symbol stays `unsupported("KK-WAVE0-S2-FN-LHS")`.
- **An uncovered application** (no member, no equality), in order: a sentence kore.k does not read applies f, `unsupported("KK-EQ-OFF-FORM")`; f's one-value fact holds (written, or stated by `injective{}()` or `functional{}()` under KDEFAULTS's defaults, `oneValueWhy`), the value is the application itself, unnamed (`kk:t14-total-no-equation`'s silent point, "The silent point" below); f carries `total{}()`, `unsupported("KK-EQ-TOTAL-ATTR")`; otherwise `kk:t13-fn-no-equation`'s point, where kore.k computes the decided default rest (rule `t13-rest`, KD-DECIDE4): the end is conditioned, `unsupported("KK-EQ-SILENT")` (a named silence, `KK-EQ-OPEN-SET-PARTIAL`, before). (Before KDEFAULTS's t397 default, f carrying `functional{}()` met `kk:t397-functional-attribute-alone`'s point there; `uncoveredBy`'s rule `t397-functional-uncovered` now reads the attribute as adding nothing beyond `oneValueWhy`'s fact, a rule the default never reaches.)

#### The silent point (KK-EQ-SILENT, slice 2a)

NORTH-STAR's silent-point rule, and `../SCHEMA.md` 2.3, "A value the text names none of": where a written one-value fact states that an application has exactly one value and no sentence names it, the end holds the unnamed application itself, which denotes the end in every model; where the run inspects the value, the end is conditioned (`kk:t423-unstated-fact-conditional-end`'s kind). It is never `open`.

- **The value.** At an uncovered application f(Vs) whose one-value fact is written (no equation states a value, no equality applies, no sentence kore.k does not read applies f), the value is the term f(Vs), at its arguments' values, produced in one place (`unnamedValue`, from `uncoveredBy`). It is one element by the fact, so the result restriction and every one-value check (`valuesIn`) hold of it. It may stand under a constructor-like symbol, as an argument of another function's application, and in a final configuration: `done(SetItem(Lblg{}(Lblf{}(Lblc{}()))))` (control `c25`).
- **Inspected.** A value is inspected where a verdict rests on which element it is. In kore.k every such verdict is a match (section 4): a rule's left side against a configuration, an equation's argument patterns, an `\in` premise, two values compared by a premise's `\equals`, `\in` or a twice-bound variable, two values of one application (`oneOf`), and two ends compared (`endsOf`). Identity (`==K`, the same term) and the one-value facts (`\ceil`, an empty side) need no element. So the inspection is decided in `match` alone: at two heads one of which is a function symbol's application, a written apart fact decides (apart); otherwise the verdict is `undecided(silentAnswer())`, `unsupported("KK-EQ-SILENT")`. Two applications of one function symbol at different arguments are told apart only by facts (apart arguments under a one-way fact); otherwise the same.
- **Why unsupported there.** Where the value is inspected the end is conditioned on it, and the normal form of a conditioned pattern is not ruled (`../SCHEMA.md` 2.3, "The patterns"). `KK-EQ-SILENT` now names exactly that, and waits on that ruling.
- **No one-value fact:** the point stays `kk:t13-fn-no-equation`'s, never `open(kk:t14-total-no-equation)`; since KD-DECIDE4 kore.k computes its decided default rest there (rule `t13-rest`), the conditioned-end interim `KK-EQ-SILENT` (a named silence, `KK-EQ-OPEN-SET-PARTIAL`, before).
- **The open set at the t13 points** (the `KK-EQ-OPEN-SET-PARTIAL` programs, c13 and c24). With the unnamed value, t13's any-member reading could be run to its end: under it the application has one unnamed element. At c13 and c24 the run then steps d to that element and matches the left side d against it, which inspects it; the any-member end there is conditioned (is the element d's?), and waits. So the set stays a lower bound at both, and both stay `KK-EQ-OPEN-SET-PARTIAL`. A fork on t13's readings would answer an exact set only where its any-member run inspects nothing; no program of the flow has that shape, and kore.k does not fork on t13.

#### Readings and ends (section 8)

An open point is open only where its readings give different ends (`../SCHEMA.md` 2.3, `open`; KCore and k-rust-a8's shared rule). At the first point where a parameter may bear, the run forks: the state runs to its end under each reading (`fork`, `branch`), and `endsOf` compares the ends. A fork is made wherever the parameter may bear, an over-approximation that the comparison removes.

| parameter | entry | readings | where kore.k forks |
| --- | --- | --- | --- |
| `pNum(I, Id)` | `kk:t425-eq-owise-beside-another-priority`, and `kk:t410-two-priority-attributes` on an equation | the stated numbers, 200 among them beside `owise{}()` | nowhere since KDEFAULTS and KD-T400: the registry decides both, and `eqDecidedNum` gives the least candidate (rules `t425-least-candidate-owise-pair` and `t410-priority-default-equation`, section 6) |
| `pNum(I, Id)` | `kk:t409-priority-not-numeral` (widened to equations, its reason (6)) | since KDROWS3 the decided default unstated's classes alone, one number per class of the order against f's other numbers, and 0 (rule `t409-unstated`); interpretations of one reading, combined by `unstatedEnds` (rule `t409-unstated-ends`), never `open` | at f, where an equation axiom of f has a priority attribute of t409's form |
| `pNonExec` | `kk:t214-eq-nonexec-owise` | in-order, outside-order (no model where the values differ) | nowhere since KD-DECIDE4: the registry decides it, and `valued` takes in-order (rule `t214-in-order`); the parameter is removed |
| `pBlocks` | `kk:t03-applied-rule-blocks` | applied-blocks, undefined-rhs-does-not-block | at a term where no rule of the least matching number gives a value |

`endsOf` is the one place that decides (Q3, by ends):
- an end that is no end under some reading (a named silence met there, or unsupported): that reading's ticket where unsupported, else `unsupported("KK-EQ-OPEN-SET-PARTIAL")`; the parameter's entry is not added for a reading that could not be compared;
- all readings end (finals, or no model): compared by what they denote, each final an element of the other's by matching or apart facts; all the same gives that end, two different give `open` of the parameter's entry, neither told gives `unsupported("KK-EQ-ENDS-UNDECIDED")`. No model is an end, the same as another and different from every finals;
- one reading whose end is itself an open set S beside readings that end gives S and the parameter's entry; two such give `unsupported("KK-EQ-ENDS-UNDECIDED")`.

Two equation axioms whose numbers are open, both met in one run, are `unsupported("KK-EQ-S1")`: each entry's readings are stated of one axiom. The set is a K `Set` of Strings built with `SetItem` and `|Set`; no rule matches it.

**Open-set completeness** (k-rust-a8 with KCore, ruling (a)). `open(S)` is answered only where the forks ran every reading to its end, so that S is exact. A named silence, an open point met where it is met without a fork (`openAt`: `kk:t397-functional-attribute-alone` at an uncovered application before its KDEFAULTS default, and `kk:t13-fn-no-equation` there before KD-DECIDE4, `kk:t396-ctor-attribute-alone` and t397 where matching needs a missing fact), gives only a lower bound: under one of its readings another entry may bear, and kore.k cannot run that reading to its end. The answer there is `unsupported("KK-EQ-OPEN-SET-PARTIAL")`, produced in one place (`partialAnswer`). Symbolic ends (the unnamed value, "The silent point" above) landed with KK-EQ-SILENT slice 2a, but they closed no PARTIAL program: at c13 and c24 t13's any-member run inspects the unnamed element, and its end is conditioned, which waits on the normal-form ruling. Since KD-DECIDE4 t13's decided default rest answers there the conditioned-end interim, `KK-EQ-SILENT`.

**Combining answers of commuting operands** (`worseEv`, and `worse` for the matcher's facts): a fork first; unsupported beside anything is unsupported, and two unsupported give the lesser ticket in String order, one of the two whatever the order of the operands (an answer names one ticket); no model beside an open is no model (both operands are evaluated under the same readings); two opens combine as the union of their sets, with no ranking between the entries. `endsOf` reads the ends of one parameter's readings by the same cases. Until KK-EQ-SILENT `worse` kept its first operand on a tie of two tickets, so a verdict could depend on the order of a left side's arguments or of the rules; it was not met before, since the matcher's only ticket was `KK-WAVE0-L3-UNSTATED`, and is met since `KK-EQ-SILENT` answers there too (control `c26`). Controls `c27` and `c28` write one premise's two conjuncts in the two orders and end alike.

#### Interim tickets

Each is produced in one place and retires with its ruling.

| ticket | where | waits for |
| --- | --- | --- |
| `KK-EQ-NO-MODEL` | no model by no settled entry: a tie of apart values, a right side of two apart values, no value beside a one-value fact, t214's outside-order, reached only by the mutation `t214-outside-order-taken` since KD-DECIDE4 (`noModelAnswer`) | an entry that states `nomodel` there (Q1) |
| `KK-EQ-SILENT` | an unnamed value inspected: a match reads which element an uncovered application with a written one-value fact is (`silentAnswer`, from `match`); where nothing inspects it the end holds the application ("The silent point") | the normal form of a conditioned pattern (`../SCHEMA.md` 2.3, "The patterns"; `kk:t423-unstated-fact-conditional-end`'s kind) |
| `KK-EQ-OFF-FORM` | an uncovered application of f beside a sentence applying f that kore.k does not read | that sentence's reading (Q4) |
| `KK-EQ-CYCLE` | a re-entry under a context or through a premise | Q5 |
| `KK-EQ-TOTAL-ATTR` | an uncovered application of f with `total{}()` and no one-value fact | Q7 |
| `KK-EQ-ENDS-UNDECIDED` | readings whose ends `endsOf` cannot compare | conditioned ends, or a ruling on combined sets |
| `KK-EQ-OPEN-SET-PARTIAL` | an open point named without a fork, only a lower bound on the open set known (`partialAnswer`); c13 and c24, where t13's any-member run would inspect the unnamed element | the normal form of a conditioned pattern (that end), then a fork on t13's readings with the unnamed value under any-member |
| `KK-EQ-S1` | constructs slice 1 does not read: `\mu`, `\nu`, `\forall`, `\next`, `\rewrites`, `\dv` or a hooked or sort-parametric symbol in a premise or value, an undetermined `\exists`, set variables, unbound variables, a function symbol in an argument pattern, several values in an argument, an equation's unread marks, two open numbers in one run | later slices |
| `KK-GUARDED-FACT` | built (GUARD), no run answers it (a work ticket, TICKETS.toml): `valuesIn` reads a collection concatenation hook's own one value, the union, where its operands' items (keys) are shown apart by the matcher's facts (`headValueWhy`, section 12); overlap is `dec`'s alone to refuse, never the guard's (GUARD-2) | done: c67-c69 and c83's waivers closed; left: t396 (4)'s narrowed constructor distinctness, not read for the guard, and t440's hookless literals (`KK-GUARD-HOOKLESS-T440`) |
| `KK-GUARD-HOOKLESS-T440` | not built, no run answers it (a work ticket, TICKETS.toml): the gate answers `KK-WAVE0-S2-DV` at a `\dv` of a hookless sort before any item pair is crossed, so c111 is waived there | the owner's design decision on open answers; then a t440 parameter (`kk:t440-hookless-token-dv`) whose readings the guard's pair test can fork on |
| `KK-READER-RAW-LITERAL` | not built, no run answers it (a work ticket, family `KK-READER`, TICKETS.toml): `KoreString` (`kore-syntax.k:44`) refuses a literal that writes a character outside printable ASCII as itself, so the text does not parse and has no run; t492's catch is `parse-cases.sh`'s `non-ascii-in-string`, run by the gate `kore-native-documents` | a reader total over string literals and a judge rule reporting `RawCharacterInLiteral`, refused by `kk:t492-raw-non-ascii-literal` (n33 comes back), with e1's raw-controls follow-up; one validity order naming t492 before t414 |

#### Open points of the slice

| entry | where kore.k answers it |
| --- | --- |
| `kk:t425-eq-owise-beside-another-priority` | never as `open` since KDEFAULTS: the decided default, least-candidate (`eqDecidedNum`); t410's form on an equation likewise takes t410's default since KD-T400 |
| `kk:t409-priority-not-numeral` | never as `open` on an equation since KDROWS3: the decided default unstated (rules `t409-unstated`, `t409-unstated-ends`), `KK-EQ-SILENT` where its classes end differently; as before on rules (`prepareAt`) |
| `kk:t214-eq-nonexec-owise` | never as `open` since KD-DECIDE4: the decided default, in-order (rule `t214-in-order`); its fork is gone |
| `kk:t03-applied-rule-blocks` | its fork, where no rule of the least matching number gives a value |
| `kk:t13-fn-no-equation` | never as `open`: since KD-DECIDE4 the decided default, rest (rule `t13-rest`), whose end is conditioned, `KK-EQ-SILENT`; `KK-EQ-OPEN-SET-PARTIAL` before |
| `kk:t397-functional-attribute-alone` | never as `open`: a named silence, `KK-EQ-OPEN-SET-PARTIAL` |
| `kk:t396-ctor-attribute-alone` | never as `open`: a named silence, `KK-EQ-OPEN-SET-PARTIAL` |
| `kk:t14-total-no-equation` | never: no open point; its shape ends with the unnamed application where nothing inspects it (`c25`), `KK-EQ-SILENT` where a match does (`c14`, `c26`, `c27`, `c28`) |

`kk:t13-fn-no-equation` was named at the point it is met and not forked on: under its reading closure-none the empty value would also meet t03's point, and under any-member the run goes on from an unnamed element, which at both programs where it is met the next step inspects, so the set was known only from below (controls `c13`, `c24`). Since KD-DECIDE4 the registry decides it, rest, and kore.k computes that default (rule `t13-rest`): the end is conditioned on the application's definedness and value, `KK-EQ-SILENT`.

The rewrite axioms' open points (t409, t411 on rules, `prepareAt`) answer `open` of one id where the order varies at the sort, as before the equation slice (t410's and t424's no longer: KD-PRIO, the decided defaults); they are not read by ends, and whether their set is exact is not shown here.

Every labelled production of `kore-syntax.k` is named by a sentence of `kore.k`, so `krust kcompile -w all --warnings-to-errors` passes with `kore-syntax.k` unchanged.
VariableShadowsToken is on: every variable at a sort above `KoreId` carries a written cast.

```sh
krust kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -w all --warnings-to-errors -o OUT
krust krun --definition OUT --sort KorePattern -c "DEF=$(cat TEXT.kore)" -c MODULE=MODULE-NAME start.kore
```

The negatives `../malformed/n20-*` to `n32-*` are native texts of this reader (`../README.md`, "Malformed programs").

### Hooks: H0, INT.add on two Int literals

kore.k section 9; `HOOK-PLAN.md` section 3 ("Family 1's first slice, H0") and section 4 (a) and (e). Before H0 every hooked symbol and every `\dv` in an object text answered `unsupported("KK-WAVE0-S2")`. H0 lifts that for one case and for nothing else.

**What kore.k decides.** In a rule's right side or in the start, an application `F(\dv{S1}(L1), \dv{S2}(L2))`, both arguments written as `\dv`, has a value where:
- **F is INT.add by its own attribute.** Its declaration (`hooked-symbol` or `symbol`) carries `hook{}("INT.add")`, and every hook attribute it carries says so (`hookIs`).
- **Its signature passes** `kk:t405-hook-attribute` [ruling.kore] (2)'s test (`intAddDecl`). It has no sort parameter and two arguments. Each argument sort and the result sort is a sort with no parameter whose declaration carries `hook{}("INT.Int")` (`intSort`). No sort or symbol name is read. The reader keeps each sort's attributes beside each symbol's, by name, in `<attrs>` (`sortAttrs`); a valid text gives no sort and symbol one name (`kk:t414-duplicate-declaration`).
- **No sentence of the text applies F**: no equation axiom, equality or unread sentence. Those are `kk:t193-hook-eq-user`'s and `kk:t341-hook-eq-owise`'s points, which H0 does not read.
- **Each argument decodes to a literal of Int.** `kstring` gives the text. A backslash, an escape no decoder here reads, answers `KK-WAVE0-S2-ADD-LIT`. The text must then be an optional `+` or `-` and one or more decimal digits (t405 reason (11)); any other text has no denotation K's text states and answers `KK-WAVE0-S2-ADD-LIT`, before any host call (`intLit`). Where a sentence of the text applies F, the answer is `KK-WAVE0-S2-ADD-EQ` whatever the literals (`intAddBy`). The value is the digits' `String2Int`, read only on digits as `digitsOnly` guards it, negated after `-`. So `"7"`, `"07"`, `"+7"` and `"+007"` are one value (t405 [ruling.kore] (3)).

The value is the sum (INT.add's prose, `domains.md:1238`), written back as `\dv{R}("<Int2String(I)>")`, with R the result sort of F's declaration (`intDv`). Int2String writes a sign only for a negative integer (`domains.md:1822-1823`), so each value has one spelling, and one value is one pattern in a configuration and in an end. The token is built by `koreString`, `hook(STRING.string2token)` at `KoreString`, from a quote, an optional `-`, digits and a quote, all in KoreString's lexical syntax. The value stays an object pattern: decode, apply and encode happen inside the one application (`intAdd`).

**Where.** The gate is `fnTerm`, which `allFormed` (right sides) and `groundChecked` (the start) read. The application is evaluated in `ev` only where `Stk` is empty, which is the start or a right side. `apply` pushes the application it evaluates before any equation of it is judged, so an equation's premise or right side never has an empty `Stk`.

**What still answered unsupported at H0.** Before H0b each of these answered `KK-WAVE0-S2`; since H0b each answers its construct's ticket ("Construct tickets: H0b", below). Since H1 a `\dv` of an Int or Bool sort, the other total INT and BOOL hooks, and INT.add at arguments not written as `\dv`, are read ("Hooks: H1", below), and the literal facts are in the matcher.
- At the gate:
  - a bare `\dv`, or a `\dv` anywhere but as an argument of H0's INT.add: `KK-WAVE0-S2-DV`;
  - a `\dv` in a left side: `KK-WAVE0-S2-DV-LHS`; a hooked symbol in a left side, INT.add included: `KK-WAVE0-S2-HOOK-LHS`;
  - INT.add at an argument not written as `\dv` (a variable, a nested application): `KK-WAVE0-S2-ADD-ARG`;
  - INT.add at a failing signature (`kk:t207-hook-result-sort`'s point; the answer any hooked symbol had): `KK-WAVE0-S2-ADD-SIG`;
  - every other hook (the other INT hooks, BOOL, KEQUAL (`==K`), STRING beyond `kstring`, and the collections), a hook string with an escape, and a hook attribute that holds no string: `KK-WAVE0-S2-HOOK`.
- `KK-EQ-S1`: a hooked symbol or `\dv` in an equation's premise or right side, INT.add included (`evApp`'s `otherKind`).
- A `\dv` value inspected by a match (a left side or an equation's argument pattern against it, two ends compared in a fork) is undecided, `KK-WAVE0-S2-DV-MATCH`. The literal facts in the matcher are slice H3's. H0's write-back makes two equal values one term, so where a verdict reads identity (`==K`, the seen set) they are one.

**Controls.**
- `c29-h0-int-add` steps `go` to `c(plus(\dv{SortN{}}("+007"), \dv{SortN{}}("35")))` and ends `done(SetItem(Lblc{}(\dv{SortN{}}("42"))))`. Its sort and symbol are named `SortN` and `Lblplus`, so only the attributes say Int and INT.add.
- `c30-h0-int-not-literal` writes `\dv{SortN{}}("7.0")` as the second argument and ends `unsupported("KK-WAVE0-S2-ADD-LIT")` (`KK-WAVE0-S2` before H0b).
- H0b's controls c31 to c35 reach section 9's rules no program reached before ("Construct tickets: H0b", below).

The mutations `int-value-signed-spelling` (a non-negative value written back with `+`) and `int-literal-plus-unread` (a `+` before the digits makes no literal) are killed by c29; `int-literal-minus-unread` (H0b: a `-` before the digits makes no literal) by c33.

### Construct tickets: H0b

k-rust-a8's decision 1 (ticket H0b): one whole ticket per construct. Until H0b every construct beyond H0 answered the one ticket `KK-WAVE0-S2`. Each now answers a ticket of its own, produced in one place, kore.k section 10 (`ticketFixpoint()` to `ticketUnbuilt()`). `KK-WAVE0-S2` is their family and no answer.
- **The table.** `TICKETS.toml`, beside kore.k, declares each ticket's family (`KK-WAVE0-S2`), its construct, the kore.k function that produces it and a line of prose. A ticket is a whole name, in expect.ts's ticket alphabet, compared by whole-value equality only. Nothing reads inside a name: whatever groups tickets (L2's worklist, the census) reads `family` from the table, never a prefix.
- **The tickets:** `KK-WAVE0-S2-FIXPOINT`, `-ASSOC`, `-STRING`, `-ALIAS`, `-CLAIM` (the reader); `-SORTVAR`, `-ATTR` (the rules at the start's sort; `-PRIO-PAIR` was one, retired by KD-T400, its row kept in `TICKETS.toml`); `-DV`, `-DV-LHS`, `-HOOK-LHS`, `-FN-LHS`, `-HOOK`, `-PARAM`, `-SIDE`, `-RHS-VAR`, `-NONGROUND` (the gate); `-ADD-ARG`, `-ADD-SIG`, `-ADD-LIT`, `-ADD-EQ` (H0's INT.add); `-DV-MATCH` (a match that reads a `\dv` value); and `-UNBUILT`, the answer of the cases no rule builds (two reasons of one rank in `worse`, an undecided match with no reason, the gate's walk finding nothing), kept so that each function stays total. Each row of `TICKETS.toml` says where it is answered. `KK-READER-RAW-LITERAL` is no ticket of this family: family `KK-READER`, a work ticket not built ("Interim tickets", above).
- **Where tickets meet.** Two tickets meet as commuting operands in the reader's `&&C`, the matcher's `worse`, the evaluation's `worseEv` and the gate's walk (`&&G`). Each keeps the lesser by String order, one of the two whatever their order, and the reader's `&&C` keeps any construct ticket before `KK-WAVE0-L2`. That order is the one place a ticket's spelling decides an answer: where two construct tickets meet, the name earlier in String order is answered.
- **The gate.** `allFormed` (the rules) and `fnTerm` at the start (`groundChecked`) still decide as one Bool each. On the false branch alone the walk `rulesGate` (a left side as `ctorTerm` reads it, a right side as `fnTerm`, the right side's variables) or `rhsGate` (the start) names the construct met. It reads the same forms the same way: where a symbol is read its arguments are walked, where it is not its construct is named, by its declaration and attributes in this order: hooked, then `function`, then sort parameters (`symGate`). INT.add by its attribute, not at two `\dv`, is `-ADD-SIG` at a failing signature and `-ADD-ARG` otherwise.
- **The short-circuit finding is fixed.** `intAddSym` holds its guarded lookup `{Sy[F]}:>SymDecl` as its first `andBool` operand, as `ctorSym` and `fnSym` do (kore.k:3066), so no backend can skip it. That fix let `check` see two more causes on the same path, in section 8's `signedInt` (kore.k:2882-2886): an `#if` whose skippable operand applied `String2Int`. The same kink-flow reports only the four `intAddSym` causes on H0's kore.k, so they were masked, not new. `signedInt` is now dispatched by rule (`signedIntOf`), the same tests as the `#if`'s, so it gives the same List on every string; only c21 reaches it, at its `-` branch.
- **c32's open value.** k-rust excluded c32's run as reading a value the definition leaves open (implementation-chosen). Two changes were made on the way to the empty text: `intLit` tests `""` before it applies `findString` at index 0, and dispatches the backslash test by rule (`escLit`); `unquote` gives `""` for a two-character literal without `substrString(S, 1, 1)`. c32 stayed excluded after the first and became comparable after the second, so the open value was read in `unquote`'s `substrString` at the literal `""`; whether `findString` at index 0 of `""` also reads one was not determined. Every other string gets the answer it had. Which open point that `substrString` is, was not determined either (kore.k's comments at :1036 and :3093 name a cause more firmly than this).
- **`priorityText` (Addendum 1).** It applied `findString` at index 0 of a possibly empty priority text, as `intLit` did. It now tests `""` first (`badNum`, the answer `""` had as no digits) and dispatches the backslash test by rule (`priorityEsc`), so every other text gets the answer it had. Control c36 reaches it. Rule ids: :1051 (the escape) keeps its meaning; :1052 is now the empty text, :1053 the digits, :1054 the dispatch and :1055 (a `requires` line before) the rest.
- **A ruled end kore.k does not reach yet (Addendum 1).** c31's expectation is the ruled finals; FLOW.toml's expectation waiver (`[[waiver]] check = "expectation"`, since kink's landing 6; a `[[spec.gap]]` before, whose `reason` named the citation and the ticket in prose) states what kore.k reaches in `reaches`, cites the ruling `kk:t405-hook-attribute` and names the ticket `KK-WAVE0-S2-ADD-LIT` in its `ticket` field (HOOK-PLAN 4 (a)). Against the baseline c31 is `waived`, counted towards no obligation and no kill.
- **Moved rule ids.** `rule:kore.k:100` (`ticketSlice2`'s rule) is gone; :101 (`ticketUnruled`) and every other rule keeps its line. :2883-2886 hold `signedInt`'s owise and `signedIntOf`'s rules (were the `#if`'s continuation lines). At :3092-3095 the backslash, the empty text and the step to `signedLit` keep their ids, and :3095, a `requires` line before, holds `intLit`'s dispatch to `escLit`. :3118, a blank line before, holds `intAddBy(false, ..)`'s rule (`-ADD-EQ`), so `intDv` stays at :3121. Section 10 starts at :3123.

| control | the text | end | reaches |
| --- | --- | --- | --- |
| `c31-h0b-int-escape` | go => c(plus("\x37", "35")) | {c(\dv("42"))}, ruled by kk:t405-hook-attribute reason (11) ("\x37" is the literal 7), with an expectation waiver in FLOW.toml whose `reaches` is what kore.k reaches, `unsupported("KK-WAVE0-S2-ADD-LIT")` (no decoder yet; HOOK-PLAN 4 (a); Addendum 1) | :3092, a backslash |
| `c32-h0b-int-empty` | go => c(plus("", "35")) | `unsupported("KK-WAVE0-S2-ADD-LIT")` ("" is no literal of Int, t405 reason (11)) | :3093, empty text |
| `c33-h0b-int-negative` | go => c(plus("-50", "8")) | {c(\dv("-42"))} (the sum, in Int2String's spelling) | :3097 and :3100, a `-` literal; the negative write-back on both backends |
| `c34-h0b-hook-no-name` | plus declared with `hook{}()` alone; go => c(plus("1", "35")) | `unsupported("KK-WAVE0-S2-HOOK")` (a hook attribute that holds no string names no hook, t405 [ruling.kore] (1)) | :3057, a hook attribute of another form |
| `c35-h0b-int-add-sort` | plus hooked INT.add at (L{N}, N) : N; go => c(plus(\dv{L{N}}("1"), "35")) | `unsupported("KK-WAVE0-S2-ADD-SIG")` (t405 (2)'s test fails: kk:t207-hook-result-sort's point) | :3065, a signature sort that is no plain sort application |
| `c36-h0b-priority-empty` | c1-t409-alone with `priority{}("")` | {b} (t409's form alone at its sort; t409 reason (4) names "") | :1052, `priorityText` at an empty text |

Section 9's rules still unreached, and why:
- :3049, a name absent from `<attrs>`: `<attrs>` holds every symbol and sort declared in `$MODULE`'s scope (`symAttrs`, `sortAttrs`), and `hookIs` is asked only of a declared symbol or of a sort of a declared signature. Only an alias has no entry, and the reader answers any alias sentence before the step (`KK-WAVE0-S2-ALIAS`).
- :3068, INT.add's test of a name absent from the symbols: `ev` and the gate ask it only of a symbol a valid pattern applies, which is declared (t417).
- :3109, an alias's result sort: as :3049, no alias reaches the step.
- :3115, `intAdd`'s other shapes: `intAdd` runs only where the gate admitted the application, which is INT.add at two `\dv` (`intAddTerm`), a declared symbol.
- :3118, `-ADD-EQ`: reachable (a text with an equation of INT.add), but no control holds one; not asked by the ticket.

### Hooks: H1, the total INT and BOOL hooks

kore.k sections 9 and 11; `HOOK-PLAN.md` section 4 (a), (b) and (e), slice H1. H1 widens H0's one hook to every total hook of INT and BOOL, and reads a `\dv` of an Int or Bool sort as a value.

**What kore.k decides.** In a rule's right side or in the start:
- **A `\dv{S}(L)`, S a sort with no parameter whose declaration carries `hook{}("INT.Int")` or `hook{}("BOOL.Bool")`** (`domainSort`, `dvRead`), is read. A literal of Int (an optional sign and decimal digits, `kk:t405-hook-attribute` reason (11)) is the integer it writes, and is written in its one spelling, Int2String's (`dvValue`): `\dv{N}("+007")` is `\dv{N}("7")`, which `kk:t405-hook-attribute` [ruling.kore] (3) makes one element. A literal of Bool is exactly `"true"` or `"false"` (reason (13)). Any other text has no denotation K's text states; the `\dv` is held as written, with no fact (HOOK-PLAN 4 (a)).
- **An application `F(P1, .., Pn)`, F declared with `hook{}("H")` for H one of the total INT and BOOL hooks**, has the hook's value where:
  - **F is H by its own attribute**, every hook attribute it carries saying so (`hookIs`, `hookOf`);
  - **its signature passes** `kk:t405-hook-attribute` [ruling.kore] (2)'s test against the table (`hookSig`, `h1Sym`): no sort parameter, and each argument and result sort of the domain K's text states H at. INT.not and INT.abs at (Int) : Int; INT.mul, add, sub, and, xor, or, min and max at (Int, Int) : Int; INT.le, lt, ge, gt, eq and ne at (Int, Int) : Bool; BOOL.not at (Bool) : Bool; BOOL.and, andThen, xor, or, orElse, implies, eq and ne at (Bool, Bool) : Bool (domains.md:1120-1129, 1248-1293, 1328-1333);
  - **no sentence of the text applies F** (`kk:t193-hook-eq-user`'s and `kk:t341-hook-eq-owise`'s points, not read);
  - **each argument's value is a literal of its domain.** The arguments are evaluated first, innermost (`kk:t10-fn-innermost`): a `\dv`, a variable bound by the left side, another hook's application, a function's value. An argument with no value leaves the application none.

  The value is the operation's, by domains.md's prose (`hookValue`): the sum, product and difference, min, max and absolute value, the six comparisons, the Bool connectives. `andThenBool` and `orElseBool` take `andBool`'s and `orBool`'s value where every argument has one, their short circuit being a remark on evaluation order (HOOK-PLAN 4 (b)). `~Int`, `&Int`, `xorInt` and `|Int` have their value at every Int, negatives included: `~Int X` is -X - 1, and the other three are bitwise over the width-free bits (`kk:t452-int-bitwise-twos-complement`, which settles HOOK-PLAN's G1, so no guard and no ticket is left at a negative argument). The value is written back at F's result sort (`encodeH`): an Int by `intDv` (H0's), a Bool as `\dv{R}("true")` or `\dv{R}("false")` (`boolDv`), each by `koreString`.
- **The literal facts** (`kk:t405-hook-attribute` [ruling.kore] (3)) enter where a value meets a comparison the step already makes: two values matched, as a variable met twice, two ends of a fork, two values of one application, a premise's `\equals` or `\in`. Two `\dv` of one sort that are one term match. Two literals of one value match, one element; of different values they are apart (`dvMatch`). Each literal is one element (`valuesIn`, `dvValuesWhy`).
- **Where.** As H0: the hooks are applied, and a `\dv` read as a value, only where `Stk` is empty, the start or a right side (`ev`, `evAppAt`, `evOther`).

**What still answers unsupported.**
- At the gate, the tickets of H0b ("Construct tickets: H0b") for every construct but those above. A `\dv` of another sort, or with sort parameters, is `KK-WAVE0-S2-DV`. A hook that is no H1 hook (KEQUAL, STRING, the collections, the partial INT hooks, INT.rand and INT.srand), and an INT or BOOL hook other than INT.add at a failing signature, are `KK-WAVE0-S2-HOOK`. INT.add at a failing signature stays `KK-WAVE0-S2-ADD-SIG` (`kk:t207-hook-result-sort`'s point; each keeps the answer it had).
- At the application, by the hook string read whole: INT.add keeps H0's tickets, and the other H1 hooks have three of their own (`TICKETS.toml`). A sentence applying F gives `KK-WAVE0-S2-ADD-EQ` or `-HOOK-EQ`; an argument whose value is no `\dv` (a constructor at a hooked sort, `kk:t103-ctor-hooked-sort`'s question, or an unnamed value) gives `-ADD-ARG` or `-HOOK-ARG`; a `\dv` with a backslash (no decoder yet) or no literal gives `-ADD-LIT` or `-HOOK-LIT`. The test for a sentence comes first, as in H0. `-ARG` comes before `-LIT`, each decided by whether some argument is so.
- Where a fact of a `\dv` is needed: a `\dv` that holds no literal answers the missing fact's answer, `KK-WAVE0-L3-UNSTATED` ("The step", Matching: one value unstated, `kk:t423-unstated-fact-conditional-end` (7)). A `\dv` with a backslash answers `KK-WAVE0-S2-DV`: it is a literal, and no decoder reads it yet.
- A `\dv` matched against an application (a left side, an equation's argument pattern) stays `KK-WAVE0-S2-DV-MATCH`. A `\dv` in a left side is H3's.
- `KK-EQ-S1`: a hook or a `\dv` in an equation's premise or right side.
- The partial INT hooks (H2), KEQUAL (H3) and the unsettled points (H4) are not read.

**Controls** (`controls/c39-*` to `c45-*`, each argued in its `end.toml`):

| control | the text | end |
| --- | --- | --- |
| `c39-h1-int-add-02` | go => c(plus("1", "02")), HOOK-PLAN 4 (e)'s smallest control | {c(\dv("3"))} |
| `c40-h1-int-le` | go => c(le("+3", "03")), INT.le at (N, N) : B | {c(\dv{B}("true"))} (two spellings of 3) |
| `c41-h1-bool-xor` | go => c(xor("true", neg("true"))), BOOL.xor over BOOL.not | {c(\dv{B}("true"))} (`true xorBool false`, by the prose alone) |
| `c42-h1-int-and` | go => c(band("12", "10")) | {c(\dv("8"))} (a bitwise hook at non-negative arguments) |
| `c43-h1-t452-negative` | go => c(bnot(-6), bnot(5), band(-6, 3), bxor(-6, -3), bor(12, -8), bnot(2^70)) | {c(5, -6, 2, 7, -4, -1180591620717411303425)} (`kk:t452-int-bitwise-twos-complement`'s points; no ticket) |
| `c44-h1-bool-not-literal` | go => c(\dv{B}("True")) | `unsupported("KK-WAVE0-L3-UNSTATED")` (no literal of Bool, t405 reason (13): the result's one value unstated) |
| `c45-h1-int-bare-literal` | go => c(\dv("+007")) | {c(\dv("7"))} (a bare literal in its one spelling) |

c39 is not H0's c29: c29 writes "+007" and "35", and HOOK-PLAN's control "1" and "02". c43 is the first live evidence for the bitwise hooks at negative operands on both backends, and at 2^70, where a 64-bit word would differ.

**Mutations** (premise `hooks`):
- `int-add-read-as-sub`: INT.add read as INT.sub; c39 and c29 kill it.
- `int-literal-leading-zero-unread`: "02" is no literal, an edit in the Int decoder; c39 kills it.
- `int-literal-kept-as-written`: a bare Int `\dv` kept in its written spelling; c45 kills it. It is HOOK-PLAN's third mutant, the canonical spelling dropped, at a value no hook wrote. H0's `int-value-signed-spelling` drops it at a hook's value.
- `bool-non-literal-read-false`: any Bool text but "true" is false; c44 kills it.
- `int-not-read-as-negation`: `~Int X` read as -X; c43 kills it.

**Moved rule ids.** Every rule before section 9 keeps its line. The in-place edits are :1531 (`valuesIn`'s other forms, to `dvValuesWhy`), :1587 (`match`'s other forms, to `dvMatch`), :2129 and :2130 (`fnTerm`: `hookTerm`, and the other forms to `dvTerm`), :2253 (`ev` at an application: `h1Sym`) and :2262 (`ev`'s other forms, to `evOther`). Section 9 keeps its span (:2985-:3122). :3031-:3057 and :3086-:3101 (`koreString`, `sortAttrs`, `hookIs`, the Int decoder) and :3119-:3121 (`intDv`) keep their rules. :3059-:3077 hold `domainSort`, `h1Sym`, `sigPasses` and `hookTerm`, in place of `intSort`, `intAddSym`, `intAddDecl` and `intAddTerm`. :3083 is `evAppAt`'s hook branch. :3103-:3118 hold `hookApp` and `hookBy`, in place of `intAdd` and `intAddBy`; `resultOf` stays at :3108-:3110. Section 10 keeps its lines. :3238 (`rhsGate` at a `\dv`) and :3242 (an H1 hook's arguments walked) are rewritten in place. :3250 (`-ADD-SIG`) and :3251 (`symGate`) keep their rules; :3249, `-ADD-ARG`'s rule at the gate, is a comment now. Section 11 is new, from :3266.

### Aliases: KK-ALIAS

kore.k section 15 (section 12 on the kk-alias branch; renumbered at its merge into integ, INTEG-F, after sections 12 to 14); k-rust-a8's ruling: "kore.k reads an alias application by its KORE meaning (the body with the parameters substituted), and an alias that no run reaches does not bear." Before it, every text holding an alias sentence answered `unsupported("KK-WAVE0-S2-ALIAS")` before the start or the rules were read, so every reference-kompiled case text did (K's prelude holds three alias sentences, each the identity on a set variable at a sort parameter, which no axiom applies).

**What kore.k decides.**
- **The meaning** is `kk:t224-all-path-alias` reason (2): an alias sentence defines the application by `:=` as its right side, whose free variables are the declared ones (`kore-syntax.md:270-271`, `310-314`), so an application denotes the right side with the arguments in place of the left side's variables; and `kk:t480-alias-sort-instance`: `g{S1, .., Sk}(phi1, .., phin)` denotes P at the instance where each sort parameter is Si, with each Xi replaced by phii. So the right side is taken at the declaration's instance where each sort parameter is Si (every sort it writes, its variables' and binders' sorts included, replaced at once, as `substSort` does for a declaration), and each free occurrence of a left-side variable is replaced by its argument. The arguments are never instantiated: a sort variable of the axiom stays free even where it has a parameter's name. Nested aliases are read the same way, innermost arguments first.
- **Where.** Every axiom of `$MODULE`'s scope, before the axioms are classified (`axiomsRead`, from `judge`), so an axiom written through an alias is classified by its meaning: `back{S}(b, a)`, with back's right side a rewrite, is a rule. And the start (`startExp`, before `stepFrom`), where it has no validity fault (one that has is answered by `sortChecked` as before, `KK-WAVE0-L2`). A text with no alias in scope is read exactly as before.
- **Validity is eager** (k-rust-a8's ruling, KK-ALIAS-2): a validity fault anywhere refuses the whole text, in validity order, whatever a run reads. An alias sentence adds nothing else to the verdict (`readSentence`), an application is checked as a symbol's (`declSort`), and an alias's right side counts for its validity alone, applied or not (`aliasBodiesCheck`: `kk:t417-undeclared-use`, `kk:t412-ill-sorted-application`, `kk:t419-alias-sentence`). Where a sort in the right side is not read (`\mu`, `\nu`, a string, sugar, at its head or inside), condition 4c is not decided and the text may be invalid: `unsupported("KK-VALIDITY-UNDECIDED-4C")`, which sorts before every `KK-WAVE0` ticket. Before KK-ALIAS-2 the construct's own ticket stood there, at the head only.
- **kore.k's expansion limits are lazy**: met only in the start and in the axioms a run reads. An axiom whose expansion stops has no known meaning, so it is shown unread only by what it writes: a written `\rewrites{S'}(..)`, S' with no sort variable, is a rule at S', no rule or competitor of a run from another sort (`kk:t02-step-successors` (2)); it is left out and its ticket does not bear (`lazyRead`, at the start's sort). The lazy class holds only axioms stopped by an expansion ticket (`KK-WAVE0-S2-ALIAS-CAPTURE`, `KK-WAVE0-S2-ALIAS` at a sugar head); an axiom stopped by a validity ticket (`KK-VALIDITY-UNDECIDED-4C`, decided in `checkModules` before any axiom is expanded) or by `KK-WAVE0-S2-ALIAS-REC` (`axiomRead` tests `recReached` before the lazy case) is never lazy, whatever its sort (k-rust-a8, KK-ALIAS-2). Any other stopped axiom bears: an alias at its head may make it a rule at the start's sort, and a stated axiom may be an equation or fact the run reads (an over-approximation: unsupported, never a wrong end).
- **Recursion bears wherever an axiom applies it.** A recursive alias is valid (`kk:t417-undeclared-use` (2)); what it denotes is `kk:t481-recursive-alias`'s open point. Under its reading undefined an axiom applying one leaves the module no theory, under least-fixpoint a theory, so the point parts every end wherever an axiom of `$MODULE`'s scope applies one, read or not; a recursive alias no axiom applies changes no axiom and does not bear. A stopped axiom's ticket may hide recursion, so it is decided from the right sides (`recReached`).
- **An applied alias bears.** An axiom the expansion changes has its constructs checked as the text's are (`constructsOf`), and the expanded start goes through `stepFrom`'s checks and the gate.

**What answers unsupported** (each that bears folded into the reader's verdict by `&&C`, the lesser ticket, so the answer does not depend on the order of axioms or arguments):

| ticket | where |
| --- | --- |
| `KK-VALIDITY-UNDECIDED-4C` | a sort not read in any alias's right side, in any module, applied or not |
| `KK-WAVE0-S2-ALIAS-REC` | an alias reached in its own expansion, in any axiom of `$MODULE`'s scope or the start: t481's point |
| `KK-WAVE0-S2-ALIAS-CAPTURE` | a binder of an applied alias's right side binds a name free in an argument (no renaming yet; the test is conservative, any binder of such a name); lazy |
| `KK-WAVE0-S2-ALIAS` | an alias at the head of `\left-assoc` or `\right-assoc`, sugar the expansion does not read; lazy |

An application with another number of sort parameters or arguments than its declaration is refused before the theory is read (`kk:t412-ill-sorted-application`), or at the start answers `KK-WAVE0-L2`; the expansion's own case for it is `KK-WAVE0-S2-UNBUILT`, which no valid text reaches.

**Controls** (`controls/c90-*` to `c96-*`, each argued in its `end.toml`, one strict `[[end]]` block each since INTEG-F ((b)), from which expect.ts writes `kore-k.toml`; c90 to c92 were c46 to c48 before KK-ALIAS-2, renumbered for ids taken on the integration branch):

| control | the text | end |
| --- | --- | --- |
| `c90-alias-unused` | a => b, beside the prelude's `weakExistsFinally{A}(@X:A) := @X:A`, applied nowhere | {b} (the alias does not bear) |
| `c91-alias-applied` | fwd{A}(X, Y) := X => Y; back{B}(X, Y) := fwd{B}(Y, X); id{A}(@X) := @X; the axiom back{S}(b, a); the start id{S}(a) | {b} (the axiom is a => b at S; arguments swapped give {a}, an uninstantiated sort a sort-variable rule, no expansion a final a) |
| `c92-alias-recursive` | loop{}(X) := loop{}(X); a => loop(b) | `unsupported("KK-WAVE0-S2-ALIAS-REC")` |
| `c93-alias-capture-unread` | a => b at S; cap{}(X) := \exists Y. X at T; c => cap(Y) at T; the start a | {b} (the capturing rule is at another sort: not read) |
| `c94-alias-capture-read` | c93's text; the start c | `unsupported("KK-WAVE0-S2-ALIAS-CAPTURE")` |
| `c95-alias-validity-undecided` | a => b, beside fix{}(X) := \mu @Z. X, applied nowhere | `unsupported("KK-VALIDITY-UNDECIDED-4C")` |
| `c96-alias-recursive-unread` | a => b at S; loop{}(X) := loop{}(X) at T; c => loop(d) at T; the start a | `unsupported("KK-WAVE0-S2-ALIAS-REC")` (a REC-stopped axiom is never lazy; the ruled strict end is open on t481) |

**Moved rule ids** (as on the kk-alias branch, before its merge into integ, where the section follows sections 12 to 14 and is numbered 15; the line numbers below are that branch's). Every line keeps its number up to section 12, which is new, after section 11. Rewritten in place: :551 (`readSentence` of an alias, no ticket), :605 (`checkModuleSig`; MUTATIONS.toml's `declaration-scope-unchecked` and `alias-unchecked` re-anchored on it in KK-ALIAS-2), :615-616 (comment), :766 (`declSort` of an alias, no ticket), :883 and :887 (`read` and `judge`, the alias definitions carried). Section 9's arguments that no alias reaches the step (:3049, :3109) still hold: no application survives the expansion, and an alias sentence is never asked for its attributes or result sort.

### Evidence: the census of kompiled texts

`evidence/validity-census/` holds three TypeScript scripts over the napi binding (`bun SCRIPT BINDING DIR`, `DIR/*/definition.kore`). They read only the binding's KORE definition JSON, never KORE text:
- `census-definition.ts`: definition conditions 3, 5, 6a and 6b;
- `census-scope.ts`: 2b and pattern 3, each use against its module's transitive scope;
- `census-sentences.ts`: 1a, 1b, 2a, 4a to 4d, and pattern conditions 2 and 5.

`corpus-*.json` is their output on the 193 cached kompiled texts of K 7.1.337 (`/artifacts/kk-kompiled/k-7.1.337-4a46d1231473/`). Every count is 0: no kompile output breaks a condition (772 imports, 61790 declared sort names, 110246 symbol applications, 405049 sort occurrences, 25946 binders, 579 alias sentences, 79731 sentences).
`controls/` holds hand texts with one fault of each kind, and `controls-*.json` shows each counter at 1 (the alias left side's number, which the controls do not exercise, aside).

## The kink flow (L5)

- `FLOW.toml`: kore.k as the specification (KORE-NATIVE over KORE-NATIVE-SYNTAX), corpus root `..`. Its programs are the case documents `../texts/*/kore-k.toml`, `../malformed/*/kore-k.toml` and `controls/*/kore-k.toml` (written `native/controls/*/kore-k.toml`, relative to the corpus root; "Controls", below). Declared ends: `answerFinished` (done, open, nomodel), `answerRefused` (refused) and `answerUnsupported` (unsupported), the two refused ends each with reason `answerReason`, kore.k's functions of the answer cell ("The interface", (e); before L0-K9 `answerRefused` held both refusals). Projections `answer` (the answer cell) and `kore-text` (acceptance).
- `MUTATIONS.toml`: L3's priority and step readings, one mutation per validity entry, t413's `inj-subsort-required` and `equals-axiom-refused`, t424's two readings each taken as the ruling (`owise-pair-has-attribute-number`, `owise-pair-has-200`; since KD-PRIO `t424-priority-attribute-taken` and `t424-priority-owise-taken`, each the other pick on one side of 200), `owise-200-not-a-candidate-beside-two` (owise beside two or more numbers adds no 200, against t424 reason (6)), and `opens-wherever-the-form-stands` (t409's, t410's and t424's narrowed open predicates replaced by "the form stands at the sort"; since KD-PRIO t409's alone), each with the ruling it breaks: 24 mutations before KORE-K-EQUATIONS. Slice 1 of the equations adds 16 (premises `equations` and `ends`): the restriction ignored (`eq-restriction-ignored`), owise last whatever the number (`eq-owise-last`), the larger number first (`eq-larger-number-first`), the owise premise dropped (`eq-owise-premise-dropped`), t425's two readings each taken as the ruling (`eq-priority-attribute-taken`, `eq-priority-owise-taken`), open wherever a parameter forks whatever the ends (`open-wherever-a-parameter-forks`), a false ensures unblocking the larger siblings (`eq-false-ensures-unblocks`), closure-none taken (`eq-closure-none-taken`), simplification read as an equation (`eq-simplification-read`), non-executable in order (`eq-nonexec-in-order`), an undefined premise taken as holding (`eq-undefined-premise-holds`), the start not evaluated (`start-not-evaluated`), applied-blocks taken (`t03-applied-blocks-taken`), a self-application read as a cycle (`eq-self-application-is-cycle`) and an equality that is no equation axiom not read (`eq-equality-not-read`): 40 mutations. `equals-axiom-refused`'s text is restated, and the t424 and t410 mutations on `numOfMarks` now reach equations too. KK-EQ-SILENT slice 2a adds 4 (premises `silent` and `commute`): an unnamed value read as apart where a match inspects it, so the symbolic end is taken where the value is inspected (`unnamed-value-uninspected`); the one-value check dropped, so an application with no one-value fact is kept as an unnamed value (`unnamed-value-without-one-value-fact`); the first of two tickets kept in the matcher's facts (`match-keeps-first-ticket`, `worse`'s order dependence before the fix) and in commuting operands (`and-keeps-first-ticket`, on `worseEv`): 44 mutations. `eq-closure-none-taken`'s anchor is restated for `uncoveredBy`'s new arguments. H0 adds 2 (premise `hooks`): a non-negative Int value written back with a `+` (`int-value-signed-spelling`), and a `+` before an Int literal's digits read as no literal (`int-literal-plus-unread`). That makes 46 mutations. H0b adds 1 (premise `hooks`): a `-` before an Int literal's digits read as no literal (`int-literal-minus-unread`, killed by c33), 47 mutations; and `equals-axiom-refused`'s mutant answers `KK-WAVE0-S2-SIDE` in place of the retired `KK-WAVE0-S2`. H1 adds 5 (premise `hooks`, "Hooks: H1"): `int-add-read-as-sub`, `int-literal-leading-zero-unread`, `int-literal-kept-as-written`, `bool-non-literal-read-false` and `int-not-read-as-negation`, 52 mutations.
- `tools/expect.ts`: KC-3. `bun tools/expect.ts --binding <k-rust-napi dist/index.js> --definition <krust kcompile of kore.k> [--check]` (or `/usr/bin/node`). It writes each case document from the end its program states: an entry's `[ruling.kore].end`, a malformed program's hand-written `end.toml` (its module and end, from `../README.md`'s row), or a control's `end.toml` (its module, end and argument; the named rule `CONTROLS_ARGUE_THEIR_END`, which carries the argument into the document's comment). An end is written `{ cells = { answer = "<content>" } }`: the answer cell's content, every other cell left out. The content term is built by the binding (`kastApply`, `kastToken`), a final pattern is read at `KorePattern` by kore.k's own grammar, the term is printed by `printKast`, and the text is checked to read back as the term (`parseKast`). `--check` writes nothing and compares byte for byte.
  - One named rule leaves a program unwritten, `CONDITIONED_END_WAITS`: a `finals` end whose patterns include one that is no term (an application of symbols to terms, a variable or a domain value), judged on the typed KORE JSON of the binding's `parseKore`. Such a pattern carries a condition (`../SCHEMA.md` 2.3, "The patterns"), whose normal form is not ruled yet, and every executor answers `unsupported` where one is due. The program is named on stdout as `waiting`, and `--check` names a `kore-k.toml` beside it as `unwritten`. Today this is `kk:t423-unstated-fact-conditional-end` alone.
  - Outside `CONDITIONED_END_WAITS`, an entry whose end kore.k does not reach yet is written as any other, its document stating the entry's end. `FLOW.toml` states what kore.k reaches there in the program's expectation waiver, `[[waiver]] check = "expectation"` (kink-flow's README, "Waived expectations"): its `reaches`, the ruling it cites by full id (`cites`, under `[citations] form = "kk"`), a reason, and the work that closes it (`ticket`). Against the baseline such a program is `waived`, and it counts towards no kill and no obligation. A control whose end is ruled takes the same form: today the one waiver is c31-h0b-int-escape's (H0b Addendum 1), citing `kk:t405-hook-attribute` with the ticket `KK-WAVE0-S2-ADD-LIT`. No entry has one. The two there were, t425 and t426, closed with KORE-K-EQUATIONS slice 1 ("Equations", above):
    - `kk:t425-eq-owise-beside-another-priority` ends `open(SetItem("kk:t425-eq-owise-beside-another-priority"))`: its two candidates give {b} and {c}, apart by the text's :15;
    - `kk:t426-eq-owise-beside-numbered-sibling` ends `done(SetItem(Lblc{}()))`: by number, the written premise kept (`kk:t426-eq-owise-beside-numbered-sibling` (6)), the owise equation (200) holds before its sibling of 250.

    `kk:t12-eq-priority-owise` is no program: its text is K, and its `[ruling.kore]` states no end.
  - An `open` end is one id or a list of ids, a set (`../SCHEMA.md` 2.3); expect.ts writes either as `open(S)`, `S` the ground K Set of the ids, each once, in code-unit order, built through the binding. A `nomodel` end is written `nomodel("kk:<id>")`.
  - Each run prints the count: `N documents, D differ, W waiting`.
- `tools/premises.ts` (k-rust-a8's ruling, 2026-11-27): the premise check of `MUTATIONS.toml`. `bun tools/premises.ts [--premises FILE] [--mutations FILE]` (or `/usr/bin/node`); FILE defaults to `PREMISES.toml` and `MUTATIONS.toml` beside FLOW.toml. Until it, no tool checked the native premises: the encoded flow's `../tools/test_mutations.py` checked that flow's own tags, and was deleted with kink's landing 7a.
  - **The data.** `PREMISES.toml` holds `premises`, the declared list (12, in `MUTATIONS.toml`'s header order: validity, t413, numbers, final, t409, t410, t424, equations, ends, silent, commute, hooks); `[exempt]`, each premise no mutation breaks with the reason it is exempt (none: every premise is broken, t409 by `opens-wherever-the-form-stands` alone); and `[mutations]`, each mutation's id and the premises it breaks. The fields sit in a side file because kink-flow's reader of `MUTATIONS.toml` admits no key but its own (kink-flow `src/mutation.rs:385` at the top level, `:742-746` per mutation, `known_keys` at `:596-604`). Each `[premise: ..]` tag at the end of a `misunderstanding` was migrated into `[mutations]` by hand, and the tags were stripped at H1's re-record (k-rust-a8's ruling, 2026-11-27): `PREMISES.toml` alone carries the premises.
  - **The checks.** (i) the premises are a declared list, each a non-empty name, none twice; (ii) every mutation names only listed premises, at least one, none twice, and the side file and `MUTATIONS.toml` name the same mutations (each `[[mutation]]` `id` has an entry, and each entry names one); (iii) every premise is broken by some mutation or exempted with a reason, and an exemption names a listed premise no mutation breaks. Names are compared by whole-value equality. It reads TOML fields only, through `python3 -I` tomllib as expect.ts does: never a comment or a description string, never K or KORE, and it needs no binding.
  - Exit 0 when every check holds, 1 on a violation (each named on stdout), 2 on a usage error or a file it cannot read. Today: `12 premises, 52 mutations, 0 exempt, 0 violations` under bun and node. With `t409` dropped from `opens-wherever-the-form-stands`, its one breaker, both report t409 unbroken and exit 1.
- The gate `kore-native-documents` (`scripts/gates.toml`) runs both: `check-documents.sh` here builds krust and a debug binding, kcompiles kore.k, and runs `expect.ts --check` under bun and node, `premises.ts` under bun, n3's and n1's `--check`, and `parse-cases.sh`, failing if any fails.
- `[spec] assume_joined`: none. Until KK-POSTL6 it held the 12 critical-pair findings of kore.k's Set folds (`leastOf`/`leastFrom`, `setVarIn`, `oneWayAll`, `valuesWhy`), unproved assumptions every verdict rested on. They are **retired by `a53b4b74a`**, the restatement route: no rule of kore.k matches a Set pattern, and `coverage` reports no finding.
  - A number's least and largest candidate are Ints, a span (`span(Lo, Hi)`, `noSpan`) carried beside the Set of numbers as the attribute List is read (`priorityText`, `addNum`'s `joinSpan`, `numOfMarks`); `leastOf`, `mostOf` and `overlaps` read the span, and the Set serves `size`, `|Set` and `==K` only.
  - `freeSetVar` finds a free set variable by walking a rule's two sides as `freeVars` does, carrying the names bound above.
  - `oneWayIn` and `valuesIn` take `worse` over a walk of a pattern's applications, the symbols `symsOf` collected. The Whys it folds there are only `oneWayWhy`'s or only `oneValueWhy`'s, and in each range every rank holds one Why, so it is the maximum, as it was over the Set. Since KK-EQ-SILENT `worse` commutes on every Why (two tickets give the lesser; before, it kept its first argument on a tie of rank, which no fold here met).
  - Each restated function gives the old answer on every input; the argument is in kore.k beside each, naming the rules it replaces. The old folds were confluent everywhere (a minimum, a disjunction, a maximum over one range), so no program's answer changed.

`kink.lock` records the verdicts (re-recorded for H1: see "H1's re-record" below, whose numbers supersede the paragraph's rest; before it for NOC's controls c37 and c38: see "NOC's re-record" below; before it at kink's landing 6, kink-flow of that landing with L6-KRS's commits: see "Landing 6's re-record" below; before it H0b's Addendum 1, kink-flow of main `4c66e2aec3` with the lane's commits; before that H0b, kink-flow of main `b4550bc5c0`; H0, kink-flow of main `c4994cf6f`; L0-K9, kink-flow of main `08525bab09`, whose `[run]` and `[coverage]` came out unchanged; KK-EQ-SILENT slice 2a, kink-flow of main `3a10e7eda`; KORE-K-EQUATIONS slice 1 and its fix round, main `0b8df7989`; main `24cf90fa4`, C6-OWISE-200-CONTROL, and `8e19cfb8f`, SPEC-GAP-MIGRATION). The flow has 73 programs: the 41 before the equations and the controls c7 to c38. 72 meet their expectation and one, c31, is waived by its expectation waiver (its expectation the ruled finals, what kore.k reaches `unsupported("KK-WAVE0-S2-ADD-LIT")`). By kore.k's answer, 34 end at `answerFinished`, 27 at `answerRefused` and 12 at `answerUnsupported`. t423 waits under `CONDITIONED_END_WAITS` (expect.ts) and is no program. `coverage` at depth 1 covers 1289 of 1921 obligations (syntax 134 of 143, rules 765 of 1139, requirements 390 of 639; before Addendum 1 1289 of 1923, before H0b 1243 of 1836, before H0 1175 of 1756, before KK-EQ-SILENT 1133 of 1747, before the equation slice 619 of 1016), finds no critical pair, and no flip is derived for a K flow. `run` kills all 47 mutations under `answer`. Under `kore-text` the mutations that keep a program's class (refused for unsupported, done or open or nomodel finished) survive or are unknown, as acceptance alone cannot tell them apart (27 killed, 18 survived, 2 unknown). KK-EQ-SILENT's `unnamed-value-uninspected` is killed there, c14 moving from refused to finished under it, and its three ticket-only mutations survive. Since H0, `priority-leading-zero-unread` is killed there too, by c29: its `digitsOnly` reads `"007"` as no digits, so `"+007"` is no literal and c29 refuses.

**H1's re-record** (kore.k sha256 `879e9e29…`, reference build key `53a8db6e…`; kink-flow of main `033e52fe6c` with the lane's commits). The flow has 80 programs, c39 to c45 added: 79 meet their expectation and c31 is waived as before. By kore.k's answer 40 end at `answerFinished`, 27 at `answerRefused` and 13 at `answerUnsupported` (c44 joins the twelve).
- **`[run]`:** the five H1 mutations were added, all killed under `answer`, with recorded killers c29 (`int-add-read-as-sub`), c39 (`int-literal-leading-zero-unread`), c45 (`int-literal-kept-as-written`), c44 (`bool-non-literal-read-false`) and c43 (`int-not-read-as-negation`, its one killer). Under `kore-text` the leading-zero and Bool mutations are killed, the other three survive. 52 mutations: 52 killed under `answer`; 29 killed, 21 survived and 2 unknown under `kore-text`. No other row moved, no recorded killer changed, and the tag strip (item 4 of the ticket) moved no line of the lock, which holds no `misunderstanding`.
- **`[coverage]`:** 1373 of 2083 obligations covered (syntax 143 of 155, rules 820 of 1256, requirements 410 of 672), 80 of 80 comparable, no mismatch. Only the lines H1 touched moved, with one exception: :1870 (`stepped` at a missing one-value fact) is closed, reached by c44. Closed are :2262, :3068, :3109, :3115 and :3249, rewritten. Newly open are :3069, :3111 and :3116 (section 9's rewritten rules) and section 11's rows that no control reaches: the table rows of the hooks no control applies, and the tickets' other branches.
- **`[compare]`:** every row's `identity_sha256` (`ccde8222…` to `1cc629f1…`), and the fourteen rows of c39 to c45 added, all `equal`. 160 of 160 `equal`, 80 of 80 agreeing in each view; no other field of any row moved. The reference leg ends c43 at t452's values too, so the Haskell backend's bitwise hooks agree at negative operands and at 2^70. 80 kruns: wall 779 to 2058 ms, scope peak 995 to 1190 MiB, every `oom_kill` 0; the whole compare took 125 s. The 73 records of `ccde8222…` were deleted by hand, and 80 records of the new identity were written.
- The `--locked` rechecks on fresh caches (compare, coverage, run) left `kink.lock` unchanged; `expect.ts --check` under bun and node: 80 documents, 0 differ, 1 waiting; `check --mutations` on a fresh cache admits the spec, with no exclusion and no short-circuit finding, and finds all 52 mutations well formed.

**NOC's re-record** (kore.k, the adapter and the pin unchanged, so the identity stays `ccde8222…`; kink-flow of main `d37aefc429`).
- **`[run]`:** no row moved; 47 mutations, 47 killed under `answer`, 27 under `kore-text`, and no recorded killer changed. In `run --full`'s matrix (each row's `killed_by`, which the run document gives per row, not per projection) c37 also kills `equals-axiom-refused`, `rule-priority-ignored`, `final-stutters`, `owise-pair-has-attribute-number`, `owise-pair-has-200`, `eq-restriction-ignored`, `eq-priority-attribute-taken` and `eq-priority-owise-taken`; c38 also kills `equals-axiom-refused`, `rule-priority-ignored`, `owise-pair-has-attribute-number` and `owise-pair-has-200`.
- **`[coverage]`:** unchanged; 1289 of 1921 obligations covered, the open ids those of before (rules 374, requirements 249, syntax 9). c37 and c38 hold their expectations.
- **`[compare]`:** the four rows of c37 and c38 added, all `equal`; 146 rows, 73 of 73 agreeing in each view. `compare --lock` ran the two new programs' kruns only (wall 1921 and 965 ms, scope peak 1205 and 1007 MiB, `oom_kill` 0) and wrote their two records; no other record changed.
- The `--locked` rechecks on a fresh cache (compare, coverage, run) left `kink.lock` unchanged; `expect.ts --check` under bun and node: 73 documents, 0 differ, 1 waiting.

**Landing 6's re-record** (L6-KRS; kore.k, the adapter and the pin unchanged, so the identity stays `ccde8222…`).
- **`[run]`:** no row moved; 47 mutations, 47 killed under `answer`, 27 under `kore-text`.
- **`[coverage]`:** `argued` is now `waived` (the flow has no obligation waiver); the open ids are those of before, rules 374, requirements 249, syntax 9.
- **`[compare]`:** the header names no `protocols`; no row moved, 142 of 142 `equal`. Every answer was read from its committed record and every row's `request_sha256` is as before, so the records key under requests that name no program, and no record was orphaned.
- **c31** is `waived` by its expectation waiver, whose `reaches` holds.
- The `--locked` rechecks on a fresh cache (compare, coverage, run) left `kink.lock` unchanged; `check --mutations` on a fresh cache admits the spec, with no exclusion and no short-circuit finding, and finds all 47 mutations well formed.

**H0b Addendum 1's re-record** (kore.k sha256 `70a70249…`, reference build key `dc17e60f…`).
- **`[run]`:** no row moved; 47 mutations, 47 killed under `answer`, 27 under `kore-text`. c31, waived, counts towards no kill.
- **`[coverage]`:** :3092 (the backslash) is open again: its one program, c31, is waived and counts towards no obligation. `priorityText`'s rewritten rules are covered (c36 reaches the empty text). Rules 765 of 1139, requirements 390 of 639.
- **`[compare]`:** every row's `identity_sha256` (`443fc282…` to `ccde8222…`); c36's two rows added. 142 of 142 `equal`. c31's two rows did not move: both legs answer `unsupported("KK-WAVE0-S2-ADD-LIT")`, what its gap states.
- **`check --mutations`** on a fresh cache: the spec is admitted, no exclusion, 47 mutations well formed, and no `spec.short_circuit` finding. The `--locked` rechecks on fresh caches (compare, coverage, run) left `kink.lock` unchanged.

**H0b's re-record** (kore.k sha256 `67a6d946…`, reference build key `62c99a87…`).
- **`[run]`:** `int-literal-minus-unread` was added, killed by c33 under `answer` and `kore-text`; the projections count 47 killed under `answer` and 27 under `kore-text`. No other row moved: `equals-axiom-refused`, whose mutant now answers `KK-WAVE0-S2-SIDE`, keeps its killer.
- **`[coverage]`:** closed rules :669 (`substSorts` at a sort with arguments; by its form, c35's `L{N}`), :1036 (`unquote` at `""`, c32), :1363, :3057, :3065, :3092, :3093, :3097 and :3100 (section 9's lines through c31 to c35, the gate's ticket branch through c34 and c35). Newly open: section 10's walk and ticket branches no program reaches, `signedInt`'s owise and `+` branches (:2883, :2885, :2886), `-ADD-EQ` (:3118), and the rewritten conditions of `&&C` (:220, :222).
- **`[compare]`:** every row's `identity_sha256` (`08223923…` to `443fc282…`); c30's two rows now refuse with reason `KK-WAVE0-S2-ADD-LIT`; the ten rows of c31 to c35 added. 140 of 140 `equal`.
- **`check --mutations`** on a fresh cache: the spec is admitted, no exclusion, 47 mutations well formed, and no `spec.short_circuit` finding.

**H0's re-record.**
- **`[run]`:** the two H0 mutations were added, both killed by c29 under `answer`. Under `kore-text`, `int-literal-plus-unread` is killed and `int-value-signed-spelling` survives. `priority-leading-zero-unread`'s `kore-text` projection moved from survived to killed (above); its verdict and its `answer` killer (t420) are unchanged. No other row moved.
- **`[coverage]`:** obligations that were open before only closed: the syntax `kore'Dv` and `argStop`, ten rules and one requirement. Every newly open obligation is in section 9.
- **`[compare]`:** see "Verdicts" below.
- **`check --mutations`** exits 0. The spec is admitted, no program or mutation run is excluded, and all 46 mutations are well formed. It also reports a short-circuit finding (`spec.short_circuit`, four causes), all of them H0's:
  - Each cause ends at `{Sy[F]}:>SymDecl`, the second operand of the `andBool` in `intAddSym` (kore.k:3066-3067). A backend may skip that operand.
  - The rule's `requires F in_keys(Sy)` makes the lookup defined wherever the rule applies, so no answer depends on it, and the two backends agree on every program.
  - The likely fix is to swap the two operands, as `ctorSym` and `fnSym` hold their lookup first. That changes kore.k, so it waits for the next re-record. (H0b made it: "Construct tickets: H0b".)
- **Not reached by any program** at H0 (section 9's open rules; H0b's controls reach :3057, :3065, :3092, :3093, :3097 and :3100):
  - a hook name absent from `<attrs>` (:3049) or from the symbols (:3068);
  - a hook attribute of another form (:3057), and a signature sort that is no plain sort application (:3065);
  - a backslash (:3092) and an empty text (:3093);
  - a `-` literal and a negative sum (:3097, :3100). So the negative write-back has not run on either backend;
  - an alias's result sort (:3109) and `intAdd`'s other shapes (:3115).

`kink.lock`'s `[compare]` section is the reference leg's ("The reference leg", below). The cache `.kink-flow/` is not committed.

```sh
kink-flow check FLOW.toml --mutations MUTATIONS.toml
kink-flow coverage FLOW.toml --lock kink.lock [--locked]
kink-flow run FLOW.toml MUTATIONS.toml --full --lock kink.lock    # or --lock kink.lock --locked
```

### Controls

`controls/` holds hand-written KORE programs that are no catalogue entries (KK-POSTL6, F3; C6-OWISE-200-CONTROL). c1 to c5 each hold one rewrite axiom of t409's, t410's or t424's form where the form does not bear: alone at its sort, or beside numbers outside its interval only. Without them no program reached the branches where the narrowed open points step, and `opens-wherever-the-form-stands` survived. c6 holds t424 (6)'s form where it bears only because owise's 200 is a candidate: beside a number in (60, 200]. Since KD-PRIO the strict run takes the decided defaults where t410's or t424's point bears (c6, c38, and c120 and c121 below).

Each directory holds `<name>.kore` (one module, valid by the binding's `validity()`), `start.kore` (`Lbla{}()`) and `end.toml`. `end.toml` gives the module and the end, and its `argument` derives the end by hand from the entries' "Where it bears" and `kk:t02-step-successors`'s conventions, citing each entry by full id, never from what kore.k answers. expect.ts carries the argument into `kore-k.toml`'s comment.

| control | the axiom r, beside | end |
| --- | --- | --- |
| `c1-t409-alone` | `priority{}("-1")`, alone | {b} (`kk:t409-priority-not-numeral`: alone, its guard is \bottom under every candidate) |
| `c2-t410-alone` | `priority{}("40")`, `priority{}("60")`, alone | {b} (`kk:t410-two-priority-attributes`: alone, every sentence keeps its form) |
| `c3-t410-outside` | the same, beside a => c of 61 | {b} (t410: 61 lies outside [40, 60]; r is tried first under both readings) |
| `c4-t424-alone` | `owise{}()`, `priority{}("40")`, alone | {b} (`kk:t424-rewrite-owise-beside-another-priority`: alone, every sentence keeps its form) |
| `c5-t424-6-outside` | `owise{}()`, `priority{}("40")`, `priority{}("60")`, beside a => c of 30 | {c} (t424 reason (6): t410's point over [40, 200]; 30 lies outside it, and a => c is tried first) |
| `c6-t424-6-inside` | `owise{}()`, `priority{}("40")`, `priority{}("60")`, beside a => c of 100 | {b} (t424 [ruling.kore] and reason (6) route two or more numbers beside owise to t410's point, with 200 a candidate: over [40, 200], 100 lies inside it; 40 and 60 give {b}, 200 gives {c}; the strict ruling is `open` of `kk:t410-two-priority-attributes`, and since KD-PRIO the run takes t410's default priority-smaller, 40) |

c7 to c24 (KORE-K-EQUATIONS) hold equation axioms of a function symbol f; most run `d => f(a)` from d. c25 to c28 (KK-EQ-SILENT) hold t14's shape, an uncovered application with a one-value fact: not inspected (c25), inspected by a match beside a missing apart fact written first (c26), and inspected by a premise's conjunct beside `KK-EQ-TOTAL-ATTR`, in the two orders (c27, c28). Each `end.toml` argues its end from the entries.

| control | the text | end |
| --- | --- | --- |
| `c7-t425-disjoint` | e (owise, 40) f(a) = b; e' (50) f(b) = c | {b} (t425's form beside a number in its interval, the premises disjoint: both candidates give {b}) |
| `c8-t425-ends-agree` | t425's text with b => e, c => e | {e} (the values at f(a) differ, the ends agree: no open) |
| `c9-t425-two-priorities` | e (40, 60) f(a) = b; e' (50) f(a) = c | {b} (t410's form on an equation; `open` of t425 before KDEFAULTS, now t410's decided default priority-smaller, e of 40, by eqDecidedNum's rule `t410-priority-default-equation`, KD-T400; kills `t410-equation-priority-larger-taken`) |
| `c10-t211-owise-premise` | e (250) f(a) = b; e' (owise) f(X0) = c under the kompiled owise premise | {b} (the written premise kept: t211's KORE shape) |
| `c11-t210-tie-agrees` | two owise equations, both b at a | {b} (an agreeing tie, `kk:t210-eq-several-owise`) |
| `c12-t03-false-ensures` | e (50) f(a) = b ensures a = b; e' (owise) f(X0) = c | `open` of `kk:t03-applied-rule-blocks` ({} or {d}) |
| `c13-t13-uncovered` | e f(a) = b; d => f(c) | `unsupported("KK-EQ-SILENT")`, t13's decided default rest, a conditioned end (`KK-EQ-OPEN-SET-PARTIAL` before KD-DECIDE4); kills `t13-closure-none-taken` ({}) and `t13-any-member-taken` (`KK-WAVE0-L3-UNSTATED`) |
| `c14-t14-silent` | c13 with f's one-value fact | `unsupported("KK-EQ-SILENT")`, the interim (f(c)'s unnamed element inspected: d's left side matched against it) |
| `c15-simplification-claim` | e f(a) = b; s f(a) = c with `simplification{}()` | {b} (a claim, no sentence) |
| `c16-t214-nonexec` | n (non-executable, 50) f(a) = b; e (owise) f(X0) = c | {b} (t214's decided default in-order; `open` of `kk:t214-eq-nonexec-owise` before KD-DECIDE4, {b} or no model); kills `t214-outside-order-taken` (`KK-EQ-NO-MODEL`) |
| `c17-t07-start-empty` | e f(a) = \bottom; start f(a) | {} (`kk:t07-undefined-initial-term`) |
| `c18-undefined-premise` | g(a) = \bottom; e (50) f(X0) = b where g(X0) = a; e' (owise) f(X0) = c | {c} (`kk:c14-fn-undef-requires`'s analogue) |
| `c19-two-open-points` | e1 (owise, 40) f(a) = b; e2 (50) f(a) = c ensures a = b | {b} (the strict ruling is `open` of t03 and t425, one reading constant, the other varying; under KDEFAULTS t425's least-candidate gives e1 40, f(a) = b, and t03's point is not met) |
| `c20-ends-undecided` | t425's text with no apart fact for b and c | {b} (`unsupported("KK-EQ-ENDS-UNDECIDED")`, the interim, before KDEFAULTS; t425's least-candidate now makes no fork, so no two ends are compared) |
| `c21-t409-equation` | e (`priority{}("-1")`) f(a) = b; e' (50) f(a) = c | `open` of `kk:t409-priority-not-numeral` |
| `c22-bare-equals-conflict` | e f(a) = b; bare `\equals(f(a), c)` | `nomodel("kk:t12-eq-priority-owise")` |
| `c23-bare-equals-value` | e f(b) = b; bare `\equals(c, f(a))` | {c} (the equality states the value) |
| `c24-self-equation` | e (50) f(a) = f(a); e' (owise) f(X0) = b | `unsupported("KK-EQ-SILENT")` (t13's point, `kk:t13-fn-no-equation` (6), under its decided default rest, a conditioned end; `KK-EQ-OPEN-SET-PARTIAL` before KD-DECIDE4) |
| `c25-t14-uninspected` | c14 with g (one value), no g-term d's; d => g(f(c)) | {g(f(c))} (`kk:t14-total-no-equation`'s shape, the unnamed application in the end; nothing inspects it) |
| `c26-t14-inspected` | c25 with m (nothing written of g-terms and m), then m => a, then g(b) => a | `unsupported("KK-EQ-SILENT")`, the interim (g(b) inspects f(c)'s element; m's verdict needs a missing apart fact, `KK-WAVE0-L3-UNSTATED`; the lesser ticket in either order) |
| `c27-and-silent-first` | k(X0) = b where X0 is a, f(c) = b and h(c) = b; f one value, h `total{}()`; d => k(a) | `unsupported("KK-EQ-SILENT")`, the interim (f(c) inspected by the premise; h(c) `KK-EQ-TOTAL-ATTR`; the lesser ticket) |
| `c28-and-total-first` | c27 with the two conjuncts swapped | `unsupported("KK-EQ-SILENT")`, c27's end (`\and` commutes) |

c29 and c30 (H0) hold a symbol hooked INT.add over a sort hooked INT.Int ("Hooks: H0", above):

| control | the text | end |
| --- | --- | --- |
| `c29-h0-int-add` | go => c(plus("+007", "35")) | {c(\dv("42"))} (t405 [ruling.kore] (2) and (3): the sum of 7 and 35, in Int2String's spelling) |
| `c30-h0-int-not-literal` | go => c(plus("1", "7.0")) | `unsupported("KK-WAVE0-S2-ADD-LIT")` ("7.0" is no literal of Int, t405 reason (11); `KK-WAVE0-S2` before H0b) |

c31 to c35 (H0b) are tabled in "Construct tickets: H0b", above, and c39 to c45 (H1) in "Hooks: H1".

c37 and c38 (NOC) hold t425's and t424's own form, `owise{}()` beside one priority attribute stating a number N other than 200, beside a competitor whose number lies in [N, 200] and which applies where it does, so that the readings' ends differ. Before them no control ended at that form's open point alone: c4 holds it alone at its sort, c5 and c6 hold owise beside two numbers, c7 and c8 hold t425's form where the ends agree, c19 holds it where it bears beside t03's point (`open` of both), c20 where the ends cannot be compared (`KK-EQ-ENDS-UNDECIDED`), and c9 holds t425's point in the form of two priority attributes. The entries' own texts, `texts/t424-…` and `texts/t425-…`, end at these two open points too.

| control | the text | end |
| --- | --- | --- |
| `c37-t425-ends-differ` | e1 (owise, 40) f(a) = b; e2 (50) f(a) = c; d => f(a) (c8's text without b => e and c => e) | {b} ({b} under 40, {c} under 200: the strict ruling is `open` of `kk:t425-eq-owise-beside-another-priority`; under KDEFAULTS the policy's pick below 200, priority-attribute, gives e1 40; kills `t425-priority-owise-taken`) |
| `c38-t424-ends-differ` | r = a => b (owise, 40), beside r' = a => c of 100 | {b} (100 in [40, 200]; {b} under 40, {c} under 200; the strict ruling is `open` of `kk:t424-rewrite-owise-beside-another-priority`, and since KD-PRIO the run takes the policy's pick below 200, priority-attribute; kills `t424-priority-owise-taken`) |

c97 to c104 (KERR) hold the errata forms kore.k leaves out (section "errata": `erratumOf`) and t100's unit law (`unitOf`, `evUnit`). c97 to c99 hold `kk:t100-ctor-unit`'s sentences (texts/t100-ctor-unit/kore.txt:2, 4, 8, 12, 16, 18, 20, 24, 26, 28, 30, 32), their declarations carrying plus's `unit{}()` alone, so that no symbol carries `constructor{}()` and `kk:t396-ctor-attribute-alone`'s point, which t100 (5) leaves open beside `unit{}()`, is met nowhere. c100 and c102 are the variants just outside a form, which stay in the theory.

| control | the text | end |
| --- | --- | --- |
| `c97-kerr-t100-unit` | t100's sentences, no rule; start plus(x, .E) | {x} (t100 (4)'s errata :18, 26, 28 left out; (2)'s law at plus with .E) |
| `c98-kerr-t100-unit-step` | c97 with x => .E | {.E} (plus(x, .E) is x, which steps to .E; .E and x apart by :20, a fact) |
| `c99-kerr-t100-unit-unruled` | c98, start plus(x, x) | `unsupported("KK-WAVE0-L3-UNSTATED")`, the interim (whether plus(x, x) is x is stated by no sentence once :28 is left out, t100 (5); errata read, the end is {plus(x, x)}) |
| `c100-kerr-t100-no-unit` | c98 with `unit{}()` removed from plus | {plus(x, .E)} (no symbol carries `unit{}()`: every sentence stays a fact, and no law; a8's Q1 ruling) |
| `c101-kerr-t35-left-out` | c83-style library Set with t35 (4)'s idempotency axiom, no rule; start r(cat(el(a), el(b))) | {r(cat(el(a), el(b)))} (the axiom left out by `kk:t35-set-concat-overlap`'s id) |
| `c102-kerr-t35-implies-kept` | c101 with the equality under `\implies{R}(\top{R}(), ..)` | `nomodel("kk:t35-set-concat-overlap")` (not t35's unconditional form: it stays, and the theory has no model, t35 (3), (4)); kore.k reaches the interim `unsupported("KK-WAVE0-S2-HOOK-EQ")`, a sentence applying the hooked cat, stated as this program's waiver in FLOW.toml |
| `c103-kerr-t100-parametric` | c98 with t100 (4)(b)'s sentence written `axiom{R}` | `unsupported("KK-ERRATUM-PARAMETRIC")` (t100 (4): the parametric variant is outside the form and t100 is silent on it; a named silence, neither left out nor a fact) |
| `c104-kerr-unit-undeclared` | c97 with plus's `unit{}(Lbly{}())`, Lbly declared nowhere; start x | `unsupported("KK-UNIT-UNDECLARED")` (the attribute names nothing, so t100 (4)'s condition is not read; answered by the theory read, the start applying no plus). The text is valid: attributes are not checked (kore.k, the comment before "axiom kinds"; the binding's `validity()` gives null), so the ticket is reachable |
| `c112-judge-t100-a-alias` | c42's text with INT.mul, go => c(mul(2, 3)); plus with `unit{}(.E)`; t100 (4)(a)'s axiom whose other application is the alias al{}(Y) := c(mul(2, 3)) | {c(\dv("6"))} (JUDGE: an erratum by its written form, left out before any alias is read, k-rust-a8's ruling of 2026-11-27; expanded first, it is no erratum and applies mul, `KK-WAVE0-S2-HOOK-EQ`) |

Killers, by argument and not yet confirmed by a run: `kerr-errata-read` is killed by c99 and c101 (in c97, c98 the law decides and :20 is no erratum; c100 and c102 hold no erratum), `kerr-unit-law-unread` by c97 and c98, and the regression mutant `judge-expand-before-errata` (alias reading before the errata filter, no reading) by c112. The shape half of t100's form is covered in part: the sort parameter by c103; an exchanged inner pair of (b) and symbols applied with sort arguments by no control. a8 asked for unit tests of `erratumOf`, and no mechanism of the flow evaluates one kore.k function (TICKETS.toml, KK-KOREK-FN-HARNESS, not built).

kore.k's answer meets each end.

c80, c83 and c84 to c86 (INTEG-D, INTEG-C and INTEG-E; c81 and c82 are H2's powmod and MAINMOD's t462 request, c67 to c69 D1-SORT's order controls). c84 to c86 are KPLAIN's silence controls (k-rust-a8 via e1): one per symbol fact the step reads ("The step", Matching), each a minimal text in which one step needs exactly that fact, every other fact it needs is written, and no symbol carries an attribute, so neither `kk:t396-ctor-attribute-alone`'s nor `kk:t397-functional-attribute-alone`'s point is met. No earlier control was one: c44 lacks a `\dv`'s one value, c59 and c66 an apart fact beside a KEQUAL or MAP hook, c26 an apart fact beside an inspected unnamed value. c83 and c67 to c69 write a one-value sentence (`\exists{R}(Val, \equals(Val, h(K0, ..)))`, distinct variable arguments) for the element symbols el and bind (el's `functional{}()` alone is t397's point) and none for the concatenations cat and merge (INTEG-G, k-rust-a8's final ruling of 2026-11-27: a total one-value sentence there contradicts the hook's no value at shared items or keys, t35 and t36, so INTEG-E's texts had no model). The cat- or merge-term's one value at disjoint operands is the hook's (t35 or t36 [ruling]; t405 (A), (B), [ruling.kore] (2)), so each end is the ordered finals; since GUARD kore.k reads it as a guarded fact (`KK-GUARDED-FACT`, `headValueWhy`), the four are unwaived, and they kill `d1-comm-order-reversed` (c67 to c69) and `ends-compared-before-order` (c83). c110 and c111 (GUARD) bound the guard: operands with an item in common get no value (t35's point (SetItem(1) SetItem(2)) SetItem(1)), refused by `dec` alone, on which the guard relies (GUARD-2: the guard has no overlap case; c110 kills `c1-set-concat-idempotent`), and items that are two hookless literals rest on `kk:t440-hookless-token-dv`'s open point (c111 waived at the gate, `KK-GUARD-HOOKLESS-T440`).

| control | the text | end |
| --- | --- | --- |
| `c80-h1-unhooked-sortint` | `sort SortInt{} []` with no hook; start `\dv{SortInt{}}("+007")`, no rule | {`\dv{SortInt{}}("+007")`} (the start as written: no rule applies, `kk:t06-final-configuration`; a sort of no domain, so no literal sentence and no canonical spelling; a test of the domain by the sort's name would fail it; kore.k answers `unsupported("KK-WAVE0-S2-DV")` today, which FLOW.toml waives, unverified by a run) |
| `c83-sameends-set-orders` | go => m, go => r(cat(el(a), el(b))); m => f(a) of 10, f(a) = \bottom; m => r(cat(el(b), el(a))) of 20 | {r(cat(el(a), el(b)))} (t03's two readings give one Set in two operand orders, one end once each final is written in order: `ends-compared-before-order`; cat's one value is its hook's, read as the guarded fact since GUARD) |
| `c110-guard-set-concat-overlap` | start c((SetItem(1) SetItem(2)) SetItem(1)), c one element at every argument, no rule | {} (the outer operands share 1, so no value, `kk:t35-set-concat-overlap`; the start denotes nothing, `kk:t07-undefined-initial-term`) |
| `c111-guard-hookless-items` | start c(SetItem(k1) SetItem(k2)), k1 and k2 `\dv` of a sort with `hasDomainValues{}()` and no hook | open on `kk:t440-hookless-token-dv` (whether the items are apart is its point; kore.k's gate answers `unsupported("KK-WAVE0-S2-DV")` today, before any item pair is crossed, which FLOW.toml waives; a t440 parameter waits on the owner's design decision on open answers, `KK-GUARD-HOOKLESS-T440`) |
| `c84-kplain-one-value-unstated` | go => d; no written sentence states how many elements d denotes, d carrying no attribute | {d} (since KD-T400: t400's reader's test selects d and its default one-value states d's one value; kills `t400-at-least-one-taken`, under which d's one value is unstated and the end `unsupported("KK-WAVE0-L3-UNSTATED")`, this control's end before KD-T400, `kk:t423-unstated-fact-conditional-end` (7)) |
| `c85-kplain-apart-unstated` | b => a, start a; a and b one element each, no apart axiom | `unsupported("KK-WAVE0-L3-UNSTATED")` (the apart fact, t423's conditioned end, its normal form unruled) |
| `c86-kplain-one-way-unstated` | k(a) => a, start k(b); a and b apart, no one-way axiom of k | `unsupported("KK-WAVE0-L3-UNSTATED")` (the one-way fact; a conditioned end there is a proposal no entry rules) |

c5 cannot tell whether owise's 200 is a candidate beside two numbers: a number outside [40, 200] is also outside [40, 60]. c6 told before KD-PRIO: without 200 the interval would be [40, 60], 100 outside it, and the end {b}, as c3's, where the point was open. Under t410's decided default c6's least candidate is 40 either way, so c121 tells it now.

c120 and c121 (KD-PRIO, KDEFAULTS) hold t424's form and t424 (6)'s with every stated number above 200, where the decided defaults pick 200; each is argued in its `end.toml` from the strict ruling and the registry's default:

| control | the text | end |
| --- | --- | --- |
| `c120-kdprio-t424-above-200` | r = a => b (owise, 300), beside r' = a => c of 250 | {b} (250 in [200, 300]; the policy's pick above 200 is priority-owise, r of 200; kills `t424-priority-attribute-taken`, which gives r 300 and {c}) |
| `c121-kdprio-owise-above-two` | r = a => b (owise, 300, 400), beside r' = a => c of 250 | {b} (t410's form over 200, 300 and 400; the default priority-smaller gives r 200; kills `owise-200-not-a-candidate-beside-two`, which gives r 300 and {c}, and `t410-priority-larger-taken`) |

c133 (KD-T400) holds two axioms of t410's form whose candidates order each other, with no single number in either interval: the pair that answered `unsupported("KK-WAVE0-S2-PRIO-PAIR")` before KD-T400, and that now runs at each axiom's default number. Beside them r0 and r1 tie at 40, r1's "40" with "040" one number (`kk:t422-two-priority-attributes-one-number`). It kills no mutation: priority-larger gives r2 and r3 the same order.

| control | the text | end |
| --- | --- | --- |
| `c133-kd400-prio-pair` | r0 = a => b ("40"); r1 = a => c ("40", "040"); r2 = b => d ("100", "120"); r3 = b => e ("110", "130") | {c, d} (r0 and r1 tie at 40, so a steps to b and c; t410's default gives r2 100 and r3 110, so b steps to d; the pairing r2 120, r3 110 would give {c, e}) |

c114 to c116 and c124 to c126 (KDEFAULTS, (d) "The decided defaults") each hold a symbol carrying `total{}()`, `injective{}()`, `constructor{}()` or `functional{}()` alone; c114 to c116, c124 and c125 each have a strict block and a block under the default's hypothesis, which end alike, and c126 a strict block only (no t397 hypothesis is in `READINGS.toml`). (c113 was KDEFAULTS's first id for c115, renumbered because rows3kk's c113-t407-not-meet-closed holds it.)

| control | the text | end |
| --- | --- | --- |
| `c114-kdefaults-t493-injective-value` | a => k(b), k with `injective{}()` alone; a and b one element each, a apart from every k-term | {k(b)} (unique-output: k(b) is one element; killed `t493-attribute-only-taken` and the one-value half of `t493-injectivity-axiom-taken` until KD-T400, after which t400's default gives k(b) its one value under every reading; c132 kills them) |
| `c115-kdefaults-t464-total-ceil` | a => g(), g() = b where `\ceil(f(a))`, f with `total{}()` alone; a and b one element each and apart | {b} (at-least-one: f(a) is not empty; killed `t464-states-nothing-taken` until KD-T400, after which t400's default gives f(a) one value, so existence, under either reading; c134 kills it) |
| `c116-kdefaults-t493-one-way-unstated` | c86's text with k carrying `injective{}()` | `unsupported("KK-WAVE0-L3-UNSTATED")` (c86's end: unique-output states no one-way fact; taken as injectivity-axiom, k(a) and k(b) are apart and the end is {k(b)}, so it kills the one-way half of `t493-injectivity-axiom-taken`) |
| `c124-kdefaults-t396-ctor-facts` | c86's text with a, b and k carrying `constructor{}()` and no apart axiom of a and b | {k(b)} (constructors-for-sort: a and b apart, k one way, as under every reading of t396 where no sentence equates the symbols' terms; before KDEFAULTS `unsupported("KK-EQ-OPEN-SET-PARTIAL")`; pins the default, and kills no mutation: `t396-stated-laws-only-taken` and `t396-stated-laws-only-apart-taken` part only at a unit law) |
| `c125-kdefaults-t396-unit-one-way` | c(r, x) => x, start c(x, x); c with `constructor{}()` and `unit{}(e())`, e no constructor; r and x apart, no one-way axiom of c | {c(x, x)} (constructors-for-sort: c one way at a unit law too; the default's one model has a one-element sort, r empty; kills `t396-stated-laws-only-taken` (the one-way edit; the apart edit is `t396-stated-laws-only-apart-taken`, waived), under which c's injectivity is silent and the end KK-WAVE0-L3-UNSTATED) |
| `c126-kdefaults-t397-functional-value` | a => k(b), k with `functional{}()` alone; a and b one element each, a apart from every k-term | {k(b)} (functional-axiom: k(b) is one element; killed `t397-stated-laws-only-taken` until KD-T400, after which t400's default gives k(b) its one value under either reading; c131 kills it) |

c131, c132 and c134 (KD-T400, (d) "t400's decided default") are c126's, c114's and c115's texts with the symbol also carrying `anywhere{}()`, so that t400's reader's test leaves it out and only the attribute's decided default states its fact; each has a strict block only, argued in its `end.toml`.

| control | the text | end |
| --- | --- | --- |
| `c131-kd400-t397-functional-unselected` | c126's text, k with `functional{}()` and `anywhere{}()` | {k(b)} (functional-axiom; kills `t397-stated-laws-only-taken`, under which k(b)'s one value is unstated and the end `unsupported("KK-WAVE0-L3-UNSTATED")`) |
| `c132-kd400-t493-injective-unselected` | c114's text, k with `injective{}()` and `anywhere{}()` | {k(b)} (unique-output; kills `t493-attribute-only-taken` and the one-value half of `t493-injectivity-axiom-taken`, each answering `unsupported("KK-WAVE0-L3-UNSTATED")`) |
| `c134-kd400-t464-total-unselected` | c115's text, f with `total{}()` and `anywhere{}()` | {b} (at-least-one; kills `t464-states-nothing-taken`, under which `\ceil(f(a))` rests on an unstated fact and the end `unsupported("KK-WAVE0-L3-UNSTATED")`) |
| `c135-kd400-one-value-unselected` | c84's text, d with `anywhere{}()` alone | `unsupported("KK-WAVE0-L3-UNSTATED")` (t400's test leaves d out and no attribute states its one value: the one-value silence control c84 was before KD-T400, a document that reaches `oneValueWhy`'s third rule) |
| `c136-kd4-t13-uninspected` | e f(a) = b; start f(c), no rewrite axiom | `unsupported("KK-EQ-SILENT")` (t13's decided default rest: the start is f(c) where it has a value, none where not, a conditioned end; KD-DECIDE4); kills `t13-any-member-taken` ({f(c)}, the unnamed application, no left side inspecting it) and `t13-closure-none-taken` ({}) |

**Kill matrix of the controls** (`run --full`, under `answer`; a mutation no control kills is left out):

| mutation | c1 | c2 | c3 | c4 | c5 | c6 | other killers |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `opens-wherever-the-form-stands` | killed | killed | killed | killed | killed | | none |
| `owise-200-not-a-candidate-beside-two` | | | | | | killed | none |
| `priority-smaller-wins` | | | | | | killed | t410 |
| `priority-duplicate-is-clash` | | killed | killed | | killed | | 1 |
| `rule-priority-ignored` | | | killed | | killed | killed | 4 |
| `final-stutters` | killed | killed | killed | killed | killed | | 4 |
| `equals-axiom-refused` | killed | killed | killed | killed | killed | killed | 6 |

- c6 does not kill `opens-wherever-the-form-stands`: its form bears, so it is open under the mutant too.
- c6 alone kills `owise-200-not-a-candidate-beside-two`. That mutant gives c6 the candidates 40 and 60 only, and so the end {b}. c5 gives {c} under both readings.
- This matrix and the matrix of c7 to c24 below are the record before KD-PRIO, which changed the rows on t410 and t424 and awaits a re-record: `priority-smaller-wins` and `priority-duplicate-is-clash` are removed (MUTATIONS.toml, "t410's decided default"); `priority-larger-wins` is `t410-priority-larger-taken` (killers c6, c121), `owise-pair-has-attribute-number` is `t424-priority-attribute-taken` (c120), `owise-pair-has-200` is `t424-priority-owise-taken` (c38), each now an edit of `ruleNum` that reaches no equation, so c9, c19 and c20 no longer kill them; `owise-200-not-a-candidate-beside-two` is killed by c121, no longer c6; `opens-wherever-the-form-stands` is t409's alone, killed by c1.

**Kill matrix of c7 to c24** (KORE-K-EQUATIONS re-record, `run --full`, under `answer`; the controls that kill each mutation, and how many other programs do):

| mutation | controls of c7 to c24 that kill it | other killers |
| --- | --- | --- |
| `eq-restriction-ignored` | c8 c9 c12 c16 c19 c20 c21 c24 | 2 (t425, t426) |
| `eq-owise-last` | none | 1 (t426) |
| `eq-larger-number-first` | c12 c24 | 1 (t426) |
| `eq-owise-premise-dropped` | c10 | none |
| `eq-priority-attribute-taken` | c19 c20 | 1 (t425) |
| `eq-priority-owise-taken` | c19 c20 | 1 (t425) |
| `open-wherever-a-parameter-forks` | c7 c8 | none |
| `eq-false-ensures-unblocks` | c12 c17 c18 c19 | none |
| `t13-closure-none-taken` (was `eq-closure-none-taken`) | c13 c24 c136 | none |
| `eq-simplification-read` | c15 | none |
| `t214-outside-order-taken` (replaces `eq-nonexec-in-order`) | c16 | none |
| `eq-undefined-premise-holds` | c18 | none |
| `start-not-evaluated` | c17 | none |
| `t03-applied-blocks-taken` | c12 c19 | none |
| `eq-self-application-is-cycle` | c24 | none |
| `eq-equality-not-read` | c22 c23 | none |
| `priority-larger-wins` | c9 | 1 |
| `owise-pair-has-attribute-number`, `owise-pair-has-200` | c19 c20 | 2 |
| `rule-priority-ignored` | c8 c9 c12 c16 c19 c20 c21 c24 | 9 |
| `final-stutters` | c7 c8 c9 c10 c11 c12 c15 c18 c19 c20 c23 | 11 |
| `equals-axiom-refused` | all eighteen | 14 |

- c7 and c8 alone kill `open-wherever-a-parameter-forks`: there t425's form forks and every reading ends alike. c8 is the control where the values at the point differ and the ends agree.
- Eleven of the sixteen equation mutations are killed by controls only.

**KK-EQ-SILENT's mutations** (re-record, `run --full`, under `answer`; the killer the lock records): `unnamed-value-uninspected` c14 (c26, c27 and c28 kill it too, by their arguments); `unnamed-value-without-one-value-fact` c13 (c24 too; replaced by `t13-any-member-taken`, KD-DECIDE4, killed by c13 and c136); `match-keeps-first-ticket` c26 alone; `and-keeps-first-ticket` c28 alone (c27 writes the operands in the order the mutant keeps). No earlier mutation's recorded killer moved.

## The reference leg (L6)

The reference leg is a second implementation of the flow: the same `kore.k`, kompiled by reference K (the Java frontend on the Haskell backend) and run by reference `krun` on each program's three inputs. `kink-flow compare` then says whether it answers as the specification does (krust's kcompile of `kore.k`).

### Files

- **`reference-k.pin`**: K 7.1.337 (`k/result/lib/kframework/version`), store path `/nix/store/18pfm4wc0m4b8phf1x7nwla65iv2s44r-k-7.1.337-4a46d1231473b599c699160132fd6e76a5c46406`, cache pin `k-7.1.337-4a46d1231473`.
- **`kompiled.toml`**: the reference builds, four per kore.k text a row keeps, in `/artifacts/kk-kompiled/k-7.1.337-4a46d1231473/<key>/` (not committed). Its top-level `current` names the kompile row of the committed kore.k; the `3058e50c…` rows stay because KCore's fixture pins that key (its header).
  - Each is keyed as `../kompiled.toml` keys its rows: sha256 of the command line, then of `kore.k` and `kore-syntax.k`, one per line.
  - The builds are the one kompile and one GLR parser per input sort (WAVE0-P1, `evidence/glr-probe/VERDICT.md`):

    ```sh
    kompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX --backend haskell -w all -o kompiled
    kast -d kompiled --gen-glr-parser -m KORE-NATIVE-SYNTAX -s SORT parser    # KoreDefinition, KorePattern, KoreId
    ```

  - Each ran in its keyed directory: the kompile over byte copies of the two files, a parser with `kompiled` a symlink to the kompile's.
  - Each had its own systemd user scope (MemoryMax 16G, 8G for a parser, no swap), an 8 GiB JVM heap and `GHCRTS=-M8G`, under nice 19.
  - The kompile of KK-POSTL6's kore.k took 7.5 s, scope peak 1.61 GB, with one warning: `_KORE-NATIVE-SYNTAX_#Layout` defined but not used. Each parser took 1.1 to 1.2 s, peak at most 0.18 GB. The builds of the earlier kore.k stay in the cache, and no row names them (kompiled.toml's header).
- **`adapters/reference-k-kore-k.mts`** (bun): `kink-implementation/6`, `given = "inputs"`. Its header is its specification (below).
- **`answers/`**: the answers, committed records (R15), one per program (80 since H1's c39 to c45; 73 since NOC's c37 and c38; 71 since H0b's Addendum 1).
  - A host without the reference reads them, so `compare --locked` needs no reference K.
  - The identity is the adapter, the pin, `kore.k` and `kore-syntax.k` (R16, R17), so an edit of any of them orphans every record (R2). kink lists no orphaned record as stale; delete the old ones by hand.

```sh
export KORE_K_BINDING=<checkout>/crates/k-rust-napi/k-rust.linux-x64-gnu.node KORE_K_KRUST_DEFINITION=<kcompile dir>
kink-flow compare FLOW.toml --lock kink.lock [--locked]
```

### What the adapter does

It writes the request's inputs to a temporary directory and runs

```sh
krun -d <kompiled> --output kore --depth 100000 -cDEF=<text> -pDEF=parsers/KoreDefinition \
  -cPGM=<text> -pPGM=parsers/KorePattern -cMODULE=<text> -pMODULE=parsers/KoreId
```

- **By path.** A `-cNAME=` argument over Linux's 128 KiB single-argument bound goes by path instead: `-cNAME=<file>`, and `-pNAME=` a wrapper the adapter writes, which runs the same parser on the file named.
  - Slice 1's texts all go inline.
  - The path route was tested once, on t412 (`REFERENCE_K_KORE_K_BY_PATH=1`). It gave the inline answer; both were read by the binding.
- **Reading.** Through the binding only: `parseKoreNative`, then `koreToKast` and `cells(.., "answer")` over krust's kcompile of `kore.k`, then `printKastNative`. krust's parse or KORE never enters the run.
- **Answers,** by `kore.k`'s declared ends:
  - `refused(R)` answers `rejected`, with `refused = {end = "answerRefused", reason = R}`, and `unsupported(T)` answers `rejected`, with `refused = {end = "answerUnsupported", reason = T}` (L0-K9; before it both named `answerRefused`);
  - any other content answers `final`, with the cell as K text, so a run that ends with no answer is compared as it is.
- **Bounds,** as `scripts/reference-memory-guard.sh` bounds a job:
  - its own scope, MemoryMax 16G, no swap and `OOMPolicy=continue` (an RLIMIT_AS of 24 GiB where there is no user manager);
  - a JVM heap of 8 GiB (`K_OPTS`), which bounds nothing here: see "Exhausted";
  - `GHCRTS=-M8G`;
  - nice 19.
- **Exhausted.** The answer is `exhausted` where the run took all 100000 steps (`[budget] max_depth`) or a memory bound was exceeded. An exit status alone is never read as a bound. The adapter has no clock; kink's `time_ms` is the host's.
  - kore-exec prints `WarnDepthLimitExceeded` whenever N steps were taken, also for a run that ends on its own at step N. t412 ends at step 5: the warning shows at `--depth 5` and not at 6, and both outputs are the term of the full run.
  - So a run of exactly 100000 steps answers `exhausted`, which is undecided, never wrong. No slice-1 run comes near: each takes a few steps.
  - **The scope's MemoryMax** is judged by the scope's own `memory.events`: its `oom_kill` count, which the shell inside the scope records before the scope ends. `OOMPolicy=continue` lets the scope outlive the killed process, so the count is there to read. Tested on t412 with a scratch copy at MemoryMax 300M (KK-POSTL6): krun exit 137, `oom_kill` 1, answered `exhausted`. As a control, a copy passing krun an unknown option exits 1 with `oom_kill` 0, and that is a failed run.
  - **kore-exec's heap** was tested on t412 with a scratch copy at `GHCRTS=-M160M`: kore-exec reports `Error (ErrorException): heap overflow`, answered `exhausted`.
  - **The JVM's heap** is reached by no run. The pinned krun is a shell script that runs kparse, the Java frontend, only for a variable without `-p`. With the three GLR parsers it starts no JVM. Copies at `-Xmx8m` to `-Xmx24m`, and one with an invalid JVM option, all ran t412 to its end. So the `java.lang.OutOfMemoryError` branch is kept only for a krun that would start a JVM.
- **Environment.** `KORE_K_BINDING` is the binding's `k-rust.linux-x64-gnu.node`, and `KORE_K_KRUST_DEFINITION` is `krust kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`. Without them, the pinned store path or a cache entry, the answer is `unavailable`.

### Symbol identity

The adapter's reading is the reference's term only where both compilers name each symbol alike (WAVE0-PLAN R6).

Each run checks this from the two `definition.kore` files, through the binding. Each of these is a hard failure, exit 3 with no answer:
- a name both sides declare with other sort parameters, argument sorts, result sort or hookedness;
- a symbol the output applies that either side does not declare;
- an output with other than one answer cell;
- a name one side declares and the other does not, unless the adapter's pinned list `ONE_SIDED` names it, on that side, with its reason;
- an entry of `ONE_SIDED` that is no longer declared by its side only (a stale entry).

`ONE_SIDED` in `adapters/reference-k-kore-k.mts` is the list of one-sided names and the reason for each, citing k-rust's source. It is part of the leg's identity, being in the adapter. A new one-sided name fails the leg until someone names it there.

The binding does not refuse an unknown symbol. `koreToKast` of t412's output over the kcompile of a rule-free stub throws nothing, and finds no answer cell. The same run through the adapter exits 3, naming each symbol.

**Census (KK-POSTL6, 2026-11-25), over the two `definition.kore` files of the re-record, through the binding.**
- 626 symbol declarations each; 624 names are declared on both sides, each with the same signature. Every symbol any of the 38 outputs applies is among them.
- **The two sets are not identical.** Two names are the reference's only and two krust's only, exactly the four of `ONE_SIDED`. None of the four is applied in any output.
- k-rust-a8 ruled (2026-11-25) that a one-sided name fails the leg unless it is pinned with its reason; `ONE_SIDED` pins these four (KK-POSTL6).
- KORE-K-EQUATIONS added symbols to kore.k and did not recount the declarations; each of its 59 runs passed the adapter's identity check (no exit 3), so the one-sided names are still exactly the four of `ONE_SIDED`.

### Frontend differs: `#Layout` below `KItem` (LAYOUT-KITEM, 2026-11-26)

K's text and the compiled text of record (`kompiled.toml`'s `kore-k` row, key `3058e50c…`, `definition_kore_sha256` `f4364403…`) differ at the sort `#Layout`.

- **K's text states `#Layout` < `KItem`.**
  - For every sort S declared in a definition, K and KItem excepted, K inserts `syntax KItem ::= S` (tutorial `1_basic/13_rewrite_rules/README.md:58-68`, K 7.1.337).
  - `kore-syntax.k:30` declares `#Layout` by a production. K's text calls it a sort: layout is given "by defining productions of the `#Layout` sort", and `syntax #Layout` is "a sort declaration for the `#Layout` sort" (`kast.md:501-507`). The manual's passage speaks of "Productions for the `#Layout` sort" (`user_manual.md:648-658`).
  - That passage says what the scanner does with the strings the productions match: "The scanner removes tokens matching these productions so they are not even seen by the parser." It is about those strings, not about the sort's place among the sorts, and it does not set the layout sort apart from the sorts the tutorial's sentence covers. `kk:t241-kitem-nojunk-sort-left-out` reason (1) reads that sentence as covering a sort whose name begins with `#`.
  - These passages don't set it apart. The manual was read to `:1118`, and its three occurrences of `#Layout` are all in `:648-658`. The tutorial's only other `#Layout` file, `3_advanced/1_parsing/1_layout/README.md`, holds a title only.
  - That no term of a program has the sort does not take it out: a declared sort that no term denotes is below `KItem` all the same (t241's KBott).
- **The compiled text writes no pair.** It declares `sort Sort'Hash'Layout{}`. No sentence carries `subsort{Sort'Hash'Layout{}, SortKItem{}}`, and `KItem`'s no-junk axiom has no disjunct `\exists{SortKItem{}} (Val:Sort'Hash'Layout{}, ..)` (KCore at 25d948079: 117 generators, its sentence 2507). It applies `inj{Sort'Hash'Layout{}, SortKItem{}}` all the same, in `kseq{}(inj{Sort'Hash'Layout{}, SortKItem{}}(Var'Hash'Layout:Sort'Hash'Layout{}),dotk{}())`, the argument of `is#Layout`'s equations (KCore's sentences 3152 and 3153). Each string was checked present or absent in that `definition.kore` by `grep -lF`, as t241 observes its own.
- **What it is: t241's edge, with `#Layout` for X.** `frontend = "differs"`, by `kk:t241-kitem-nojunk-sort-left-out` [ruling.kore], settled. The conventions read the written subsort pairs (`kk:t399-inj-coherence-convention`, `kk:t401-inj-ctor-distinct` [ruling.kore] (4) and (6)), and the written text holds no pair `#Layout` < `KItem`, so no reading adds it and `KItem`'s no-junk axiom stands as written, no erratum. Against K's text that axiom is false at the injected elements of `#Layout`, as t241 rules for its X: `kore-syntax.k:30` is the one sentence of the two files that names `#Layout`, and no subsort production names it, so K's text puts it below `KItem` (and `K`) only; the compiled text has no subsort axiom from or into it. That is a consequence of the dropped pair, not a second finding.
- **Only the edge is shared.** `#Layout` is neither of t241's two sorts: it has a production, a regex terminal without `token`, which the reference compiles to a symbol (`ONE_SIDED`'s first entry). The finding is the pair K's text states and the written text lacks, while it applies the injection.
- **For KCore.** Reading the written subsort pairs only is t241's theory of the written text. It is not K's text, which states the pair; this section records the gap.

### Verdicts (kink-flow compare, KK-POSTL6, 2026-11-25)

Both required views, `answer` and `kore-text`, are `equal` on all 39 programs, the six controls among them.
- 12 programs end finished (`final`) and 27 refused (`rejected`).
- No run is `exhausted`, and no answer differs. Every run had its own scope (`systemd-scope`), and every scope's `oom_kill` was 0.
- `compare --lock kink.lock` wrote 38 records, all of one identity, and the `[compare]` section. `compare --locked`, with a fresh cache and neither environment variable set, read all 38 from the records and exits 0. A second `compare` writes no byte.
- Each krun ran alone: wall 0.47 to 1.01 s, scope peak 751 to 1076 MiB (largest t410). The whole compare took 51 s.
- C6-OWISE-200-CONTROL (identity unchanged): `compare --lock kink.lock` ran c6 alone, read the 38 others from their records, and wrote exactly one record, c6's, of the same identity. krun wall 0.91 s, scope peak 1131 MiB, now the largest of the 39 (the range above is KK-POSTL6's 38 runs). `compare --locked` (fresh cache, neither variable set) read all 39 from the records, and a second `compare` wrote no byte.
- SPEC-GAP-MIGRATION (identity unchanged): t425 and t426 became programs, each waived under a `[[spec.gap]]`. `compare --lock kink.lock` ran the two alone and wrote their two records. Both answer `rejected` with reason `KK-WAVE0-S2`, `equal` under both views, so 41 programs: 12 `final`, 29 `rejected`. The section gained exactly their four verdict rows, and each view's counts went from 39 to 41. `compare --locked` (fresh cache, neither variable set) read all 41 from the records, and a second `compare` wrote no byte.
- KORE-K-EQUATIONS slice 1 (identity changed: `kore.k`): the 41 old records were deleted by hand, and `compare --lock kink.lock` ran all 59 programs and wrote 59 records of the new identity. Both views are `equal` on all 59 (118 verdicts): 30 `final`, 29 `rejected`. The section's changes: t425 and t426 moved from `rejected` (`KK-WAVE0-S2`) to `final`, `equal` (four rows), and the 36 rows of c7 to c24 were added. Each krun had its own scope: wall 0.71 to 2.92 s, scope peak 989 to 1157 MiB, every `oom_kill` 0; the whole compare took 1 min 42 s on a shared host. `compare --locked` (fresh cache, neither variable set) read all 59 from the records and exits 0. The new rows (the 39 others as above, re-run):

| program | answer | answer, kore-text | krun wall (ms) | scope peak (MiB) |
| --- | --- | --- | --- | --- |
| `texts/t425-eq-owise-beside-another-priority` | final | equal, equal | 1539 | 1032 |
| `texts/t426-eq-owise-beside-numbered-sibling` | final | equal, equal | 1316 | 1014 |
| `native/controls/c7-t425-disjoint` | final | equal, equal | 1908 | 1017 |
| `native/controls/c8-t425-ends-agree` | final | equal, equal | 1912 | 1026 |
| `native/controls/c9-t425-two-priorities` | final | equal, equal | 1605 | 1017 |
| `native/controls/c10-t211-owise-premise` | final | equal, equal | 2702 | 1015 |
| `native/controls/c11-t210-tie-agrees` | final | equal, equal | 2242 | 1013 |
| `native/controls/c12-t03-false-ensures` | final | equal, equal | 1555 | 1014 |
| `native/controls/c13-t13-uncovered` | final | equal, equal | 1251 | 1014 |
| `native/controls/c14-t14-silent` | rejected | equal, equal | 1318 | 1016 |
| `native/controls/c15-simplification-claim` | final | equal, equal | 1307 | 1015 |
| `native/controls/c16-t214-nonexec` | final | equal, equal | 1514 | 1015 |
| `native/controls/c17-t07-start-empty` | final | equal, equal | 1279 | 1004 |
| `native/controls/c18-undefined-premise` | final | equal, equal | 1466 | 1019 |
| `native/controls/c19-two-open-points` | final | equal, equal | 1846 | 1017 |
| `native/controls/c20-ends-undecided` | rejected | equal, equal | 1464 | 1016 |
| `native/controls/c21-t409-equation` | final | equal, equal | 2915 | 1017 |
| `native/controls/c22-bare-equals-conflict` | final | equal, equal | 2151 | 1013 |
| `native/controls/c23-bare-equals-value` | final | equal, equal | 1306 | 1014 |
| `native/controls/c24-self-equation` | final | equal, equal | 1291 | 1003 |

- KORE-K-EQUATIONS fix round (identity changed: `kore.k`): the 59 records were deleted by hand and written again, 118 of 118 `equal`, 28 `final`, 31 `rejected`. The section's changes are c13's and c24's four rows, from `final` to `rejected` with reason `KK-EQ-OPEN-SET-PARTIAL`. krun wall 0.67 to 2.28 s, scope peak 990 to 1138 MiB, every `oom_kill` 0. `compare --locked` (fresh cache, neither variable set) exits 0. In the table above, c13 and c24 now answer `rejected`.
- KK-EQ-SILENT slice 2a (identity changed: `kore.k`): the 59 records were deleted by hand, and `compare --lock kink.lock` ran all 63 programs and wrote 63 records of the new identity. Both views are `equal` on all 63 (126 verdicts): 29 `final`, 34 `rejected`. The section's changes are the 8 rows of c25 to c28: c25 `final` (`done(SetItem(Lblg{}(Lblf{}(Lblc{}()))))`, so the reference leg carries the unnamed application too), c26 to c28 `rejected` with reason `KK-EQ-SILENT`. No earlier row moved; c14 keeps `KK-EQ-SILENT` by the new route (d matched against f(c)). krun wall 0.89 to 3.09 s on a shared host; `compare --locked` (fresh cache, neither variable set) exits 0.
- L0-K9 (identity changed: `kore.k` and the adapter; "The interface", (e)): the 63 records were deleted by hand, and `compare --lock kink.lock` (kink-flow of main `08525bab09` with the lane's commits) ran all 63 programs and wrote 63 records of the new identity. Both views are `equal` on all 63 (126 verdicts): 29 `final`, 27 `rejected` at `answerRefused`, 7 `rejected` at `answerUnsupported` (c13, c14, c20, c24, c26, c27, c28). The section's changes are the 14 rows of those seven, whose `refused` now names `answerUnsupported`, and every row's `identity_sha256`; no verdict moved. krun wall 0.72 to 2.05 s, scope peak 990 to 1123 MiB, every `oom_kill` 0; the whole compare took 92 s. `compare --locked` (fresh cache, neither variable set) read all 63 from the records and exits 0. Before the re-record, the narrow check was a scratch flow of five programs (t412, n23-dup-sort, c1, c13, c14), the new adapter beside the base adapter, through `kink-flow compare` built from this checkout. Under the new adapter all 10 verdicts are `equal`: t412 and n23 name `answerRefused`, c13 and c14 `answerUnsupported`, the definition's ends having the same classes. The base adapter, naming `answerRefused` for c13 and c14, is `different` on both views of both (`kink-k-refusal/1`: implementation `answerRefused`, definition `answerUnsupported`) and `equal` on the other three. krun wall 0.71 to 2.04 s, scope peak at most 1113 MiB, every `oom_kill` 0.
- H0 (identity changed: `kore.k`; the reference build of key `1cfedcbb…`). The 63 records were deleted by hand. `compare --lock kink.lock` (kink-flow of main `c4994cf6f` with the lane's commits) ran all 65 programs and wrote 65 records of the new identity.
  - Both views are `equal` on all 65 (130 verdicts): 30 `final`, 27 `rejected` at `answerRefused`, 8 `rejected` at `answerUnsupported` (c30 joins the seven).
  - The section's changes are c29's and c30's four rows and every row's `identity_sha256`; no verdict moved.
  - c29 is `final`: the reference leg ends `done(SetItem(Lblc{}(\dv{SortN{}}("42"))))` too, so its string2token at KoreString and the decoding agree. c30 is `rejected` at `answerUnsupported`, reason `KK-WAVE0-S2`.
  - The whole compare took 96 s. Per-krun wall and scope peak were not recorded, because the adapter's evidence file was not set.
  - `compare --locked` (fresh cache, neither variable set) read all 65 from the records.
  - The narrow check before it was a scratch flow of c29, c30, c25, c13 and t412 against the new build: 10 of 10 `equal`.
- H0b (identity changed: `kore.k`; the reference build of key `62c99a87…`). The 65 records were deleted by hand. `compare --lock kink.lock` (kink-flow of main `b4550bc5c0` with the lane's commits, `REFERENCE_K_KORE_K_EVIDENCE` set) ran all 70 programs and wrote 70 records of the new identity.
  - Both views are `equal` on all 70 (140 verdicts): 31 `final`, 27 `rejected` at `answerRefused`, 12 `rejected` at `answerUnsupported`.
  - The section's changes are every row's `identity_sha256`, c30's two rows (reason `KK-WAVE0-S2` to `KK-WAVE0-S2-ADD-LIT`, both views) and the ten rows of c31 to c35; no verdict moved.
  - c33 is `final` on the reference leg too, `done(SetItem(Lblc{}(\dv{SortN{}}("-42"))))`: the negative literal's decoding and the negative write-back agree on both backends. c31, c32, c34 and c35 refuse at `answerUnsupported` with their tickets on both.
  - krun wall 728 to 2630 ms, scope peak 990 to 1183 MiB, every `oom_kill` 0; the whole compare took 116 s. `compare --locked` (fresh cache, neither variable set) read all 70 from the records and exits 0.
  - The narrow check before it was a scratch flow of c29 to c35, c25, c13, c21 and t412 against the new build: 22 of 22 `equal`.
- H0b Addendum 1 (identity changed: `kore.k`; the reference build of key `dc17e60f…`). The 70 records were deleted by hand. `compare --lock kink.lock` (kink-flow of main `4c66e2aec3` with the lane's commits, evidence set) ran all 71 programs and wrote 71 records of the new identity `ccde8222…`.
  - Both views are `equal` on all 71 (142 verdicts). The section's changes are every row's `identity_sha256` and c36's two rows; c31's rows did not move (both legs answer what its gap states).
  - krun wall 749 to 3485 ms, scope peak 992 to 1185 MiB, every `oom_kill` 0; the whole compare took 137 s. `compare --locked` (fresh cache, neither variable set) read all 71 from the records and exits 0.
- NOC (identity unchanged, `ccde8222…`). `compare --lock kink.lock` (kink-flow of main `d37aefc429`, evidence set) read the 71 records and ran c37 and c38 alone, writing their two records.
  - Both views are `equal` on all 73 (146 verdicts). The section's changes are the four rows of c37 and c38, both `final`; no other row moved.
  - The two kruns: wall 1921 and 965 ms, scope peak 1205 and 1007 MiB (the evidence keys each by its request, not its program), `oom_kill` 0; the whole compare took 11 s. `compare --locked` (fresh cache, neither variable set) read all 73 from the records and exits 0, in 97 s.
- H1 (identity changed: `kore.k`; the reference build of key `53a8db6e…`). The 73 records were deleted by hand. `compare --lock kink.lock` (kink-flow of main `033e52fe6c` with the lane's commits, evidence set) ran all 80 programs and wrote 80 records of the new identity `1cc629f1…`.
  - Both views are `equal` on all 80 (160 verdicts). The section's changes are every row's `identity_sha256` and the fourteen rows of c39 to c45; no other row moved.
  - c39 to c43 and c45 are `final` on the reference leg too, with the same ends: the Bool write-back, the comparisons, the connectives and the bitwise hooks at negative operands and at 2^70 agree on both backends. c44 is `rejected` at `answerUnsupported` with `KK-WAVE0-L3-UNSTATED` on both.
  - krun wall 779 to 2058 ms, scope peak 995 to 1190 MiB, every `oom_kill` 0; the whole compare took 125 s. `compare --locked` (fresh cache, neither variable set) read all 80 from the records and exits 0, in 101 s.
  - The narrow check before it was a scratch flow of c39 to c45, c29, c30 and c33 against the new build: 20 of 20 `equal`.

The table below is KK-POSTL6's and C6-OWISE-200-CONTROL's (the 39 programs before the equation slice; their verdicts are unchanged).

| program | answer | answer, kore-text | krun wall (ms) | scope peak (MiB) |
| --- | --- | --- | --- | --- |
| `texts/t410-two-priority-attributes` | final | equal, equal | 845 | 1076 |
| `texts/t412-ill-sorted-application` | rejected | equal, equal | 564 | 892 |
| `texts/t413-inj-no-subsort-pair` | final | equal, equal | 632 | 981 |
| `texts/t420-priority-numerals` | final | equal, equal | 1009 | 993 |
| `texts/t421-next-control` | final | equal, equal | 705 | 980 |
| `texts/t422-two-priority-attributes-one-number` | final | equal, equal | 821 | 980 |
| `texts/t424-rewrite-owise-beside-another-priority` | final | equal, equal | 797 | 980 |
| `malformed/n20-arity-count` | rejected | equal, equal | 614 | 913 |
| `malformed/n20-arity-sorts` | rejected | equal, equal | 556 | 907 |
| `malformed/n20-arity` | rejected | equal, equal | 582 | 904 |
| `malformed/n21-connective-operand` | rejected | equal, equal | 556 | 877 |
| `malformed/n22-ill-unimported` | rejected | equal, equal | 718 | 947 |
| `malformed/n23-dup-module` | rejected | equal, equal | 531 | 752 |
| `malformed/n23-dup-sort` | rejected | equal, equal | 476 | 751 |
| `malformed/n23-dup-symbol` | rejected | equal, equal | 498 | 756 |
| `malformed/n23-dup-unimported` | rejected | equal, equal | 487 | 751 |
| `malformed/n23-name-shared` | rejected | equal, equal | 477 | 753 |
| `malformed/n24-import-after-sentence` | rejected | equal, equal | 506 | 780 |
| `malformed/n24-import-undefined` | rejected | equal, equal | 522 | 771 |
| `malformed/n25-hooked-out-of-scope` | rejected | equal, equal | 512 | 828 |
| `malformed/n25-sort-arity` | rejected | equal, equal | 566 | 809 |
| `malformed/n25-sort-undeclared` | rejected | equal, equal | 489 | 802 |
| `malformed/n26-sortvar-repeated` | rejected | equal, equal | 473 | 755 |
| `malformed/n27-param-repeated` | rejected | equal, equal | 482 | 755 |
| `malformed/n28-sortvar-unlisted` | rejected | equal, equal | 510 | 765 |
| `malformed/n29-binder-sort` | rejected | equal, equal | 484 | 798 |
| `malformed/n30-sort-arity` | rejected | equal, equal | 527 | 842 |
| `malformed/n31-sort-undeclared` | rejected | equal, equal | 519 | 827 |
| `malformed/n31-symbol-out-of-scope` | rejected | equal, equal | 558 | 887 |
| `malformed/n32-alias-free-variable` | rejected | equal, equal | 561 | 830 |
| `malformed/n32-alias-lhs-repeated` | rejected | equal, equal | 527 | 838 |
| `malformed/n32-alias-lhs-sorts` | rejected | equal, equal | 545 | 844 |
| `malformed/n32-alias-result-sort` | rejected | equal, equal | 570 | 838 |
| `native/controls/c1-t409-alone` | final | equal, equal | 692 | 981 |
| `native/controls/c2-t410-alone` | final | equal, equal | 736 | 980 |
| `native/controls/c3-t410-outside` | final | equal, equal | 867 | 980 |
| `native/controls/c4-t424-alone` | final | equal, equal | 692 | 980 |
| `native/controls/c5-t424-6-outside` | final | equal, equal | 821 | 980 |
| `native/controls/c6-t424-6-inside` | final | equal, equal | 911 | 1131 |

**What `equal` shows.**
- For the 27 refused programs (29 with t425 and t426 since SPEC-GAP-MIGRATION), kink compares acceptance and the refusal's reason. The reason is the full catalogue id or, for t425 and t426, the ticket `KK-WAVE0-S2`, a String compared in its normal form.
  - A `rejected` answer that states no reason agrees with any refusal at its declared end, so the adapter always states one. Since L0-K9 the end is compared too: a refusal that names `answerRefused` where the definition ends at `answerUnsupported`, or the other way round, is `different`.
  - As a control, a scratch stub answering t412 with a wrong reason was `different` (WAVE0-L6).
- For the 12 finished programs, kink compares the whole answer cell (`done(..)`) with the definition's end.
- t423 waits (expect.ts), so it is no program of the flow and was not compared. Since KORE-K-EQUATIONS t425 and t426 are compared on their entries' ends, which both legs reach.
- An `open` or `nomodel` answer is `final`: kink compares the whole answer cell, a ground Set of ids for `open`, equal in any order.

## Next

- The corpus texts of K3 to K6 (lane L4) reach `done` only with the written one-value and apart sentences of their constants. Without them they answer t396, t397 or `KK-WAVE0-L3-UNSTATED`. ATTR-LAWS's D-NEXT-r as designed, with attributes and functional axioms but no apart sentence, gives `open("kk:t396-ctor-attribute-alone")`.
- t423's text answers `KK-WAVE0-L3-UNSTATED` until the normal form of a conditioned end is ruled; kore.k then computes its conditioned finals list, and expect.ts writes its document.
- The equation slice's interims ("Equations", "Interim tickets") retire with their rulings: `nomodel` ends where an entry states one (Q1), conditioned ends (`KK-EQ-SILENT` where an unnamed value is inspected, `KK-EQ-ENDS-UNDECIDED`, and `kk:t13-fn-no-equation`'s point under its decided default rest since KD-DECIDE4, which was `KK-EQ-OPEN-SET-PARTIAL` before), the hook slices (hooked and sort-parametric symbols, `\dv`). Rule requires are a second slice over the same evaluator. The unnamed-application end itself landed with KK-EQ-SILENT slice 2a ("The silent point").
- The rewrite axioms' open points (t409 on rules) still answer where the order varies, not by ends; reading them by ends, as the equations' are, is a later change. t410's and t424's take the registry's decided defaults (KD-PRIO).
- The controls reach the branches where t409's, t410's and t424's narrowed open points step, and c121 (c6 before KD-PRIO) tells whether 200 is a candidate beside two or more numbers ("Controls", above). Two forms whose candidates order each other, untested before and answered `unsupported("KK-WAVE0-S2-PRIO-PAIR")`, run at their defaults since KD-T400, and c133 holds that branch.
