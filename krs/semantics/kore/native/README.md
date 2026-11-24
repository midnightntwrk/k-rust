# Native kore.k: KORE's grammar as a K syntax module

This directory is the base of the native `kore.k`, the rebuild of `../kore.k` in which a case's program is the real `.kore` text, with no encoder (`../README.md`, "Retired").
It holds the grammar and the reader:

- `kore-syntax.k`: module `KORE-NATIVE-SYNTAX`, every production of `haskell-backend/docs/kore-syntax.md` written as K syntax. A program of this module is a KORE text.
- `kore.k`: module `KORE-NATIVE`, the reader (WAVE0-PLAN lanes L2 and L2b, "The reader" below) and the step (lane L3, "The step" below).
- `parse-cases.sh`: `KRUST=…/krust ./parse-cases.sh`. It runs two `krust kast` sessions over `kore-syntax.k`. The first holds 45 one-construct texts, each of which must parse. The second holds 29 texts KORE does not admit, each of which must be refused. It exits 0 only if both hold. The cases are written inline, so there are no separate input files.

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

`kore.k` reads three inputs: `configuration <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>`.
`$MODULE` names the module whose theory is read.
Its cells are `start`, `sorts`, `symbols`, `rules`, `stated`, `missing`, `attrs` (each symbol's attributes, which the step reads) and `answer`.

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
- **Scope.** `$MODULE` and its imports, transitively. Each module is read once. A `$MODULE` that no module of the text has goes in `<missing>` and answers `unsupported("KK-WAVE0-L2")`: every validity condition has its entry, and which theory a valid text has under a name it gives no module is what no entry rules. `KK-WAVE0-L2` is a ticket name, not a catalogue id. Its other use is a start that is no valid pattern ("The step").
- **Signature by name.** Sort, symbol and alias declarations, `hooked-` forms included and marked, in Maps keyed by the name's token. Every name has one declaration, the text having met t414.
- **The answer.** A construct not read answers `unsupported("KK-WAVE0-S2")`: `\mu`, `\nu`, `\left-assoc`, `\right-assoc`, a string literal as a pattern, an alias or a claim sentence, anywhere in the text. Otherwise the text's rewrite axioms are held in `<rules>` with their attributes, and its other axioms are stated, not executed, in `<stated>`, and the step runs ("The step", below).

### The step (L3)

From the start `$PGM`, under the theory of `$MODULE`, kore.k answers `done(Fs)`, `open("kk:<id>")` or `unsupported(T)`.
`done(Fs)` says: in every model of the theory, the final configurations reachable from the elements of the start are exactly the elements of the patterns of `Fs`, each one a configuration no rule applies to (`kk:t06-final-configuration`). A start whose every run is endless (`a => a`) gives `done(.Set)`.

- **Rules.** The rewrite axioms of `$MODULE`'s scope at the start's sort. A rule of another sort is no competitor and steps no element of the start's sort (`kk:t02-step-successors` (2)). Every term the step reaches is of the start's sort. A written axiom that is not a rewrite axiom is no rule and no competitor, `\implies(.., \next(..))` included (t02 (2), last bullets).
- **Numbers, t02 (1).**
  - `priority{}("N")` with N digits only is N in decimal, so "060" is 60. `owise{}()` is 200, and a rule with neither attribute is 50.
  - Marks that state one number give that number: "40" with "040", or `owise{}()` with `priority{}("200")`.
  - Marks that state two or more numbers leave the number open among them; each stated number is a candidate. `owise{}()` beside priority attributes stating two or more numbers adds its 200 to theirs (t410's form); beside one number n other than 200 it gives the two candidates n and 200 (t424's form).
  - A rule applies only where no rule of a smaller number at its sort applies. At a term, the successors are the results of the matching rules of the least number.
- **Open points at the start's sort**, in this order. Each is open only where it bears at that sort, a sentence of the sort whose form varies with the point; there it leaves the closure at that sort open, and with it the successors of every term of the sort. The readings of each are the axiom's candidate numbers only: none of t409, t410 and t424 has `not-a-rule`.
  1. `kk:t409-priority-not-numeral`: a priority attribute of another form. This covers not digits only (`"x1"`, `"-1"`, `""`), no argument or several, an argument that is no string literal, and sort parameters. It bears where another rewrite axiom stands at the sort: its candidates (50, the integer the attribute states, and every number under `unstated`) lie on both sides of every other number. Alone at its sort its guard is `\bottom` under every candidate, and the step runs with 50, one candidate, which gives the one run any candidate gives. t409 comes first because t410's form presupposes digits-only arguments.
  2. `kk:t410-two-priority-attributes`: priority attributes stating two or more numbers, N1 the least and N2 the largest. It bears where another rewrite axiom of the sort has a number q with N1 <= q <= N2, the order of the two then differing between the candidates. The form alone at its sort, or beside numbers outside [N1, N2] only, steps. "40" with "040" states one number and is not t410's point.
  3. `kk:t424-rewrite-owise-beside-another-priority`: `owise{}()` beside priority attributes stating one number n other than 200. It bears as t410 does, over [min(n, 200), max(n, 200)], by the same predicate (`orderVaries`). It comes after t410 because its form presupposes one stated number.
  4. Two rules of those forms whose candidates order each other, with no single number in an interval: `unsupported("KK-WAVE0-S2")`. Both entries rule one axiom of a form at a sort, and neither rules whether two such axioms' numbers vary together.
  5. `kk:t411-rewrite-free-set-variable`: a rule with a free set variable. Its open guard is that of each rule of a larger number, which reads the numbers, so it comes after them.

  Where none of 1 to 4 bears, the step gives each rule the least of its candidates. No other axiom's candidate lies in the interval of a rule of t410's or t424's form, so every number of that interval orders the same way against every other number of the sort, and the step reads numbers only through that order.
  Such a rule at another sort changes nothing (scratch `t409-other-sort`, `setvar-other-sort`).
- **Matching.** Ground terms are matched against left sides with element variables. Non-linear left sides are included, and a side may be written `\and{S}(P, \top{S}())`.
  Each verdict other than a syntactic match rests on facts about the symbols:
  - **One value:** the start that steps, each result and a twice-matched subterm each denote one element.
  - **Apart:** two head symbols build no common element.
  - **One way:** a symbol is injective.

  A fact holds where the text writes its sentence, in the kompiled forms the entries quote (t397 basis kore.txt:47; t396 basis kore.txt:16-17, 23). These sentences are facts, never rules. A sentence states what it states whatever the attributes carry (t396 reason (3)).
  Where a needed fact is not written:
  - symbols carrying `constructor{}()` give `open("kk:t396-ctor-attribute-alone")` (apart, one way);
  - a symbol carrying `functional{}()` gives `open("kk:t397-functional-attribute-alone")` (one value);
  - otherwise the answer is `unsupported("KK-WAVE0-L3-UNSTATED")`. No reading of either entry states the fact (t396 (6), t397 (4)). The name is a ticket, not a catalogue id, and what it covers differs by fact:
    - **apart:** `kk:t423-unstated-fact-conditional-end` rules the end. It is one finals list whose patterns carry the missing fact as a condition (the start inside the rule's left side, or outside it), the same in every model, though what the list denotes varies. kore.k does not compute such a list. Until the normal form of a conditioned pattern is ruled, every executor answers `unsupported` where a conditioned end is due (`../SCHEMA.md` 2.3, "The patterns"), so the ticket is the interim answer here.
    - **one way:** the same split, on whether the symbol is injective, is a proposal no entry rules.
    - **one value:** t423 (7) rules that a text leaving a result's one value unstated has no end of that kind, and no entry rules what it has.

  A term of a sort that no rule has is final whatever its symbols state. So t413's text, which has no rewrite axiom, gives `done(SetItem(Lbla{}()))` with no fact. Neither t396's nor t397's point is met there.
- **Result restriction, t02 (3).** It holds without effect wherever the step answers `done`, because every result it builds is required to denote one element. Where that is not known, the answer is the missing fact's. For the same reason, App' is the same under both of `kk:t03-applied-rule-blocks`'s readings at every step taken.
- **Search.** Deterministic: one term at a time, each term once, and the finals collected in a K `Set` of `KorePattern`.
- **Unsupported, `KK-WAVE0-S2`.**
  - In the rules or the start: a rewrite axiom whose sort holds a sort variable, anywhere in scope; an application with sort parameters; a hooked symbol or one carrying `function` or `hook`; `\dv`; a requires or another side form; a right-side variable the left side lacks; and a non-ground start.
  - In a rule's attributes: `simplification` or `anywhere`, `owise` of another form than `owise{}()`, and a priority string with an escape.
  - At the start's sort: two rules of t410's or t424's form whose candidates order each other (open point 4 above).
- **Unsupported, `KK-WAVE0-L2`:** a start that is no valid pattern of the theory, which no entry rules.
- **Not decided:** whether the theory has a model (WAVE0-PLAN Q13). Every verdict is a consequence of the theory, so it holds in each model.

Every labelled production of `kore-syntax.k` is named by a sentence of `kore.k`, so `krust kcompile -w all --warnings-to-errors` passes with `kore-syntax.k` unchanged.
VariableShadowsToken is on: every variable at a sort above `KoreId` carries a written cast.

```sh
krust kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -w all --warnings-to-errors -o OUT
krust krun --definition OUT --sort KorePattern -c "DEF=$(cat TEXT.kore)" -c MODULE=MODULE-NAME start.kore
```

The negatives `../malformed/n20-*` to `n32-*` are native texts of this reader (`../README.md`, "Malformed programs").

### Evidence: the census of kompiled texts

`evidence/validity-census/` holds three TypeScript scripts over the napi binding (`bun SCRIPT BINDING DIR`, `DIR/*/definition.kore`). They read only the binding's KORE definition JSON, never KORE text:
- `census-definition.ts`: definition conditions 3, 5, 6a and 6b;
- `census-scope.ts`: 2b and pattern 3, each use against its module's transitive scope;
- `census-sentences.ts`: 1a, 1b, 2a, 4a to 4d, and pattern conditions 2 and 5.

`corpus-*.json` is their output on the 193 cached kompiled texts of K 7.1.337 (`/artifacts/kk-kompiled/k-7.1.337-4a46d1231473/`). Every count is 0: no kompile output breaks a condition (772 imports, 61790 declared sort names, 110246 symbol applications, 405049 sort occurrences, 25946 binders, 579 alias sentences, 79731 sentences).
`controls/` holds hand texts with one fault of each kind, and `controls-*.json` shows each counter at 1 (the alias left side's number, which the controls do not exercise, aside).

## The kink flow (L5)

- `FLOW.toml`: kore.k as the specification (KORE-NATIVE over KORE-NATIVE-SYNTAX), corpus root `..`. Its programs are the case documents `../texts/*/kore-k.toml` and `../malformed/*/kore-k.toml`. Declared ends: `answerFinished` (done, open), `answerRefused` (refused, unsupported) with reason `answerReason`, kore.k's functions of the answer cell. Projections `answer` (the answer cell) and `kore-text` (acceptance).
- `MUTATIONS.toml`: L3's priority and step readings, one mutation per validity entry, t413's `inj-subsort-required` and `equals-axiom-refused`, and t424's two readings each taken as the ruling (`owise-pair-has-attribute-number`, `owise-pair-has-200`), each with the ruling it breaks: 22 mutations.
- `tools/expect.ts`: KC-3. `bun tools/expect.ts --binding <k-rust-napi dist/index.js> --definition <krust kcompile of kore.k> [--check]` (or `/usr/bin/node`). It writes each case document from the end its program states: an entry's `[ruling.kore].end`, or a malformed program's hand-written `end.toml` (its module and end, from `../README.md`'s row). An end is written `{ cells = { answer = "<content>" } }`: the answer cell's content, every other cell left out. The content term is built by the binding (`kastApply`, `kastToken`), a final pattern is read at `KorePattern` by kore.k's own grammar, the term is printed by `printKast`, and the text is checked to read back as the term (`parseKast`). `--check` writes nothing and compares byte for byte.
  - One named rule leaves a program unwritten, `CONDITIONED_END_WAITS`: a `finals` end whose patterns include one that is no term (an application of symbols to terms, a variable or a domain value), judged on the typed KORE JSON of the binding's `parseKore`. Such a pattern carries a condition (`../SCHEMA.md` 2.3, "The patterns"), whose normal form is not ruled yet, and every executor answers `unsupported` where one is due. The program is named on stdout as `waiting`, and `--check` names a `kore-k.toml` beside it as `unwritten`. Today this is `kk:t423-unstated-fact-conditional-end` alone.
- `[spec] assume_joined`: the 12 critical-pair findings of kore.k's Set folds (`leastOf`/`leastFrom`, `setVarIn`, `oneWayAll`, `valuesWhy`), each with the argument that its result does not depend on the element matched first (FLOW.toml). They are **unproved assumptions**: kink checks none of them, and every verdict of the flow rests on them. Each is one of two kinds, and each kind has two discharge routes:
  - **self** (an equation overlapping itself): its pattern `SetItem(X) S` matches one set at several elements, and kink cannot show that the result is the same for each.
    - Checker route: k-rust's critical-pair checker (`k_rust_backend::confluence`) joins a Set fold's self-overlap when the per-element step commutes, so that `f(x, f(y, S))` and `f(y, f(x, S))` are one value. Here the steps are minimum under `<Int`, a disjunction, and `worse`, the larger rank.
    - Restatement route: kore.k folds no Set pattern. It carries the least and largest numbers as Ints while the marks accumulate, finds a set variable by walking the pattern tree instead of the Set `freeVars` builds, and folds `worse` over a pattern's applications by walking the tree instead of the Set `symsOf` builds.
  - **root** (an equation on `.Set` against the same function's equation on `SetItem(X) S`): kink's unifier does not decide the two sets.
    - Checker route: the unifier decides `.Set` against `SetItem(X) S` by size, 0 against at least 1, as it already decides two maps with a size clash.
    - Restatement route: the same restatement as for self.

  | name (as FLOW.toml, hashes shortened) | equation (kore.k at kink.lock's spec) | kind |
  | --- | --- | --- |
  | `self:id:fff3ef05…#95635c79…` | `leastOf(SetItem(I:Int) N)` :1235 | self |
  | `self:id:c903cd0d…#b03bf78c…` | `leastFrom(I, SetItem(J:Int) N)`, guarded by `numLess` :1238 | self |
  | `self:id:1d3c0333…#fc3cdf7f…` | `leastFrom(I, SetItem(_) N)` `[owise]` :1239 | self |
  | `root:id:c903cd0d…,id:f38e44e7…#9594a9c6…` | `leastFrom(I, .Set)` :1237 against :1238 | root |
  | `self:id:e11d35a0…#6e21bd3a…` | `setVarIn(SetItem(_) S)` `[owise]` :1184 | self |
  | `root:id:15694c70…,id:9971f0ee…#6333dd1e…` | `setVarIn(.Set)` :1182 against `setVarIn(SetItem(SetVar) _)` :1183 | root |
  | `self:id:0bd75d39…#e3feab57…` | `oneWayAll(Fa, SetItem(F:KoreSymbolId) Fs)` :1412 | self |
  | `self:id:0e97b882…#762b2937…` | `oneWayAll(Fa, SetItem(_) Fs)` `[owise]` :1413 | self |
  | `root:id:0bd75d39…,id:3f947875…#3618e396…` | `oneWayAll(_, .Set)` :1411 against :1412 | root |
  | `self:id:0f2bd882…#cd4a049e…` | `valuesWhy(Fa, SetItem(F:KoreSymbolId) Fs)` :1415 | self |
  | `self:id:804ac59e…#6adb4aa9…` | `valuesWhy(Fa, SetItem(_) Fs)` `[owise]` :1416 | self |
  | `root:id:0f2bd882…,id:decf5b1f…#26f2a60e…` | `valuesWhy(_, .Set)` :1414 against :1415 | root |

  kink's reason, as `coverage` gives it in `data.findings`: for self, "the overlap has a map or set pattern that matches one collection in several ways, with a result that depends on the choice"; for root, "the overlap has two collections the unifier does not decide (two maps with no key written alike and no size clash, two sets, or lists with elements at both ends)". The names did not change under KK-FOLLOWUP's edits: the five folds are unedited, and no new function matches a Set pattern (`mostOf` and `overlaps` go through `leastOf`, `size` and `-Set`).

`kink.lock` records the verdicts (kink-flow on main `ff94d0472`, KK-FOLLOWUP). Every program's baseline meets its expectation (33 programs: 6 finished, 27 refused; t423 waits, see expect.ts). `coverage` at depth 1 covers 607 of 1007 obligations (syntax 80 of 97, rules 339 of 546, requirements 188 of 364), and no flip is derived for a K flow. `run` kills all 22 mutations under `answer`. Under `kore-text` the mutations that keep a program's class (refused for unsupported, done for open) survive or are unknown, as acceptance alone cannot tell them apart (11 killed, 8 survived, 3 unknown). Its `[compare]` section is the reference leg's ("The reference leg", below). The cache `.kink-flow/` is not committed.

```sh
kink-flow check FLOW.toml --mutations MUTATIONS.toml
kink-flow coverage FLOW.toml --lock kink.lock [--locked]
kink-flow run FLOW.toml MUTATIONS.toml --full --lock kink.lock    # or --lock kink.lock --locked
```

## The reference leg (L6)

The reference leg is a second implementation of the flow: the same `kore.k`, kompiled by reference K (the Java frontend on the Haskell backend) and run by reference `krun` on each program's three inputs. `kink-flow compare` then says whether it answers as the specification does (krust's kcompile of `kore.k`).

### Files

- **`reference-k.pin`**: K 7.1.337 (`k/result/lib/kframework/version`), store path `/nix/store/18pfm4wc0m4b8phf1x7nwla65iv2s44r-k-7.1.337-4a46d1231473b599c699160132fd6e76a5c46406`, cache pin `k-7.1.337-4a46d1231473`.
- **`kompiled.toml`**: the four reference builds, in `/artifacts/kk-kompiled/k-7.1.337-4a46d1231473/<key>/` (not committed).
  - Each is keyed as `../kompiled.toml` keys its rows: sha256 of the command line, then of `kore.k` and `kore-syntax.k`, one per line.
  - The builds are the one kompile and one GLR parser per input sort (WAVE0-P1, `evidence/glr-probe/VERDICT.md`):

    ```sh
    kompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX --backend haskell -w all -o kompiled
    kast -d kompiled --gen-glr-parser -m KORE-NATIVE-SYNTAX -s SORT parser    # KoreDefinition, KorePattern, KoreId
    ```

  - Each ran in its keyed directory: the kompile over byte copies of the two files, a parser with `kompiled` a symlink to the kompile's.
  - Each had its own systemd user scope (MemoryMax 16G, 8G for a parser, no swap), an 8 GiB JVM heap and `GHCRTS=-M8G`, under nice 19.
  - The kompile took 6.8 s, scope peak 1.57 GB, with one warning: `_KORE-NATIVE-SYNTAX_#Layout` defined but not used. Each parser took 0.9 s, peak at most 0.18 GB.
- **`adapters/reference-k-kore-k.mts`** (bun): `kink-implementation/5`, `given = "inputs"`. Its header is its specification (below).
- **`answers/`**: the 33 answers, committed records (R15).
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
  - `refused(R)` and `unsupported(R)` answer `rejected`, with `refused = {end = "answerRefused", reason = R}`;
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

**Census (2026-11-25).**
- Both definitions have modules BASIC-K, KSEQ, INJ, K and KORE-NATIVE, and 616 symbol declarations each.
- 612 names are declared on both sides, each with the same signature. Every symbol any of the 33 outputs applies is among them.
- **The two sets are not identical.** Two names are the reference's only and two krust's only, the four of `ONE_SIDED`. None of the four is applied in any output.
- k-rust-a8 ruled (2026-11-25) that a one-sided name fails the leg unless it is pinned with its reason; `ONE_SIDED` pins these four (KK-POSTL6).

### Verdicts (kink-flow compare, 2026-11-25)

Both required views, `answer` and `kore-text`, are `equal` on all 33 programs.
- 6 programs end finished (`final`) and 27 refused (`rejected`).
- No run is `exhausted`, and no answer differs.
- `compare --lock kink.lock` wrote the `[compare]` section, the only change to `kink.lock`. `compare --locked` exits 0, and a second `compare` writes no byte.
- Each krun ran alone, one JVM at a time: wall 0.46 to 0.98 s, scope peak 0.74 to 0.97 GiB (largest t410 and t420, 992 MiB). The whole compare took 41 s.

| program | answer | answer, kore-text | krun wall (ms) | scope peak (MiB) |
| --- | --- | --- | --- | --- |
| `texts/t410-two-priority-attributes` | final | equal, equal | 871 | 992 |
| `texts/t412-ill-sorted-application` | rejected | equal, equal | 551 | 898 |
| `texts/t413-inj-no-subsort-pair` | final | equal, equal | 614 | 980 |
| `texts/t420-priority-numerals` | final | equal, equal | 978 | 992 |
| `texts/t421-next-control` | final | equal, equal | 686 | 980 |
| `texts/t422-two-priority-attributes-one-number` | final | equal, equal | 820 | 980 |
| `texts/t424-rewrite-owise-beside-another-priority` | final | equal, equal | 785 | 982 |
| `malformed/n20-arity-count` | rejected | equal, equal | 564 | 921 |
| `malformed/n20-arity-sorts` | rejected | equal, equal | 567 | 914 |
| `malformed/n20-arity` | rejected | equal, equal | 545 | 909 |
| `malformed/n21-connective-operand` | rejected | equal, equal | 557 | 884 |
| `malformed/n22-ill-unimported` | rejected | equal, equal | 593 | 954 |
| `malformed/n23-dup-module` | rejected | equal, equal | 464 | 759 |
| `malformed/n23-dup-sort` | rejected | equal, equal | 455 | 757 |
| `malformed/n23-dup-symbol` | rejected | equal, equal | 472 | 763 |
| `malformed/n23-dup-unimported` | rejected | equal, equal | 476 | 758 |
| `malformed/n23-name-shared` | rejected | equal, equal | 494 | 759 |
| `malformed/n24-import-after-sentence` | rejected | equal, equal | 490 | 785 |
| `malformed/n24-import-undefined` | rejected | equal, equal | 481 | 778 |
| `malformed/n25-hooked-out-of-scope` | rejected | equal, equal | 507 | 835 |
| `malformed/n25-sort-arity` | rejected | equal, equal | 498 | 817 |
| `malformed/n25-sort-undeclared` | rejected | equal, equal | 495 | 809 |
| `malformed/n26-sortvar-repeated` | rejected | equal, equal | 482 | 762 |
| `malformed/n27-param-repeated` | rejected | equal, equal | 469 | 761 |
| `malformed/n28-sortvar-unlisted` | rejected | equal, equal | 473 | 773 |
| `malformed/n29-binder-sort` | rejected | equal, equal | 513 | 805 |
| `malformed/n30-sort-arity` | rejected | equal, equal | 521 | 849 |
| `malformed/n31-sort-undeclared` | rejected | equal, equal | 507 | 833 |
| `malformed/n31-symbol-out-of-scope` | rejected | equal, equal | 542 | 894 |
| `malformed/n32-alias-free-variable` | rejected | equal, equal | 525 | 836 |
| `malformed/n32-alias-lhs-repeated` | rejected | equal, equal | 522 | 845 |
| `malformed/n32-alias-lhs-sorts` | rejected | equal, equal | 567 | 852 |
| `malformed/n32-alias-result-sort` | rejected | equal, equal | 547 | 845 |

**What `equal` shows.**
- For the 27 refused programs, kink compares acceptance and the refusal's reason. The reason is the full catalogue id, a String compared in its normal form.
  - A `rejected` answer that states no reason agrees with any refusal, so the adapter always states one.
  - As a control, a scratch stub answering t412 with a wrong reason was `different`.
- For the 6 finished programs, kink compares the whole answer cell (`done(..)`) with the definition's end.
- t423 waits (expect.ts), so it is no program of the flow and was not compared.

## Next

- The corpus texts of K3 to K6 (lane L4) reach `done` only with the written one-value and apart sentences of their constants. Without them they answer t396, t397 or `KK-WAVE0-L3-UNSTATED`. ATTR-LAWS's D-NEXT-r as designed, with attributes and functional axioms but no apart sentence, gives `open("kk:t396-ctor-attribute-alone")`.
- t423's text answers `KK-WAVE0-L3-UNSTATED` until the normal form of a conditioned end is ruled; kore.k then computes its conditioned finals list, and expect.ts writes its document.
- No program of the flow reaches the branches t409's, t410's and t424's narrowing opened: a form alone at its sort, or beside numbers outside its interval only, and two forms whose candidates order each other. Each is argued above and untested.
