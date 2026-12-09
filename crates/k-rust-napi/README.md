# `@midnightntwrk/k-rust`

Typed Node.js bindings for the [`k-rust`](https://github.com/midnightntwrk/k-rust) frontend.

The public TypeScript facade provides:

- Concrete program parsing from in-memory K definitions and virtual `requires` sources.
- Full in-memory definition compilation into backend-facing KORE artifacts.
- Persistent in-process execution, simplification, implication, model, and proof sessions.
- One-call `krust fuzz` campaigns that craft program inputs reaching a target, with a canonical report.
- Typed KAST JSON v4 parsing and printing.
- Typed KORE JSON v1 parsing and printing.
- Width-aware formatting for complete textual KORE definitions.
- A KORE definition handle with a lossless JSON form and one-call queries (sentences, cells,
  collections).
- K terms read against a compiled definition, and KAST queries (first difference, computation
  items, tokens, cells).

## Development

```console
npm install
npm run build:debug
npm test
```

Which native build serves which runtime:

- `npm run build:native`: the published build, which downloads its own Z3.
- `npm run build:native:local`: links a Z3 already on the machine (`--features z3-inference`
  under a wrapper that provides it) with the host's C toolchain, for a runtime that loads with the
  host's glibc, such as a distribution's `node`.
- `npm run build:native:nix -- NIXPKGS_FLAKE_REF`: the local build linked with the C toolchain of
  that nixpkgs revision, its glibc and libstdc++ recorded as the module's RUNPATH, for a runtime
  Nix packages from that revision (a Nix `bun`, which loads with its own glibc and does not search
  the host's libraries). With `bun` on PATH, the script checks that it is that revision's.

A module from the Nix build also loads in a host runtime whose glibc is at least as new.

A built module and `dist/` do not follow the sources: they are what the last build made. A
checkout whose scripts load this package rebuilds both (the native build its runtime needs, then
`npm run build:typescript`) after every change to the binding's sources lands there, so a script
never meets an older binding than the code it was written against.

The tests run on the built `dist/` and native module. The `.test.mts` tests are TypeScript run by
Node's type stripping, which needs Node 22.18 or later; they use erasable syntax only.

## Parsing example

```typescript
import { parseProgram } from '@midnightntwrk/k-rust'

const { text, kast, diagnostics } = parseProgram({
  definition: `
    module MAIN
      syntax Int ::= r"[0-9]+" [token]
      syntax Exp ::= Int
    endmodule
  `,
  moduleName: 'MAIN',
  sort: 'Exp',
  program: '42',
  includePrelude: false,
})
```

## Compilation example

```typescript
import { compileDefinition } from '@midnightntwrk/k-rust'

const {
  definitionKore,
  syntaxDefinitionKore,
  macrosKore,
  diagnostics,
} = compileDefinition({
  definition: `
    module MAIN
      syntax Int ::= r"[0-9]+" [token]
      syntax Exp ::= Int
    endmodule
  `,
  moduleName: 'MAIN',
  backend: 'rust',
  includePrelude: false,
})
```

`compileDefinition` runs the same ordered frontend pipeline as `krust kcompile` without writing
files. The backend defaults to `rust`; select `llvm` only when emitting input for the external LLVM
backend. Native compilation includes Z3-backed sort inference. `includePrelude` defaults to
`true` in this package.

## Backend example

`compileBackend` is the shortest path from K source to a reusable backend. The returned object
retains the internalized definition, added modules, and native Z3 preludes across calls.

```typescript
import { compileBackend } from '@midnightntwrk/k-rust'

const backend = compileBackend({
  definition: `
    module REACHABILITY
      syntax State ::= "a" [symbol(a)] | "b" [symbol(b)] | "c" [symbol(c)]
      configuration <k> $PGM:State </k>
      rule <k> a => b </k>
      rule <k> b => c </k>
      claim <k> a => c </k> [one-path, label(reaches-c)]
    endmodule
  `,
  moduleName: 'REACHABILITY',
  includePrelude: true,
})

console.log(backend.capabilities) // includes smt: true
console.log(backend.ruleCatalog().filter(rule => rule.kind === 'rewrite'))
console.log(backend.prove({ claim: 'reaches-c' }).status) // "proven"
```

Use `createBackend({ definitionKore, moduleName })` when KORE has already been compiled.
`backend.ruleCatalog(moduleName?)` lists the compiled axioms of the selected execution definition.
Each entry carries its identity, backend classification, executability, label, priority, and ordered `origins` containing the backend's `source` and `location` strings.
A written sentence's kind is found by matching its source and location against the origins; a position absent from the catalog compiled to no axiom of that definition.
Equal written rules have one catalog entry with multiple origins.
`sharedIdentity` marks an id also carried by another compiled entry; the observation filter refuses that id as ambiguous.
Backend methods accept typed KORE JSON from `parseKore` and include `execute`, `simplify`, `implies`, `getModel`, `prove`, `addModule`, and four reachability methods: `search`, `searchPaths`, `searchPattern`, and `searchPatternPaths`.
`backend.textAnswer(moduleName?, {readingMode?})` gives the whole text's answer of the module to a request whose answer presumes a model (a final state, a countermodel, a `sat` model), the answer `krun`, `kprove` and the RPC server apply before reporting one, in the reading mode `readingMode` (`'default'` when absent), naming no readings, read once per module definition and mode (`TextAnswer`).
It is `{kind: 'noModel', ticket, exit, message, sentences, entries, readings}` where a sentence of the text's own is decided false of every model (each sentence `{form, entry, sentence, witness}`, `entry` the catalogue entry whose ruling leaves the text no model by it; `entries` those entries, `readings` empty): the text has no model under every reading, and no such answer stands.
Otherwise, where the theory's no model rests on a reading (`k_rust::direct_answer::theory_no_model`), every route whose answer presumes a model answers through it (k-rust-a8's THEORYROUTES ruling, 2026-12-05): in default mode the answer is `noModel` with no `sentences`, `entries` the entries the no model is by and `readings` the ids of the readings it rests on, which the request takes; in strict mode it is `{kind: 'stopped', ticket, exit, message, readings}`, the stop at their point (`ticket` the strict stop's, `exit` 1), unless the text's own refusal below stands over it.
Otherwise it is `{kind: 'refused', ticket, exit, message, sentence, readings}` where a sentence krust does not decide, of a form that refuses, may deny every model (`sentence` `{form, sentence}`, the first in form order): every such answer is refused, unless the run itself decides that the text has no model (a ground `total` or equation-tie record among its `contradictedClaims`), which stands before the refusal.
Otherwise it is `{kind: 'none', readings}`.
Every kind also carries `readings`, the readings the answer took as full reading ids (as the CLI's direct record prints them), sorted (a8's RPCSTART ruling 3): the theory's `noModel` lists the readings it rests on, as above; a decided `noModel` lists none, since it holds under every reading; every other kind lists the readings the text's answer took in its mode, naming no readings and no start, so a default `none` resting on t396's no confusion at generators that are not free lists `kk:t396-ctor-attribute-alone#constructors-unless-equated`, and a strict answer lists none.
`message` is the error `krun` prints after `error: `, and `exit` its status (3, 6, or 1 for a stop); the rendered `sentence` and `witness` are for display.
An answer that holds in every model (a valid implication, a proved claim) holds vacuously where there is none and is not withheld. A simplification is withheld like the answers that presume a model: it may take a step because no sentence read says otherwise, which a sentence not decided may contradict, and it does not say which steps it took, so `kore-simplify` and the RPC `simplify` read the whole text first and answer through it (k-rust-a8's FACADEWATCH ruling (B), 2026-12-05).
`execute` and the searches report their states and leave this answer to the host, as they leave a contradicted claim's; it throws where the module cannot be selected or the backend holds no text of it, whose sentences are then not read, which is not that none stands.
The method name declares state-set versus path-set modality; no request flag changes a result's meaning.
Each search response carries `schemaVersion`, a literal `modality`, accumulated effects, and a closed `incomplete` union that reports every bound or backend uncertainty structurally.
A response whose every initial state had no instance before any step (its constraints, or its term's definedness, refuted) also carries `initialBottom: true`, so a search from no configuration is told apart from one that reached no result.
A reported state or path witness (a search's result, a match's state or witness, an `incomplete` entry's state; an `execute` or `executeObserved` leaf, a leaf's candidate or remainder) that holds a collection value with no writing in the definition's symbols carries `unwritable: {sort, role, entry}` (`UnwritableMark`; absent otherwise): writing the value needs the collection sort's `role`, which no symbol plays, since a symbol plays a role only by the role's hook (`entry`, `kk:t794-collection-sort-keys`); the state's `state` writes the value with the plain symbol the sort's key names, which states another value, so it is not the state's writing.
The same mark sits on an observation event's states (`beforeUnwritable`, `afterUnwritable`), on a state match's state (`StateMatch.unwritable`) and a chain step's (`ChainStepMatch.unwritable`), and on a chain step's or undecided chain part's bindings (`bindingsUnwritable`, the first binding value with no writing).
Set `maxResults` for definitions with many converging paths because path witnesses can grow exponentially and the synchronous response is fully materialized.
Implication responses use schema version 2; their optional `condition` keeps `predicate`,
term-match `substitution`, and existential `witnesses` as three separate KORE values.

`executeObserved` and the four `*Observed` search methods opt into branch-local structured transition events.
Their optional `rules` allowlist is validated atomically against exact executable rewrite, function-equation, simplification, and definedness rule ids; builtin activity is observable only without an allowlist.
Ordinary calls do not collect observation events.
A `transition` event names a committed transition of the leaf's `branch` that the rule filter admits, in branch order; an `evaluation` event records an equation, simplification, or builtin application that normalized a branch state, with `anchor` the number of `branch` entries preceding it.
Evaluation events are diagnostics: which ones occur, and in which order, depends on the simplifier's strategy.
The legacy execution-leaf `detail` string remains human-readable diagnostic context for compatibility and must not be parsed as semantic data; use the closed `reason`, `branch`, and `observations` fields instead.
An undefined-step (`trivial`) execution leaf includes `ruleId` and, when labeled, `ruleLabel` for the rule responsible for the halt; the id matches `ruleCatalog` and the step commits no transition.
A `trivial` or `vacuous` leaf whose emptiness comes from an equation of a `total` symbol that reduced an application of it to bottom also includes `contradictedTotal` (the symbol's KORE name and `kLabel`, the equation's `ruleId`, `ruleLabel` and `origin`, the `application` and the `undefined` term): the definition contradicts the attribute there; the leaf is otherwise unchanged.
`execute` exposes depth/breadth bounds, all/any strategy, branch stopping, cut-point and terminal rules, step timeouts, and rewrite traces.

The native addon is synchronous. Call it from a worker thread when parsing untrusted or especially
large definitions or running long searches in latency-sensitive Node.js applications.
Search cancellation and streaming/backpressure are not exposed by this synchronous API; use explicit depth, breadth, result, and simplification bounds.

## KORE definition example

```typescript
import { readFileSync } from 'node:fs'
import { KoreDefinition } from '@midnightntwrk/k-rust'

const definition = KoreDefinition.parse(readFileSync('definition.kore', 'utf8'))
const document = definition.toJson()        // KORE definition JSON v1
const rules = definition.sentences({ kind: 'Axiom', attribute: 'label' })
const cells = definition.cells()
const collections = definition.collections()
```

`KoreDefinition` holds a parsed textual KORE definition. `toJson` gives the versioned
`KORE-DEFINITION` document, whose patterns and sorts are KORE JSON v1; it is lossless, so
`KoreDefinition.fromJson(definition.toJson()).print()` equals `definition.print()`.
The queries answer from the written text alone:

- `sentences(filter)` selects by `kind`, `module`, `attribute`, `hook`, `label`,
  `labelUnqualified` and `name`, and gives each sentence with its module and index. Each given
  condition must hold. `label` is the whole `label` attribute. `labelUnqualified` is the label
  after a module qualifier: the attribute is `<M>.<labelUnqualified>` for `M` the name of one of
  the definition's modules, as kompile qualifies a rule's label, so `t13-rest` selects
  `MAIN.t13-rest` but `t13` does not, and a label written without a qualifier is `label`'s alone.
  `name` selects symbol declarations only: those whose KORE name is `name` (`LblticketClaim`),
  whose `symbol'Kywd'` attribute (K's `symbol`) holds `name`, or whose KORE name decodes to the K
  label `name` (`decodeKoreLabel`). Each sentence comes with its `location`,
  `{source, startLine, startColumn, endLine, endColumn}`, where its
  `Location(<startLine>,<startColumn>,<endLine>,<endColumn>)` attribute is written as kompile
  writes it: the K source span of its production or rule, `source` the path its `Source(<path>)`
  attribute names or `null`. A definition read by `KoreDefinition.parse` also gives each
  sentence's `span`, `{startLine, endLine}`: the lines, numbered from 1, of its first and last
  token in the exact KORE text that was parsed. They are not lines of `print()`'s output; to cite
  lines of a printed text, parse that text. A definition read by `fromJson` has no spans.
- `validity()` gives the first place the text breaks a condition of kore-syntax.md's validity, or
  `null` for a valid text: every module is checked in its own import scope, and the result names
  the condition, the catalogue entry that rules such a text where one does
  (`kk:t412-ill-sorted-application`, `kk:t414-duplicate-declaration`), the module, the sentence and
  its line span.
- `cells()` lists the symbols that have the `cell` attribute, with `cellName` and `topcell` only
  where the text writes them. A definition with no `cell` symbol has no cells.
- `collections()` lists the sorts hooked to `LIST.List`, `MAP.Map`, `RANGEMAP.RangeMap` or
  `SET.Set`. Each comes with its `concat`, `unit` and `element` symbols and the cell symbols its
  elements hold.

`decodeKoreLabel` gives the K label a KORE symbol name encodes.

`parseKoreSentences(text)` reads a bare sequence of sentences with no module around them, as a
`kore.txt` excerpt writes them: each sentence with its `span`, and each comment with its exact
`text` (delimiters included), `startLine` and `endLine`. A comment after a sentence on its line is
a comment of its own, on that line.

One sentence, as `sentences()` or `parseKoreSentences` gives it, can be printed and compared:

- `printKoreSentence(sentence, {dropAttributes, renumberGenerated, width, compact})` prints it,
  without the attributes whose keys `dropAttributes` names (an attribute's key is the name of the
  symbol it applies, `label`), and with its generated variables renumbered by first occurrence
  when `renumberGenerated` holds. `compact` prints it on one line.
- `renumberGeneratedVariables(sentence)` gives the sentence with its generated variables
  renumbered by first occurrence. Every variable with a generated name is renamed, to one new
  generated name per kind, name and sort, and every other variable keeps its name, so no variable
  is captured.
- `koreSentenceAttributeString(sentence, key)` gives the string an attribute written with one
  string argument holds (a `Source` attribute's path, a `label`'s name), or `null`. `key` is the
  attribute symbol's name as KORE writes it (`org'Stop'kframework'Stop'attributes'Stop'Source`).
- `koreSentenceLocation(sentence)` gives the sentence's K source `location` as `sentences()` does,
  or `null` where its `Location` attribute is absent or written otherwise.
- `orderConnectiveOperands(sentence)` gives the sentence with the operands of each `\and` and
  `\or` of its pattern flattened and ordered. Both are associative and commutative, so the
  sentence keeps its theory; attributes and variable names are left as they are.
- `koreSentencesEqual(left, right, dropAttributes)` says whether two sentences are equal once
  each leaves out those attributes and has its generated variables renumbered. Nothing else is
  identified: the order of binders, operands and attributes, and the other variables' names, must
  agree.

A pattern built elsewhere, such as a start configuration or a search result, can be read against a
definition and taken apart, each as KORE JSON v1:

- `definition.patternViolation(module, pattern, expectedSort?)` reads one pattern against the
  declarations `module` sees, under kore-syntax.md's pattern conditions, and gives
  `{sort, violation, sortMatches}`: the pattern's sort (or `null`), its first violation, shaped as
  `validity()`'s without `sentence` and `span` (or `null`), and whether the sort is known and is
  `expectedSort`, compared structurally by the binding (`null` with no `expectedSort`). A sort can
  stand beside a violation below the root, and a sort mismatch is no violation, so a caller that
  needs a pattern of one sort (kink's start, of the top cell's sort) requires
  `violation === null && sortMatches === true` and compares no sort itself. An unknown or
  duplicated module throws.
- `searchSolutions(result, variable)` gives a search result's solutions: `\bottom` none, otherwise
  each binding `\equals(variable, C)` of an `\or` nest, alone or in an `\and` with predicates, as
  `{configuration, predicate}` (`predicate` `null` for a bare binding). Every other form throws,
  naming the form and the disjunct.
- `appliedSymbols(pattern)` gives the distinct names of the heads a pattern applies, sorted.
- `definition.normalizeEnd(sort, finals, start)` gives the normal form of an end of `start`, a
  list of finals at the end's sort (`krs/semantics/kore/SCHEMA.md` 2.3, "The normal form of a
  conditioned end", CONDNF, and the finals row: an end is read at each valuation of the start's
  free variables): each final under the collection laws the definition's hooks give, then A1 to
  A6, N1, E1 and absorption, bottom-up; then an `\or` at `sort` is split into finals, `\bottom`
  at `sort` dropped, each final's bound variables renamed (`VarAlpha0`, ..., one per name and
  sort in order of first binder, a number passed over where its name is a start variable's) and
  the start's free variables kept as written in every final, duplicate finals merged and the
  list put in one order. A final with a free variable that is not the start's (a variable is its
  name and sort) throws, an unbound name. Two ends of one start agree where their normal forms
  are equal lists.
- `definition.normalizeEndKoreSpelling(sort, finals, start)` gives `{ finals, floats }`: `normalizeEnd`
  of the finals after each `\dv` at a sort hooked to `FLOAT.Float` is written in kore.k's
  spelling of its value, as `normalizeLlvmEndKoreSpelling` writes the LLVM leg's (below), a NaN
  or an infinity kept as written and every other `\dv` untouched; `floats` lists each value
  respelled as `normalizeLlvmEndKoreSpelling`'s does. An above-range or unreadable Float, or a
  `\dv` at an undeclared sort, throws, naming it.
- `definition.isNormalEnd(sort, finals, start)` tests that a written end of `start` is in normal
  form up to the names of its bound variables (a8, 2026-11-28 and 2026-11-30): `normalizeEnd` of
  it is the written finals each with its bound variables renamed, the start's free variables
  kept, and no law applied, the list's order not counted. A binder written `X` need not say
  `VarAlpha0`; an `\or` or `\bottom` final at `sort`, a final written twice, or a law left
  unapplied (`\and(t, \top)`) fails it.
- `endShapeViolation(sort, finals)` gives the first final that fails the shape of a final (a
  term, or an `\and` of exactly one term and conditions), as `{index, kind, operand, first,
  found, message}`, or `null`. It compares only the sorts connectives and predicates write; the
  rest of a sort check is `patternViolation`'s. It repairs nothing.

`definition.kompiledStart(module, pgmKore)` gives the start of a run of a kompiled text (a
`definition.kore` a kompile writes for the haskell or llvm backend, with `$PGM` its one
configuration variable) at a `pgm.kore` text `P` of the sort `S` of `$PGM`'s cast
(kk:t439-kompiled-start), as `{start, readings}`. The text is read as written: a module holding
an import after another of its sentences breaks kk:t415-import-order, which `validity()` reports
on the same text, and the call throws `import-order` (with `entry`, `module`, `import`) before
anything is built; it never moves the imports first. `start` is the constructor pattern's KORE
text, printed as `printKore` prints: the initializers' equations unfolded at the map binding
`$PGM` to `inj{S,KItem}(P)` in strict mode, so the initializer application is never returned in
its place. One equation more is applied, and only where that construction puts it: on the path
from the root of the right side of the initializer equation that looks `$PGM` up (the `<k>`
cell's) down to `P`, each application of a symbol the definition states as a projection is
replaced by what its equation's result variable matches in its argument. Kompiled texts carry no
`projection` attribute, so such a symbol is a function with no hook, no sort parameter and one
argument whose one equation is `f(X0) = V` under `\in(X0, L)`, `V` a variable of `L`, as
`project:S`'s is. So `<k>` holds `kseq(inj{S,KItem}(P), dotk)`; an application of the same form
inside `P`, or in a cell written without `$PGM`, stays as written; and one on that path whose
argument is no instance of `L` throws `unreduced`, naming the symbol. `<generatedCounter>` holds
what the text's `initGeneratedCounterCell` equation states. `readings` lists the registry readings
the start takes, each `{parameter, reading}` named exactly as the registry names it
(`start-counter`, `initializer-value`), for a caller to record as they are; a run of `start`
passes them unchanged as its request's `startReadings` (`execute` and every search: `search`,
`searchPaths`, `searchPattern`, `searchPatternPaths` and their `*Observed` forms), so
the run records `initializer-value` on every path in default mode and stops at the start, at
`open(start-counter)`, in strict mode, as krun's run of the same start does. Where no start is
built it throws a `KompiledStartError` whose `refusal.cause` names the cause: `program-text`,
`import-order`, `definition`, `program`, `program-sort`, `missing` (with `names`), `unreduced`,
or one per refusal of the
initializers (`no-top-cell-initializer`, `other-top-cell-initializer`,
`not-an-initializer-application`, `initializer-equations`, `initializer-condition`,
`recursive-initializer`, `map-passed-whole`, `lookup-key`, `map-under-connective`,
`sort-parameters`, `initializer-reading`), with the symbol at fault where there is one.

`entryExpectedEnds(entryDir)` reads the expected end that a catalogue entry's `entry.toml`
states (`krs/semantics/kore/SCHEMA.md` 2.3): one record for the strict end,
`[ruling.kore.end]`, with `assignment` `null`, and where `[ruling.kore.default_end]` stands
beside an open end, a second record whose `assignment` is its `readings`. Each record gives the
end's `kind` (`finals`, `nomodel`, `open`, `refused`, `unsupported`, `unwritable` or
`undetermined`), its `ids` (an open end's ids in written order; the ids of `nomodel`, a set of
entry ids written `nomodel = ["kk:a", ..]`, a non-empty array of distinct ids, a singleton
included, given sorted by code point, the old plain string read as the one-element set until
KRS re-records those ends; the one id of `refused`, the ticket of `unsupported`, the `entry` of `unwritable` or of `undetermined`, none for
`finals`), on an `unwritable` end only its `sort`, exactly as written (`unwritable = { sort,
entry }`, a table of exactly those two strings; the sort is checked as a string only;
`undetermined = { entry }`, for a text whose models disagree on the finals, is a table of exactly
that one string), `finals`, the number of patterns, and `patterns`, each
final in written order as
k-rust's KORE parser reads it, in `parseKore`'s form `{text, kore}` (its canonical text and its
KORE JSON v1 document; empty for an end of another kind), so a caller compares finals as patterns
and never reads their text itself. A final the parser does not read throws
`<entry>: [ruling.kore.end] finals[i] is not a KORE pattern: ...` (or `[ruling.kore.default_end]`).
An entry that states no `[ruling.kore.end]` gives `null`, never a list, so no end stated is told
apart from every stated end: the empty end (`finals = []`) is one record with `finals` 0 and no
pattern. A missing `entry.toml` or a malformed end throws, naming the entry.

`entryRulingStatus(entryDir)` reads the `status` of the `[ruling]` table of a catalogue entry's or
case's `entry.toml` (`krs/semantics/kore/SCHEMA.md`; its values there are `settled` and
`unsettled`) and gives it as written, or `null` where there is no `[ruling]` table or it has no
`status`. A missing or invalid `entry.toml`, a `[ruling]` that is no table and a `status` that is
no string (`<entry>: [ruling] status is a <type>, not a string`) throw, naming the entry.

`controlExpectedEnd(controlDir, readings = [])` reads, with the same reader, the end a native
control states in its `end.toml` (`krs/semantics/kore/native/README.md`, "Controls") under the set
of hypotheses `readings`. The file holds one or more `[[end]]` blocks, each an end of the same
forms (the same check of each final) and optionally `readings`, a list of distinct hypothesis ids
(`kk:<entry>#<reading>` or a later form, each compared whole); exactly one block is strict (no
`readings`, or `[]`), and no two blocks name one set. The record is the block whose `readings` are
the set asked for, compared as sets (the strict block for none), with `hypotheses`, its `readings`
in written order, `null` where the key is absent. A block whose readings are inadmissible states
`unsupported = "KK-…"`, given as `kind` `unsupported` with the ticket its one id. A missing
`end.toml`; an `end` that is a plain `[end]` table or no block; no strict block or two; two blocks
of one set; a key other than `module`, `argument`, `end`, `default_end` and `module_absent`; a
malformed end or readings; an id asked for twice; and a set no block names
(`<control>: end.toml has no [[end]] block under the readings [...]`) throw, naming the control.
The strict block is the text's end, whether or not the control states a `[default_end]`.

`controlExpectedEnds(controlDir)` reads a native control's ends in an entry's shape, as
`entryExpectedEnds` gives them: the strict block's end with `assignment` `null`, then, where the
`end.toml` states a top-level `[default_end]` (`krs/semantics/kore/native/README.md`, "A control's
default-mode end"), the end of its strict document in default mode, whose `assignment` is its
`defaults`, the registry readings it is taken under. `[default_end]` holds one end key and
`defaults`, a non-empty table of non-empty readings; without `defaults`, beside `module_absent`, or
beside `defaults` on the strict block it throws. It may stand beside a settled strict end, where a
registry departure decides a point the text settles; which row it names is checked by
`native/tools/expect.ts`, not here.

`krustDirectAnswerNative(definitionKore, moduleName, startKore, maxDepth, maxBreadth,
readingMode?, readings?)` gives krust's own record of a native case as the JSON of
`k_rust::direct_answer::RecordDocument` (`{answer, finals?, reason?, reasons?, cause?, readings,
parameter?, sort?, picks}`). A `nomodel` answer names its entries in `reasons`, in place of
`reason`: the set of their full ids, never empty, sorted by value in code-point order, each
`{value, kast, text}` (the K `String` element of the `Set` that kore.k's `nomodel(_)` holds, a
singleton included). An `undetermined` answer has no `finals`, and its `reason` is the entry with
its part, `kk:t423-unstated-fact-conditional-end (7)` (`{value, kast, text}`, the K `String` of
kore.k's `undetermined(String)`). `readings`, a list of hypothesis ids (`kk:<entry>#<reading>`, or
`kk:<entry>/<point>#<reading>` at an entry of several points), asks for the end under those named
readings: the run takes each at its point, in either `readingMode`, and the record's `readings`
lists them whole beside the readings the run took. Where krust cannot apply one (its code has no
path that takes that reading, the definition's load read the parameter by another reading, or a
step at it computes by another reading), `answer` is `could-not-apply`, with `cause` and
`parameter` (the registry parameter's name) and `readings` `[]`. A malformed list (an id that
names no open point or no reading of it, an entry of several points named without its point, two
readings of one point) throws. Every search's options take the same list as `readings`, a
pattern search's included.

`krustNomodelTermNative(entries)` (TypeScript: `nomodelTerm(entries)`) writes kore.k's answer
`nomodel(S)` as KAST JSON v4 (a `Kast` in TypeScript), `S` the K `Set` of the entries' full ids
`entries` (a nomodel record's `reasons`, by their `value`s), each the K `String` element the
record's `reasons` give, built by k-rust's one builder `k_rust::direct_answer::nomodel_term`. The
term is a function of the set: the ids' order and repetitions do not change it. `printKastNative`
(`printKast`) prints it. An empty `entries` throws: a theory has no model by at least one ruling.

`koreLexicalCensus(text)` counts, with k-rust-kore's own lexer, what parsing decodes or drops:
each escape sequence of KORE (`\"`, `\\`, `\n`, `\r`, `\t`, `\f`, `\x`, `\u`, `\U`) in the text's
string literals, zeros included, and its `//` and `/* */` comments. A text the lexer refuses, or a
literal that does not unquote, throws.

`koreSections(path)` returns the section headers of the K file at `path` (kore.k, for one) as
`{ path, blob, sections: [{ name, firstLine, ruleDashes }] }`, read by k-rust's outer parser
(`k_rust::outer::source_sections`): each `//` comment the parse reads as layout outside every
bubble, beginning its line, whose own body is whitespace, a rule of at least 32 dashes (a shorter rule is a sub-heading), whitespace
and a name (trailing whitespace and a whitespace-led run of 3 or more dashes trimmed). `blob` is the
git blob id of the bytes read. `koreSectionsOfText(path, text)` reads a text instead. An unreadable
file, or one the outer parser refuses, throws.

`replaceKoreAttributes(definitionText, edits)` returns the KORE definition text with the attribute
lists the edits name replaced, and every other byte (comments, whitespace, other sentences, other
lists) as written (`kore::splice`). An edit names the definition's own list (no `module`), a
module's (`module` alone), or a sentence's, by `module` and `index` (as `KoreDefinition.sentences`
counts it) or by `module`, the `name` it declares (sort, symbol, alias, imported module) and an
optional `kind`. Its `attributes` are KORE JSON terms, as `toJson()` gives a list's; the new list
is printed on one line by k-rust-kore's printer, over the parser's span of the old list, `[`
through `]`, and the result is parsed again and must read as the definition with exactly those
lists replaced. A comment inside a replaced list goes with it. A text that does not parse, a
module or sentence it does not have (named in the error), a name two sentences declare, and two
edits of one list throw.

`wrapRewriteSides(definitionText)` and `addHasDomainValues(definitionText)` are two rewrites of a
KORE definition's form that keep its meaning (`kore::form_rewrites`). Each returns
`{ text, applied }`: the new text, every byte outside the change as written, and one report per
place reached (`module`, `sentence` index). `wrapRewriteSides` writes each side `φ` of each
rewrite axiom as `\and{S}(\top{S}(), φ)`, `S` the rewrite's sort, which denotes what `φ` does in
every model. The rewrites of an axiom are its pattern, the right operand of an `\implies` and each
operand of an `\and` on that spine. A left side holding a requires clause, `\and{S}(L, Q)` with `Q`
an `\equals{T,S}(c, \dv{T}("true"))`, is not wrapped: its two operands are exchanged, giving
`\and{S}(Q, L)`, which denotes the same set since `\and` is commutative. A left side already
`\and{S}(Q, L)` is left as is. Each report gives the rewrite's index in the axiom, its `sort`, and
`left` and `right`, each `wrapped` or `already-wrapped` (a side already of that form, two
operands, is left as is). `left` may also be `requires-moved-first` or `requires-first`. Claims
are not touched. A `\rewrites` off the spine throws, naming the axiom. `addHasDomainValues`
appends `hasDomainValues{}()` to the attribute list of each sort declaration that carries a `hook`
attribute and lacks it, and reports the `sort`. A hookless sort is never touched. Both parse the
text written again, which must read as the definition with exactly the reported changes.

`markFreeConstructors(definitionText)` is a third rewrite of another kind: it does not keep the
text's meaning but takes a named hypothesis, `FREE_CONSTRUCTOR_HYPOTHESIS`
(`every-non-function-symbol-is-a-free-constructor`). It appends those of `constructor{}()`,
`functional{}()` and `injective{}()` it lacks, in that order, to each symbol declaration marked
neither `function` nor `constructor` whose own marks show no evaluation: a free constructor's
application denotes exactly one element and distinct argument tuples give distinct elements, so
all three state the one hypothesis. It returns `{ text, hypothesis, applied, left }`: `applied`
lists each declaration marked (`module`, `sentence`, `symbol`, `marks`, the attributes added in
order, and `hypothesis`); `hypothesis` is the hypothesis's name exactly when
`applied` is not empty, so an answer on `text` is recorded as holding under it, and `null` when
`text` is the input. `left` lists each unmarked declaration it left, with a `mark` and a `reason`
naming the symbol. `mark` is `hooked-symbol`, or the attribute `hook`, `sortInjection`,
`anywhere`, `assoc`, `comm`, `idem`, `unit`, `macro`, `macro-rec`, `alias` or `alias-rec`, each
showing the symbol evaluated; or `result-sort-hook`, for a declaration it would otherwise mark
(with no attribute, or only `functional`, `total`, `injective` and the like) whose result sort
carries a `hook` attribute: the hook fixes that sort's elements, and the hypothesis would make
the symbol one of the sort's generators. It throws, naming the sentence, at an unmarked declaration
with an attribute it does not classify, and where a symbol it would mark heads an operand of an
`\equals` on an axiom's spine, since the text then equates that symbol's applications; an
equation whose other operand is headed by a `function` symbol, or one left, states that symbol's
value and refuses nothing.

`kompileShape(definitionText)` is a conversion, not a rewrite: it writes a new control, the one
kompile writes for the same declarations as far as their constructors go, and returns
`{ text, applied, skipped, left, contradictions, readings }`. Each constructor (a symbol marked `constructor`,
or one `markFreeConstructors` would mark) gets the marks it lacks of `constructor{}()`, `functional{}()`
and `injective{}()`, and after the module's last sentence come kompile's axioms in its order:
per constructor its functional axiom, for arity above 0 its injectivity axiom, and a no-confusion
axiom with each later constructor of its sort; then per sort a no-junk axiom. The text written
states these itself, so it takes no hypothesis beyond the t397 default reading below, which
`readings` records wherever it is taken; `applied` lists every mark and axiom added
(`module`, `sentence`, `symbol`, `other`, `sort`, `added`). An axiom the text already states is
given kompile's attribute (`functional-attribute`, `constructor-attribute`) instead of being
written twice, so a second run adds nothing. A sort that may hold other elements (domain values,
a `\dv` of it in the text) gets no no-junk axiom and is listed in `skipped`. A symbol marked
neither way whose result sort carries a `hook` attribute is no constructor, as for
`markFreeConstructors`: it is left unmarked and listed in `left` (`result-sort-hook`, with the
reason), and so is an anywhere symbol at such a sort. No axiom is written for either but its
functional axiom where its declaration carries `functional{}()`: the attribute read as that
axiom, by kk:t397-functional-attribute-alone's default reading `functional-axiom`, which gives
each application one element of the sort and adds no generator. `readings` lists that reading
by its catalogue id, `kk:t397-functional-attribute-alone#functional-axiom` (functional{}() read
as its functional axiom (t397 default)), exactly when `applied` names a symbol of `left`, and is
`[]` otherwise. Kompile's sort
injection `inj{From, To}(From) : To [sortInjection{}()]` is shaped too: the subsort relation is
the one the text's subsort axioms (`[subsort{A, B}()]`) state, the injection composition axiom is
written (`injection-composition-axiom`), and a sort's no-junk axiom takes a disjunct
`\exists{S}(Val:A, inj{A, S}(Val:A))` per sort below it in the transitive closure. An anywhere
symbol declared as kompile declares an overloading symbol (`anywhere{}()`, `functional{}()`,
`injective{}()`, no `constructor` or `total`) gets every axiom a constructor gets and no mark, and
an axiom whose `symbol-overload` attribute names it must be kompile's overload equation
`f(K0, inj(K1), …) = g(K0, K1, …)`. Where `g` is a constructor of `f`'s sort, the control then
holds both that equation and the no-confusion axiom between `f` and `g`, which deny each other
wherever `g`'s argument sorts are inhabited (kompile writes both). Each such pair is listed in
`contradictions` (`module`, `sentence`: the equation's, `symbol`: `f`, `other`: `g`, `sort`:
`f`'s, `kind`: `overload-vs-no-confusion`), inhabitation untested, on every run including a run
on the function's own output (unlike `applied`, which that run leaves empty), so a consumer does
not take such a control as consistent unruled. A function marked `idem{}()` or `unit{}(u())` gets the law
axioms those marks state (`idem-axiom`, `unit-axiom`, before its functional axiom), and one marked
`assoc{}()` the associativity axiom (`assoc-axiom`); kompile writes no `assoc` mark, so that axiom
is never inferred. It throws,
naming the sentence, for a text of other than one module, a symbol of another class (hooked,
collection laws, macros, an injection or anywhere symbol declared otherwise; `unit` or `idem` on
a symbol not marked function, whose law kompile writes only for functions; a law on a function
not of one sort `S × S → S`, or with a unit not a constant of `S`), an axiom equating a
constructor's applications, another axiom carrying an anywhere symbol's overload attribute, and a
subsort relation kompile would not state (a `subsort` attribute
off kompile's subsort axiom, a cycle, `inj` applied outside the closure, a constructor named as an
overloading symbol).

Three exports serve running a native case on the LLVM backend (`k_rust::llvm_wrap`).
`addKPrelude(definitionText)` returns `{ text, applied }` with the declarations of `SortK`,
`SortKItem` and `inj` (`sortInjection{}()`) and `inj`'s `simplification` axiom, taken from the KORE
prelude krust emits, written at the start of the case's one module; each report gives the
`sentence` index in the text written, its `kind` and the `name` it declares (`null` for the axiom).
A sentence the case already holds, equal as a KORE sentence (attributes in the same order), is not
written again and is reported with kind `reused` at its index in the text written; when nothing is
written the text comes back unchanged. A text with other than one module, or declaring `inj`,
`kseq`, `dotk`, `SortK` or `SortKItem` other than by one sentence equal to the prelude's, throws,
naming each.
`statedFactAxioms(definitionText)` lists each axiom holding no `\rewrites` as
`{module, sentence, fact, erratum, silence}`: `fact` is what `kore::stated_facts::stated_fact`
recognises it as (`{form, symbols}`, `form` one of `one-value`, `apart`, `one-way`) or `null`;
`erratum` and `silence` name a reason it states none. `normalizeLlvmEnd(definitionText, endText)`
reads one end pattern LLVM wrote as `{ finals, floats }`: the operands of an
`\or{SortGeneratedTopCell{}}` (else the pattern itself) as a set of KORE JSON v1 documents, each
once in one order, with each `\dv` at a sort hooked to `FLOAT.Float` in its canonical text, and
`floats` listing each value respelled. A `\dv` at an undeclared sort, or a Float text with no
canonical text, throws, naming it. `normalizeLlvmEndKoreSpelling(definitionText, endText)` is
the same with each Float `\dv` in kore.k's spelling of its value (below), a NaN or an infinity
kept as written. `koreKFloatText(literal)` gives kore.k's spelling of the value
a Float literal names (`k_rust_domain::kore_k_float_text`: its exact decimal expansion and the
suffix `pNxM`, `1.5e3` giving `1500.0p53x11`) as `{ text }`, or `{ refused, reason }` with
`refused` one of `nan`, `infinity` and `unreadable`; it never throws. An above-range literal is a
`text` too: its own rational's exact decimal, unrounded, and `pNxM` (`1.0e39f` gives `1` and 39
zeros, then `.0p24x8`); writing it adds no size bound, so a huge exponent meets the process's
memory bound (the reading still declines a literal beyond `MAX_FLOAT_CANONICAL_BITS`, or with a
decimal exponent of more than 20 digits, as `unreadable`).

`erratumSentences(definitionText, moduleName)` reports the sentences of the module `moduleName`
and of every module it imports, transitively, that k-rust-kore's errata matcher
(`kore::errata::matching`, each sentence read in the whole text) names: one
`{entry, module, sentenceIndex, text}` per sentence, with the id of the catalogue entry that rules
it, the module that writes it, its position among that module's sentences (from 0, every kind
counted, as `KoreDefinition.sentences` counts), and its print by `printKore`'s printer. Modules
come in the text's order and sentences in their module's; a text with no such sentence gives
`[]`. A text that does not parse, a module name the text does not declare, and an import of a
module the text does not declare throw. The matcher is the one krust's emission calls, on the
axioms it generates in the theory it emits, to leave a sentence out, so in a text krust writes
the list is expected to be empty (a text recorded before the matcher named a form may still hold
it), and an erratum the matcher learns to name is reported without a change here. The backend, loading a text, leaves out
through the same matcher only the cell collection no-junk sentences; it keeps the idempotent set
concatenation axiom, which it drops by its `idem` tag instead.

`hookParts(hook)` splits a hook attribute's value (`INT.add`) where krust's dispatch splits it,
at the first `.`, into `namespace` and `name`, with `dispatched`, whether krust's dispatch
evaluates it under the default hook table (false for a sort's hook such as `INT.Int`, and for a
name the dispatch refuses by name). It is `null` where krust's code names no namespace for the
string: no `.`, an empty name, or a namespace neither the backend's dispatch nor the frontend's
list of K's builtin hook namespaces names.
`hookPartsAll(hooks)` maps it over a list, with `{hook, unknown: true}` for a `null`.

## K terms against a compiled definition

```typescript
import { RunnableDefinition, kastFirstDifference, kastSequenceItems, kastTokens } from '@midnightntwrk/k-rust'

const definition = RunnableDefinition.open('path/to/kcompiled')   // a `krust kcompile` directory
const program = definition.parseProgram(programText, { sort: 'Pgm' })
const kore = definition.programKore(programText, { sort: 'Pgm' })
const target = definition.patternKore(patternText)
const result = definition.koreToKast(target.kore)                 // text is null where KAST text cannot spell it
const cells = definition.cells(result.kast, 'k')
```

`RunnableDefinition` reads programs and patterns as `krust kast --definition DIR` and
`krun --definition DIR` read them: `parseProgram` with the syntax module, `programKore` typed as
krun types `$PGM`, `patternKore` compiled as `krun --pattern` compiles one, and `koreToKast` as
krun reads its result back. `cells` finds the applications of the labels the definition declares
as cells, named by their declared syntax, with their paths.

`canonicalTerm(kast)` is the one way to compare two terms of a definition, such as two answers:
the term is read into the KORE pattern it denotes, its collections are put in the canonical form
of `KoreDefinition.orderCollections` under the laws the definition's `definition.kore` declares by
hook attribute (a Set's or Map's operands ordered, a List's kept, units dropped, nothing merged),
and the pattern is read back as KAST. Two terms are equal by those laws exactly where their
canonical `text`s are equal; `kore` is the canonical pattern, printed. For an answer of the native
`kore.k` (`krs/semantics/kore/native/kore.k`, `syntax Answer`), `kore` is the Answer-sorted term:
the content of `<answer>` as an answer's text is read there (kink's `read_cell`, which compiles
`<answer> TEXT </answer>` as `patternKore` does) less the computation around it, the injection
into `KItem` and the `.K` that follows (`crates/k-rust/tests/canonical_answer_cell.rs`). That is
`cell_kore`, the canonical bytes of an answer cell.

`korePatternOf(kast, sort)` is the route back from a term of a grammar that spells KORE, such as
the native kore.k's (`krs/semantics/kore/native/kore-syntax.k`), to the KORE pattern it spells:
an element of a kore.k `done(S)` answer at `KorePattern` becomes the KORE pattern a direct leg
compares with. The term is written back as text through the syntax module's own productions,
with no label named by the route: each production's terminals and children in order, separated
by one space, an injection as nothing, a user list as its elements and separators and the empty
list as no text, a token as its text. The text must read back, with the program parser at `sort`,
as the same term, and is then parsed as KORE (`k_rust::unparse::kore_pattern_of`). A term the
grammar cannot write throws with its cause: a variable, a label no syntax-module production builds
(a main-module function such as kore.k's `side`), a term whose sort is not `sort` or below it, or
a text that reads back otherwise.

The KAST functions need no definition. A path is one child step per level, as the term's
children are stepped (annotations are not nodes):

- `kastFirstDifference(a, b)`: the path of the first node, in pre-order, where two terms differ,
  or `null` when they are equal (annotations aside).
- `kastSequenceItems(kast)`: the items of a computation, with `~>` flattened and `.K` empty.
- `kastTokens(kast, sort?)`: the tokens, with their sort and path.
- `kastApply(label, args)` and `kastToken(text, sort)`: a term built from its parts, an application
  of a K label and a token of a K sort, so a script builds K terms by binding calls and never as
  text. `printKast` prints one; its text reads back as the same term, and as the cell content of a
  pattern it reads as the term written by hand in the definition's syntax.
- `nomodelTerm(entries)`: kore.k's answer `nomodel(S)`, `S` the K `Set` of the entries' ids, a
  function of the set (`krustNomodelTermNative`, above); an empty list throws.
- `kastStringValue(token)`: the value of a K `String` token, its quotes removed and each escape
  decoded by k-rust's decoder of K's `String` literals (the one by which a token of a sort hooked
  `STRING.String` denotes its value), so a script never unquotes a token itself. The token must be
  of K's prelude sort `String`: a term that is no token, a token of another sort (a user sort
  hooked `STRING.String` included, since no definition is given), and a literal with an escape K
  does not define throw, naming the cause (`not a String token: ...`, `the String token does not
  decode: ...`).

## Fuzzing example

`runFuzzCampaign` runs one `krust fuzz` campaign of the [`k-rust-fuzz`](../k-rust-fuzz/README.md)
library in one call: it compiles the definition, crafts values for the program's holes until the
budget is spent or a concrete re-run confirms a witness, and returns the report. The campaign
specification is the library's JSON, with kebab-case fields; `json` is the report's canonical text
(schema `krust-fuzz-report`, version 10), and `report` the same document parsed.

```typescript
import { runFuzzCampaign } from '@midnightntwrk/k-rust'

const { report } = runFuzzCampaign({
  definition: impDefinition, // the IMP semantics, with module IMP-SYNTAX
  moduleName: 'IMP',
  includePrelude: true,
  campaign: {
    program: {
      program: { name: 'le.imp', text: leProgram, 'start-sort': 'Pgm' },
      'config-vars': [],
    },
    holes: [
      { name: 'X', sort: 'Int', location: { kind: 'span', program: 'le.imp', find: 'x = 3;', literal: '3' } },
      { name: 'Y', sort: 'Int', location: { kind: 'span', program: 'le.imp', find: 'y = 5;', literal: '5' } },
    ],
    target: {
      kind: {
        kind: 'pattern',
        pattern: '<k> .K </k> <state> (#token("r", "Id") |-> R:Int) _:Map </state> requires R =/=Int 1',
        at: 'final',
      },
      'run-to-completion': false,
      'negated-property': true,
    },
    seed: '24301',
    identity: { 'k-rust-revision': 'my-build' },
    budget: { cases: '64' },
  },
})

if (report.outcome.status === 'witness-found') {
  console.log(report.outcome.witness.first.holes.map(hole => hole.value))
}
```

`options`, `proposers` and `bounds` are partial: each field given replaces the library default, and
an unknown field throws, at any depth of the specification (a misspelt `constraints` of a hole
throws rather than leaving the hole unconstrained). The seed, the rejection cap and the budget's limit are canonical decimal
strings. The default proposer is blind generation alone; `proposers: { weights: { blind: 1,
dictionary: 1 } }` adds the dictionary, which draws values from the literals of the rules
before the target, and the report then records its parameters in `identity.dictionary`. A `mutant` definition, with the same fields as the baseline's, is given exactly for a
differential target. Observer targets are library-only. A campaign that runs returns its report
whatever its outcome, and "no witness found" is never a proof that none exists; a malformed
specification, a definition that does not compile, and a campaign the library refuses throw.

The call is synchronous and holds the calling thread until the campaign ends; nothing cancels it,
so bound it with the budget and the case options (`max-work`, `max-depth`, and
`safety-limit-ms` for a per-case wall-clock limit), and call it from a worker thread in
latency-sensitive applications. Without `safety-limit-ms` (the library default is none), a step
whose function evaluation never terminates holds the calling thread for good.

The compilation and the campaign run on a thread of the binding with a 256 MiB stack, as
`krust fuzz` does, whichever thread calls: the backend stops a step for lack of stack from the
stack that remains, so the outcome would otherwise depend on the caller's thread. The report
records that size as `identity.thread-stack-size`, and a campaign that sets the field throws.
Without an `identity`, the report's `k-rust-revision` is the build identity of the k-rust this
package links (`<version>+src.<digest of its sources>`, as `krust-fuzz --version` prints it). A
panic inside the campaign, which would be a k-rust defect, throws an error rather than ending
the process. `includePrelude` defaults to `true` here, as `krust kcompile` loads the prelude.
