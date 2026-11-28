# N1: the universe ledger

N1 is the denominator for "complete" (GOAL-DAG node N1): one row per KORE construct, each with a state and the corpus columns of the owner's definition of done (ruled, case, kore.k's answer, mutants, reference answers; "The corpus columns" below).
A census ties every catalogue entry to the rows its text exercises, and the uncovered list is what is left on either side.

Slice 1 gave the grammar, validity and attribute-key rows, the census tie and the uncovered list.
Slice 2, partial, adds the hook rows and the declaration rows, each hook row with its family and dispatch from the binding's `hookParts`.
The comparison of the per-family counts with `native/HOOK-PLAN.md` section 2 is pending (below, "Hook rows").

| file | what it is |
| --- | --- |
| `ROWS.toml` | the hand rows: 49 grammar rows and 19 validity rows from `haskell-backend/docs/kore-syntax.md` (K 7.1.337), each grammar row's and validity row's `name` (the value an entry's `[rules].grammar` or `[rules].validity` names it by), and the attribute names of `docs/user_manual.md`'s Attribute Index; the W hook names (`[world]`) |
| `universe.k` | the universe text: one module importing every builtin module of K 7.1.337 a semantic module can import; its header lists the 32 modules left out and why |
| `universe-concrete.k` | the second universe text: the two `[concrete]` modules `universe.k`'s haskell compile leaves out, kompiled for the llvm backend (below, "The universe texts") |
| `kompiled.toml` | N1's own build table: the universe text's one row, apart from the catalogue's index |
| `n1.ts` | generates `N1.json`; `--check` regenerates and compares |
| `N1.json` | the rows (hook and declaration rows included), the attribute keys, the census and the uncovered list, with counts |

## Regenerate and check

```sh
bun n1/n1.ts            # from krs/semantics/kore; writes n1/N1.json
bun n1/n1.ts --check    # exit 1 on a difference, naming the first JSON path that differs
node n1/n1.ts --check   # the same under Node (erasable TypeScript only)
```

The gate `kore-native-documents` (`scripts/gates.toml`, `native/check-documents.sh`) runs `--check` under bun, on a binding it builds.

The binding is the directory `K_RUST_NAPI` names (a built `crates/k-rust-napi`), else this checkout's; only its native functions are called.
The catalogue's cache root is the one `tools/excerpt.ts` resolves (`KK_KOMPILED` moves it); the universe build has a root of its own (below).
It reads every compiled text of the catalogue, so a run takes about a minute and a half.
It never kompiles. The binding loader, the TOML reader, the current kore-k reader, the JSON comparison and the layout are imported from `native/n3/n3.ts`, which runs only as the entry script.

**What turns `--check` red.** N1.json records every key it reads, so it is stale, and `--check` fails, after:
- every catalogue lane that adds an entry or re-kompiles one (a new or changed `kompiled.toml` row, a new entry directory);
- every `kore.k` re-cut (a new current row in `native/kompiled.toml`);
- an edit to `ROWS.toml`, `universe.k` or `universe-concrete.k`.

The one regeneration command, from `krs/semantics/kore`, is `bun n1/n1.ts`. Commit the regenerated `N1.json` with the change that made it stale.

## Sources and keys

Every cache entry is refused unless its sha256 is its row's `definition_kore_sha256`, and `N1.json`'s `source` records each key, so a rebuilt text shows as a `--check` difference.

- **The universe:** `n1/kompiled.toml` row `universe`, its one file `n1/universe.k` (checked against `file_sha256` and the key rule). It is no catalogue entry, so it is not in the catalogue's index, and its build lives under N1's own cache root: `KK_KOMPILED_N1`, by default the directory `kk-kompiled-n1` beside the catalogue's cache root, at `<root>/<pin>/<key>/definition.kore`. Nothing that globs the catalogue's cache sees it.
- **The empty module:** `kompiled.toml` row `empty-module` (its `text` checked the same way).
- **Native `kore.k`:** `native/kompiled.toml`'s current `kore-k` row (N3's text), read by `n3.ts`.
- **The catalogue:** one row per kompiled entry; the entry directories `cases/*` and `texts/*`, read by file name only (no `entry.toml` is parsed).

## The universe text and its kompile

`universe.k` imports 71 of the 103 modules the builtin files declare (`kast.md` 4 of 30, `domains.md` 52 of 57, `ffi.md` 2, `json.md` 2, `rat.md` 5, `substitution.md` 4 of 5, `timer.md` 1, `unification.k` 1).
Left out, each with the builtin text's reason in the file's header:
- `kast.md`'s 23 implementation modules (`kast.md:15-18`);
- `DEFAULT-LAYOUT`, a parsing module;
- `K-AMBIGUITIES` and `K-LOCATIONS`, parser-feature modules;
- the two `*-STREAM` modules;
- the two `-PROGRAM-PARSING` token modules;
- the two `[concrete]` modules, which the haskell backend leaves out. So the BUFFER hooks are absent from this compile; they come from the second text (below).

It was kompiled by the census recipe: `kompile --backend haskell universe.k -o out` in the fixed run directory the catalogue's `kompiled.toml` header names, under a 24 GiB address-space limit, at nice 19. It took three runs; each rerun had a stated reason:
1. Key `cd123fbf…`, exit 113, no definition. `DEFAULT-LAYOUT`'s three `#Layout` productions are regular expressions with neither `token` nor `symbol` (`kast.md:511-513`), so they became three symbols with one generated name (kore-syntax.md:309).
2. Key `c883cae1…`, exit 113. The frontend wrote a definition (sha `7530704c…`), and the haskell backend's check refused it: "Cannot define constructor Lbl'Hash'location with variable result sort". Through the binding, `#location` and `amb` are its only constructors whose result sort is a sort variable. The binding's `validity()` finds the text valid by kore-syntax.md's conditions.
3. Key `ee0af92d…`, exit 0, the row. Its compiled text: 37 sorts, 540 symbols, 3592 axioms, 3 aliases, 296 distinct hook strings, 32 attribute keys.

The builds of runs 1 and 2 were deleted from the cache. Run 3's build was first cached under the catalogue's root and then moved, unrebuilt, to N1's root.

### The universe texts

A `[concrete]` module is included only in concrete backends (`user_manual.md:3098`), so the haskell compile of `universe.k` leaves out `STRING-BUFFER-HOOKED` (`domains.md:1968-1976`) and `BYTES-CONCRETE` (`domains.md:2227-2229`, empty). That is a fact about the haskell backend, not about K, so the ledger counts them from a second text (a8, 2026-11-28):
- `universe-concrete.k` imports `STRING-BUFFER` and `BYTES`, which reach the two modules as K's own modules reach them;
- it is `n1/kompiled.toml` row `universe-concrete`, `kompile --backend llvm universe-concrete.k -o out` (the llvm backend is a concrete one), kompiled by the same recipe in `/tmp/kk-kompile/universe-concrete/` under a 16 GiB user scope at nice 19: exit 0, 12 s. `--backend kore` writes no `definition.kore`, so it cannot serve;
- n1.ts reads both. A hook name both declare keeps the haskell compile's declarations, and a sort both declare is one row whose hook is the one either gives: the haskell compile declares `SortStringBuffer` hookless (through `STRING-BUFFER-IN-K [symbolic]`), the concrete one with `BUFFER.StringBuffer`. Two different hooks for one sort are refused. The concrete compile's Source strings join the builtin set, and its attribute keys are counted as `seenIn.universeConcrete`;
- it adds the four BUFFER hook rows (296 to 300; `counts.universeConcrete.hooksOnlyHere`) and StringBuffer's sort hook; no attribute key and no sort is new.

## Rows

| group | rows | tied by |
| --- | --- | --- |
| grammar | 49 | 24 pattern forms (the 20 of kore-syntax.md:186-213, element and set variables, application, string literal), 2 sort forms, 8 sentence kinds, attributes, definition, module, 9 escapes, a string literal's raw character (kore-syntax.md:17-29, the condition `RawCharacterInLiteral`), 2 comment forms |
| validity | 19 | 13 definition conditions (condition 3 as two) and 6 pattern conditions, kore-syntax.md:303-331, each named by its own label (`'definition 1a'`, `'pattern 4'`; `../SCHEMA.md` 2.5); the entries that rule them follow `native/README.md`'s map |
| attribute key | 42 | one per attribute key in any compiled text: the universe, native `kore.k` and every catalogue entry's cached text, with where each was seen |
| hook | 300 | one per hook name the two universe compiles declare (below, "Hook rows") |
| declaration | 37 | one per sort the two universe compiles declare, with its sort hook if any (12 have one) |

### Ties

A row has two kinds of tie, and only one covers it (owner and k-rust-a8, 2026-11-28):
- **Ruled** (the row's `entries`, counted by kind in `byTie`): an entry rules the row when it names the construct in its `[rules]` table or its `[ruling].hook` (`../SCHEMA.md` 2.5, "What an entry rules"), joined by whole-value equality to the row's key (a grammar or validity row's `name` in `ROWS.toml`, a hook name, an attribute key, a sort's KORE name). An entry's claim is the only ruled tie: `ROWS.toml` holds none, and `n1.ts` refuses a row key it does not know. Until 2026-11-28 `ROWS.toml` also held hand ties (`entries = [...]`), written before `[rules]` existed, for the validity rows, the comments (t106), the raw character (t492), `\mu`/`\nu` (t690), the assoc forms (t691) and claim (t692); they moved into those entries' `[rules]` (`grammar`, and `validity` for t412 and t414-t419), each row ruled by the same entries as before. A hand row's `state` (`"ruled refusal"`) applies while an entry rules it. A row is covered only by a ruled tie: `counts.rowsRuled` is the headline.
- **Exercised** (the row's `exercisedBy`): the entry's own text holds the construct, a computed fact of the census. It moves no coverage. It says where cases exist, and it checks the claims: a claim of an entry with a text of its own that the text does not exercise is listed in `uncovered.claimsNotExercised`, and a claimed name that is no row's key in `uncovered.claimsWithNoRow`. The computed facts are:
  - a JSON tag of the binding's sentence JSON, in a sentence's body (its attributes' tags are recorded apart and exercise no row);
  - a sentence kind;
  - for a hand-written KORE text, its definition and modules, and the condition the binding's `validity()` names;
  - an attribute key;
  - a hook the entry's own sentences declare or apply (a sort's declaration row is exercised as its sort hook's row is).

  No computed fact sees an escape or a comment (the binding gives a literal's decoded value and drops comments), nor a sort with no sort hook, so a claim of one is not checked.

Until 2026-11-28 the two were one tie, and "tied" counted 339 rows. 146 of those were exercised and ruled by no entry.

### State

Superseded by the corpus columns (below): a row's `state` is the hand state of slice 1, kept as it was, and the columns are the measure.

A row's state is one of: case, ruled refusal, "stated, not executed", open.
- **The rule (a8, citing NORTH-STAR:64):** an answer of unsupported never marks a row, family or entry covered; it counts as open. A row whose only tie is an unsupported end is open. Kills from programs that end unsupported stand as kills and move no coverage.
- Whether a case's expected end is unsupported is written only in K text (`case.toml`'s `ends`, `entry.toml`'s `interpreter`), which no script here may read. So slice 1 credits no row with "case" from its case ties: every computed row is open, with its case and text ties counted.
- The validity rows, and the grammar row `g-string-literal-raw-character`, are "ruled refusal" (`ROWS.toml`): their entries rule that a text failing the condition is refused, an end that is a refusal, not unsupported.
- "stated, not executed" needs `kore.k`'s answers, so it is not used yet.

The done-parts are the columns of each row's `done` (below, "The corpus columns").

### The corpus columns

The owner's definition of done (DECISIONS.md, "When the corpus is done", 2026-11-28): a row is complete when it is ruled, has a case, kore.k answers it by its decision, its mutants are killed, and reference K's answers are recorded, from both Haskell and LLVM. krust and KCore are not columns. Each column is joined from committed outputs (KK-LEDGER′, a8); n1.ts runs nothing.

| column (`done.`) | what it holds | from |
| --- | --- | --- |
| `ruled` | the number of entries that rule the row | the entries' claims ("Ties") |
| `case.programs` | the row's cases: kink's programs (strict documents) that cite an entry ruling the row and whose text holds the row's construct by the census's facts | below |
| `case.byCitationOnly` | true at a row no computed fact can exercise (`uncomputed`: escapes, comments, hookless sorts): its cases are taken by citation alone | |
| `koreK` | the row's cases split by kore.k's answer: `decided`, `differs`, `ticket`, `open`, `no-record` | below |
| `mutants` | `state` (`none owed`, `covered`, `uncovered`, `no record`), the number of reading ids, the uncovered ids, the entries with readings but no baseline row | `native/READINGS-BASELINE.toml` |
| `reference.haskell`, `reference.llvm` | the row's cases whose entry's `evidence.json` records that implementation's finals; `haskellError`, `llvmError` those where it records an `error` (a recorded answer too) | `evidence.json` (`tools/case.py`) |

- **Programs.** The four patterns of `native/FLOW.toml` (checked present), the strict document `kore-k.toml` of each:
  - `texts/<id>/` and `cases/<id>/`: cite the entry, and a case also each id of its `rests_on`; the text is the entry's (its census facts).
  - `malformed/<n>/`: cite the full ids its `end.toml` end names; the text is `<n>.kore`, read by the binding.
  - `native/controls/<c>/`: cite each entry whose full id `kk:<id>` its `end.toml` `argument` holds whole (the next character is none of an id's), and the ids its strict end names; the text is `<c>.kore`. The strict block is the `[[end]]` with no `readings`.
  - A program's start is not read: a construct only its start applies does not make it a case.
  - A hook row's construct is held where a sentence applies the hook, or, for a sort's hook, where a sort declares it; a symbol hook declared and never applied is not held.
- **kore.k's answer**, by the key of the program's end, never its K text, and by `native/kink.lock`'s `[compare]` verdict of view `answer` (kore.k's recorded run: the reference leg against krust's kcompile of kore.k): `unsupported`, a program a `[[waiver]] check = "expectation"` of FLOW.toml excuses, or a verdict `agree-incomplete` (both legs end at the declared incomplete end) is `ticket`; `open` with no decided default in it (a control's `defaults`, an entry's `default_end`) is `open`; otherwise no verdict is `no-record`, `equal` is `decided`, and any other verdict `differs`. Whether kore.k's end meets the document's expectation is kink's `expectation` member of its run documents (kink-flow's README, "Expectations"), which the lock does not keep: `decided` says the expectation is a decision and kore.k's answer is recorded and agrees across the two legs.
- **Mutants** are the reading mutants only: an entry's reading ids (`kk:<entry>#<r>`, `kk:<entry>/<p>#<r>`, the entry before the first `#` or `/`) with their baseline status; covered is `covered-by-default`, `covered-by-mutant`, `covered-with-recorded`, `recorded-no-mutation`, `equivalent` and `distinguishing-control`. A settled entry owes none. The construct mutants of `native/MUTATIONS.toml` (`validity-unchecked`, the hook mutants) carry no row: `native/PREMISES.toml` names premises, not rows, so no row sees them.
- **Reference** is recorded, not agreed: whether the finals agree with the ruling is `tools/check.py`'s per-case standing, which it prints and does not write. `reference-k-kore-k` (reference K running kore.k) is kore.k's provenance, not a reference column, and `reference-k-direct` has no committed answers.
- `counts.columns` counts the ruled rows per column (`koreKTicketOnly` and `koreKNoRecordOnly`: rows with no decided case whose cases are tickets, or have no record; `referenceHaskellError`, `referenceLlvmError`: rows whose only recorded answer of that implementation is an error), and `complete` the rows with a decided case, mutants `none owed` or `covered`, and both references recorded. `caseHeldUncited` counts the ruled rows with no case whose construct some program's text holds: a citation is missing there, not a program (`uncovered.rowsHeldUncited` lists them). `counts.programs` counts the programs by answer; `uncovered.programsCitingNothing` lists a program that cites no entry.
- `--check` now reads `native/kink.lock`, `native/FLOW.toml`, `native/READINGS-BASELINE.toml`, every control's and malformed program's `end.toml` and text, and the entries' `evidence.json`: a change to any of them needs N1.json regenerated.

### Hook rows and declaration rows

Both come from the universe's compile through the binding: each hooked sort's or symbol's `hook{}("H")` value, taken whole, and each sort declaration. Hook and declaration rows have the same keys as the other rows. The keys specific to them are under `detail`.

| key | hook row (`h:<hook>`, group `hook`) | declaration row (`d:<sort>`, group `declaration`) |
| --- | --- | --- |
| `construct` | the hook name, whole | the sort's KORE name |
| `family` | the hook's namespace from the binding's `hookParts`, or `unknown` (below) | `sort` |
| `detail.dispatched` | whether krust's dispatch evaluates the hook, from the same answer, or `unknown` | |
| `detail.class` | `W` where `ROWS.toml`'s `[world]` names the hook, else `P` | |
| `detail.declarations` | each declaration carrying the hook: its `kind` (`Sort` or `Symbol`), its KORE `name`, and `total` (it carries an attribute key the binding decodes as `total`) | |
| `detail.hook` | | its sort hook, or null |
| `locator` | the universe compile | the universe compile and the module holding the sort |

- **Counts:** 300 names and 302 declarations, 12 sorts and 290 symbols; the four BUFFER names are the concrete compile's. IO.traceTerm and STRING.string2token are declared twice each, so `total` is recorded per declaration (145 carry it). 42 names are W.
- **Class:** `native/HOOK-PLAN.md` names the W hooks in sections 4 (b), 6.1 and 7. Section 7 names FFI, TIMER and UNIFICATION as whole families, so their names come from their builtin files (`ROWS.toml`'s `[world]` comment). Every other name is P. n1.ts refuses a W name that is no hook name of the compile.
- **Ties** (above, "Ties"):
  - an entry rules a hook row when its `[ruling].hook` or `[rules].hook` names the hook, whole. A hook-value entry (`form = "hook-value"`) carries `[ruling].hook` by its form. An entry of another form, or an unsettled one, carries it where its sentences or its ruling state the hook's value at some argument, judged by its words (KDHOOKTIE: a bare mention ties nothing, nor does a value an entry uses as a premise while saying it does not rule it). Until 2026-11-28 `ROWS.toml` held a hand copy of these lists, `[[hookValue]]`. It equalled the entries' fields at its 91 entries, missed three (t527, t528, t713), and is retired: the ledger reads the entries. t474's four BUFFER names have no hook row, the universe leaving out the `[concrete]` module, and are listed in `claimsWithNoRow`;
  - an entry exercises a hook row when its own sentences declare or apply the hook: the census's `hooksDeclared` and `hooksApplied`, joined by whole name;
  - a declaration row is ruled by an entry whose `[rules].sort` names the sort or that rules its sort hook, and is exercised as its sort hook's row is.
- **Family.** a8 ruled that families are keyed by **hook namespace**, given by the binding's `hookParts(hook) -> { namespace, name, dispatched } | null`.
  - The recorded compile cannot give the family otherwise. It flattens every builtin module into its main module, so no declaration states the K module that declares it. The hook name is never split here.
  - n1.ts calls the native `hookPartsNative` once per hook name (the function the binding's `hookPartsAll` maps over; n1.ts loads only native functions). `family` is the answer's `namespace` and `dispatched` the same answer's. A null answer, `hookPartsAll`'s `unknown: true`, is `unknown` in both columns; `counts.hooks.unknownFamily` lists those names (one: `KVAR.KVar`, a namespace krust's code does not name).
  - The tie does not depend on the family: a hook row is tied by its whole hook name, so filling the family moved no tie.
  - `counts.hooks.families` gives, per family: its names, the names ruled and exercised, and the names dispatched, not dispatched and W.
  - Pending: the comparison of these counts with HOOK-PLAN section 2's table (316 names over all builtin files, 278 in `domains.md`).

## The census

Each entry gets one class:

| class | what it means |
| --- | --- |
| `kompiled` | the entry's `kompiled.toml` row (which decides first, whatever its K file is named) has exit 0 and a cached text; the census reads its residue (below) |
| `kore-text` | a hand-written KORE text; the census reads the whole file |
| `rejected` | kompile refused the K text, so there is no compiled text |
| `declaration` | the entry quotes a declaration and has no text; it exercises no row, and rules the rows its claims name |
| `no-row` | a K text with no `kompiled.toml` row |

For each entry the census records:
- the sentence kinds, the binding's JSON tags, the attribute keys;
- the hooks its sentences declare, and the hooks of the symbols its axioms apply (joined to the declarations by exact name);
- its claims (`[rules]` and `[ruling].hook`), the rows it rules (`rules`) and the rows it exercises (`exercises`).

**An entry's text (the one judgement call).** A kompiled entry's sentences are those of its main module that meet both conditions:
1. They carry no Source attribute, or one whose string is not a member of the builtin compiles' Source-string set. The builtin compiles are the empty module and the universe, every sentence of every module.
2. They are equal to no sentence of the empty module's main module (`koreSentencesEqual`, Source and Location dropped).

The Source string is used only as an opaque key, by whole-value set membership. Nothing reads inside it (a8's ruling on names and Source strings).
- **Why the difference alone falls short:** against the empty module it would count every builtin sentence an entry's imports bring in (c01: 186 sentences, against 54).
- **Why the universe is needed:** without its keys, a builtin file the empty module never cites would count as the entry's own (`rat.md`).
- **The self-check:** a residue under more than one non-builtin Source string would be listed as "not separated"; none is. For every entry whose `kore.txt` passes `tools/excerpt.ts check` (193 at slice 1), the residue has exactly as many sentences as `kore.txt`.

## The uncovered list

`N1.json`'s `uncovered` holds these lists:
- `rowsNotRuled`: the rows no entry rules, hook and declaration rows included (`counts.rowsNotRuledByGroup`); `rowsWithNoTie`, those of them no entry exercises either;
- `entriesWithNoRow`: the entries that rule and exercise no row (with their class);
- `claimsWithNoRow`: the claimed names that are no row's key, by entry and field;
- `claimsNotExercised`: the claims of an entry with a text of its own that its text does not exercise (skipped for a row no computed fact can see);
- `manualAttributesInNoText`: the manual's attribute names that no compiled text carries (decoded by the binding's `decodeKoreLabelNative`, joined by whole-value equality; frontend-only attributes such as `bracket` land here);
- `notSeparated`: the entries not separated;
- `censusHooksWithNoRow`: the hooks an entry's own sentences declare or apply that no hook row has, by entry.

The string literal as a pattern (kore-syntax.md:166) is exercised by no entry: a literal inside `\dv` is the domain-value row, and literals in attribute arguments are recorded as `attributeTags`, which exercise no pattern row. The attribute keys `freshGenerator`, `impure`, `smt-hook`, `smtlib`, `symbolic`, `topCellInitializer` and `update` occur in compiled texts, but only in builtin or generated sentences, never in an entry's own.

## Relation to COVERAGE.toml

`../COVERAGE.toml` holds the retired encoder's rows (its own header). N1 does not extend it and does not read it. N1's rows are generated or written from K's text, and its ties are computed from the entries.

## Slice plan

1. **Slice 1 (done):** grammar, validity and attribute-key rows; the census tie over every entry; the uncovered list.
2. **Slice 2:**
   - **done (partial):**
     - one hook row per hook name of the universe compiles (300 with the concrete one), with its declarations, `total` per declaration, and P/W class;
     - one declaration row per sort (37);
     - ties by the census's hook facts and by the hook-value entries' `hook = [..]`;
     - the uncovered additions.
     - the family and `dispatched` columns, from the binding's `hookParts` (hook namespace, a8's ruling), and the per-family counts.
   - **pending:**
     - the per-family counts beside HOOK-PLAN section 2;
     - the account of names HOOK-PLAN lists that the compiles lack: `RAT.add` (the BUFFER hooks, which a haskell compile leaves out, come from the concrete compile since 2026-11-28).
3. **States from ends:** once a case's expected end can be read through the binding (or kink) rather than as K text, rows tied to cases whose end is not unsupported become "case"; `kore.k`'s answers give "stated, not executed".
