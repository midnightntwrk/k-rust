# N1: the universe ledger

N1 is the denominator for "complete" (GOAL-DAG node N1): one row per KORE construct, each with a state and NORTH-STAR's four done-parts ("A construct is done when": ruled with cases and `kore.k`'s meaning, mutations killed, KCore proved, `compare` agrees).
A census ties every catalogue entry to the rows its text exercises, and the uncovered list is what is left on either side.

This is slice 1: the grammar, validity and attribute-key rows, the census tie and the uncovered list.
Hook rows are slice 2 (below).

| file | what it is |
| --- | --- |
| `ROWS.toml` | the hand rows: 48 grammar rows and 19 validity rows from `haskell-backend/docs/kore-syntax.md` (K 7.1.337), their hand ties, and the attribute names of `docs/user_manual.md`'s Attribute Index |
| `universe.k` | the universe text: one module importing every builtin module of K 7.1.337 a semantic module can import; its header lists the 32 modules left out and why |
| `kompiled.toml` | N1's own build table: the universe text's one row, apart from the catalogue's index |
| `n1.ts` | generates `N1.json`; `--check` regenerates and compares |
| `N1.json` | the rows, the attribute keys, the census and the uncovered list, with counts |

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
- an edit to `ROWS.toml` or `universe.k`.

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
- the two `[concrete]` modules, which the haskell backend leaves out. So the BUFFER hooks are absent from this compile.

It was kompiled by the census recipe: `kompile --backend haskell universe.k -o out` in the fixed run directory the catalogue's `kompiled.toml` header names, under a 24 GiB address-space limit, at nice 19. It took three runs; each rerun had a stated reason:
1. Key `cd123fbf…`, exit 113, no definition. `DEFAULT-LAYOUT`'s three `#Layout` productions are regular expressions with neither `token` nor `symbol` (`kast.md:511-513`), so they became three symbols with one generated name (kore-syntax.md:309).
2. Key `c883cae1…`, exit 113. The frontend wrote a definition (sha `7530704c…`), and the haskell backend's check refused it: "Cannot define constructor Lbl'Hash'location with variable result sort". Through the binding, `#location` and `amb` are its only constructors whose result sort is a sort variable. The binding's `validity()` finds the text valid by kore-syntax.md's conditions.
3. Key `ee0af92d…`, exit 0, the row. Its compiled text: 37 sorts, 540 symbols, 3592 axioms, 3 aliases, 296 distinct hook strings, 32 attribute keys.

The builds of runs 1 and 2 were deleted from the cache. Run 3's build was first cached under the catalogue's root and then moved, unrebuilt, to N1's root.

## Rows

| group | rows | tied by |
| --- | --- | --- |
| grammar | 48 | 24 pattern forms (the 20 of kore-syntax.md:186-213, element and set variables, application, string literal), 2 sort forms, 8 sentence kinds, attributes, definition, module, 9 escapes, 2 comment forms |
| validity | 19 | 13 definition conditions (condition 3 as two) and 6 pattern conditions, kore-syntax.md:303-331; hand ties are `native/README.md`'s map |
| attribute key | 42 | one per attribute key in any compiled text: the universe, native `kore.k` and every catalogue entry's cached text, with where each was seen |

A row is tied to an entry by a computed fact or, where none can be, by a hand tie in `ROWS.toml` (`entries = [...]`). The computed facts are:
- a JSON tag of the binding's sentence JSON, in a sentence's body (its attributes' tags are recorded apart and tie no row);
- a sentence kind;
- for a hand-written KORE text: its definition and modules, and the condition the binding's `validity()` names;
- an attribute key.

Hand ties are used only for the two comment forms (t106) and the validity rows. The escapes have no tie at all: the binding gives a literal's decoded value, so no computed fact sees an escape, and hand ties were not sought.

### State

A row's state is one of: case, ruled refusal, "stated, not executed", open.
- **The rule (a8, citing NORTH-STAR:64):** an answer of unsupported never marks a row, family or entry covered; it counts as open. A row whose only tie is an unsupported end is open. Kills from programs that end unsupported stand as kills and move no coverage.
- Whether a case's expected end is unsupported is written only in K text (`case.toml`'s `ends`, `entry.toml`'s `interpreter`), which no script here may read. So slice 1 credits no row with "case" from its case ties: every computed row is open, with its case and text ties counted.
- The validity rows are "ruled refusal" (`ROWS.toml`): their entries rule that a text failing the condition is refused, an end that is a refusal, not unsupported.
- "stated, not executed" needs `kore.k`'s answers, so it is not used yet.

The four done-parts are columns of each row. Slice 1 fills `ruled` with the number of tied entries (cases and texts apart) and leaves `mutations`, `kcore` and `compare` as `unknown`.

## The census

Each entry gets one class:

| class | what it means |
| --- | --- |
| `kompiled` | the entry's `kompiled.toml` row (which decides first, whatever its K file is named) has exit 0 and a cached text; the census reads its residue (below) |
| `kore-text` | a hand-written KORE text; the census reads the whole file |
| `rejected` | kompile refused the K text, so there is no compiled text |
| `declaration` | the entry quotes a hook declaration and has no text; it waits for slice 2's hook rows |
| `no-row` | a K text with no `kompiled.toml` row |

For each entry the census records:
- the sentence kinds, the binding's JSON tags, the attribute keys;
- the hooks its sentences declare, and the hooks of the symbols its axioms apply (joined to the declarations by exact name);
- the rows it ties.

**An entry's text (the one judgement call).** A kompiled entry's sentences are those of its main module that meet both conditions:
1. They carry no Source attribute, or one whose string is not a member of the builtin compiles' Source-string set. The builtin compiles are the empty module and the universe, every sentence of every module.
2. They are equal to no sentence of the empty module's main module (`koreSentencesEqual`, Source and Location dropped).

The Source string is used only as an opaque key, by whole-value set membership. Nothing reads inside it (a8's ruling on names and Source strings).
- **Why the difference alone falls short:** against the empty module it would count every builtin sentence an entry's imports bring in (c01: 186 sentences, against 54).
- **Why the universe is needed:** without its keys, a builtin file the empty module never cites would count as the entry's own (`rat.md`).
- **The self-check:** a residue under more than one non-builtin Source string would be listed as "not separated"; none is. For every entry whose `kore.txt` passes `tools/excerpt.ts check` (193 at slice 1), the residue has exactly as many sentences as `kore.txt`.

## The uncovered list

`N1.json`'s `uncovered` holds four lists:
- the rows tied to no entry;
- the entries tied to no row (with their class);
- the manual's attribute names that no compiled text carries (decoded by the binding's `decodeKoreLabelNative`, joined by whole-value equality; frontend-only attributes such as `bracket` land here);
- the entries not separated.

At slice 1 the untied rows are the string literal as a pattern (kore-syntax.md:166; a literal inside `\dv` is the domain-value row, and literals in attribute arguments are recorded as `attributeTags`, which tie no pattern row), `\iff`, `\mu`, `\nu`, `\left-assoc`, `\right-assoc`, the claim sentence, the 9 escapes, and the attribute keys `freshGenerator`, `impure`, `smt-hook`, `smtlib`, `symbolic`, `topCellInitializer` and `update`. Those keys occur in compiled texts, but only in builtin or generated sentences, never in an entry's own.

## Relation to COVERAGE.toml

`../COVERAGE.toml` holds the retired encoder's rows (its own header). N1 does not extend it and does not read it. N1's rows are generated or written from K's text, and its ties are computed from the entries.

## Slice plan

1. **This slice:** grammar, validity and attribute-key rows; the census tie over every entry; the uncovered list.
2. **Hook rows:**
   - one row per hook string of the universe's compile (296), grouped by family;
   - the `declaration` entries tied to them by their quoted hook;
   - the BUFFER hooks, which a haskell compile leaves out (the `[concrete]` module), and `RAT.add`, which is not among this compile's hook strings although `rat.md` declares it, accounted for.
3. **States from ends:** once a case's expected end can be read through the binding (or kink) rather than as K text, rows tied to cases whose end is not unsupported become "case"; `kore.k`'s answers give "stated, not executed".
