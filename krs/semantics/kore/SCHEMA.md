# The entry schema

An entry is one point of K's or KORE's meaning: a K text, the ruling on it, the reason of the ruling, and what each implementation was observed to do on the text.
The ruling is derived from the K and KORE texts. Every implementation (kompile, a backend, `kore.k` as krust runs it, KCore) is evidence, and none of them is the ruling.
`tools/check.py` checks that an entry's record is consistent with itself (section 5).

The catalogue is the text column (NORTH-STAR.md, `draft-personal/k-semantics-core-2026-11/`, section "Evidence columns and the decision"). Each source of evidence on a point is a column: the implementations, which are run, and the text, which is read: K's manual, tutorials and `domains.md`, kompile's output read as a document, and the specifications they name, at the versions and editions read. An entry records what the text says, where it is silent and where it contradicts itself, and a settled entry records that the text column is settled on what the text read says, not that the semantics is decided. The decision is KORE-in-K's (`kore.k`, with KCore's parameter registry for defaults): it weighs this column beside the implementations', and says why wherever it departs from either. An entry is reopened only by a better reading of the text, never by what an implementation does.

## 1. Layout

Two kinds, one schema.

| kind | directory | what it is |
| --- | --- | --- |
| `case` | `cases/<id>/` | an executable entry: an object definition `def.k` and an initial term `pgm`; the ruling is the set of final configurations of the search |
| `text` | `texts/<id>/` | a text-ruling entry: a K text, a hand-written KORE text, or a hook declaration quoted from `domains.md`; the ruling is a statement about the text |

- An id is `cNN-name` for a case and `tNN-name` for a text entry. A number is never reused.
- An entry is cited as `kk:<id>`, for example `kk:c44-ensures-priority`, wherever it is cited: in another entry, a ticket, a finding.

Files of an entry:

| file | written by | content |
| --- | --- | --- |
| `entry.toml` | by hand | section 2. **No tool writes or changes it.** |
| the K text | by hand | `def.k` and `pgm` for a case; `<id>.k` or `<id>.kore` for a text entry; none for a hook entry that quotes a declaration |
| `start.kore` | by hand, a hand-written KORE text entry only | one KORE pattern, the start of a run of the text: the run whose end `[ruling.kore].end` states (section 2.3), or, at an entry that states no end, the run a program over the text starts from. It is no file of `[text].files`, so neither `evidence.json` nor the ruling hash holds its bytes: the entry's statement names the start, and that is what the hash covers |
| `evidence.json` | `tools/case.py` only | section 4 |
| `kompile.txt`, `kore.txt` | `tools/case.py` only | kompile's command, release, exit code and messages, with the entry's directory and K's paths replaced by names and the process numbers kore-exec prints by `PID`; the sentences the text adds to an empty module (those of the main module that come from no builtin file of K and that the main module of an empty module does not hold), each after a line `//@ N`, N the sentence's index among the main module's sentences, counted from 0 as the binding's `KoreDefinition.sentences` lists them (no `module` or `endmodule` line among them), plus one (`tools/excerpt.ts`: c01's `//@ 7` is the main module's sentence 6), without their `Source` and `Location` attributes and with the variables kompile generates renumbered, so that no absolute path is committed. The one absolute prefix a `kompiled` locator may name is the kompiled cache root `/artifacts/kk-kompiled/`, a documented default (`/artifacts/kk-kompiled/<pin>/<key>/definition.kore:LINES (K RELEASE)`, `<pin>` and `<key>` from `kompiled.toml`; `KK_KOMPILED` moves the root for `tools/excerpt.ts`). A rebuild of the same text need not write the same `kore.txt`: kompile writes the disjuncts of an `[owise]` premise in an order that depends on the absolute path of the text it kompiles (seen on c48), and a rebuild in another directory that reorders them changes the file, its hash in `evidence.json`, and the lines a `kompiled` locator names; the run directory of a cached kompile is fixed in `kompiled.toml`'s header. No `kore.txt` where kompile refused the text. A sentence number in an implementation's `[[note]]` is that implementation's numbering, is named as such, and carries the `//@` marker beside it: KCore's "sentence N" is `//@` − 1 plus the sentences of the modules before the main one, written "(KCore's sentence N, //@ M)" |
| `pgm.kore`, `kore.pgm`, `symbols.json` | `tools/case.py`, cases only | the initial term's KORE, the encoded program for `kore.k`, and the encoder's numbering |
| `case.toml` | `tools/expect.py`, cases only | the kink case document: the program `kore.pgm` and `[expect] ends`, the ends of `kore.k`'s run the ruling admits (`ruling_canonical`, by `symbols.json`, and at an unsettled case each refusal whose reason names the open point of an unsettled entry it rests on) |

A whole kompiled text an entry tracks (a definition a K tool wrote, such as c131's `definition.kompile-7.1.337-haskell.kore` and `definition.krust.kore`) is committed only in the form `krs-gate kore-canonicalize --source-root <dir> INPUT OUTPUT` writes, `<dir>` the directory the tool compiled the text in, the one its `Source` paths name (the command's refusal lists them when given another directory; a `kompiled.toml` row compiled under its header's rule names that header's fixed run directory, but c131's cache text names the scratch directory it was compiled in). In that form each `Source` attribute names `SOURCE-ROOT/<path below dir>`, K's own `NIX-STORE/<path below the store object>`, or a file embedded in krust, `krust-builtin://<name>`, kept as written; the command refuses a text with any other `Source` path, so the committed text names no host path; and its sentences are in the command's canonical order. The sha256 an entry records for such a text is that of the canonical text, and a note names the command with `<dir>` as written here, never the host path. `kompiled.toml`'s `definition_kore_sha256` is not such a record: it stays the sha256 of the cache text, which `tools/excerpt.ts` checks before reading it. The canonical form is a rewrite of metadata and order only: `krs-gate kore-compare` reads it as it reads the text the tool wrote.


## 2. `entry.toml`

The example is an unsettled case, which uses every field of a case. Its content is an illustration of the form, not a ruling.

```toml
id = "c44-ensures-priority"
kind = "case"                      # case | text
family = "steps"                   # one value of the closed list of section 2.1, "The families"
subject = "A rule whose ensures is false, beside an overlapping rule of larger priority number."
retro = ["R3"]                     # optional: rows of the retrospective this entry answers
rests_on = ["kk:t05-rule-ensures-result", "kk:t03-applied-rule-blocks"]

[text]                             # what the ruling is about
files = ["def.k", "pgm"]           # case: def.k and pgm. text: one K or KORE file
# or, for a hook entry with no K text:
#   declaration = { source = "domains", locator = "domains.md:LINE", quote = "syntax ..." }
kompile = "accepts"                # accepts | rejects | not-run (a declaration quoted alone)

[ruling]
status = "unsettled"               # settled | unsettled
reason = """
The derivation, in sentences: which sentence gives which step. No implementation is named in it."""
interpreter = "applied-blocks"     # unsettled case only: the reading kore.k computes, "outside", "refused", or "unsupported"
# unsupported_ticket = "KK-..."    # with interpreter = "unsupported" only: the ticket that covers the construct
separates = ["undefined-result-does-not-block", "ensures-false-not-applied"]

[[ruling.basis]]                   # at least one; each is a sentence of a text
source = "manual"                  # manual | tutorial | domains | builtin-module | kore-syntax | prelude | kompiled | matching-logic
locator = "docs/user_manual.md:LINE (K 7.1.337)"
quote = "the sentence, verbatim"

[[reading]]                        # unsettled only: at least two
name = "applied-blocks"
statement = "A rule has applied once its left side matches and its requires holds; an empty result is still an application."
finals = ["b(1)"]                  # or answer = "prose" where no single ground answer exists
consequence = "a(0) has no successor and is not final."

[[reading]]
name = "empty-result-does-not-block"
statement = "A rule that gives no successor has failed in the sense of the manual sentence on owise."
finals = ["b(1)", "c(0)"]
consequence = "The rule of priority 60 steps a(0) to c(0)."

[[disposition]]                    # one per implementation result that is not the ruling
implementation = "llvm"
is = "difference"                  # difference | reading:<name> | coincides:<name>
reason = "Why the result is not the ruling, or no reading."
```

### 2.1 The fields

| field | where | required | meaning |
| --- | --- | --- | --- |
| `id` | top | yes | the directory's name |
| `kind` | top | yes | `case` or `text` |
| `family` | top | yes | the subject matter the entry's point is of: one value of the closed list below ("The families"), written by hand. Outside the ruling hash (section 6) and the answer hash (section 4) |
| `subject` | top | yes | one or two sentences: what the entry is about |
| `retro` | top | no | row ids of the retrospective |
| `rests_on` | top | no | the entries (`kk:<id>`) whose readings the reason uses |
| `origin` | top | no | text entry: the fixture its K text was copied from |
| `files` or `declaration` | `[text]` | exactly one | the entry's K text, or a quoted declaration with `source`, `locator`, `quote` |
| `kompile` | `[text]` | yes | `accepts`, `rejects`, or `not-run` |
| `frontend`, `frontend_difference` | `[text]` | no | `as-ruled`, `differs` or `manual-silent`: how the sentences kompile writes stand against the manual; `differs` needs `frontend_difference`, a sentence saying where |
| `status` | `[ruling]` | yes | `settled`, `unsettled` |
| `reason` | `[ruling]` | yes | the derivation of the ruling from the basis and from `rests_on` |
| `[[ruling.basis]]` | `[ruling]` | at least one | `source`, `locator`, `quote` |
| `[[ruling.external_quote]]` | `[ruling]` | no | a passage of a pinned specification the entry relies on: `pin`, `locator`, `text`, `verified`, each required; cited as `external_quote[N]` from `reason`, `[ruling].statement`, `[ruling.kore].statement` or a `[[reading]]`'s `statement`, `answer` or `consequence` (section 2.2, "A value stated by reference"). Inside the ruling hash, but for `verified` (section 6) |
| `finals` | `[ruling]` | settled case | the final configurations, as terms in the syntax of `def.k`; `[]` means there is none |
| `finals_canonical` | `[ruling]`, `[[reading]]` | no | finals in the canonical text of `tools/korek.py`, where `kast` cannot parse them from `def.k`'s syntax; then in place of `finals` |
| `statement`, `form` | `[ruling]` | settled text entry | section 3 |
| `refuses` | `[ruling]` | no, at a settled text entry of form `means` only | `true`: the entry rules that a request a valid text cannot answer has no answer, so that its `refused` end may name the entry itself (sections 2.3 and 3); written by hand, never inferred from the statement or the reason, and otherwise left out |
| `[ruling.kore]` | `[ruling]` | no | the ruling on the written KORE sentences: `statement`, and its own `[[ruling.kore.basis]]`; at a hand-written KORE text, `end` may stand alone (section 2.3) |
| `end` | `[ruling.kore]` | no | the expected end of a run of the written KORE, machine-readable: exactly one of `finals`, `open`, `refused`, `unsupported` (section 2.3) |
| `default_end` | `[ruling.kore]` | no, beside an open `end` only | the end of a run in default mode: one key of `end`'s forms and `readings`, the registry defaults it is taken under (section 2.3, "The default-mode end") |
| `rests_on` | `[ruling.kore]` | no | the entries (`kk:<id>`, each once) whose readings the KORE derivation, `[ruling.kore]`'s statement and end, uses: a subset of the top-level `rests_on` (section 2.2) |
| `open` | `[ruling.kore]` | no, at a text entry with no `end` only | the open set of the written KORE's meaning: a non-empty list of full ids of unsettled entries, each once (section 2.3, "The open set of a text with no end") |
| `interpreter` | `[ruling]` | unsettled case | the name of the reading `kore.k` computes, `"outside"`, `"refused"`, or `"unsupported"` |
| `unsupported_ticket` | `[ruling]` | with `interpreter = "unsupported"` | the ticket that covers the construct `kore.k` does not, as a non-empty string |
| `separates` | `[ruling]` | no, unsettled case | the mutations of `MUTATIONS.toml` that tell the readings apart |
| `[[reading]]` | top | unsettled: at least two | `name`, `statement`, `consequence`, and `finals` (or `finals_canonical`) or `answer`; at an entry of several open points, `points`, the points the reading is of (section 2.4, "Several points") |
| `[default]` | top | unsettled only, exactly where KCore's registry decides a default for the entry | KCore's default reading of the open point: `parameter`, one of `reading` and `policy` (with `picks`), `decided_by`, `reason` (section 2.4) |
| `[[default]]` | top, in place of `[default]` | at an unsettled entry of several open points, one table per point KCore's registry decides | KCore's default reading of one point: the keys of `[default]` and `point`, the point's name (section 2.4, "Several points") |
| `[[disposition]]` | top | one per implementation result that is not the ruling | `implementation`, `is`, `reason` |
| `[[observe]]` | top | no | `file` (`kore.txt` or `kompile.txt`) and one of `contains`, `absent`: a substring that must, or must not, occur in that file |
| `[[note]]` | top | no | `implementation`, `text`: an observation of an implementation that is no disposition. Never part of the reason |

#### The families

`family` (a8, graph v81) classifies an entry by the subject matter of its point, so that work over the catalogue (the coverage of its reading ids among them) can be split by it. The list is closed: `tools/check.py` admits no other value. Each entry has one family, its primary one.

| family | the entry's point is of |
| --- | --- |
| `steps` | rewrite steps: when a rule applies (what a left side, of a rule or of an equation, matches and binds: nonlinear variables, as-patterns, domain values), its requires and ensures, a result with no value, the successors of a configuration, final configurations, the initial term and the start of a run |
| `priority` | the order of axioms: `priority` attributes and their numerals, `owise`, two marks on one axiom, and the order in which rules and equations are tried |
| `equations` | function equations and the value of an application: when an equation applies, innermost evaluation and strictness, an application no equation covers, an ensures on an equation, simplifications, equations of the text's own beside a hook, many-valued right sides |
| `connectives` | matching-logic connectives and variables in a sentence: `#And`, `#Or`, `#Not`, `#Top`, `#Bottom`, `#Ceil`, `#Floor`, `#Exists`, `\next`, existential (`?X`) variables, variables no side binds, set variables |
| `sorts` | sorts and injections: subsorts, matching through injections, injection coherence, overloaded productions, sort parameters, sorts with no constructor, no-junk sentences of sorts, sort predicates |
| `attributes` | what a symbol, production or rule attribute states by itself: `constructor`, `functional`, `total`, `injective`, `assoc`, `comm`, `idem`, `unit`, `anywhere`, `hook` and the like, and a symbol named as a library one whose meaning its attributes give |
| `tokens` | tokens and literals: token sorts, `\dv` at a sort with no hook, the lexer's choice among token productions, literals and keywords by precedence |
| `frontend` | the sentences kompile writes for a K construct: strictness and heating, macros, configurations and configuration variables, generated symbols and names, kompile's options, all-path modules and claims, syntactic lists |
| `validity` | well-formedness: whether a hand-written KORE text is a valid definition (sorts, declarations, imports, bindings, aliases, literals), whether a K text has a KORE text, and requests a valid text cannot answer |
| `integers` | the INT, MINT and RAT modules: the values of their hooked and defined operations, Int and MInt literals |
| `float` | the FLOAT module and the conversions of floats to and from strings: formats, literals, operations, rounding |
| `strings` | the STRING, BYTES, JSON and StringBuffer modules: the values of their operations, `==String` and `<String` |
| `collections` | Map, Set, List and RangeMap and cell collections: their values, hooks, patterns and order |
| `kequal` | K-EQUAL (`==K`, `=/=K`, `#if`) and K's own sorts and terms: `K`, `KItem`, the K sequence, substitution |

The family is the point the subject asks about, not the construct the text uses to exhibit it: an entry on whether a rule blocks, whose right side divides by zero, is of `steps`, not `integers`. An entry on what one module's operation gives is of that module's family; an entry on what an attribute states across modules is of `attributes`. An entry whose question is whether a text has a KORE text, or is a valid definition, is of `validity`, whatever construct makes it so. A missing `family` is a schema fault wherever some entry of the package carries one; a package none of whose entries carries one (hand-built test entries) is checked without it, and the run says so on one line (section 5). The programs of `malformed/` are no entries and have no `family`.

### 2.2 Rules on the fields

- **`reason` and `ruling.basis`.** The reason is a derivation from the sentences in `ruling.basis` and from the entries in `rests_on`. It names no backend, no krust, no KCore and no document of an implementation. A `quote` is verbatim, with the file and line in the pinned K release. The sources are K's manual (`manual`), K's tutorial, `k-distribution/k-tutorial/` (`tutorial`), `domains.md` (`domains` for its prose, `builtin-module` for the K text of the builtin modules), the other files of `k-distribution/include/kframework/builtin/` (`builtin-module`, for their prose as for their K text, as `kk:t358-private-makerat` quotes rat.md:85-87; a8, 2026-11-27), `kore-syntax.md` (`kore-syntax`), the KORE prelude (`prelude`), and matching logic where the text defines it (`matching-logic`).
- **`source = "kompiled"`** names a sentence by its place in `kore.txt`. It supports a statement about what the written KORE sentences mean (`[ruling.kore]`, with `matching-logic` or `kore-syntax` beside it), never a statement about what the K text means: kompile is an implementation, and its output is an observation of one release.
- **`rests_on`.** A case rests on several readings at once (strict evaluation, when a rule applies, what a priority does). Those readings are text entries, and a case cites them instead of restating them. A `settled` entry rests only on `settled` entries. An entry that rests on an `unsettled` entry is `unsettled`, and its readings are named after that entry's. The one exception is a settled entry whose written KORE turns on an unsettled entry's open point (section 2.3, "Which end" and "The open set of a text with no end"): the entry rests on that entry at the KORE level only, its open set names it (its open `[ruling.kore].end`, or at a text with no end its `[ruling.kore].open`), and `[ruling]`, K's text's ruling, does not rest on it.
- **`[ruling.kore].rests_on`.** The same test at the KORE level: where the entry states it, it lists the entries whose readings `[ruling.kore]`'s statement and end use, each once, by full id, among those of `rests_on`, which also holds the entries `[ruling]` uses. It is what "Which end" (section 2.3) reads to tell whether the KORE derivation uses an unsettled reading; where it is absent, `rests_on` stands in for it. It is part of `[ruling]`, so inside the ruling hash (section 6).
- **`unsettled`.** Where the text is silent, the entry has no answer of its own and at least two readings. Each reading has a name, a statement, an answer and a consequence. A reading without a single ground answer carries `answer` in prose instead of `finals`.
- **A value the text leaves open.** Where the text states not whether a value exists (`kk:t13-fn-no-equation`), the readings that each fix the value are joined by a reading `rest` that keeps the choice open per interpretation, with a prose `answer`: the result in each interpretation. A result given per interpretation, each reading's result under the condition that selects it, is that reading (`reading:rest`, c11). Where the text states that exactly one value exists and not which (a `total` function no equation covers, `kk:t14-total-no-equation`), it leaves no point open: each value is a hypothesis, not a reading, the entry is settled with no readings, and the text holds of the value only what holds under each (section 2.3, "A value the text names none of"). A case whose end under K's text is conditioned on such a value is settled in substance, but no settled form of a case carries a condition: it stands unsettled for that reason alone, with one reading per hypothesis and `rest` joining them, and its `[ruling]` says so (c42 (4)).
- **A value stated by reference** (a8, 2026-11-27). A sentence of K's text that defines one operation's value by naming an external function (floatFormat's "the resulting string is one which results directly from passing that `format` to `mpfr_printf`", domains.md:1806-1808) states it by reference. That is a third kind, neither a value the sentence covers without stating it nor a silence.
  - It states that the value is the named function's result. So the value is fixed exactly as far as that function's published specification fixes it (for floatFormat, the MPFR manual's description of `mpfr_printf` for the format used), and never by what an implementation of the function does.
  - The entry quotes the K sentence in `ruling.basis`, and the specification passages it relies on from a pinned copy, read with the Read tool, by line numbers of its text. Every passage relied on, by `reason` or by a reading, is quoted in a `[[ruling.external_quote]]` table (below), which the prose cites.
  - The pin (a8, 2026-11-27). No copy of a third-party document is committed. The copy is a gitignored local file at a path relative to this package (`specs/local/<name>-<version>/<upstream file name>`), holding the upstream file. It is identified by its upstream identity (project, version, the file in that release) and by its SHA-256, both recorded in the committed manifest `specs/SPECS.toml`, with a recipe that regenerates the file from a distribution package or the upstream release. Where the copy was taken from a distribution package and not compared with the upstream release's file, the manifest says the equality is unverified. No catalogue file names a host path (section 1).
  - External quotes, `[[ruling.external_quote]]` (a8, 2026-11-27). Each passage of a pinned specification that the entry relies on, in `reason` or in a reading, is one table of the array `[[ruling.external_quote]]`, inside `[ruling]` as `[[ruling.basis]]` is, with four keys, each required:
    - `pin`: the `name` of a `[[spec]]` row of `specs/SPECS.toml`;
    - `locator`: the passage's place in that pin, never with the pin's name (the name is `pin`'s): lines of a text copy (`2464-2470`), or a PDF's printed page and paragraph (`309:4`, `310 note 276`; "PDF locators", below);
    - `text`: the passage verbatim, with the copy's own quote characters, and `...` where words are left out;
    - `verified`: a bool, `false` where the quote was transcribed, read with the Read tool and copied by hand. `true` says a quote checker matched `text` against the pin's copy at `locator`; no tool does that yet (the ticket EXTPIN-VERIFY), so every quote is `false` until one does.

    A table holds one passage of one pin. Where the prose says a second pin holds the same words, that stays a comparison in the prose beside the first table's citation, unless the second pin's words were read from it, which makes them a table of their own. `reason`, `[ruling].statement` (a settled text entry's), `[ruling.kore].statement`, and a `[[reading]]`'s `statement`, `answer` and `consequence` cite a table by its index in the array, counted from 0, as `external_quote[N]` (for example "external_quote[2]"); a fragment of a quoted passage that the prose repeats cites the passage's table. The tables are inside `[ruling]`, so inside the ruling hash (section 6): a change of a quote's `pin`, `locator` or `text` moves it, as a change of a `[[ruling.basis]]` quote does. `verified` is left out of the hash: it records a tool's check of the quote, not what the entry rules, so turning it `true` leaves a citing row current. `tools/check.py` checks their form and their citations (section 5), and never reads a pin's copy.
  - Checking the quotes. A quote checker over the pins (the ticket EXTPIN-VERIFY) reads the `[[ruling.external_quote]]` tables only, never the prose of `reason` or of a reading: it is to check each table's `text` against the local copy at its `locator` where the copy is present and its SHA-256 is the manifest's, and to skip it with a note naming the pin where the copy is absent. `source` stays a closed list that `tools/check.py` enforces, and `--verify-quotes` resolves a locator in the K checkout only, so it reads no `[[ruling.external_quote]]`, and until that checker exists no tool checks an external quote's text.
  - Where the specification is silent, or leaves a part implementation-defined or underdetermined (a precision, a rounding mode, a choice it says may change), that part is an ordinary open point with named readings.
  - K names no version of the function. A behaviour documented the same across two or more versions read is stated; where versions document it differently, the point has one reading per documented behaviour. A text-column settlement records what was read (a8, 2026-11-27): where the text speaks to a point and the versions or editions read agree, the point is settled for the versions recorded, and the entry records at each such point the versions it read and lists those it did not. Where only one version's specification has been read, a point its words speak to is so settled for that version; the entry names it and says that the cross-version check is not done, and a version read later that documents the point differently makes it a version point. a8 so ruled `kk:t472-floatformat-mpfr-precision` (4) and MPFR's handover sentences there, settled for MPFR 4.2.2 (the pin `mpfr-manual-4.2.2`), in place of an earlier rule that held every point resting on one version read pending, with (4)(c) alone ruled settled.
  - A reference chain (a8, 2026-11-27). Where the specification hands a point over to another document (MPFR's manual gives `flags`, `width` and `precision` "the same meaning as for the standard ‘printf’", and its conversions "the same meaning as for a ‘double’ argument"), that point is stated by the other document's specification, by reference, and is read in like the first. Where the first names no edition of the second, editions are a version question, as above. For C's printf the editions are C11, C17 and C23, by their public committee drafts N1570, N2176 and N3220 (a8, 2026-11-27). Two or more editions read that state a point alike settle it, and the entry lists the editions not read (a8, 2026-11-27, in place of an earlier rule that all three be read); C17's draft N2176 is unread, its file being password-protected (`specs/SPECS.toml`). Editions read that state a point differently make it a version point with named readings. Until a source of it is read, the point is stated by reference, unread: pending (below). The entry names the passage needed (for C's printf: ISO/IEC 9899:2011, draft N1570, §7.21.6.1, the fprintf flags, field width and conversions).
  - Precedence along a reference chain (a8, 2026-11-27). Where two links of a chain speak to one point:
    - the nearer link's normative words govern where it speaks to the point itself (MPFR's own statements on how `nan` and `inf` are written govern there, over printf's implementation-defined forms);
    - where the nearer link defers to the further one ("the same meaning as for the standard ‘printf’"), the further link's text governs;
    - an example alone never overrides a normative sentence. An example that contradicts one makes the point open, with one reading per candidate the two name (MPFR's instance `8e+1` against printf's "at least two digits": `kk:t472-floatformat-mpfr-precision` (5)(d)). This is `kk:t297-prose-against-sentence`'s form along a reference chain, which states no general order of one kind of text over another: neither link wins by its place in the chain.
  - PDF locators (a8, 2026-11-27). A specification pinned as a PDF is quoted by its printed page and paragraph number (`pin = "n1570"`, `locator = "309:4"`), with the offset of printed to PDF page recorded in the manifest's row. The quote is read from the page with the Read tool and copied by hand, so its `[[ruling.external_quote]]` table has `verified = false` (once marked in `reason` as "transcribed, unverified by tool") until a quote checker reads the pin's extracted text (the ticket EXTPIN-VERIFY). A pin whose copy cannot be read (a password-protected file) is recorded in the manifest as unread; no entry quotes it, and an entry that reads the other editions lists it as unread (two editions read and alike settle a point without it, "A reference chain", above).
  - Pending (a constraint, a8 2026-11-27). A point that rests on a source of which no version or edition has been read is open: strict mode answers open there, and no settled claim may rest on it. It is never filled from what an implementation prints. An entry that holds such a point is unsettled while it does, and says which source is unread. A point settled for the versions read (above) does not rest on the versions not read: the entry lists them, and its settlement claims nothing of them.
  - It is a sentence of one operation naming the function its value is. The generic naming of a standard in a section's opening, which names no operation and no value, is not a reference of this kind (`kk:t140-float-ieee-references`).
- **`interpreter`.** `kore.k` computes something at an unsettled case, or refuses the text. The entry says which reading it computes, or `"outside"` when what `kore.k` computes is no reading of the text, or `"refused"` when `kore.k` refuses the text for a reason that names the open point of an unsettled entry the case rests on (`tools/korek.py`, `REFUSALS`: such a refusal says that the text leaves that point open, which is what the ruling says); `"outside"` needs a disposition for `kore.k`, and only then has `kore.k` one; `"refused"` needs an entry in `rests_on` whose point a reason names. `"unsupported"` says that the text holds a construct `kore.k` does not cover, so that its result, if it gives one, is no evidence on the case's point: a label distinct from silence (a result that is a reading) and from a difference (a disposition). It needs `unsupported_ticket`, the ticket that covers the construct, and no disposition names `kore.k` there.
- **`disposition`.** How an implementation's result stands against the ruling, with its reason. At a settled entry the one form is `difference`: the result is not the ruling. At an unsettled entry:
  - `difference`: the result is no reading;
  - `reading:<name>`: the result is that reading and cannot be compared mechanically (finals under conditions that cover several readings);
  - `coincides:<name>`: the finals equal that reading's, reached by a route that is not the reading. The equality must hold.
- The implementations are named `haskell`, `llvm`, `kcore`, and `kore.k` for the interpreter as krust runs it.

### 2.3 The expected end, `[ruling.kore].end`

The end a run of the written KORE has, stated so that a tool can read it: the expectation writer turns it into a kink document, and no tool writes it. It is a table with exactly one key:

```toml
[ruling.kore.end]
finals = ["<KORE pattern>", ...]   # or
# open = "kk:<full id>"            # or open = ["kk:<full id>", ...], a set
# nomodel = "kk:<full id>"
# refused = "kk:<full id>"
# unsupported = "<ticket>"

[ruling.kore.default_end]          # beside an open end only: the end in default mode
finals = ["<KORE pattern>", ...]   # or another key of [ruling.kore.end]
readings = { <parameter> = "<reading>", ... }
```

| key | value | the end |
| --- | --- | --- |
| `finals` | a list of KORE patterns, each a string; `[]` for none | the text's theory (its written sentences with the conventions, without the ruled errata) has a model, and in each of its models the states reachable in zero or more steps from a state the start denotes to which no rule applies (`kk:t06-final-configuration`) are exactly the states the patterns denote. A state to which a rule applies with a result that has no value is no end: it is not final, and it has no successor by that rule (`kk:t05-rule-ensures-result`); whether a rule whose right side has no value applies there is `kk:t03-applied-rule-blocks`'s point |
| `open` | the full id of an unsettled entry, the entry itself or one of `rests_on`; or a non-empty list of such ids, each once, read as a set (its order means nothing). At a settled case, only unsettled entries of `rests_on` ("Which end", below) | the end depends on the open points the ids name: for each id p, two assignments of readings that differ only at p's point give different sets of ends, compared by meaning ("Where a point bears", below); a single string is the set of one id. Where every assignment gives one set of ends, the end is that set (`finals`), not `open` |
| `nomodel` | the full id of a settled entry, the entry itself or one of `rests_on` | the run reaches a point where the text's theory has no model, as that entry rules (an inconsistency reached, such as two equations of one number giving one application two apart values); the other end forms are stated under the hypothesis that the theory has a model |
| `refused` | the full id of a settled entry | the request has no answer, by that entry, and an implementation refuses it naming that entry (k-rust-a8's ruling of 2026-11-27, option (a)). Either the text is invalid, and the entry is the first entry of the validity family, in the order of `kk:t414-duplicate-declaration` reason (5), whose condition the text fails; or the text is valid and the request is one it cannot answer, as a module name that is none of its modules (`kk:t462-requested-module-absent`) or a start that is no valid pattern of the module's theory (`kk:t463-start-not-valid-pattern`), and the entry is of form `means` with `refuses = true` (section 3), read after the validity family. The end names the entry itself only at form `invalid`, or at form `means` with `refuses = true` |
| `unsupported` | a ticket's name, not a `kk:` id | the text holds a construct the native `kore.k` does not cover yet, and the ticket covers it; the answer expected is that refusal, distinct from a no-meaning one |

- **The start.** At a text entry the run starts at the pattern of `start.kore` (section 1), at the text's module; the statement names both. Where the entry rules a request that names a module the text does not have, the run is asked at that name, which the statement gives (`kk:t462-requested-module-absent`). At a case it starts at `pgm`. At a text entry an `end` is of a hand-written KORE text only (one `.kore` file in `[text].files`, `kompile = "not-run"`), and `finals`, `open` and `nomodel` need `start.kore`. A `refused` end of an invalid text, or of a request that names no module of the text, does not depend on the start, which the run still needs; one whose point is the start itself does (`kk:t463-start-not-valid-pattern`).
- **The patterns.** A pattern of `finals` is a string: `tools/check.py` checks that it is one and does not parse it. The expectation writer reads it through the binding.
  - A pattern may carry a condition, a predicate conjoined to a term (`\and{S}(T, \ceil{S', S}(P))`, `\and{S}(T, \not{S}(P))`). The denotations of the patterns then vary across models where the theory leaves a fact undecided, while the end, the list, is the same in every model (`kk:t423-unstated-fact-conditional-end`).
  - A pattern holds no `\next`, `\rewrites`, `\mu` or `\nu`. With them every text with a model has a trivially true `finals` list ("what is reachable from the start and no rule applies to"), which states no end.
  - An executor's end is matched against `finals` by meaning, through k-rust's canonical form, never by string. The normal form of a conditioned pattern (operand order, `\ceil` against `\equals`) is ruled when the first executor emits one, or when kink reads text-entry ends, whichever is first. Until then every executor answers `unsupported` where a conditioned end is due.
  - **The normal form of a library collection (a convention, not a ruling).** The key is the hook attribute, never a name or a written `comm` (kompile writes no `comm{}()` and writes `assoc` only as an axiom: `kk:t398-hooked-algebraic-attribute` [ruling.kore] (1), `kk:t406-ctor-algebraic-attribute` [ruling.kore] (1)). It applies at a sort hooked `SET.Set`, `MAP.Map` or `LIST.List` that passes `kk:t405-hook-attribute` [ruling.kore] (2)'s test (its element at `SortKItem{}`, or a cell collection's sort per (8)), to the concatenation hooked `SET.concat`, `MAP.concat` or `LIST.concat` and the unit hooked `SET.unit`, `MAP.unit` or `LIST.unit` (`kk:t34-collection-values` [ruling.kore] (2)(b)). A user symbol with `assoc` or `comm` in K gets no step.
    - **Flatten and drop units, at all three.** The canonical form flattens a nest of the concatenation, drops operands that are the unit, and rebuilds the rest right-nested, `CONCAT(o1, CONCAT(o2, ...))`; no operand left gives the unit, one gives that operand.
    - **Order, at Set and Map only.** Their elements have no order of their own, so the canonical form lists the operands in one fixed total order. Any fixed total order is sound: it changes no end's meaning, only which spelling stands for it. A List keeps its written order. Sorting never merges or drops a repeated element or Map key (`kk:t35-set-concat-overlap`): whether a repeat matters is what the end denotes, not its spelling. The order is this one. Two patterns compare by the first of these that differs:
      1. the variant's rank, in this order: string literal, variable, application, `\top`, `\bottom`, `\and`, `\or`, `\not`, `\next`, `\implies`, `\iff`, `\rewrites`, `\exists`, `\forall`, `\mu`, `\nu`, `\ceil`, `\floor`, `\equals`, `\in`, domain value (`\dv`), associative application (`\left-assoc`, `\right-assoc`);
      2. the variant's own fields, in their declaration order: for an application, its symbol name byte by byte, then its sort parameters as in 3; for a string literal, its bytes; for a variable, its kind (element before set variable), its name, then its sort; for `\top`, `\bottom` and a connective, its sort; for `\exists` and `\forall`, the sort, then the bound variable; for `\mu` and `\nu`, the variable; for `\ceil` and `\floor`, the operand sort, then the result sort; for `\equals` and `\in`, their two sorts; for a `\dv`, its sort, then its string's code points; an associative application is not yet representable in an end, because the reader answers `KK-WAVE0-S2-ASSOC` first, and it gets fields only once the reader admits assoc (k-rust-a8, D1-SORT, 2026-11-27);
      3. sorts compare one by one, a sort variable before a sort application, then by name, then by the arguments left to right; then by their count;
      4. the children, left to right;
      5. the number of children.

      A symbolic rest variable comes last, after every element, and two symbolic rests keep their written order, since no name-independent order tells them apart. A ground end has neither.
- **Which end.** The end is settled at the KORE level where no pair of assignments of readings parts it at any open point it could turn on ("Where a point bears", below), those of the unsettled entries whose points the run meets and the entry's own where it is unsettled, and where its derivation uses no reading of an unsettled entry, so that the entries it rests on at the KORE level include none (section 2.2). Those entries are `[ruling.kore].rests_on` where the entry states it, and `rests_on` where it does not: `rests_on` is shared with `[ruling]` and may list more than the KORE derivation uses, so read against it the condition bars some ends this rule settles and admits none it does not. It is then one end under every assignment, `finals` or `nomodel`, and not `open` (the `open` row: where every assignment gives one set of ends, the end is that set). The two forms are under one rule, and whether `[ruling]`, K's text's ruling, is settled is a separate question: an end settled at the KORE level stands at an unsettled entry as at a settled one. An end not settled so is `open`, `refused` or `unsupported`. In the other direction a case whose `[ruling]` is settled has an `open` end where the end of the written KORE turns on an unsettled entry's open point, a point K's text does not leave open for `[ruling]` (the K sequence's symbols kseq and dotk, which carry their attributes and no sentence that states their values, are `kk:t397-functional-attribute-alone`'s point in every run that reaches a sequence its start does not hold; `kk:t104-kseq-attributes`, whose readings add no sentence to the written KORE, is not). That `open` names only unsettled entries, each in `rests_on` (section 2.2), never the case.
- **Where a point bears.** An assignment of readings to the open points gives a set of ends where the theory with the hypotheses of those readings fixes one list of patterns, the same in every one of its models; otherwise it gives none. Two assignments give different sets of ends where one gives a set and the other none, where they give different sets, or where some model of both theories has different ends under the two. The last clause reaches a reading that changes the form of a convention's sentence rather than adding a hypothesis, as `kk:t03-applied-rule-blocks`'s readings change the guard App' of `kk:t02-step-successors` [ruling.kore] (1) and whether a rule whose right side has no value applies, and so whether a state is final (the `finals` row above): at a state where a rule's right side has no value, the two readings can give different ends in one model, as where every right side there has none, and the state is no end under one and final under the other, even at a rule with no competitor. An entry whose readings add hypotheses that the end's derivation does not use, and that leave both sides of every such pair fixing one list or both fixing none, does not bear, and the end does not name it.
- **The default-mode end, `[ruling.kore.default_end]`.** Beside an `open` end, the entry may state the end a run reaches in default mode (section 2.4): the end of the written KORE under the readings the registry's defaults name. It holds one key of `[ruling.kore].end`'s forms and `readings`, a table of `parameter = "reading"` pairs.
  - Each parameter is the registry name of the `[default]` of an entry that the open end names or that the entry rests on, or of a table of its `[[default]]` (section 2.4, "Several points"), and its reading is that table's `reading`, or, where the default is a `policy`, the one of its `picks` it takes at this instance. These are the registry's names (section 2.4), not a second vocabulary.
  - Every id of the open end whose entry has a `[default]` has its parameter there; an id whose entry has a `[[default]]` has at least one of its parameters there, those of the points the run meets (which points those are is the statement's claim, and no tool checks it). An id whose registry row is undecided has no default, and default mode answers open on it, as strict mode does (section 2.4); so an `open` default end names only ids of the strict end whose entries have no default.
  - `finals` and `nomodel` there are answers under the readings' hypotheses, not the entry's own, so they stand at an unsettled entry too. The patterns are of `finals`'s form, and every other rule of `[ruling.kore].end` holds of it.
  - It stands only where `[ruling.kore].end` is `open`. Where the strict end is exact, that end is the default-mode end as well, and it is not repeated.
  - **It is execution's default, never the ruling.** What the entry rules is `[ruling]`, the readings and the strict `[ruling.kore].end`. The default-mode end states what the written KORE gives under named hypotheses, which holds whatever KCore decides, and a reading being a default is no argument for it. It stands inside `[ruling]`, so inside the ruling hash (section 6): a change of the readings it is stated under, as when KCore changes a default, is a change of that statement and moves the hash. `[default]`, the choice itself, stays outside.
- **A value the text names none of.** Where the text states that exactly one value exists and names none (a written one-value fact, `kk:t14-total-no-equation`'s shape), the end holds the unnamed application itself as a pattern (`f(a)`), which denotes the end in every model; where the run inspects that value, the end is conditioned (`kk:t423-unstated-fact-conditional-end`). It is never `open` on such a point, which no unsettled entry's readings part. Where no one-value fact is written the application may denote nothing, and that is `kk:t13-fn-no-equation`'s point. A text of form `invalid` has the end `refused`, where it has an end.
- **`end` alone.** At a hand-written KORE text, `[ruling]` already rules the written sentences, so `[ruling.kore]` may hold `end` alone, with no statement and no basis; the end then follows from `[ruling]`.
- `end` is part of `[ruling]`, so it is inside the ruling hash (section 6): setting or changing an end moves it.
- **The open set of a text with no end, `[ruling.kore].open`.** A text entry with no `[ruling.kore].end`, a kompiled text or a hand-written one without `start.kore`, has no run whose end can be stated, and its written KORE may still turn on open points. There `[ruling.kore]` may hold `open = ["kk:<full id>", ...]` beside its statement: a non-empty list of full ids, each once, read as a set, of the unsettled entries whose readings part what the written sentences state, by the test of "Where a point bears" read of the text's meaning rather than of one run's end; the entry itself is among them where its own point bears there. Each id is the entry itself or one of `rests_on`, and the statement or the reason names each. A settled text whose written KORE turns on an unsettled entry's point rests on that entry at the KORE level only, and its `open` names it (section 2.2). It is a key of its own, not `[ruling.kore].end`'s `open`: beside an end, the end states the open set. `tools/check.py` checks its form only (section 5): that each id is so, named so and stands so. That the readings of each id part the meaning, and that no other entry's do, is the reason's claim, argued in the statement or the reason, and no tool checks it. It is part of `[ruling]`, so inside the ruling hash (section 6).

### 2.4 The default, `[default]`

An execution that meets an unsettled entry's open point runs in one of two modes. In strict mode it answers open there. In default mode it takes one named reading, the default, and records in its result the reading it used. KCore decides each default and records it in its parameter registry, `kcore/open-points.toml`, which is the authority. The entry records the same default, and `tools/check.py` checks that the two agree (section 5, cause 4).

```toml
[default]                                           # unsettled only; a table of its own, outside [ruling], last in the file
parameter  = "<the registry's descriptive name>"    # never a kk or ticket id
reading    = "<one [[reading]].name>"               # exactly one of reading | policy
policy     = "<a stated policy>"                    # picks one named reading per instance
picks      = ["<reading>", ...]                     # with policy only: the readings it can pick
decided_by = "KCore"
reason     = "<KCore's reason>"
```

- **A default is execution's choice, never the ruling.** The ruling stays strict: `[ruling]`, the readings and `[ruling.kore].end` (`open` wherever the end turns on an unsettled entry's point) are what the entry rules, and `[default]` changes none of them. The end under the defaults is stated apart, beside an open end, in `[ruling.kore.default_end]` (section 2.3). It stands outside `[ruling]`, so it is outside the ruling hash (section 6) and the answer hash (section 4), and adding or changing it moves neither. It is written last in `entry.toml`, so that adding it moves no line that a citation of the form `entry.toml:LINE` names. A reading being the default is no argument for it. Settling the entry is a ruling change, argued from K's text as any other.
- **`parameter`** is the registry row's `name`: a stable descriptive name of lower-case words joined by hyphens, never a catalogue or ticket id. No two entries name one parameter.
- **`reading` or `policy`**, exactly one. `reading` is the registry's `default`, one of the entry's `[[reading]]` names. `policy` is the registry's `policy`, a stated rule that picks one named reading per instance. A run under a policy records the reading picked at each instance. `picks` stands beside a `policy` only: the two or more readings it can pick, each one of the entry's `[[reading]]` names.
- **`decided_by`** is `"KCore"`. **`reason`** is KCore's reason, as the registry states it. It is a reason for a default, not a derivation from K's text, so the rule on implementation words in `[ruling].reason` (section 2.2) does not reach it.
- **Agreement with the registry.** The registry row whose `entry` is `kk:<id>` gives the entry's default (at an entry of several points, the row of each point gives that point's: "Several points", below).
  - The entry has `[default]` exactly where that row is `status = "decided"`.
  - Its `parameter`, `reading`, `policy` and `picks` are the row's `name`, `default`, `policy` and `picks`, with the picks in any order. `reason` is copied, and not compared.
  - An undecided row gives no default. Its entry has no `[default]`, and default mode answers open there, as strict mode does.
- **Several points** (k-rust-a8, SCHEMAPTS, 2026-11-27). An entry whose readings answer more than one open point, each of which the registry may decide apart (`kk:t143-float-special-operands`: absFloat at a zero, at an infinity and at a NaN, --Float at each of the same, and the other operations at a zero divisor, an infinity or a NaN), writes `[[default]]` in place of `[default]`: an array of tables, one per point the registry decides, each with the keys of `[default]` and `point`:

  ```toml
  [[default]]                                         # one table per point the registry decides
  parameter  = "<the registry row's name>"
  point      = "<the point's name>"                   # a descriptive name, unique in the entry
  policy     = "<the row's policy>"                   # or reading = "<the row's default>"
  picks      = ["<reading>", ...]                     # with policy only, the row's picks
  decided_by = "KCore"
  reason     = "<KCore's reason>"
  ```

  - **`point`** names one of the entry's open points: lower-case words joined by hyphens, never a catalogue or ticket id. It is the entry's name of the point, not the registry's of the parameter. Its whole name, compared across the catalogue, is `<id>/<point>` (`native/READINGS.toml`, "point"). Every other key is the single form's, with its rules.
  - **One table per point, one point per parameter.** No two tables of one entry have one `point` or one `parameter`. An entry has a table for exactly the points the registry decides, so an entry of several points writes `[[default]]` even where one of its points is decided, and none where none is. An entry of one point keeps the single `[default]`, which has no `point`.
  - **The registry rows.** A row of an entry of several points carries `point`, the same name. The registry holds, per entry, either one row with no `point` (an entry of one point) or one row per point, each with its `point` (an entry of several), never two rows of one point.
  - **Agreement.** A `[[default]]` table is paired with the row of its entry whose `point` is the table's; a `[default]` with the entry's one row, which has no `point`. The pair's `parameter`, `point`, `reading`, `policy` and `picks` are the row's `name`, `point`, `default`, `policy` and `picks`, with the picks in any order. The entry has a table of a point exactly where that point's row is decided. `reason` is copied, and not compared.
  - **A reading's points** (k-rust-a8, FLOATROWS, 2026-11-27). At an entry of several points a `[[reading]]` names the points it is a reading of in `points`, a non-empty list of point names, each once, each a descriptive name:

    ```toml
    [[reading]]
    name   = "abs-positive-zero"
    points = ["abs-zero"]                               # a reading of one point
    ...
    [[reading]]
    name   = "rest"
    points = ["abs-zero", "abs-infinity", "abs-nan", "neg-zero", "neg-infinity", "neg-nan"]
    ```

    A point's readings are exactly the entry's `[[reading]]`s whose `points` name it, and nothing else states them: at t143, abs-zero's are abs-positive-zero, keeps-zero and rest. They are a set: their order in the file means nothing, and a reader that compares them (a registry row's readings against the entry's) compares them as a set. A reading shared by several points (rest) lists each. Each name of `points` is the `point` of a `[[default]]` table of the entry or of a registry row of the entry, decided or not. A `[default]`, the form of an entry of one point, has no reading with `points` beside it. A `[[default]]` table's `reading`, or each of its `picks`, is one of its point's readings. A reading whose point no registry row names yet carries no `points` (t143's signed-limits and nan-and-negative-zero, of the other operations, until a row of KCore's assigns them). `points` is part of `[[reading]]`, so inside the ruling hash (section 6).
  - What each reading states, and which instances of the entry's text are of which point, is the entry's `[ruling]` and readings' statement (t143's readings each name the operation and the kind of operand they speak of); `points` names the points, and `[[default]]` adds no reading and states no point the ruling does not.
- **Reading ids** (k-rust-a8, 2026-11-27). A reading, assumed at a point, is named `kk:<id>#<reading>` at an entry of one point. At an entry of several points it is named once per point its `points` lists, `kk:<id>/<point>#<reading>`, the reading at that point: `kk:t143-float-special-operands/abs-zero#abs-positive-zero`, and rest once at each of t143's six points (`kk:t143-float-special-operands/neg-nan#rest`). A reading of no point there has no id until it is given one. The point's whole name in such an id is `<id>/<point>`, as `native/READINGS.toml` states it. `tools/check.py --reading-ids ID` prints an entry's ids; `native/tools/expect.ts` composes each read-table id from its row's fields in the same form.
- **Where a default differs from another implementation**, `kore.k`'s case documents record the difference, not the entry.
- **`interpreter` and the end are independent.** `interpreter = "unsupported"` records a coverage gap of one implementation, `kore.k`, and never contradicts `[ruling.kore].end` or `[ruling.kore.default_end]`, which state what the written KORE gives whatever any implementation computes; kk:c131-set-overlap-library-and-cell is the first case to carry both.

## 3. The ruling of a text entry

A settled text entry has `statement`, in prose, and `form`:

| `form` | the statement says | further fields |
| --- | --- | --- |
| `means` | what the sentence or the construct denotes | none |
| `same-text` | the construct changes no sentence: the text equals another entry's | `other = "kk:tNN-..."` |
| `differs-in` | the construct changes these sentences against another entry | `other`, `sentences` |
| `no-sentence` | the construct gives no sentence of its own | none |
| `rejected` | there is no text: the frontend refuses the K text | none |
| `no-model` | the sentences as written have no model at the stated point | none |
| `hook-value` | the value of a hook at stated arguments | `hook`, `points` (argument and value pairs, or `unstated`) |
| `invalid` | the text is not a valid KORE definition (a condition of kore-syntax.md's Validity fails); every implementation refuses it, naming the entry | none |

- `invalid` claims only invalidity. Whether the text would have a meaning is stated in the entry's statement, case by case: as no meaning, argued (a pattern of no sort is no pattern, `kk:t412-ill-sorted-application`), or as the definite theory the invalid text would otherwise have. An implementation refuses the text either way, and its refusal cites the entry. A refusal may say that the text has no meaning only for a case the entry argues as such; otherwise it says that the text is invalid KORE.
- `invalid` is not `no-model`. A text of form `no-model` is a valid text and a theory, a set of patterns that no model satisfies, and that is its meaning. Only a hand-written KORE text carries the form `invalid`: one `.kore` file in `[text].files`, `kompile = "not-run"` (`tools/check.py` checks both).
- **A request a valid text cannot answer** (k-rust-a8's ruling of 2026-11-27, option (a)). Where the text is valid and the request asked of it has no answer (a module name that is none of the text's modules, `kk:t462-requested-module-absent`; a start that is no valid pattern of the module's theory, `kk:t463-start-not-valid-pattern`), the entry is of form `means`: the statement says what the request denotes, which is nothing, and that the text is not invalid. It carries `refuses = true` in `[ruling]` (section 2.1), and its `[ruling.kore].end` is `refused`, naming the entry itself. Every implementation refuses the request naming the entry and does not say that the text is invalid KORE. `tools/check.py` reads the field as written: it admits a self-naming `refused` end at form `means` only beside `refuses = true`, and never infers a refusal from the statement or the reason.

- A `hook-value` entry quotes the `domains.md` sentence in `ruling.basis` and needs no K text. A point the prose leaves open makes the entry `unsettled`, with the candidate values as readings.
- `rejected`, `same-text` and `differs-in` are statements about what the frontend delivers.

## 4. `evidence.json`

Written by `tools/case.py`, never by hand.

```json
{
  "inputs":  {"answer": "<sha256>", "def.k": "<sha256>", "pgm": "<sha256>"},
  "kompile": {"release": "K v7.1.337", "command": "kompile --backend haskell ...", "exit": 0,
              "kore.txt": "<sha256>", "message": null},
  "ruling_canonical": {"settled": ["inj{SortS,SortKItem}(Lblb...(1))"],
                       "readings": {"applied-blocks": ["..."], "empty-result-does-not-block": ["...", "..."]}},
  "implementations": {
    "haskell": {"version": "K v7.1.337: kompile --backend haskell; krun --search (kore-exec 0.1.155)", "finals": ["..."]},
    "llvm":    {"version": "...", "finals": ["...", "..."]},
    "kcore":   {"version": "kcore-spec <commit>, kcore oracle", "finals": ["..."], "imported_from": "<file sha256>"}
  }
}
```

- `inputs` holds the SHA-256 of each file of `[text].files`, and `answer`.
- `inputs.answer` is the hash of the answer fields alone, so that a change of a reason, a basis or a disposition leaves the evidence current. It is the SHA-256 of the UTF-8 text of this JSON value, with sorted keys, no space after `,` and `:`, and characters outside ASCII written as themselves (`check.answer_hash`):

  ```json
  {"finals": <[ruling].finals or null>, "finals_canonical": <[ruling].finals_canonical or null>,
   "kompile": <[text].kompile>,
   "readings": [{"finals": <or null>, "finals_canonical": <or null>, "name": <name>}, ...]}
  ```

  with the readings in the order of `entry.toml`.
- `kompile` is absent for an entry that has no K text to kompile (a KORE text, a quoted declaration). Its `exit` is 0 exactly when `[text].kompile` is `accepts`; `message` is kompile's output where it refused the text, else `null`. `kore.txt` is the hash of the entry's `kore.txt`, absent where kompile wrote none.
- `ruling_canonical` (a case only) is the hand-written `finals` (`settled`), and each reading's (`readings`, by name; a reading with a prose `answer` has no key), in the canonical text `tools/korek.py` prints. It is a translation of the ruling and changes no word of it. `tools/case.py` parses each term with `kast` against the kompiled `def.k`: the term the `<k>` cell holds, for a configuration of one cell; the top cell, for one of several. Where `kast` does not parse the terms (a cell collection of several instances, or of none), the entry carries `finals_canonical` in place of `finals`, taken as written.
- A row of `implementations` holds `version` and `finals` (canonical texts, sorted), or `error` where the implementation failed. `kcore` is optional, added by `tools/case.py --import kcore=FILE` with `imported_from`, the SHA-256 of FILE. A row is kept only while the K text it was computed from is unchanged. For a text entry the rows hold what was observed of each implementation on the text, and there may be none.
- `kore.k`'s result is not stored: `tools/check.py` runs it and treats it as one more implementation.

## 5. What `tools/check.py` checks

An entry fails for one of four causes.

1. **Schema fault.** `entry.toml` does not parse; a field of section 2.1 is missing, has a value outside its list, or is not one of the fields (a `family` outside the closed list of section 2.1, "The families"; a missing `family` only where some entry of the package carries one, and otherwise the run prints one line saying that no family is required); no `ruling.basis`, or one without `locator` and `quote`; an unsettled entry with fewer than two readings, or a reading without an answer and a consequence; a settled entry resting on an entry that is not settled, unless the entry's open set names it (its open `[ruling.kore].end`, or a text's `[ruling.kore].open`); `rests_on` naming no entry; an unsettled case without `interpreter`; `interpreter = "refused"` where no unsettled entry of `rests_on` has its open point named by a reason of `kore.k`'s refusals; `interpreter = "unsupported"` without `unsupported_ticket`, or `unsupported_ticket` beside another `interpreter`; a word of an implementation in `reason` (`haskell`, `llvm`, `krust`, `kcore`, `backend`, `compatibility.md`); `[text].kompile` against the exit code in `evidence.json`; an `[[observe]]` pointer that does not hold; a field of `[ruling.kore]` other than `statement`, `basis`, `end`, `default_end`, `open` and `rests_on`, or a `[ruling.kore]` with no statement that is not `end` alone (with its `default_end`) at a hand-written KORE text; a `[ruling.kore].open` (section 2.3, "The open set of a text with no end") at an entry that is no text entry or beside an `end`, that is not a non-empty list of ids each once, or with an id that names no entry by its full id, names a settled entry, is neither the entry nor one of `rests_on`, or occurs neither in `[ruling.kore].statement` nor in `[ruling].reason` (its form only: whether each id's readings part the meaning is not checked); a `[ruling.kore].rests_on` (section 2.2) that is not a list of full ids each once, or that names an id the top-level `rests_on` does not; a `default_end` (section 2.3) beside an `end` that is not `open`, without a non-empty `readings` table, with a parameter there that is the `[default]` of no entry the open end names or the entry rests on, with a reading that is not that `[default]`'s `reading` or one of its `picks`, without a reading for an id of the open end whose entry has a `[default]`, with an `open` naming an id the strict end does not name or whose entry has a `[default]`, or whose one end key fails a rule of `end` (its `finals` and `nomodel` stand at an unsettled entry too); an `end` (section 2.3) that is not exactly one of its four keys, `finals` that is not a list of strings, `finals` or `nomodel` at an unsettled entry whose `[ruling.kore].rests_on`, or `rests_on` where that is absent, names an unsettled entry (such an end is settled at the KORE level: its one key names no open id, so its open set is empty, and its derivation uses no reading of an unsettled entry; that no pair of readings parts it is the reason's claim, which the script does not check), `open` that names no unsettled entry that is the entry or one of `rests_on`, `refused` that names no settled entry or names the entry itself at a form other than `invalid`, unless the form is `means` and `[ruling].refuses` is `true`, an end other than `refused` beside `refuses = true`, a `refuses` that is not the boolean `true` or that stands elsewhere than at a settled text entry of form `means` (the field read as written, never inferred from prose), `unsupported` that is no ticket's name, an end at a text entry that is no hand-written KORE text, `finals` or `open` there without `start.kore`, or an end other than `refused` at a text of form `invalid`; a `start.kore` beside a text that is no hand-written KORE text; a `default` that is neither one table (`[default]`) nor a non-empty array of tables (`[[default]]`); a `[default]` or a table of `[[default]]` (section 2.4) at a settled entry, with a field not of its list (`point` is of `[[default]]`'s only), without exactly one of `reading` and `policy`, with `picks` beside a `reading`, with a `policy` and fewer than two `picks` or a pick twice, with a `reading` or a pick that is no `[[reading]]` name of the entry, with a `parameter` that is no descriptive name or that another entry's default names too, with `decided_by` other than `"KCore"`, or without `reason`; a table of `[[default]]` whose `point` is no descriptive name, or two tables of one entry with one `point` or one `parameter`; a `[[reading]]`'s `points` that is not a non-empty list of descriptive names each once, a `points` beside a `[default]`, or a `[[default]]` table whose `reading` or a pick is no reading of its point (none whose `points` names it); a `[[ruling.external_quote]]` (section 2.2) that is not an array of tables, a table with a key not of its four or without one of them, a `pin`, `locator` or `text` that is not a non-empty text, a `verified` that is not a bool, a `pin` that is the `name` of no `[[spec]]` row of `specs/SPECS.toml` (a manifest absent or not parsing is a fault where an entry has a table), or an `external_quote[N]` in `[ruling].reason`, `[ruling].statement`, `[ruling.kore].statement` or a `[[reading]]`'s `statement`, `answer` or `consequence` whose N is not an index of the array (a top-level `[[external_quote]]` is a field not of section 2.1) (whether a table's `text` stands at its `locator` is not checked, and no pinned copy is read).
2. **Stale.** A hash in `evidence.json` is not the present one (the answer, a file of the K text, `kore.txt`), the canonical text of the ruling is missing, or there is no `evidence.json`.
3. **Unrecorded or outlived difference**, for each implementation result of a case, `kore.k`'s included:
   - settled: the result equals `ruling_canonical.settled`, or a disposition names the implementation. Equal and named fails: a disposition does not outlive its difference.
   - unsettled: the result equals one reading's finals and no disposition names the implementation; or a disposition names it, and then `difference` requires that the result equal no reading, and `coincides:<name>` that it equal that reading's finals. `reading:<name>` is not compared.
   - `kore.k` at an unsettled case: its result equals the finals of the reading `interpreter` names (not compared where that reading's answer is prose); or `interpreter` is `"outside"` and a disposition names `kore.k`; or `interpreter` is `"refused"` and `kore.k` refuses the text for a reason that names the open point of an unsettled entry the case rests on. A refusal is no reading's finals, so at an entry whose `interpreter` is not `"refused"` it fails, and at a settled entry it is a difference. Where `interpreter` is `"unsupported"`, `kore.k` is not run, its result is not compared and needs no disposition, and the line names the ticket (`kore.k:unsupported:<ticket>`).
   - a disposition names an implementation of which no result is recorded.
4. **Registry disagreement** (section 2.4), checked after cause 1 and before cause 2: KCore's registry has a decided row for the entry and the entry has no `[default]`; the entry has a `[default]` and no row of no `point` names it, or its row is undecided; or the row's `name`, `default`, `policy` or `picks` is not the `[default]`'s `parameter`, `reading`, `policy` or `picks`. At an entry of several points ("Several points"): a decided row of the entry whose `point` no `[[default]]` table has, or a decided row of no `point` beside `[[default]]`; a table whose `point` is the `point` of no row of the entry, or whose row is undecided; or the row's `name`, `default`, `policy` or `picks` is not the table's `parameter`, `reading`, `policy` or `picks` (the `point` is compared by the pairing itself: a table pairs only with the row of its point); a `[default]` beside rows that carry a `point`; a name of a `[[reading]]`'s `points` that is the `point` of no `[[default]]` table and of no registry row of the entry. And a parameter of `[ruling.kore.default_end].readings` that names no decided row, or whose reading is not the row's `default` or one of its `picks`. The line reads `FAIL registry:`.
   - The registry is `$KORE_IN_K_OPEN_POINTS`, else `kcore/open-points.toml` at the root of the checkout that holds the package.
   - Where that file is absent, cause 4 is skipped, and the run prints one line saying so. Each `[default]` is then checked against its entry only (cause 1).
   - The registry's own rows are checked as the catalogue reads them, and a fault there fails the run, on a line `open points: FAIL registry:`: a file that does not parse; a row whose `entry` names no entry by its full id; two rows of one `name`; two rows of one `entry` of which one carries no `point`, or two of one `entry` and one `point`; a `name` or a `point` that is no descriptive name; a `status` other than `decided` and `undecided`; a decided row without exactly one of `default` and `policy`, an undecided row with either, or `picks` that do not stand beside a `policy`.

An implementation that differs from the ruling under a disposition is not a failure, whichever implementation it is.
A text entry is checked for causes 1, 2 and 4.
What the script does not check: that a `quote` stands at its `locator`, that the reason follows from the basis, and the rule on `source = "kompiled"`.

It prints one line per entry, its status and, for a case, how each implementation stands (`=`, `reading:<name>`, `coincides:<name>`, `refused:<reason>`, `unsupported:<ticket>`, `differs`), then a summary: the entries that pass, how many are settled and unsettled, and per implementation the number of recorded differences, `kore.k`'s apart. `kore.k`'s count is the list of cases where the catalogue's interpreter does not compute the settled ruling or computes no reading of the text: work for `kore.k`, not a fault of the entry. Before the entries it prints one `open points:` line where the registry is skipped, and one per fault of the registry; the summary ends with the registry the run read, or `open points: not checked`.

## 6. The ruling hash

A reader of the catalogue that rests on an entry (a `rows.toml` row of kcore-spec) records which ruling it read by the entry's ruling hash. `tools/check.py --ruling-sha ID...` prints it, one line `ID SHA` per id (`kk:ID` or `ID`). It is the SHA-256 of the UTF-8 text of this JSON value, serialized as `inputs.answer` is (`check.ruling_hash`):

```json
{"reading": <the [[reading]] blocks, in order, or []>, "ruling": <the [ruling] table, with its [ruling.kore], [[ruling.basis]] and [[ruling.external_quote]], each [[ruling.external_quote]] table without its `verified`>}
```

Each `[[reading]]` is hashed whole, its `points` included (section 2.4, "Several points"). The dispositions, notes, `[[observe]]` pointers, `subject`, `family`, `rests_on`, `[text]`, `[default]` (or `[[default]]`) and each external quote's `verified` are outside it: a change of those leaves a citing row current, and a change of the ruling, of a quoted sentence, of an external quote (its `text`, `locator` or `pin`) or of a reading marks it stale. `verified` records whether a tool has checked the quote against its pin (section 2.2, "External quotes"), not what the entry rules, so it is left out only inside `[[ruling.external_quote]]`; a key of that name anywhere else is hashed as written. A default is execution's choice and no part of the ruling (section 2.4), so setting or changing one moves no ruling hash. `[ruling.kore.default_end]` is inside it: it states what the written KORE gives under the named readings, so a change of its end or of its readings moves the hash, as a change of any statement does (section 2.3). `[ruling].refuses` is inside it too: whether the entry rules a request to have no answer is part of its ruling (section 3).
