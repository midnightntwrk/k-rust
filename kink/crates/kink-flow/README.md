# kink-flow

The primary usage flow of kink:
a K specification, a concrete corpus of programs an LLM writes for it,
cached results, a mutation list, a kill search and a survivor report.
The root README's "Using kink-flow" section is the walkthrough; this file is the reference.
[`examples/vending`](../../examples/vending) is a worked K flow of the newer features, each commented where it is declared and walked command by command with real outputs:
declared ends (`[[end]]`, "Declared ends"), case expectations as K patterns ("Expectations of a K flow"), an `accepts` and an `end` projection, one with a `domain` ("Projections", "Kills under each projection"), a generated grammar set and a parse negative ("A generated grammar set", "Programs rejected before they run"), and `admit` with `--mutations`.

This crate provides the corpus manifest and the `check` command (flow F-02),
the result cache (flow F-03), which the `coverage` command reads: the obligations the specification states, family by family, each covered or open, with a target for each open one ("`kink-flow coverage`" below),
the mutation list with its resolution into patches (flow F-04),
the kill search with its killer cache, the `run` command (flow F-05),
the survivor report with the `report` command (flow F-06),
Markdown sources (flow F-10),
the outcome cache: proved outcomes kept across commands and `run --verify` (flow F-14),
one baseline run per program per command (flow F-12),
report usability: named oracle slots, timings, leaf censuses in the causes of stopped runs, and the rules no mutation targets (flow F-13),
per-input pattern checks with the `query` command (flow F-18; "Checking a pattern" below),
the `fuzz` command: hole values of a template program that kill a mutation, match or fire a rule, or hit a pattern, found by k-rust-fuzz on kink's own sides (fz26 P7-KINKFLOW T3a and T5; "Killing a survivor with `fuzz`" below),
the mutations directory, anchors by a suffix of a label's components and the required `misunderstanding` (CF-13; `MUTATIONS.toml` below),
the resolve-only check of a mutation list, `check --mutations` (CF-18; "Checking mutations" below),
the definition exclusions read at admission, each named with its causes by one formatter for every command, with `check` failing when a fact known before any mutant runs makes a verdict impossible (CF-02; "When `check` fails" below),
the compared cells: the specification's unobservable cells left out of every comparison, a manifest's narrowing, and every document naming the cells compared ("Which cells are compared" below),
the corpus record, a `kink.lock` with one section per command that `run --lock`, `coverage --lock` and `compare --lock` read and rewrite, each its own: `[run]`, one recorded killer per killed mutation, kept while it still kills, `[coverage]`, the same for the condition flips with each family's open and waived obligations, and `[compare]`, one verdict per implementation, program and view ("The corpus record" below),
the comparison of other implementations of a corpus's system with the definition, over its programs, inputs and `[stop]`, under declared views, with `compare` (FB-47; "Comparing implementations" below),
the report of which programs are redundant, from the mutations the corpus kills, the patterns it hits and the items `coverage` covers, each cell of the kill and pattern matrices asked only where a decision needs it (`--full`: `run --full` and `query --full`, with the same decisions), with `prune` (FB54-PRUNE, FB56; "Redundant programs" below),
the admission of a case found elsewhere: what the flow says of a candidate case document, the obligations its baseline run would newly discharge, and the case document to save, written nowhere, with `admit` (PJ-22; "Admitting a case found elsewhere" below),
the snapshots of a projection whose relation is a snapshot, values a user accepted that `compare` judges an implementation's value against, written only by `accept` (PJ-20; "Snapshots" and "Accepting snapshots" below),
and the library for both front ends, kink-flow's command line and the krs front end (`krs kink <verb>`): one manifest schema with a K or a KRS `[spec]`, one command layer, and the deterministic `--output verdicts` rendering (CF-40; "Front ends" and "Verdicts" below).

## Building

Build the portable (no-Z3) profile for the LLM loop, from the root of k-rust's checkout:

```sh
cargo build --release -p kink-flow --no-default-features
```

The executable is `target/release/kink-flow`.
kink-flow's default features are the Z3 solver profile, as k-rust's and the other kink crates' are (the root README, "Gate"), and k-rust's own workspace build and test run use it.
Under Z3 every solver query of kink's backends is bounded by Z3 resource units (`budget.smt_resource_limit`), never by the clock, so the caches are on in both profiles ("The cache directory").
A complete exploration with no match is `no` under Z3 only when the search received no undecided solver answer (`query`, "Answers"), and its `cause` then names that count.

## `FLOW.toml`

```toml
[spec]
entry = "calc.k"              # relative to this file's directory
main_module = "CALC"
syntax_module = "CALC-SYNTAX" # optional
include_dirs = ["."]          # optional
md_selector = "k"             # optional
assume_joined = ["root:CALC.add-one,CALC.add-two#337aa3962ecb9eb79c8ff961bdb03f41"]   # optional; findings named as premises
hook_modules = []             # optional; hook modules the definition runs with

[corpus]                      # optional; the cases are in this file's directory when absent
root = "../corpus"            # the corpus root, relative to this file's directory ("The corpus root")

[budget]                      # optional
time_ms = 10000
max_depth = 100000
work_factor = 4               # optional; default 5: a mutant's run may use max(5 × P, P_max) polls
baseline_max_work = 200000    # optional; baselines bounded by time and depth only when absent
baseline_max_polls = 50000000 # optional; a baseline run's polls, the work inside a step included
smt_resource_limit = 370000   # optional; Z3 resource units of a query's first attempt

[[projection]]                # optional; one projection, `default`, when absent ("Projections")
name = "regs"
compare = ["k", "regs"]       # compare only these cells; default: every observable cell

[run]                         # optional
projections = ["regs"]        # optional; default: every projection of the flow ("Kills under each projection")
determinacy = true            # optional; default false: a determinacy slot ("Determinacy kills")
executed_cells_only = true    # optional; default false: past a row's first kill under a projection, the others on the cells run ("Kills under each projection")

[stop]                        # optional; every run ends where its paths end when absent
after = ["CALC.frame-end"]    # and/or before = [...]: rewrite rules by exact K label
count = 60                    # optional; default 1
when = { function = "Frame", cells = ["frames"] }  # optional; krs kink only: a stop condition

[[program]]
id = "add"
file = "programs/add.calc"    # or: text = "1 + 2"; neither on a definition without $PGM
start_sort = "Exp"            # optional; only with file or text
variables = { N = "42" }      # optional; configuration variable $N = 42
stop_count = 120              # optional; only with [stop]: this program's count
expect = { rejected = "parse" }   # optional; or "input": the program must be rejected before it runs ("Programs rejected before they run")

[[patterns]]                  # optional; the patterns `query` and `fuzz --pattern` ask
files = "patterns/*.toml"     # kink pattern lists, matched as a [[program]] glob matches cases

[[end]]                       # optional, a K flow only; any number ("Declared ends")
class = "refused"             # or "finished"
function = "failed"           # K label of a Bool function of the configuration's top cells
reason = "why"                # optional, a refused end only: K label of its reason function
```

A KRS corpus declares its specification as the K a KRS package emits, which the krs front end (`krs kink <verb>`) binds:

```toml
[spec]
# The Cargo package (krs --package) and its definition facet (krs --definition).
krs = { package = "story-plus", definition = "main" }
assume_joined = []             # optional, as above
```

With `krs`, `[spec]` takes no other key but `assume_joined`: `entry`, `main_module`, `syntax_module`, `include_dirs` and `md_selector` are each the error `spec.<key>: not allowed with spec.krs: the krs front end supplies it`, `hook_modules` the error that the krs front end builds the package's hook modules from its hooks crate and supplies them, and `krs` takes exactly the keys `package` and `definition`, both required.
The krs front end builds a package's hook modules as `krs run` and `krs prove` build them and sets them on the manifest it binds (`FlowManifest::with_hook_modules`, each `HookModule::built`: the absolute path of the file the build wrote and the SHA-256 of the bytes it built), so a KRS flow is judged with the modules, and keyed by the identities, that `krs prove` reports; a list written in the manifest could name other bytes.
A KRS flow names the definition it is for, `PACKAGE:FACET`.
Every file of a flow is a function of one definition: `definition.k` is its emitted K (which KRS-managed corpora should keep out of version control and regenerate with `krs kink emit --corpus DIR` before `--locked` checks, while hand-authored K files stay tracked), a mutation is a patch of that K, and each section of the corpus record holds its verdicts.
So the flow says which definition that is; a record that does not name its subject can be overwritten by another's.
A declaration without `package` is the error `spec.krs.package: missing`, which says what to add.
The corpus record's header states the same name ("The corpus record").
Every other table is the same for both kinds of corpus.
kink-flow refuses a KRS corpus (``spec.krs: a KRS corpus: run `krs kink <command>` in the package``, stage `manifest`); the krs front end refuses a K corpus (`spec.entry: a K corpus`, naming `kink-flow`), and refuses a KRS corpus of another package or facet than the command selected before it builds or writes anything (stage `definition`, reason `another-definition`, naming both).
A `krs kink` command given `--corpus DIR` takes the package and the facet from the flow, so it needs no `--package` and no `--definition`.

Every path is relative to the manifest's directory and must stay inside it, except the paths of the cases in a flow that names a corpus root, which are relative to that root and must stay inside it ("The corpus root").
Unknown keys, values of the wrong type, duplicate or empty program ids,
a program with both `file` and `text`, a `start_sort` on a program with neither, and a pattern that is invalid or matches nothing are errors that name the key or the program id.

A program is a case: an assignment of a value to each configuration variable of the definition.
`file` or `text` is the program text bound to `$PGM`; every other variable is bound by name.
A definition without `$PGM` takes no program text: its case gives neither `file` nor `text` and binds every variable under `variables`,
and a program text given to it is refused (stage `inputs`, reason `stray-program`, naming `$PGM` and every declared variable with its sort), since it would bind nothing.
A case of a definition that declares `$PGM` without a program text is refused as missing it (`inputs`/`assemble`), unless a front end gives `$PGM` a default (below).

A program may also have `inputs`, a table of typed inputs by input name (`inputs = { rom = { "$file" = "rom.bin" } }`): documents of an encoding derived from the specification's declared types, which only a front end that knows those types reads (the krs front end, `krs kink`).
kink-flow keeps them as written and never reads them; a front end sets its decoder on the manifest it decoded (`FlowManifest::with_input_decoder`, the `InputDecoder` trait), which gives for each input the configuration variable it binds and the K term it denotes, reading the files a document names inside the manifest's directory.
kink binds the term as it binds a parsed value: it types the term in the definition's grammar and refuses it when its sort is not at most the variable's.
A manifest read at the K level has no decoder, so a program with `inputs` is refused (`inputs`/`typed-inputs`): at the K level, bind K text under `variables`.
A typed input may bind `$PGM` on a program without `file` or `text`: kink binds the term as a program built without the parser.
A document the decoder refuses, or a variable bound twice (by both `variables` and `inputs`, by two inputs, or `$PGM` by an input and the program's `file` or `text`), is refused (`inputs`/`input-value`, with the decoder's message or the two bindings).
A file a document names is read as a program file is: its path is relative to the manifest's directory (or, for a file a decoder reads from another, to that file's directory), resolved by the operating system, links included, and an absolute path or one that resolves outside the manifest's directory is refused.
A front end that knows the definition's main input may also read each program's bytes itself (`InputDecoder::program`) and say which variable they bind, as K text read at the variable's sort or as a term: the krs front end binds a program file to the `#[k::init]` main parameter, whatever its K name, as the file's bytes where that parameter's type is exactly `Bytes`.
Where the decoder gives no answer, or without a decoder, the program is UTF-8 text bound to `$PGM`, as above.
A front end whose definition declares defaults gives, for the variables a case binds no value for, each declared default (`InputDecoder::defaults`: the krs front end, an input's `#[k::config_var(.., default = D)]`), the value the front end lowered with the definition at the variable's declared sort; kink binds it as that value, so the case is the one that binds the default by hand, and a value the case binds replaces the default whole.
A variable with no default and no value is refused as missing (`inputs`/`assemble`, naming the variable).
A K definition declares no defaults, so without a decoder no default is bound.
A default a case takes is in its program digest (`defaults`: each variable's name and the SHA-256 of its default's KORE text), since the K text, and so the execution digest, is the same whatever the default; a case that takes none keeps the digest it had before defaults existed.
A program the decoder refuses, one it binds otherwise than as `$PGM` text while the program gives a `start_sort` (which reads `$PGM` text only), and a variable the program and `variables` or an input both bind are refused (`inputs`/`input-value`).
Whichever way a program binds, its digest holds the SHA-256 of its bytes (`program_sha256`), or, where a front end rewrites the text it binds to `$PGM`, of that text.
`fuzz` reads a template's own `file` or `text` as admission reads a program's, so a template binds what the same text as a `[[program]]` binds.
It refuses a template of a program with typed inputs, one whose program (its own, or the `[[program]]` it names) the front end binds otherwise than as `$PGM` text, and one that leaves a variable to its declared default: it varies and replays `$PGM` text and `variables` only.

### The corpus root

```toml
[corpus]
root = "../../corpus/cpu"     # relative to this file's directory; it may climb above it
```

A flow may read its cases from a corpus root it names, so that the flows of several definitions read one tree of cases.
A case is a value for each input of a machine, which every definition that takes those inputs reads alike.
Every other file of a flow is a function of one definition: the emitted K, a mutation (a patch of that K), a pattern list (a statement over its runs), a template, the corpus record, the cache, and an implementation's command and identity file (one build of one system).
So the cases live under a root that belongs to no definition, and a definition's files stay beside its flow.

Two definitions over one corpus, each flow naming `root = "../../corpus"`:

```text
corpus/                       the corpus root
  cases/t1.nat                a case; its id is cases/t1.nat in every flow
  cases/t2.nat
spec/kink/                    the flow of one definition
  FLOW.toml                   [spec] names the definition; [corpus] root = "../../corpus"
  definition.k                under `krs kink`, the K that definition emits (generated; need not be committed)
  mutations/plus.toml         patches of that K
  PATTERNS.toml               patterns over that definition's runs
  TEMPLATES.toml              case templates for `fuzz`
  kink.lock                   that definition's verdicts
  .kink-flow/                 its cache
refined/kink/                 the flow of another definition
  FLOW.toml                   the same root
  definition.k                under `krs kink`, generated; need not be committed
  mutations/zero.toml
  kink.lock
  .kink-flow/
```

What each owns:

- The corpus root owns the cases: the program files, the case documents, and the files they include or name. Each has one id, its path relative to the root, in every flow.
- A flow owns what is a function of its definition: the manifest's tables that name the definition's rules and cells or bound its runs (`[stop]`, `[observe]`, `[budget]`, `[[implementation]]`), the specification's files, the mutation lists, the pattern and template lists, an implementation's command and identity file, the corpus record and the cache.
- A KRS flow and its corpus record each name the definition they are for (`[spec] krs`, and the record's `definition`), and a command that selects another package or facet is refused before it builds or writes anything ("`FLOW.toml`").

What is relative to the root, and must stay inside it:

- a `[[program]]`'s `file`, and its `files`, `cases` and `exclude` patterns ("Programs from a pattern");
- a case document, the files it includes and the files its inputs and its expectation name;
- a file the `inputs` of a listed `[[program]]` name.

A program id that is a path (a pattern's match) is the path relative to the root.
Two flows that name one root therefore give each case the same id, in every document and in each flow's record.
The containment rule has the root as its boundary: a path may not climb above the root, and a file that a link leads out of the root is refused, the message naming the root as the manifest writes it (``programs/out.calc escapes the corpus root `../corpus` ``), never by an absolute path.
The flow's own directory is outside the root unless the root contains it, so a case cannot name a file of one definition.
The rule keeps what it kept for a manifest's directory: an id is relative to a tree that is checked in, and a flow reads two named trees and nothing else of the host.

What stays relative to the manifest's directory, whatever `[corpus]` says: `[spec] entry` and `include_dirs` (hand-authored K files stay tracked; under `krs kink`, generated `definition.k` need not be committed), `[[patterns]] files`, an `[[implementation]]`'s `command` and `identity.file` (not `identity.env`, whose variables name absolute paths), and the files a command line or a front end's layout names beside the flow (the mutation lists, `PATTERNS.toml`, `TEMPLATES.toml` and a template's own `file`, the corpus record `kink.lock` and the cache `.kink-flow/`).
Every file a command writes is among these, so no command writes under a root that does not contain the manifest's directory.

`root` is a relative path of names, `.` and `..`; an absolute path is refused, and so is a path that names no directory (`corpus.root`).
The root may be the manifest's directory itself (`"."`), contain it (`"../.."`, flows kept under the corpus) or be a sibling of it.
Without `[corpus]` the root is the manifest's directory: the layout every corpus had before the key existed, with the same documents and records.

No digest and no cache key holds the root or the manifest's directory, as written or resolved: a program's digest is of its bytes and its decoded inputs, the specification's of its files by their names relative to the manifest's directory, and a request to an implementation names the program by its id.
A flow moved to another depth, naming the same root by another path, reads the cache it had.

A case's `expect` is checked by every flow that reads the case; an expectation true of one definition only is written `[expect_for.<definition>]`, which only the flows of that definition check ("Expectations").
No flow knows which other flows name its root, since a flow anywhere may name it by a relative path; `check FLOW.toml FLOW.toml...` takes them from the command line and warns of a scoped expectation that no flow given reads ("Other flows on the corpus root"), and `prune FLOW.toml FLOW.toml...` answers for the flows given together ("Several flows").

What the layout does not give:

- No comparison between the definitions. Each flow runs the cases on its own definition and records its own verdicts; nothing checks that two definitions end a case alike. An `[[implementation]]` compares a definition with one other system ("Comparing implementations"). A statement about two definitions (that one refines the other) is a claim about every run of both, not a verdict on the corpus's runs: it belongs to the proof tool, and no kink command makes it.
- No shared verdicts. Each flow has its own record and cache; a case added under the root is run by every flow that reads it on that flow's next command, and each flow's `--locked` gate judges it for that flow's definition.
- No `prune` of the root without its flows. A flow's report is of that flow's obligations and answers for that flow only; a case redundant in one flow may be the only discharger of an obligation of another, so a case is removable from the root only when the cases kept discharge every flow's obligations, which `prune` answers for the flows its command line names ("Several flows" under "Redundant programs").
- No check that two flows are of one interface. A definition that cannot read a case's inputs refuses that case (`inputs`), naming it.

### Programs from a pattern

A `[[program]]` entry may name a pattern of case files instead of one program, so that a corpus of many cases needs no generated manifest:

```toml
[[program]]
files = "programs/**/*.imp"   # each match is a program text, as `file = "<match>"`
start_sort = "Pgm"            # optional; the entry's start_sort, variables and inputs are every match's
variables = { IN = "3" }

[[program]]
cases = "cases/*/case.toml"   # each match is a case document: one case, or named cases
```

Each match is a program whose id is its path relative to the manifest's directory (the corpus root, where the flow names one: "The corpus root"), as matched (`programs/sum.imp`, `cases/boot/case.toml`), and each named case of a matched case document is a program whose id is that path, `#` and the case's name (`cases/boot/case.toml#reset`).
Adding a matching file adds a program and removing it removes it, without editing the manifest; the id depends only on where the case is, never on the host, the corpus's absolute path or the pattern that matched it, and every document reports it as a listed program's id.
The entry is replaced in place by its matches, sorted by path, each document's named cases in document order, so the program order, and every document, never depends on the order the file system lists a directory in.
A pattern entry takes no `id`; an id that a listed program or another entry's match also gives is an error (`duplicate program id`, naming both entries).

A pattern is components separated by `/`: a literal name; a glob of literal characters, `*` (any run of characters) and `?` (one character); or exactly `**` (zero or more directories; a trailing `**` matches every file below).
It is relative to the manifest's directory; `.` and `..` components, empty components, `\`, and `[`, `]`, `{`, `}` (no classes, alternatives or escapes) are refused.
A `files` pattern has at least one wildcard (one program text is `file`); a `cases` pattern may name one case document by its path, since no other key names one.
A wildcard never matches a name that starts with `.` (the cache directory `.kink-flow/`, editor and version-control files): `**` never enters one, and a glob matches one only by its own literal first `.` (`.cases*`), as a literal component may name one;
`**` descends into real directories only, never through a link, while literal and glob components follow links.
A match is a regular file, links followed, or a link that does not resolve, which is refused when it is read, so a case never disappears silently; a directory is no match, and a named pipe, socket or device the pattern matches is an error, since reading one can block for good.
A name that is not UTF-8 is an error when the pattern matches a path through it, since no id can name that match, and is ignored otherwise.
A pattern that matches nothing is an error, not an empty corpus: a typo or a run in the wrong directory would otherwise judge every mutation by no program.

A `files` or `cases` entry takes `exclude`, a pattern or an array of patterns: a program the entry would give is dropped where an exclude pattern holds it.

```toml
[[program]]
cases = "cases/**/*.toml"
exclude = ["cases/slow/**", "cases/boot.toml#reset"]
```

An exclude pattern has the grammar of `files` (above) and is matched by that grammar alone, without the file system, as a projection's `domain` is ("Projections"): it holds a program whose id it matches or, for a case of a case document, whose document's path it matches, and a wildcard matches no name that starts with `.`.
So a pattern of a document's path drops every case of the document, and a pattern of a named case's id (`cases/boot.toml#reset`) drops that case alone; it needs no wildcard and no `.toml` suffix.
A document an exclude pattern drops whole is not read: it is no part of the corpus.
An array of exclude patterns names each once.
Each exclude pattern must remove some program the entry gives, judged against the entry's matches before any exclude, as a pattern that matches nothing must not: a pattern that selects nothing is a mistake (refused at `program[i].exclude[j]`, or `program[i].exclude` for one pattern).
A pattern that holds only cases of a document another pattern drops whole removes nothing, since that document is not read.
An entry whose excludes remove every program it gives is refused (`program[i].exclude`), as an empty pattern is.
A listed program (`id`) has no `exclude`.

`files` takes `exclude`, `start_sort`, `variables` and `inputs` beside it (`file` and `text` are the matches').
`cases` takes no other key but `exclude` and `stop_count`: a match is a case document, the document `krs run --case` reads, so the document is the whole case in every tool.
A document of one case holds the case's inputs under `[inputs]` by input name, the end it expects under `[expect]` and of a named definition under `[expect_for.<definition>]` ("Expectations", below) and who found it under `provenance` ("Provenance", below), and no other top-level key; in a flow with a K declaration it may also give `start_sort` (below).
A document of named cases holds only `case`, the list of its cases: an array (`[[case]]` tables) of named cases, each a table of `name`, `inputs`, `expect`, `expect_for` and `provenance` (and `start_sort` in a flow with a K declaration), and of includes, `{ "$data-file" = "path" }`, each naming a `.toml` or `.json` file whose document is such a list (an array, or a table whose one key is `case`), whose cases stand at the include's place; `case` may itself be an include.
A name is a nonempty string that no other case of the document has, the included files' cases included, so that the document's path and the name identify the case; the cases are programs in document order.
A case's `run`, how `krs run --case` runs it on its own, is refused, in a case and beside `case`: kink runs every program as the corpus says (`[stop]`, `stop_count`, `[budget]`), and the ends a kill compares are those of that one observation.
A `stop_count` beside `cases` is not part of the case but of how the corpus observes it ("Where a run ends"), and applies to every case the entry matches.
A value many cases share is written once in a file the documents include, through the encoding.
The paths a case document's inputs name are relative to the document's directory as matched, not that of the file a link leads to, which is the directory `krs run --case` resolves them against for the same path; those an included file names, its includes' and its cases', are relative to that file, links resolved.
The document and its included files are read when the manifest is, inside the manifest's directory by the rule a program file is read by; a document that cannot be read, is no TOML, has another key, an `inputs` that is not a table, an unnamed case, a name given twice, an include that includes itself, directly or through others, or a list of no case is a manifest error naming its program and the position.
The last component of a `cases` pattern must end in `.toml`: kink hands typed inputs to the front end's decoder as TOML values, so it reads case documents in TOML, and an included JSON file as TOML values, refusing JSON's `null` and an integer outside TOML's 64-bit range, which have none.

A case is a program and its inputs whatever the front end; how the inputs are injected is the front end's.
Under a front end's decoder (`krs kink`) they are typed values, which the decoder reads.
At the K level (a flow with a K declaration, run by kink-flow itself, which has no decoder) they are K texts parsed by the grammar, so a case binds configuration variables to texts:

```toml
provenance = { found_by = "a grammar fuzzer" }
start_sort = "Pgm"                    # optional; the sort PGM's text is read at

[inputs]
PGM = { "$file" = "found.imp" }       # the program text, $PGM
IN = "3"                              # configuration variable $IN
```

Each key of `[inputs]` names a configuration variable without `$` (a name written with `$` is refused, `inputs`/`input-value`, so one variable has one spelling), and its value is the variable's text: a string, or `{ "$file" = path }`, the text of a file named relative to the file the case is written in, read inside the corpus root as the files every case document names are.
`PGM` is the program text, read as a `[[program]]`'s `file` or `text` is: at the case's `start_sort`, else at the start position of `$PGM`'s sort, and refused on a definition without `$PGM` (`stray-program`); `start_sort` is refused at the case document where `[inputs]` has no `PGM`.
Every other text is read as a `variables` text is.
A file that cannot be read, escapes the root or is no UTF-8 is refused at `load` (`load-error`), as a program file is, and a text that does not parse at `parse`.
Every value is read before any file is: one that is neither a string nor `{ "$file" = path }` is a typed value, and the case is refused as a listed program with `inputs` is (`inputs`/`typed-inputs`); a listed or `files` program's `inputs` stay typed values, since its texts are `variables`.
The texts enter the program digest as the program text and `variables` of a `[[program]]` do, so a case stated as a case document and as a `[[program]]` with the same texts and start sort is one program to every store and shares its records: a run reads only the configuration assembled from the texts, and how they are written (inline or in a file, in a case document or in `FLOW.toml`) changes nothing it reads.
Since its texts are parsed, such a case may state that it is rejected before it runs ("Programs rejected before they run").
A flow of `[spec] krs` reads neither `start_sort` nor `rejected` in a case document, as `krs run --case` does not.

### Mutation lists a flow names

A flow may name its own mutation lists:

```toml
[mutations]
lists = ["MUTATIONS.toml", "mutations/*.toml"]   # globs of mutation lists beside the manifest
```

Each glob is matched as a `[[patterns]] files` glob is, under the manifest's directory: its last component ends in `.toml`, one list may be named without a wildcard, and a glob that matches nothing is an error, as is a list two globs match, an empty `lists` and any other key.
The lists are those of `kink-flow prune FLOW.toml...` ("Several flows" under "Redundant programs"), which reads each as a list operand is read, their mutations in the order the globs name them, and refuses an id two lists give; no other command reads the section, and it is in no digest or key.
A KRS flow's list is its layout's (`mutations/`, else `MUTATIONS.toml`, beside `FLOW.toml`), so `krs kink` refuses a KRS flow that names lists (`mutations.lists`).

### Declared patterns

A corpus declares the patterns `query` and `fuzz --pattern` ask ("Checking a pattern", below) in `[[patterns]]` entries, as it declares its programs in `[[program]]` entries:

```toml
[[patterns]]
files = "patterns/*.toml"     # each match is a pattern list ([[pattern]] tables)

[[patterns]]
krs = "sm83-patterns"         # a KRS patterns package, which only the krs front end compiles
```

Each entry has exactly one of `files` and `krs`, and no other key; an entry with both, with neither, or with another key is an error naming it (`patterns[1]`, `patterns[1].id`).
- `files` is a pattern with the grammar and the matching rules of a `[[program]]` glob ("Programs from a pattern", above), relative to the manifest's directory. As for `cases`, it may name one list by its path without a wildcard, and its last component must end in `.toml`, since a pattern list is a TOML document. A glob that matches nothing is an error, not an empty list of patterns, and a list two entries match is an error: a list is declared once.
- `krs` names a KRS patterns package. Its patterns are compiled by the front end that compiles KRS (`krs kink query`, `krs kink fuzz --pattern`), which hands them to kink-flow each with the item, file and line it is written at, after the checks a list's `[[pattern]]` passes (an empty field, `expect` beside `programs`, the rules of `steps`): a front end gives each pattern as written, and kink-flow's one check makes the entry. The front end is asked for a package only when a command assembles the declared patterns and reaches its entry, so a command that names a list, and every command that asks no pattern, builds no package. A package the front end cannot build, or one of whose patterns the checks refuse, refuses the entry with the reason. kink-flow compiles no KRS package, so its own commands refuse such an entry (``patterns[1].krs: a KRS patterns package, which only the krs front end compiles: run `krs kink query` ...``) rather than skip a declared obligation. A package two entries name is an error.

The globs are matched when the manifest is read; the lists are read only by the commands that ask patterns, inside the manifest's directory by the rule a program file is read by.
The corpus's patterns are, in order: the entries as written; within a `files` entry, the lists it matched, sorted by path; within a list, its `[[pattern]]` tables in file order; within a `krs` entry, the package's patterns as the front end gives them.
So the order never depends on the order the file system lists a directory in.
A pattern's id is the one its author wrote, with no prefix naming its list: moving a pattern from one list to another keeps its id, its cached answers and its `[query]` lock row.
An id two patterns of the corpus give is an error naming both (``pattern "three": duplicate pattern id: patterns/a.toml pattern[0] and more/b.toml pattern[1] both give it``), and an error of a list's own names the list (`bad/c.toml pattern "a".label: unknown key`).
`[[patterns]]` is in no digest or key: a pattern decides no result, outcome or verdict, so declaring or editing patterns reruns no program and moves no `run` or `coverage` record.

### Expectations

A case's `expect` states the end the specification computes for it, as the front end writes an end (the krs front end: `krs run --case`'s expectation, a halt, the cells by Rust field path and the cells compared).
An expectation of a value is read by the front end's renderer of ends (`EndRenderer::read_expectation`, `check_expectation`), and one whose expectation the front end refuses is refused (`inputs`/`expectation-value`), before it runs.
A K flow, which has no values, states its end as K patterns over the final configuration instead (`ends`, "Expectations of a K flow", below), and refuses an expectation of a value (`inputs`/`typed-expectation`, its detail pointing to `ends`).
After the baseline runs, the expectation is checked against the baseline's ends, and the case's row in the `coverage`, `run` and `query` documents carries `expectation`: `{verdict, detail, difference}`, `verdict` `holds` (every end agrees with it), `does-not-hold` (the document of the first difference in `difference`: the front end's, or a K flow's `kink-k-ends/1`) or `inconclusive` (`detail` says why: the baseline is not `comparable`, the expectation states what kink does not observe of the case, or whether an end matches is not decided).
`detail` of a met or unmet verdict says how the check compared what kink does not observe in full: under `[stop]` an end is stuck or stopped at a rule of the stop, which the ends do not say, so the krs front end compares only the cells of an expectation of either halt (unmet when they differ, inconclusive when they agree, since met is agreement on the halt as well) and finds an expectation of another halt unmet at the class, since no end has it.
In a definition that declares ends, an expectation may state the declared class of a stuck end, `class`, `end` and `reason` ("Declared ends"), each compared only where it states it, as `krs cases` compares them: without `[stop]` the krs front end reads each baseline end's class from the definition's own end functions before it compares, and a class it cannot decide (or ends of both classes) makes the check inconclusive; under `[stop]` the halt, and so the class, is not observed, as above.
`check` runs no program: it checks each expectation against the case's current result record, and is inconclusive for a case without one (a K flow's patterns are still lowered and matched against the recorded ends).

A case read by flows of several definitions ("The corpus root") may scope an expectation to one of them:

```toml
[expect_for.static]           # checked only by a flow whose definition is `static`
class = "refused"
reason = "type-error"
```

`expect_for` is a table of expected ends by definition name, each written as `expect` is; a flow's definition name is its `[spec] main_module` as written for a K corpus, and its facet (`[spec] krs`'s `definition`) for a KRS corpus, never `PACKAGE:FACET` nor the module of the emitted K.
`expect` is a claim about the case in every flow that reads it, and an expectation scoped to a definition a claim about it in that definition's flows, so a flow checks `expect` and the expectation scoped to its own definition, both where the case states both, and reads no expectation scoped to another definition, at admission or after.
A scoped expectation adds a check and replaces none.
A scope that names no flow's definition (a misspelt name, a definition whose flow does not read the case) is checked by no flow: `check FLOW.toml FLOW.toml...` warns of one that no flow given reads (`unread-scope`, "Other flows on the corpus root").
The row's one `expectation` member then reports both: `does-not-hold` where either is unmet, else `inconclusive` where either is, else `holds`, its `detail` naming the expectation that decides it (`` `expect_for.static` is unmet ``); a case with one expectation its flow checks has the row it has without `expect_for`.
A scope is never inferred from `expect`'s own keys: `[expect.static]` is a member of the expected end, which the front end refuses as it refuses any key an end does not have.
`expect_for` that is no table, scopes no definition, names a definition by an empty string or scopes one to a value that is no table is refused at the case document, before any front end reads it.
Like `expect`, it is in no digest, cache key or lock.

A baseline that misses its own expectation is a finding about the specification against the reference the case was written from; it is reported, and the case is kept (`prune` keeps it).
It counts towards no obligation and no kill, as a program whose rejection statement is unmet counts for nothing: a mutant whose ends differ from a baseline the ruling refutes may be right there, so the difference says nothing of the corpus's power to tell a fault, and an obligation covered only by such a run is covered by behaviour the ruling says is wrong.
The one exception is a kill on a program whose expectation the flow waives where the baseline reaches what the waiver states ("Waived expectations", "A waived program's kill"): the waiver then says what the baseline is, which removes the ambiguity, and a mutant that meets the ruling, a candidate fix, is excluded; such a program still covers no obligation.
A program whose baseline the ruling refutes: `run` runs no mutant on it (but that exception), `coverage` lists it with the programs that do not count, `query` asks no pattern of it, and `check` reads no witness from its record.
A program whose baseline ends at an end the flow declares incomplete, a ticket, kills nothing by a difference either, whatever its expectation says, but by the same exception where the case states a value and the waiver's `reaches` the ticket, and where the flow judges it by its ruling ("Tickets and kills", "Programs judged by their ruling").
Unlike a refuted one, it stays in O and counts: `run` runs mutants on it (each pair with a side at the ticket `unknown`), `query` asks it patterns and `check` reads its witnesses; only `coverage` lists it apart, as it lists the programs that do not count, since it covers no obligation (`results::covers`).
A kill says that the corpus tells the mutant from the specification on settled ends, not that the baseline is confirmed correct: an `inconclusive` expectation is no refutation, so its run counts as a run that states no expectation does, and only a baseline the ruling refutes drops out.

An end is settled only where no step on its path depends on an undecided open point, a parameter of KCore's registry that K's text leaves open and the registry gives no default or policy (`kcore/open-points.toml`). kink asks k-rust for default readings on every run (kink-native `READING_MODE`): a step on a decided parameter takes the registry's default or policy pick and records it on the path, and the end holds under those decided readings; a step on an undecided one takes no reading of it, and its path ends there undecided, as does a path that took a reading no registry choice takes. A mutant whose end is open is no kill on that program: it is `unknown`, and the cause names the parameter (`1 leaf stopped at a step depending on <parameter>, taking no reading of it`); a refused baseline's cause names each open point the same way. A difference the mutant settled before the open point still kills, since it is a difference under every reading: an observed channel's element, as any incomplete run's observed prefix does (`[observe]`). A final configuration settled on another path of the run is no one-sided kill, because the one-sided rule reads only a run cut by its work budget.
A corpus whose expectations are all met counts what it counted before this rule.
`coverage` exits by an expectation: 1 for a `does-not-hold` one, 3 for an `inconclusive` one ("Exit status").
No run depends on one: it is in no digest, no cache key and no stored record, and every command that reads it checks it again from the baseline's ends.

#### Waived expectations

A case's expectation is the ruling, true of every flow that reads the case; a flow whose specification does not meet it yet states so in `FLOW.toml`, not in the case, as a waiver of the expectation ("Waivers"):

```toml
[[waiver]]
check = "expectation"
program = "cases/t425/case.toml"
cites = "kk:t425-owise-order"
reason = "the specification does not order owise equations yet"
reaches = { ends = ["<k> refused(owise) </k>"] }
```

`program` names a program of the flow that states an expectation the flow checks and no rejection, waived at most once; `cites` and `reason` are reported, never compared; `reaches` states what the specification reaches today, written as an expectation is (`ends` on a K flow), and is read when the program is admitted, which refuses the case where it does not read (`inputs`/`expectation-value`, naming `waiver.reaches`).
Against the baseline:

- an expectation that does not hold and whose `reaches` holds is `waived` (outcome `waived`): no finding (status 0), counted apart in the `expectations:` line, and, as one that does not hold, counted towards no obligation and no kill;
- an expectation that does not hold and whose `reaches` does not hold either stays `does-not-hold` (status 1), and an `inconclusive` one stays `inconclusive` (status 3): outcome `not-waived`;
- an expectation that holds keeps its verdict, and the waiver has lapsed (outcome `lapsed`, status 1): the specification does what the ruling says, and the waiver should go.

The row's `expectation` has `waiver`: its `cites`, `reason` and `outcome`, and, where the expectation does not hold, `reaches`, the verdict of what the waiver states, with its `detail`.

#### Expectations of a K flow

A K flow's ends are configurations of the K definition, and no front end gives them values, so an expectation of a halt, of cells by field path or of a declared class has nothing to be read against.
What kink reads of an end is a K term, and it already reads K patterns over states ("Checking a pattern"), so a K flow's case states its expected end as such patterns:

```toml
[inputs]
PGM = "1 + 2"

[expect]
ends = ["<k> 3 </k>", "<k> 3 </k> <steps> N </steps> requires N >Int 0"]
# imports = ["BOOL"]     # optional, as a pattern list's: modules the patterns name
```

- `ends` is a nonempty list of distinct patterns, each written as a pattern list's `pattern` is: the content of a rule of the main module, a configuration fragment with `...` and omitted cells completed as in a rule, variables and an optional `requires`. A pattern matches an end modulo the cells it leaves out, as a query pattern matches a state.
- The list is a set of acceptable ends: the expectation is `holds` when every end of the baseline run matches one of the patterns, so a run with several ends (a nondeterministic definition) meets it when each end matches some pattern, and a case accepting either of two results lists both.
- It is `does-not-hold` when some end matches none: every pattern's match against that end is a decided `no`, under the premises of a query's `no` (no undecided solver answer, no value the definition leaves open read by the match, no exclusion, the definition's data). `difference` is `{format: "kink-k-ends/1", end, configuration, ends}`: the first such end, by its index in the row's `ends` and as its configuration, printed as kill evidence prints a value (one line, cut at 2000 characters: `{text, rendering, truncated}`, below under "Kill evidence"), and the patterns. A cell the slot leaves out prints as `#Top`: it is left out of the comparison, so the end does not hold its content.
- It is `inconclusive` otherwise: whether an end matches is not decided (an undecided match, a `requires` k-rust cannot decide, a solver query left undecided; `detail` names the end, the pattern and the query's own cause), the baseline has no end, or it is not `comparable`.

An element of `ends` may also state cells by name and content, as a table whose one key is `cells`:

```toml
[expect]
ends = [{ cells = { answer = 'done(#token("\"x\"", "KoreString"), 1)', steps = "1" } }, "<k> .K </k>"]
```

It is the pattern made of those cells, each `<cell> content </cell>`, every other cell left out as a written pattern leaves out a cell it does not write, so the cells of one table describe one end that matches all of them; strings and tables mix in one list.
Each content is read as an implementation's answer reads a cell ("Comparing implementations on a K flow"), by the one composition of a cell's text, `<cell> content`, a line break, `</cell>`, and lowered with the expectation's `imports` as every pattern is, so a token-spelled variable is refused here too; unlike an answer's, a content may hold variables (`done(_, I:Int)`), since an expectation is a pattern.
A table may also state `requires`, the K text of a condition on its contents' variables, `{ cells = { answer = "open(S)" }, requires = "..." }`: the pattern is then the cells' text, a line break, `requires` and the condition, so a condition built by the same printer as the contents needs no composed text either. Such a pattern is symbolic (below), matched as a written pattern with a `requires` is: an end whose cells match but whose condition is refuted fails it.
A table states nothing else: a pattern written otherwise is written as a string, and a key other than `cells` and `requires` is refused (`inputs`/`expectation-value`, pointing to the string form), as are an empty `cells`, a content that is no nonempty string, a `requires` that is no nonempty string, and a cell the configuration does not declare (`expect.ends[i].cells`, naming the declared cells).
A document prints a table element as written, a table (`{"cells": {...}}`, with `"requires"` where it states one, in a `kink-k-ends/1` difference's `ends`, and as TOML in `admit`'s `fragment`), never as the composed text.
Use it where the content is built by a printer that prints terms rather than cells, such as k-rust's binding, which prints a cell application as `` `<answer>`(…) ``, text no rule parses.

A ground pattern is compared with an end by k-rust's canonical form, not matched.
A pattern is ground where it has no `requires`, its cells' contents hold no variable, `_` or `...`, and every other cell is omitted (completed as in a rule); the end must hold each stated cell once, with a content that is not a placeholder.
Each stated cell's content and the end's are written in k-rust's one canonical form (`order_collections` under the compiled definition's collection laws: a set or map in any order, a collection with its unit or nested otherwise, is one form) and compared: the pattern matches exactly where every pair is equal.
A function of the definition left in a compared cell (an application of a symbol declared neither a constructor nor an injection, nor a collection's element, concatenation or unit by its hook, never by its name) makes the two different, and the detail of an unmet expectation says `unevaluated f in the baseline end`: nothing is evaluated, since an end is a value.
So a pattern that applies a function in its configuration is refused at admission (`inputs`/`expectation-value`, naming the function): write the value it has.
A set or map concatenation two of whose operands certainly share an element or a key (k-rust's `CollectionLaws::overlap`: `SetItem(1) SetItem(1)`, `1 |-> 2 1 |-> 3`) has no value: in a compared cell of either side it makes the two different, the detail saying `no value: `_Set_` shares `SetItem(1)` in the baseline end`, and in a pattern's configuration it is refused at admission (`inputs`/`expectation-value`, naming the concatenation and what its operands share); one only in a `requires` is not. Not finding one proves nothing (kink's `trust.md`).
While kink keeps the backend's matcher beside the canonical form, a ground comparison whose canonical forms differ is also asked of the matcher, and a match it finds is written to standard error as a warning naming both forms; the canonical forms decide.
Every other pattern is symbolic, and is matched as follows (kink's `trust.md`, "What an expected end and a compared cell trust").

Each end is matched alone, by a search of depth 0 from it: the question is of that configuration, so under `[stop]` an end is where the case's run ends as the corpus observes it, at a stop event or at its own end, and a stop leaf's successors are no part of it.
An end is recorded as the second slot compares it ("Which cells are compared"): `<generatedCounter>`'s content erased, and the content of each cell left out replaced by a placeholder that states nothing.
A placeholder is matched as a variable standing for every content the cell can have: a match that holds of every content is a hit, so a pattern that leaves such a cell out and matches is met.
A pattern that leaves every such cell out matches each placeholder by its frame (an omitted cell, `...`, an anonymous variable), which matches any content, so its match failure is decided by the cells it states: a refutation, under the query's other premises as usual.
A pattern that states a left-out cell may fail at the placeholder, which says nothing of the content, so its failure is never a refutation: it is `inconclusive` (the detail names the cell) unless it matches.
So a flow whose slot leaves a cell out (an unobservable cell, or projections that narrow the compared cells) finds an end `does-not-hold` when its compared cells differ from every pattern, each pattern leaving the left-out cells out; whether a pattern leaves a cell out is read from its compiled target: one that reaches the cell through a collection, or binds it to a variable it names again, is taken to state it, and so may one that writes the cell with any content, even `<c> _ </c>` (the compiler's sort test of `_` names its variable again), so leave a left-out cell out of a pattern.
A pattern that states `<generatedCounter>`'s content is refused, since no end states it.

The patterns are lowered when the case is admitted: one that does not parse, sort or compile refuses the case (`inputs`/`expectation-value`, naming `expect.ends[i]` and k-rust's message), as an `ends` that is no list of distinct elements, each a nonempty text or a table of `cells`, does, and a key other than `ends` and `imports` is a front end's expectation of a value (`inputs`/`typed-expectation`).
So does a pattern that writes a capitalised name where the name is also a token ("Tokens and variables" under `PATTERNS.toml`): `<out> Other </out>` reads `Other` as a variable, which every end matches, so with a token sort `Name` holding `Other` it is refused, and the case writes `<out> #token("Other", "Name") </out>` for the token or `<out> Other:Name </out>` for a variable; a variable at a cell of sort `K` is written `Rest:K` or `_`.
`expect_for.<definition>` is read the same way.
The matching uses a searcher of its own, built once per command and only where a case states such an expectation: no pattern answer is cached, and the expectation is in no digest, key or lock, as every expectation.
A flow with a renderer of ends (`krs kink`) reads its expectations through the renderer, never as K patterns.

### Programs rejected before they run

A grammar is part of a specification, so that a text is no program is a statement a corpus can hold.
A `[[program]]` entry, listed or `files`, may state that its program must be rejected before it runs:

```toml
[[program]]
files = "malformed/*.imp"     # every matched text must be rejected
expect = { rejected = "parse" }
```

`expect` has this one form on a `[[program]]` entry: a table whose one key is `rejected`, `parse` or `input`; any other form is a manifest error naming the key, since an expected end is a case document's.
A case document of a flow with a K declaration binds K texts, which are parsed ("Programs from a pattern"), so its `expect` may state a rejection in the same form, `expect = { rejected = "parse" }` or `{ rejected = "input" }`, with no expected end beside it; such a case is decided and reported as a `[[program]]` that states one.
A scoped expectation states the end of a run in one definition's flows, so it holds no `rejected` in any flow.
A krs case document's typed inputs are never parsed, so it states no rejection: `rejected` in its `expect` or a scoped expectation is refused at its position, by kink's case reader and by `krs run --case`'s alike.

Admission runs its stages in order: the front end's decoder reads the program's bytes and each typed input, then every K text the program binds (its program text at its start sort, each `variables` text at its sort) is parsed in assembly, then the initial configuration is checked.
A program is rejected at `input` where the decoder refuses its program's bytes or a typed input's document (`inputs`/`input-value`), and at `parse` where a K text it binds does not parse (`inputs`/`parse`).
Neither is met by a refusal that is not about what the stage reads: a decoder's refusal after a file the document names could not be read, kink's own refusals of a binding (a variable bound twice), or a grammar that gives no parser for the text.
Decoding comes before parsing, so a program rejected at `input` says nothing of whether its text parses.

A program rejected at the stage it states meets its statement and is not refused; one admission admits does not meet it, a finding about the specification, which accepts what the corpus says it must not, and is not refused either.
A program refused at the other stage, or for any other reason, is refused as any program is, its detail naming the statement, since that refusal may be the corpus's own error.
`check` reports each (below), and its exit status depends on neither verdict.
The statement is in no digest, cache key or lock.

A program whose entry states a rejection runs nothing, whether admission meets the statement or not: the statement says that it is no program to run, and an unmet one is a fault of the specification, which no kill or covered obligation may rest on.
Its program row in the `coverage`, `run` and `query` documents has the class `rejected` (met, `cause` the refusal) or `accepted` (unmet, `cause` the expectation's detail), with its `expectation`, no record and no baseline run ("Programs and the result cache"); the `compare` document's `programs` entry has the same class and cause.
Every command but `compare` skips it:

- `run` never runs it on a mutant, and it is no failure of the run;
- `coverage` counts it towards no obligation and reads no run of it for a waived item's evidence; its class exits 0, and an unmet statement exits 1, as an unmet expectation does;
- `query` asks no pattern of it (it has no row), an obligation is `open` when every other program answered a final `no`, and a claim (`programs`) naming it refuses the pattern list;
- `fuzz` refuses a template whose `program` is it (`template-refused`);
- `prune` keeps it (`rejected-before-run`): it is in the corpus for what prune does not read, the implementation's acceptance and the kill of a grammar mutation.

`compare` reads a met one as a program the definition rejects ("Acceptance: acceptance views and `rejected`"): an implementation given the inputs is asked about it, and one given `start` is not, since the program has no start.
An unmet one is asked of no implementation: it runs nothing, so whether the definition's whole pipeline accepts it is not known.

### Provenance

A case's `provenance` states which tool or person found the case and why it is in the corpus, as its author knows it:

```toml
provenance = { found_by = "cargo-fuzz decode_target", reason = "a prefix byte the decoder read twice" }

[inputs]
pc = 256
```

It is a table of `found_by` and `reason`, each optional and a nonempty string, at least one given, and no other key; another value is a manifest error naming the position.
A case states it, in a document of one case or in a named case; a document of named cases holds none beside `case`.
`krs run --case` and `krs cases` read the same key under the same rule (krs-exec's case documents), so a document one reader accepts the other accepts.
Who found a case is an authored fact about it, not a fact kink derives (the lock holds those), and no run depends on it: it is in no digest, no cache key, no stored record and no lock, so adding, editing or removing it reruns nothing and moves no lock.
The case's row in the `check`, `coverage`, `run` and `query` documents carries it as `provenance: {found_by, reason}`, null for a member not stated; a row of a case without one has no `provenance`.

Defaults:

| Key | Default | Note |
| --- | --- | --- |
| `spec.syntax_module` | none | k-rust then uses `<main_module>-SYNTAX` if it exists, else the main module (a kompile warning). |
| `spec.include_dirs` | `["."]` | The manifest's directory. |
| `spec.md_selector` | `"k"` | |
| `spec.assume_joined` | none | The findings of the definition's full critical-pair check you accept as premises (fz26 KINK-BASELINE-FINDINGS; kink's `trust.md`, "What a kill trusts"), each by the name `coverage` prints in `data.findings` (k-rust-backend `data_term::names`: k-rust-fuzz's `definition-findings` name, byte for byte). A name is the finding's kind, its sentences and a digest of the compiled sentences it is about (KINK-FINDING-NAMES): `root:A,B#D` (two equations at the root, either order read), `self:A#D`, `inner:A,B@1.0#D`, `hook:A#D`, `equation:A#D`, `precondition:A#D` or `precondition:KIND:SYMBOL..#D`, each sentence by its K label (`id:UNIQUE_ID` for an unlabelled one, `overload:G:L` or `witness:...` for a generated one; under krs by the KRS item that wrote it, `crate::plus_zero`). It holds no position, so a line inserted above the named equations, a reformatting or a renaming of variables leaves it naming the same premise; an edit of the sentences themselves, or of the declarations of the symbols they apply, changes the digest. A premise assumes the findings whose name is byte-equal to it; anything else refuses the specification (stage `assume-joined`) with one reason per name: `malformed` (no name; refused at decode, key `spec.assume_joined[i]`), `position-name` (a name of the former grammar, `FILE:LINE:COLUMN,...@POSITION`, with the names of the findings at that position now), `unnamed-sentence`, `no-digest` (with the full names it reads as), `changed` (the sentences changed: the new name, to review again), `no-finding`, `decided` (a decided or genuine finding, or one the check now joins) or `ambiguous`. The refusal's `reason` is the first refused name's, and its `detail` gives each refused name with its reason and what to write; every refusal involving an `id:` sentence suggests a label. A k-rust release that changes how definitions are internalized refuses every premise once with its new name. With a finding left unnamed, no end of the definition is data: every mutation is `unknown` (`baseline-findings`), no comparable program can kill, and no query `no` is given. The list is in the specification digest (when not empty) and every document prints it (`data.assume_joined`). |
| `spec.hook_modules` | none | The hook modules (`docs/hook-module-abi.md`) the definition is run with, as `krust --hook-module` takes them, each a path relative to this file's directory; a path written twice, or a file that cannot be read, is refused at decode (key `spec.hook_modules[i]`). Each is read when the manifest is decoded and named by its identity, the SHA-256 of its bytes (the digest `krust` reports). A module computes the values of the hooks its namespace serves, and the compiled definition names only the namespace, so the identities, sorted, are in the specification and execution digests (member `hook_modules`, absent without modules, so a flow without modules keeps its digests): every cache misses when a module's bytes change, and neither the order of the list nor the paths are in any key. Admission loads the modules first, before the specification (stage `hook-modules`): it reads each file again and refuses it unless its bytes are those decoded (reason `changed`; `unreadable` when it can no longer be read), loads it with k-rust's loader, the one `krust --hook-module` uses (the module's static check and identity, one instantiation and its manifest's check; reason `refused` with the loader's diagnostic, which also refuses a namespace k-rust or an earlier module serves), and then compiles the definition admitting the modules' namespaces, so their hooks are hooked symbols, and runs every side of the flow, the baseline and each mutant, with k-rust's default hook table followed by one provider per module, in the order written (kink's `trust.md`, "What a kill trusts", its project-hook passage); the order changes no evaluation, since no two modules serve one namespace. `fuzz` refuses a flow with modules (stage `hook-modules`, reason `unsupported`): k-rust-fuzz builds its backends with the default table. The admission record names each module by path and identity. |
| `budget.time_ms` | `10000` | Wall-clock bound of one program run; must be positive. It decides no verdict: a run it stops is cancelled, and is reported as not decided on this host ("What decides a verdict"). A mutant's run of a program that is made again past an undecided difference is one run: the bound is of the whole chain of its requests ("How far a mutant's request goes"). |
| `budget.max_depth` | `100000` | Rewrite-depth bound of one program run; must be positive. A run is never unbounded. |
| `budget.work_factor` | `5` | `k`, the work budget of a mutant's run of a program, in the backend's polls (k-rust `max_polls`: its interruption points, counted inside a step too, each solver query once): at most `max(k × P, P_max)` polls, where `P` is the polls of the program's baseline run (its row's `polls`) and `P_max` the largest `P` of the corpus's comparable programs (the run document's `poll_floor`); must be positive. The floor keeps a program whose baseline is cheap from being cut before it has done the work of the corpus's most expensive baseline, and a mutant that never ends, by a loop of states or inside one step (a function equation that applies itself to a growing argument), costs at most `k` program-worths. A mutant that runs past it is `unknown` on that program, with a cause naming the polls and the bound (`the mutant's run used more than 5 × the baseline's 1234 polls (6170), its work budget ...`), long before `time_ms` would stop it, unless the part it ran already holds a final configuration the baseline's program never ends in: then the program kills it one-sidedly (re-pin L1-2, decision 6; kink's `trust.md`, "What a kill trusts"). A cut never makes a verdict wrong, so `k` decides how many outcomes are decided, never which way one goes: it is a cost and completeness setting. The count is a function of the request and the definition, so a cut outcome is cached, locked (the lock's `work_factor` line) and checked by `--locked` like any other. It never bounds a baseline run; `budget.baseline_max_work` does. A chain pattern's run (`query`, "Chains") is a run of the program other than its baseline too, and has the same bound, so a chain that can never complete costs at most `k` program-worths, and one the bound cuts is a cached `unknown`. |
| `budget.baseline_max_work` | absent | The most states one baseline run of a program may visit across all its paths (k-rust `max_work`), and so one run of the baseline's definition that `query` makes (a stopped run, and a chain's run beside its work budget, whichever bound it reaches first); must be positive. A bound only stops a run: a baseline it does not stop is the run without it (same row, same `run_sha256`, same work `W` for `work_factor`), and one it stops is `unknown`, with the bound in its cause. Unlike a `timeout`, which depends on the host's load, such an `unknown` is a function of the result key, which names the bound, so it is cached. Absent: baselines are bounded by `time_ms` and `max_depth` only, and a program that never ends is a `timeout` in every command. It has no default because any value turns some baseline that completes today into `unknown`; the right value depends on the corpus's programs. |
| `budget.baseline_max_polls` | absent | The most polls one baseline result run of a program may count (k-rust `max_polls`: the backend's interruption points, the simplifier's rounds and a step's phases included, each solver query once), and so `query`'s stopped run, which is that run matching its states (a chain's run has its own bound of polls, from `work_factor`); must be positive. It bounds the work inside a step, which `baseline_max_work`, a count of states, does not see: a step whose equations loop, or apply millions of times, visits no new state and was bounded only by `time_ms`. The count is a function of the request and the definition, the same on every host and on a fresh or a used backend, so where the bound stops a run is too. A bound only stops a run: a baseline it does not stop is the run without it (same row, same `run_sha256`, same polls `P`), and one it stops ends in a `poll-bound` leaf and is `unknown`, with the bound in its cause (`the run reached its bound of polls, baseline_max_polls = N; ` and the run's leaf census). Like a `baseline_max_work` stop, and unlike a `timeout`, such an `unknown` is a function of the result key, which names the bound, so it is cached. An incomplete run is no program's `P` and never the corpus's `P_max` (`work_factor`): its record carries no polls. Where both bounds are set the run ends at whichever it reaches first. Under `[observe]` a run the bound of polls cut is not `comparable-prefix`, as one `max_depth` or `baseline_max_work` cut is: its last state was stopped within its step, so it stays `unknown`. A stopped run of `query` the bound cuts is `unknown`, never `no`, its cause naming `[budget] baseline_max_polls = N` (a `poll-bound` leaf), and a hit it reached before the cut stands. Absent: no baseline is bounded by polls, and no key, class or cause changes. |
| `budget.memory_mb` | absent | The declared peak memory, in MiB, of one job of `run --jobs` and of the baselines `compare --jobs` makes (one program's baseline result run), which admits the job only when the host's memory holds it beside the jobs in flight and the reserve, as an implementation's `memory_mb` admits its runs under `compare --jobs`; must be positive. `run --jobs` charges it until four jobs of a pool ended, then what the pool measured a job to hold, at most this (`kink-flow run`, `--jobs`). A declaration and no bound of any run: no key, digest, record or lock names it, so it changes when a job starts, never what it gives. Absent: `run --jobs` admits every job on the reserve alone, and its document says so (`admitted_on_reserve`). |
| `budget.resolve_memory_mb` | absent | The declared peak memory, in MiB, of one mutation's resolution, the load of its edited definition that `run --jobs` makes on the command's jobs before any mutation runs; must be positive. A resolution loads and parses the definition but compiles and runs nothing, so it holds far less than the jobs `memory_mb` declares (measured on krs's native kore.k, 1.34 MB of K: the first resolution of a run raised the resident memory by 397 MB, each later one by at most 90 MB); declaring it lets more resolutions start beside one another under the same reserve. As `memory_mb`, a declaration, never measured by kink, in no key, digest, record or lock: it changes when a resolution starts, never what it gives. Absent: a resolution is charged `memory_mb`. |
| `budget.smt_resource_limit` | `370000` (kink-native `SMT_RESOURCE_LIMIT`) | The Z3 resource units of the first attempt of every solver query of a run, the baseline's and each mutant's; each of the 3 retries of an undecided answer gets twice the previous units, and no attempt is bounded by the clock. Whether a query is decided is then a function of the query, this budget and the Z3 build, never of the host's load, and the budget enters every cache key with the Z3 build. The default is about what Z3 5.3.3 counts in 125 ms (k-rust `DEFAULT_SMT_RESOURCE_LIMIT` states the calibration); a build that counts at another rate reaches it after another time (Z3 4.16.0 after about 1.2 times it, Z3 4.12.5 after about 0.4 times it), and what it decides there is known only from runs on that build. Must be positive and at most 536870911, so that the last retry's eight times it fits in 32 bits. |
| `program.start_sort` | the sort of `$PGM` | |
| `program.variables` | none | Every configuration variable other than `$PGM` must be given, here or under `inputs`, unless a front end gives it a default (above); streams default to empty (`$IO` to `"off"`, `$STDIN` to `""`). A variable's text is read with the rule every tool reads it with (k-rust `variable_reading_modules`): with the syntax module's grammar first wherever that module has the variable's sort, then with the main module's, so one text denotes one term in kink, krs-exec, krun's `-c` and a `fuzz` campaign. On a definition with stream cells a program may not bind `$IO` (refused at `inputs`, reason `stream-mode`): with IO off the stream cells hold the text printed and the input not yet read, so a final configuration states the program's output. |
| `program.inputs` | none | Typed inputs, read only by a front end's decoder (above). |
| `program.files`, `program.cases` | none | A pattern of program texts or of case documents (above, "Programs from a pattern"); at most one, in place of `id`. |
| `program.exclude` | none | With `files` or `cases`: a pattern or an array of patterns; a program the entry would give that one holds is dropped (above, "Programs from a pattern"). |
| `projection` | absent | The flow's projections (below, "Projections"). Absent: one projection, `default`, every observable cell and every `[observe]` channel. The cells the projections compare narrow the programs' second slot ("Which cells are compared"), in the specification digest when they narrow it. |

### Projections

A projection is a named function under which the corpus is measured: what of each side's result is observed, and on which cases.
A flow that declares no `[[projection]]` has one projection, `default`: every observable cell of the end and every channel of `[observe]`, what a kill compares.
A flow that declares projections has exactly those; one of them may be named `default`.

| Key | Default | Meaning |
|---|---|---|
| `name` | required | Unique among the flow's projections. |
| `kind` | `end` | `end`: the end's cells, through `views`, and `channels` besides; `accepts`: whether the side accepts the case, as an acceptance view compares it ("Comparing implementations"); `trace`: the elements of `channels`; `metric`: one metric an implementation's answer states, or a count of the definition's run (`source`, "Metrics"). |
| `compare` | every observable cell | `end` only: the cells compared, by the front end's names (a K name here, a Rust path through `krs kink`); a nonempty array without repeats. |
| `views`, `observer` | none | `end` only: functions of the cells' values, as a view's ("Comparing implementations"). Only a front end that reads values resolves them: kink-flow's own front end refuses a projection with either at stage `projection`, reason `unsupported-front-end`. |
| `channels` | none | Channels of `[observe]` by name, each one the flow declares; required for `trace`, optional for `end`, refused for `accepts`. |
| `domain` | every case | The cases the projection applies to: an array of `[[program]] files` patterns, each matching some program of the flow, or a table `{ include = [...], exclude = [...], hits = [...], excludes_hit = [...] }` (below); `compare` and `run` apply it. |
| `relation` | the definition | What the observed values are judged against: absent, each side's against the definition's; `snapshot`, an implementation's against the value a user accepted for the case ("Snapshots"). A `metric` projection's is `snapshot`, written or not, and a host-dependent one has none ("Metrics"). |
| `source` | `implementation` | `metric` only: whose run the value counts: `implementation`, a metric an implementation's answer states, or `definition`, a count of the definition's run on the case ("Metrics"). |
| `metric`, `direction` | required for `metric` | `metric` only: the name of the metric in the answer's `metrics` (an implementation's metric only), and which way its value is better, `lower` or `higher` ("Metrics"). |
| `count` | required for `source = "definition"` | `metric` with `source = "definition"` only: `{ channel = NAME }`, the number of elements of the channel `NAME` of `[observe]` in the definition's run; `"steps"` is refused ("Metrics"). |
| `max_regression` | none | `metric` only: `{ absolute = N }` or `{ percent = P }` (non-negative integers): a regression from the baseline beyond it is a finding ("Metrics"). |
| `host_dependent` | `false` | `metric` with `source = "implementation"` only: the value depends on the host (wall time, resident memory), so it is reported only ("Metrics"). |

A projection's `domain` holds a program when one of its patterns matches the program's id or, for a case of a case document, the path of that document: the id of a `files` match and of a document's one case is the path the pattern matched, relative to the case root (the corpus root under `[corpus] root`), so a domain written as a `[[program]]` entry's pattern holds every program that entry gives, a document's named cases (`<document>#<name>`) included, and a pattern of a named case's id (`cases/a.toml#b`) holds that case alone; a listed program is matched by its `id`.
A pattern is matched by its grammar alone, without the file system, and a wildcard matches no name that starts with `.`, as when it walks a directory.
A pattern that matches no program of the flow is refused (`projection[i].domain[j]`), as a `[[program]]` pattern that matches nothing is: a projection measured on no case measures nothing.

`domain` may also be a table of `include` and `exclude`, each an array of patterns, at least one of the two given:

```toml
[[projection]]
name = "registers"
compare = ["regs"]
domain = { include = ["cases/**"], exclude = ["cases/io/**"] }
```

The domain holds a program when some `include` pattern holds it (every program, without `include`) and no `exclude` pattern holds it, each by the rule above; the array form is the table of its `include`.
An `include` pattern that matches no program is refused (`projection[i].domain.include[j]`); an `exclude` pattern that holds no program the `include` patterns hold removes nothing and is refused (`projection[i].domain.exclude[j]`), as a `[[program]]` exclude that removes nothing is; a domain its excludes leave empty is refused (`projection[i].domain.exclude`); and `{}`, an empty `include` and an empty `exclude` are refused.

The table may also name patterns, `hits` and `excludes_hit`, each an array of ids of patterns of the flow's pattern list:

```toml
[[projection]]
name = "accesses"
kind = "trace"
channels = ["bus"]
domain = { excludes_hit = ["interrupt-dispatched"] }
```

The flow's pattern list is the one `query` reads with no list operand: the patterns `[[patterns]]` declares ("Declared patterns"), or, where the manifest declares none, the list the front end's layout names (`krs kink`: the corpus's `PATTERNS.toml`).
A list a command line names (prune's `PATTERNS` operand) does not change a domain.
Of the programs the glob part holds (`include`, `exclude`), the domain holds those on whose baseline some `hits` pattern hits (every one, without `hits`) and no `excludes_hit` pattern hits.
A pattern hits a program where `query` answers `hit`: some run of the program reaches a state the pattern matches ("Checking a pattern").
It does not hit where `query` answers a final `no`, which it gives only on a comparable baseline.
Any other answer (`unknown`, `error`, `invalid-pattern`) decides nothing.
A domain selects cases, and every projection observes a case through its whole set of runs, so a case some run of which reaches a pattern is held under `hits` and excluded by `excludes_hit`, whatever its other runs do.
Membership is decided wherever the decided answers fix it: one hit of a `hits` pattern holds the case although another `hits` pattern is not decided, and one hit of an `excludes_hit` pattern excludes it, whatever the others give.
Where they do not fix it, its membership is *undecided*.
A program whose entry states that it is rejected before it runs has no run, so it hits nothing: it is outside a domain with `hits`, and no `excludes_hit` pattern excludes it.

Membership is decided on the specification's baseline only, never on a mutant's run, so no mutation moves a domain.
It is a fact of the definition's runs, which no manifest states, so each command that reads it (`run`, `compare`, `accept`, `prune`) computes it before anything else, by `query`'s asker and its pattern cache: the `hits` patterns of each program the glob part holds, in the order written, until one hits, then the `excludes_hit` patterns.
It is never read from a document.
Each command that reads membership refuses an id that is no pattern of the flow's list (`projection[i].domain.hits[j]`, `projection[i].domain.excludes_hit[j]`), and a domain that names patterns in a flow with no pattern list at all (`projection[i].domain.hits`); the manifest is decoded before any list is read, so decoding checks only that each key is a nonempty array of ids without repeats.
`run` judges a program of undecided membership under the projection as one outside the domain and lists it apart (the run document's `projection_domains_undecided`, "Kills under each projection"); `compare` gives a view naming the projection `not-compared` there, for the reason `domain-undecided` ("Verdicts"); `prune` reads its cells under the projection as unknown ("Kill obligations under each projection"); `admit --mutations` lists a candidate's cells there in `kills_undecided`, reason `domain-undecided`, deciding the candidate's membership on its own baseline; and `accept` accepts no value of it (`not-accepted`, `domain-undecided`) and counts no snapshot of it as stale.
`check` runs nothing, so it asks no pattern: a definition metric's case that such a domain's glob part holds is `not-compared` there, reason `domain-undecided`.
An undecided membership names the run the clock stopped where the answer it rests on is of one (the program's baseline, or the pattern's search): a membership the clock left undecided is a fact of the host, and the lock keeps what depends on it ("The corpus record"); any other undecided membership is a fact of the definition and the corpus.
`run`'s search judges its kills on one second slot over the union of the cells the projections compare, and on every channel of `[observe]` ("Which cells are compared"), on every program whatever the projections' domains, and then judges each projection `[run] projections` lists on the programs of its domain ("Kills under each projection"): a program outside it is neither judged nor counted under the projection.
An implementation's view may name a projection ("Comparing implementations"), and is then compared on the programs of its domain only.
A front end that reads values resolves each projection's `views` and `observer` once per command, before anything runs, whether or not a view names the projection (`krs kink`: stage `projection`, reason `projection-unresolved` for one that does not resolve).
Every projection's `compare` is checked against the configuration, also where another projection keeps every cell in the record and the record does not narrow to it: kink-flow's own front end checks it as the narrowing of a record of its own, refused at stage `result` with the reason a flow whose only projection it is would get (`result-cell-unknown`, `result-cell-unobservable`, `map-key-left-out`, or `cell-layout` where the configuration's cells cannot be placed), and `krs kink` checks an unknown, repeated or unobservable cell.

Every document of a flow that declares projections names them, `projections`: the `check`, `coverage`, `run` (and so `report`), `query`, `compare`, `fuzz` and `prune` documents, a refused one's too once the manifest decodes.
It lists each declared projection in the order written, `{name, kind, compare?, views?, observer?, channels?, domain?, relation?, metric?, source?, count?, direction?, max_regression?, host_dependent?}`, its keys as the manifest writes them (a deterministic `metric` projection's `relation` is `snapshot` whether written or not, `host_dependent` is there where it is true, and `source` and `count` are a definition-sourced metric's, which has no `metric`).
A projection with `views` or `observer` also has `observation`: the identity of the functions those keys name, as the front end that resolved them states it (`FlowManifest::with_projection_observation`), so that a changed observer or view function is a changed projection on the document's face, as `observe.functions` is for `[observe]`; it is null where the front end states none, and `krs kink` states none yet (its observer's Definition IR digest is to come).
A projection that names no function has no `observation`: its keys are its whole observation, and its channels' functions are identified by `observe.functions`.
A flow that declares no projection has no `projections` member: its projection, `default`, is every observable cell (`result`) and every channel of `[observe]` (`observe`), which the document names already, so its documents are the ones it wrote before projections existed but for their versions.
`projections` is in no digest, key or lock section: no run of the definition reads a projection's functions, and a lock row of a flow with projections is the row it would be without them but for the row's own entries under each projection `run` judges ("The corpus record").

#### Snapshots

A projection with `relation = "snapshot"` judges an implementation's value against a value a user accepted for the case, a *snapshot*, and reads no side of the definition.
A snapshot is an input of the relation, as a case's `expect` is, not a derivation, so it is never in the record ("The corpus record"): each (projection, case) has one file beside the flow, `snapshots/<projection>/<case id>.json`, which only `accept` writes ("Accepting snapshots"), and which `compare` reads.
The projection's name is one path component and the case id's `/` separates directories, so the snapshots mirror the cases; each component is percent-escaped outside `[A-Za-z0-9._#-]`, a component `.` or `..` has its dots escaped and an empty one is written `%`, so no two cases share a file and none is outside `snapshots/<projection>/`.

| Kind | Value |
|---|---|
| `accepts` | the implementation's whole answer to whether it accepts the case: `{answer: "accepted"}` (`stopped` or `final`), `{answer: "rejected", message?, refused?}` with the members a `rejected` answer states, `{answer: "horizon"}` (it has not ended), or, for a run that crashed, `{answer: "crashed", exit_code}` or `{answer: "crashed", signal}` |
| `end` | the end as the answer states it: `{end, cells?, message?, refused?}`, the members it states |

Every value is a JSON document: the file holds it with sorted keys and two-space indentation and a newline at its end, and it is compared as a JSON value, so a file re-ordered or re-spaced by hand is no difference.
Every answer has a value (`could-not-apply` aside, a verdict of its own), so a case is `pending` exactly where its file does not exist.
An exit status is a function of the binary and the request, and so is a signal the program raises (an abort, a fault); a signal something else sends (the out-of-memory killer, an operator) depends on the host, which kink does not tell apart.

An `end` snapshot projection names no `compare`, `views`, `observer` or `channels`: narrowing the cells or comparing functions of their values is the front end's comparison with the definition, which states no value to store, so it holds every cell the answer states.
A `trace` projection has no snapshot.
The path names no implementation, so one implementation names a snapshot projection: a view of a second one naming it is refused (`implementation[i].views[j].projection`).
A snapshot projection keeps no cell of the result record, whatever its kind ("Which cells are compared"), `run` judges no snapshot projection, and a mutation's `expect` names none: the snapshot relation is `compare`'s alone, since a mutant of the definition gives no implementation's answer ("Kills under each projection").
A definition-sourced metric ("Metrics") is the exception: its snapshot is the baseline of a count of the definition's run, which `check` reads, and a mutant of the definition has that count, so `run` judges it and an `expect` may name it.
How `compare` judges a snapshot view: "Comparing implementations", "Snapshot views".

#### Metrics

A projection of `kind = "metric"` measures one metric an implementation states of its run on a case: `metrics` in an answer ("The protocol"), by the name `metric` gives.
A metric is a count the implementation makes, a non-negative integer no greater than 2^63 - 1: bytes allocated or peak live bytes from a counting allocator, instructions executed.
It has no specification side: no run of the definition is read for it, it keeps no cell in the result record, and `run` does not judge it.
A flow that declares projections has exactly those, so a flow whose only projection is a metric keeps no cell in its record and its kills compare none: declare an `end` projection beside it (`[[projection]] name = "default"`) to keep what the flow compared before.
Where the implementation counts deterministically, the metric is a fact of the binary and the request: it is cached with the answer and judged against a baseline a user accepted, a snapshot ("Snapshots") holding `{metric, value}` (`metric` the name the projection's `metric` gives; a definition-sourced metric's, below, is `channel:NAME`), which `accept --projection NAME` writes from the values `compare` measures ("Accepting snapshots").
The value is `improved`, `regressed` or `stayed` against the baseline in the projection's `direction` (`lower` or `higher` is better), with the change, or `pending` where no baseline is accepted.
The gate is opt-in: with `max_regression`, a regression beyond it (`absolute = N`: by more than N; `percent = P`: 100 times the regression exceeds P times the baseline, so a baseline of 0 lets no regression through a percentage) is a finding, status 1, and a view naming the projection may be `required`, which makes that finding compare's exit status.
Without `max_regression` no metric decides an exit status, and a view naming the projection may not be `required` (refused at `implementation[i].views[j].required`).
The lock records each case's verdict and the counts per projection, never a measured value: `--locked` goes stale only where a verdict moves (a case that stays within its baseline moves none).
A metric's history is in two places: the accepted baselines' commit history (`snapshots/<projection>/<case id>.json`, `{metric, value}`, which each `accept` rewrites), and each run's compare document (`metric.value` of each entry, `summary.metrics`).

A metric declared `host_dependent = true` (wall time, resident memory) depends on the host as well as on the build, which only the flow's author knows, so the answer's `metrics` carries no such flag.
It is reported only: its value is `measured`, with no baseline and no change; it takes no `max_regression`, `relation` or `required`; `accept` refuses its projection (`host-dependent`); several implementations may name it.
It is never cached: an implementation one of whose views names it is never answered from the answer cache and never written to it, on every case, so its value is this run's and no cached answer holds it.
It is never recorded: its views have no rows in the lock ("The corpus record").

A metric declared `source = "definition"` counts the definition's run on the case instead of an implementation's, by `count = { channel = NAME }`: the number of elements of the `[observe]` channel `NAME` in the run's record, after its stutter rule (a content equal to the last element kept is no element under `collapse`; under `count` an undecided element is one element).
Its value is a fact of the definition's run, read from the case's result record (its `observations`), and decided only where the baseline is `comparable`, its record of the channels is of one path (the observation probe saw the run split nowhere, "What a run observes"), and the channel is closed by that path's end.
A run that is not comparable (a bound cut it, `comparable-prefix` or `unknown`; it is excluded), a record of several paths, and a channel left open or closed otherwise (an undefined step, a cycle) give no value, with the reason stated.
It takes `direction` and `max_regression` as an implementation's deterministic metric does, its relation is `snapshot`, and it takes no `metric` (`count` names what is counted, and the baseline file's `metric` holds it as `channel:NAME`) and no `host_dependent` (refused: the count is a fact of the definition, never of the host).
`count = "steps"` is refused (`projection[i].count`; decided 2026-11-21): a run's step count is not a fact of the definition, since k-rust's state set merges equal final leaves reached at different depths into the first one explored, so the steps kink could read of a run's leaf depend on the order its paths are explored in; to count steps of a kind, declare an `[observe]` point or log channel that records them and count its elements.
It is judged in two places:

- `run` judges mutants under it as under any projection of the definition: a mutant is killed under it where both counts are decided and differ ("Kills under each projection"), so a case that pins how often something happens is visible to mutation testing.
- `check` judges each case's value against the baseline a user accepted (`accept --projection NAME` writes the definition's values, "Accepting snapshots"), `improved`, `regressed`, `stayed` or `pending` in the projection's direction, with `max_regression` as for an implementation's metric ("`kink-flow check`").

An implementation's view naming a definition-sourced metric is refused at declaration (`implementation[i].views[j].projection`): it measures nothing of the implementation.

### Which cells are compared

A program's run is compared by two oracle slots: the exit stop (no exit-code cell), then its final configurations.
A cell declared `unobservable` (`<w unobservable=""> 0 </w>`; KRS does not accept its spelling `#[k::cell(unobservable)]` yet) holds state no use of the definition may observe, so no kill may rest on its content.
The second slot therefore compares every cell except the unobservable ones:
it is `cells`, the final configuration with the content of each cell left out replaced by `\top` of its sort (kink-campaign `StateProjection::Cells`), exactly when some cell is left out,
and `whole-term`, the whole final configuration, otherwise.
Either way `<generatedCounter>`'s content is erased, as before.
Two final configurations agree under `cells` exactly when they are equal outside the cells left out, so a kill is a difference some compared cell shows, and a survivor survives relative to the cells compared: every document names them (`result`, below).
A cell wrongly declared unobservable can hide kills, never make one.
The projection is defined on every configuration, so the one-sided kill applies to a `cells` slot as to `whole-term` (kink's `trust.md`, "What a kill trusts").
Whether an end is data is still judged on the whole end: an unobservable cell holding a non-value makes the slot `unknown`.

The flow's projections narrow the compared cells to the union of the cells they compare and the cells inside them ("Projections"):
an `end` projection compares the cells its `compare` names, every observable cell without `compare`;
an `accepts` projection needs every observable cell, since whether a run accepts is the class of its declared end, which the front end reads from the end's cells by functions kink-flow cannot name, and a declared end that reads a left-out cell is undecided;
a `trace` projection compares no cell of the end, since its channels are recorded during the run;
a snapshot projection ("Snapshots") compares no cell of the end, whatever its kind, since it reads no side of the definition.
So the second slot is narrowed only when every projection is an `end` projection with `compare`, a `trace` projection or a snapshot projection, and to no cell (every declared cell left out) when every projection is a `trace` or a snapshot projection.
An implementation's views narrow nothing: an implementation is no input of the definition's runs.
So where the record keeps no cell, an implementation's inline end view without `compare` compares none, and is `not-compared` (`compared-nothing`, "Comparing implementations"), never an agreement on nothing.
A name is a cell's K name, whether or not the cell lies inside a `?` or `*` cell: a cell inside one is compared in each instance, with no index.
A Map collection holds each instance by its key, the instance's key cell, so a cell compared inside a Map's instances is compared per key: the key of every Map that encloses a named cell is compared too.
Every other cell is left out, except the cells that enclose a compared one; an unobservable cell inside a compared cell is left out too.
A projection can narrow the compared cells, never widen them past the specification's statement.

A cell inside a `?` or `*` cell is left out of each instance, at its position relative to the instance (kink's `trust.md`, "What a kill trusts", the bullet "Unobservable cells"): an optional cell's presence is compared, a Map's instances by key, a Set's as a multiset of the projected instances (two instances the projection makes equal stay two), and a List's in order.
A `?` or `*` cell can itself be left out, the whole optional cell or collection.
A Map's key is never left out: each element holds the key as its first argument beside the instance, and the projection leaves out positions of the instance only, so the key's content would still be compared in the element.
The specification is refused at stage `result`, naming the cell, when
an unobservable cell is a Map's key or lies inside one (`map-key-left-out`: drop `unobservable` from it, or compare no cell inside the Map so that its `*` cell is left out whole, by marking it unobservable without a narrowing, or by narrowing to cells outside it; under a narrowing that names a cell inside the Map, marking the Map unobservable is refused as `result-cell-unobservable`), unless the cells left out include the whole collection,
an unobservable cell production is placed by no configuration (`unobservable-cell-outside-configuration`),
a projection's `compare` names no cell of the configuration (`result-cell-unknown`; `<generatedTop>` and `<generatedCounter>` are compilation's, not the specification's),
or names an unobservable cell or one inside an unobservable cell (`result-cell-unobservable`), the detail naming the projection;
`cell-layout` (the configuration's cells cannot be placed in its KORE terms) is a k-rust defect to report.
The layout is a premise only of leaving a cell out, so a specification that declares no unobservable cell and whose projections narrow nothing is never refused with `cell-layout`: its slot is `whole-term`, and `compared` is null when its cells cannot be placed.

The `check`, `coverage` and `run` documents (and so `report`) carry `result`, `{slots, compared, not_compared, unobservable}`, null when the specification is refused:
`slots` the slot names (`["exit-stop", "whole-term"]` or `["exit-stop", "cells"]`),
`compared` the outermost cells compared (the named cells and the keys of the Maps that enclose them when the projections narrow them; a cell listed is compared except for the cells of `not_compared` inside it, in each instance; null for a `whole-term` slot whose cells cannot be placed),
`not_compared` the cells left out, and `unobservable` every cell the specification declares unobservable, each in configuration order.
Beside it, the documents of a flow that declares projections name them (`projections`, "Projections"), each with the cells its `compare` names, so a reader sees which projection keeps each compared cell.
Where the slot is `cells`, a program's recorded final configurations and ends are the projected ones.
A mutation that only adds or removes `unobservable` compiles to the same KORE and is `equivalent`.

### Where a run ends

A definition that never ends on its own (a console that runs frame after frame) has no end of its own to compare; the observer names one.
`[stop]` names it: every program's run ends at its `count`th stop event, a step by a rule of `before` or `after` that is its state's one successor (before the step for a rule of `before`, after it for a rule of `after`), or where the definition's own run ends, whichever comes first.
The ends of this truncated system are what both slots compare, so a kill is relative to the stop: two definitions whose truncated runs end alike are not told apart, whatever they do after the stop.
A program's `stop_count` replaces `count` for that program (the count is a property of the observation of one program, a ROM that needs more frames than another), while the rules are the corpus's.

| Key | Meaning |
| --- | --- |
| `before`, `after` | The rewrite rules a path stops before or after, each by its exact K label (`MODULE.label`, as `coverage` names it); at least one name in all, none twice and none in both, kept sorted. A KRS corpus names them by KRS item or label, which the krs front end maps to the labels before kink-flow reads them. |
| `count` | The stop event a path ends at, a positive integer; default 1. |
| `stop_count` (in `[[program]]`) | That program's count, a positive integer; refused without `[stop]`. Beside `files` or `cases` it is the count of every program the entry matches. |
| `when` | A stop condition, `{function, cells, observer}`, `observer` optional: a stop event is then an arrival whose stop state the condition holds of. Only a front end that reads the definition's values states one (`krs kink`, with KRS's spellings); kink-flow's own front end refuses it. A case document names it `run.stop_when`, which `[stop]` refuses with a hint toward `when`. |

Each name must label a rewrite rule of the specification, or the specification is refused at stage `stop`, reason `stop-unresolved`, naming the side and the name: an equation's label, a `UNIQUE_ID` or a suffix of a label selects no step.
A backend that cannot list the specification's rules refuses it at stage `stop` with reason `backend-error` instead, since the names were never checked.
A mutant on which a name labels no rewrite rule (the edit deleted the rule, or made it an equation) is `not-admitted`, reason `stop-unresolved`: the observation the stop states is not defined on it, and running it without the stop would compare ends of two different observations.

kink runs a program to its count in one request (kink-campaign `Stop`): k-rust counts each path's stop events and ends the path at its `count`th, taking each earlier one as any other step.
`budget.max_depth` bounds the whole path from the program's initial configuration, as without `[stop]`, so it must cover every step up to the last stop, not only those between two stops.
A stop leaf is an end of the truncated system by a fact of its own path, so it completes a path as a stuck leaf does, and a poll-bound mutant run (one its work budget cut) can kill one-sidedly at a stop leaf (kink's `trust.md`, "What a kill trusts").
A step of a named rule that has another successor stops nothing in k-rust; a run that went on past one is excluded (`passed-stop`), so every verdict is a fact of the system in which every step of a named rule is a stop event.
A mutant that never reaches its last stop meets `max_depth` or its work budget (or `time_ms` first, under a large `work_factor`), so its program is `unknown` (or `timeout`) for it (a one-sided kill still possible); one that ends on its own first has another end.

Under a stop before a rule, a program whose count is 1 never takes the rule's step, so an edit of only the rule's right-hand side or `ensures` changes no end of it and survives there; a count above 1 takes the rule's earlier steps, and an edit of its left-hand side, `requires` or attributes moves the stops.
`check --mutations` warns of an edit of such a rule (`stop-hides-edit`), and a survivor that edits one says so in the run document (`stop_hides_edit`).
It warns instead of a mutation that deletes a rule the stop names (`stop-rule-deleted`): `run` does not admit that mutant (`stop-unresolved`).

The `check`, `coverage` and `run` documents (and so `report`) carry `stop`, `{before, after, count}` with `counts`, each program's own count by id, when a program has one; it is absent without `[stop]`.
Each `ends` entry of a comparable program run with a stop has `halt`: `stop` where some path of the run reached the end at its last stop, `own` where every path that reached it ended on its own.
It is evidence for a reader, never compared: a state set that merges a stopped path with a stuck one at the same configuration keeps one leaf of the two, so which halt it reports for that end can depend on the order the run explored them.
The stop keys what it changes: each program's result key holds `stop`, its rules and that program's count, and the tier-1 context holds the document's `stop`; both are absent without `[stop]`, so a corpus without a stop keeps its keys.
`query` answers a corpus with `[stop]` through each program's stopped run ("Checking a pattern", "A corpus with `[stop]`"): a state past a path's last stop event is no state of the case, so a pattern only such a state matches is a `no`, and a passed stop, a condition that refused or was left undecided, or an undecided solver answer makes the answer `unknown`.
`fuzz` runs every job of a corpus with `[stop]` on the truncated system ("Killing a survivor with `fuzz`", "A corpus with `[stop]` or `[observe]`"): every request of its campaign carries the stop's rules and the template's count, so a case's coverage, reach, hit and kill are those of the runs the corpus states.
It refuses a stop condition (stage `stop`, reason `unsupported-verb`): its campaign runs its cases on k-rust-fuzz's wire route, which carries no callback to ask the condition at each arrival.

`[stop] when` names a stop condition: a function of named cells of the stop state, the state before a `before` rule's step or the successor of an `after` rule's, evaluated in one fixed observer definition (the named one, else the baseline) for the baseline and every mutant alike (kink-campaign `StopWhen`).
An arrival, a step by a named rule that is its state's one successor, is a stop event only where the condition holds, and `count` counts events; every other arrival is taken as any other step.
The names are the front end's: `krs kink` names the function by KRS path, the cells by Rust field path and the observer as `PACKAGE:DEFINITION`, resolves them as `krs run --stop-when` does and refuses a condition `krs run` refuses at stage `stop`, reason `stop-condition-unresolved`.
kink-flow's own K front end reads terms, not values, and has no observer, so it refuses `when` at stage `stop`, reason `unsupported-front-end`.
A program whose run's condition is undecided at an arrival, or has no value there, is `unknown` with the cause `stop-condition`, on a mutant, and not judged on the baseline (class `unknown`, never cached: an undecided answer can be its evaluation's budget).
The condition reads every side's cells as the specification declares them, and refuses a term with a part the specification does not declare, so a mutant that declares a sort or symbol the read cells reach otherwise than the specification (or a new subsort of a reached sort between two sorts the specification declares) is `not-admitted`, reason `stop-condition-incompatible`; a constructor added under a new name, or one removed, is admitted.
Under a condition a stop rule's step is taken wherever the condition fails, so `stop-hides-edit` is given for a rule the stop stops before exactly when the coverage decides and no comparable program fired the rule (each arrival at it was the event that ended its path).
The documents' `stop` gains `when`, the condition's identity as the front end resolved it (for `krs kink`, `{observer: {definition, definition_ir}, function, cells}`, with `subject: {definition_ir}`, the baseline's digest, whose declarations read the cells, beside a named observer), and so do each program's result key and the tier-1 context; a stop without a condition keeps its keys.

The tool supplies everything else: the k-rust revision is the build's (every output's `k_rust_revision` is k-rust's build identity, `k_rust::build_identity`: the version of the in-repo k-rust kink is built with and a digest of its sources; the semantics identity and the cache keys name the version, `kink_native::K_RUST_REVISION`, beside the executable's digest),
and the below-floor conformance cases (kink-corpus `BELOW_FLOOR`) are refused for the entry and for every file the load reads (stage `refused-case`).

### What a run observes

A program that never ends has no end to compare, but its run still shows what it does on the way.
`[observe]` declares observation channels, and every run is compared by them besides its end, so such a program is a case, compared over the prefix its budget explores (kink-campaign `Observe`; kink's `trust.md`, "What a kill trusts").

```toml
[[observe.point]]
name = "clock"
before = ["CONSOLE.tick"]
stutter = "collapse"
cells = ["n"]

[[observe.log]]
name = "out"
cell = "out"
at = ["clock"]
```

A point class (`[[observe.point]]`) samples the state at the steps of named rules.
Its point event is a step of a path by a rule of `before` or `after` whose successor is defined; the event observes the state before the step for a rule of `before`, and the normalized successor for a rule of `after`.
The class's channel is the sequence of its events' contents in path order, each content the named cells' contents as the cells hold them.
A log (`[[observe.log]]`) reads a `List` cell at the events of the named classes and where the path ends; its channel is the concatenation of the items the cell appends, each item an element.

| Key | Meaning |
| --- | --- |
| `name` | The channel's name, unique among the declaration's channels. |
| `before`, `after` (point) | The rewrite rules whose steps are the class's events, each by its exact K label; at least one name in all, none twice and none in both. |
| `stutter` (point) | `collapse`: an element equal to the previous one is dropped, so only changes are observed; `count`: every event is an element, so how many events there were is observed. Required: which is meant is a property of the specification. |
| `cells` (point) | The cells whose contents, in this order, are each event's element, by K cell name: each a leaf cell of multiplicity 1 below cells of multiplicity 1, not `unobservable`. It may be empty (`cells = []`, or absent): each element is then empty, so under `stutter = "count"` the channel has one element per event and records no cell's content, which is all a definition-sourced count ("Metrics") reads; under `collapse` the equal empty elements fold into one. |
| `cell` (log) | The `List` cell, by K cell name. |
| `at` (log) | The point classes at whose events the log is read; it is also read where the path ends. |
| `observer`, `views`, `components`, `when`, `element` | Functions of an observer, evaluated on the cells' values: only a front end that reads values can state them. `krs kink` resolves them and sets them on the manifest (`FlowManifest::with_observe_functions`), and then gives every content, filter and log element, its functions' identity named in `observe.functions`; a filter not known at a point, and every filter of a request the front end gives no evaluator, opens its class's channel there; kink-flow's own front end refuses them at stage `observe`, reason `unsupported-front-end`. |

Positions are where elements are read, not what they are: which rule of a class fired, and the relative order of two classes' events, are not observed.
To tell two rules apart, put them in separate classes, or observe a cell one of them writes; to observe an order, put both rules in one class.

The specification is refused at stage `observe` when a class names a rule no rewrite rule is labelled with (`point-unresolved`; an equation's label names no step), when a cell states no observation (`cell-refused`: a cell the configuration does not have, an `unobservable` one, one inside a `?` or `*` cell, a log cell that holds no `List`), and when the backend cannot list the rules (`backend-error`).
A mutant on which a class's rule labels no rewrite rule is `not-admitted`, reason `point-unresolved`, so no kill rests on an edit of a label; `check --mutations` warns of a mutation that deletes such a rule (`point-rule-deleted`).
A mutation can state that a rule never fires as `requires false`, which keeps the label and is judged.
A mutant whose declarations could make an observed cell's content denote another value (a sort or symbol the observed cells reach declared otherwise, or a constructor of one heading an axiom) is `not-admitted`, reason `observation-incompatible`.

A path that ends at a determined end closes every channel with END, a path whose last step is undefined closes them with UNDEF, and a channel stays open where its path was cut by a bound, and at an undecided element (under `count`, an undecided element is one unknown position, and the elements after it are still compared).
A baseline run that `budget.max_depth` or `budget.baseline_max_work` cuts, every other path of it complete, has no end: its program is `comparable-prefix`.
Its end slots compare nothing, and each channel is compared up to its horizon, the number of elements the baseline recorded before the channel's open point; a horizon is a function of the result key, so the class is cached.
Every horizon names why its channel opened, its `opening`: `bound` where a bound cut the path, `undecided-element` at an element that is no value (or a log cell that holds no list of known items), `branch` on every channel of a record of a run with several paths, at 0, since its prefix sets hold what it observed (below), `undecided-path` where the path's states or end are not decided, and, in a survivor's horizon only, `cycle` (below).
Only a `bound` horizon moves with the budget; a channel of a baseline that ended can be open too, at an undecided element, and so can a prefix program's before its bound.
A program whose baseline the clock stopped stays `timeout`, since its horizon would depend on the host.
`coverage` exits 0 for a `comparable-prefix` program: it answers what the baseline computes for the declared observation, up to its horizons.
A prefix program none of whose channels kept an element within its budget or closed by a cycle observed nothing, so no mutant can differ from it within its horizons: it is `unknown`, its cause beginning `observed-nothing` and naming why each channel opened, and `coverage` exits 3 for it as for any program it cannot compare.
An element kept undecided under `count` is an observed event, so a program with one is `comparable-prefix`.
An end expectation on it is `inconclusive`, since it has no end.

A path that returns, before it has several successors, to an earlier state of itself with nothing new observed closes each channel not yet open or past the baseline's horizon by a cycle (`closed = "cycle"`): the path runs forever and adds no element, so the channel is complete and has no element at its length, ever.
This proves divergence, which a bound never does.
k-rust recognizes the return only between states whose configurations are the same ground term with no constraint, with equal stop counts, effects and console, so a symbolic state is never compared; among the states reached since the channels last changed it keeps a fixed number (kink-campaign `CYCLE_STATES`), and a return to a state past them is not recognized.
A baseline closed so is still `comparable-prefix` (its run goes on to its bound as without observations), and a channel closed by a cycle has no horizon.

A mutant is killed on the channels at the first channel and index at which both sides' elements are decided to differ, END, UNDEF and a cycle's silence being elements; no element past either side's open point is read, so a budget never kills.
An undecided element (under `count`) is a content whose value is not known: it differs in every model from END, UNDEF and a cycle's silence and from no content, so a mutant whose path ends where the baseline kept an undecided element is killed by its END.
A channel closed by a cycle has no element at its length, ever: a mutant that idles forever where the baseline still emits, or ends, is killed there, and so is a mutant that emits, ends or is undefined past a baseline channel closed so, while a mutant closed alike at the same length agrees with no horizon.
The mutant's run stops at that difference, at its own return, or, on a prefix program, once every channel has reached the baseline's horizon or opened.
A mutant that agrees with a prefix program up to every horizon survives, with each horizon: the row has `horizon`, `[{program, horizon: {<channel>: {elements, opening}}}]`, its action says that the mutant may differ past it, and `--output verdicts` renders it, so a survivor that rests on a prefix says so.
Against a baseline channel closed by a cycle, a mutant whose channel stopped being observed past every baseline element (its path cut, or its channel opened) agrees up to the baseline's elements, with the opening `cycle`.
The action follows the openings: it asks to raise the bound only when some horizon's opening is `bound` or `cycle` (where the mutant's path may have been cut), and otherwise for another program, since a larger budget reaches the same horizon.
In `coverage`, an `undistinguished` flip whose search rests on a horizon has the row's `horizon` too.
An agreement up to horizons that are all 0 observed nothing, and is `unknown`.

Each executed entry's `slots` has `observations` after the end slots: `position: {channel, index, at_end}` where it distinguished (`at_end` when the difference was read where the mutant's path ended), `horizon` (`{<channel>: {elements, opening}}`) where it agreed up to the baseline's horizons, and `cause` where it was unknown.
The baseline's record keeps 8 bytes of each element's digest, not its value, so the evidence of a kill only the channels decided is re-derived: a capture run runs the baseline's request again, with a probe that ends the path at the reported element, and the element read there must be the recorded one (a content with the recorded digest, or an undecided element where the record kept one undecided), and the two elements must differ in every model, or the mutation is an `error` with reason `observation-capture:<program id>`; the mutant's element is its probe's.
That evidence is kink's own (`kink-k/1`): `{format, position, baseline: {element}, mutant: {element}}`, each element `{cells: {<cell>: value}}` for a class, `{item: value}` for a log, each value printed as K text, or `end`, `undefined`, `cycle` (the side's channel was closed by a cycle there) or `undecided`.
A `killed` outcome record keeps it, as it keeps an end difference, so the capture runs once per kill; a test whose ends also distinguished keeps its end evidence.

A program whose run has several paths is compared by each channel's prefix sets over its paths (kink's `trust.md`, "What a kill trusts"): a mutant is killed by a prefix one side has and the other lacks, at an index to which the lacking side is explored on every path, and its slot's `position` has `outside`, `mutant` where the mutant's prefix is outside the baseline's set and `baseline` where a real baseline prefix is outside the mutant's.
No one baseline path holds such a difference, so no capture run re-derives it: its evidence is `kink-k-sets/1`, `{format, position: {channel, index, at_end, outside}, mutant: {element}}`, the mutant's element at the index where its prefix is outside and `absent` where the baseline's is.
A baseline record of such a run holds `paths`, `{paths, real, channels: [{prefixes, complete_to}]}`: the number of paths, whether every leaf of the run is real and clean and every path the run stopped exploring is known up to where it was left, and per channel the 8-byte chain truncations of each index's prefixes and the horizon to which every path is explored (null where every path is).
Its `channels` hold no element, each open at 0 by `branch`.
A path the run stops exploring with no leaf of its own (a pending state the work budget drops) counts up to where its parent split, the part a leaf of the run stands for, and bounds its channels there; one no leaf stands for bounds them at 0 and makes the record not real (kink's `trust.md`).

The `check`, `coverage` and `run` documents (and so `report`) carry `observe`, the declaration as every run compares by it (`{points: [{name, before, after, cells, stutter}], logs: [{name, cell, at}]}`); it is absent without `[observe]`.
Each program row of a corpus with `[observe]` has `observations`, `{channels: [{name, elements, closed, open}], horizon}`: the number of elements its baseline recorded per channel, `closed` (`end`, `undefined` or `cycle`) or `open` (`{index, opening, reason}`), and each open channel's horizon, `{elements, opening}`; a channel closed by a cycle has none.
For a run with several paths it is `{paths, real, channels: [{name, complete_to}], horizon}` instead: the number of paths, whether the record is real, each channel's horizon to which every path is explored (null where every path is explored to its end), and `horizon` each such horizon by channel name.
The declaration keys what it changes: each program's result key and the tier-1 context hold `observe`, absent without `[observe]`, so a corpus without one keeps its keys.
`query` admits a corpus with `[observe]` and ignores the declaration, and its document says why (`observe`, `{declaration, ignored}`): a pattern query asks which states one definition's run reaches, while an observation channel compares two definitions' runs and changes neither which states a run reaches nor where it ends.
Its one effect on a query is indirect: a program a bound cuts is `comparable-prefix`, not `comparable`, and a `no` keeps requiring `comparable`.
`fuzz` admits a corpus with `[observe]` for its single-definition jobs (rule, coverage-gap and pattern jobs), which run their cases as without it and say why (`job.observe`, `{ignored}`): they ask what one definition's run reaches, matches or fires, which no channel changes, and a rule or coverage-gap witness is confirmed when `coverage` counts it, `comparable-prefix` included (the search itself finds `comparable` witnesses only).
It refuses a kill job there (stage `observe`, reason `unsupported-verb`): its campaign compares the two definitions' ends, while a kill of such a corpus is a decided difference of a channel, so a search judged by ends would look for another kill than the one `run` judges.

### Waivers

A waiver is a recorded, reasoned acceptance of one determination that does not hold (kink/terminology.toml, "waiver"). Each is a top-level `[[waiver]]` of `FLOW.toml` naming the check whose determination it accepts (`check`) and that determination's key, with what it rests on (`cites`) and why (`reason`):

```toml
[citations]
form = "kk"              # optional: the form every `cites` takes; without it a cite is any nonblank text

[[waiver]]
check = "expectation"    # a case's expectation ("Waived expectations")
program = "cases/t425/case.toml"
reaches = { ends = ["<k> refused(owise) </k>"] }
cites = "kk:t425-owise-order"
reason = "the specification does not order owise equations yet"
ticket = "KK-OWISE-ORDER" # optional: the work that would make the waiver lapse

[[waiver]]
check = "obligation"     # a coverage obligation ("Waived obligations")
item = "rule:LOOP.spin"
invariant = "spin-bounded" # optional: the [[coverage.invariant]] the reason rests on
cites = ["requirement:LOOP.spin:held"]
reason = "a defence against a state the definition never builds"

[[waiver]]
check = "view"           # one view's verdict on one program ("Waived views")
implementation = "cli"
program = "print"
view = "out"
cites = "kk:t241-layout-kitem"
reason = "the build prints one more"

[[waiver]]
check = "mutation"       # a survivor the corpus should kill and does not yet ("Every survivor is accounted for")
mutation = "owise/beside-above"
cites = "kk:t211-eq-owise-prio250"
reason = "the case that kills it, t425, misses its own expectation until the owise order is read"
ticket = "KK-OWISE-ORDER"
while_waived = ["cases/t425/case.toml"] # optional: the waiver lapses once t425's expectation waiver above goes

[[waiver]]
check = "answer-across-legs" # a [[check]] of the flow: one expected split ("Checks between subjects")
program = "texts/t241-layout-kitem/kore-k.toml"
apart = ["reference-k-direct"]
cites = "kk:t241-layout-kitem"
reason = "kompile writes no LAYOUT-KITEM sentence; the direct leg reads K's text, which states it"
```

- `check` is `expectation`, `obligation`, `view`, `mutation`, or the name of a `[[check]]` of the flow (which no flow check may share with the first four), and a waiver takes `check`, `cites`, `reason`, optionally `ticket`, and that check's keys alone: `program` and `reaches` for an expectation, `item` and optionally `invariant` for an obligation, `implementation`, `program` and `view` for a view, `mutation` (the row id `run` gives it, `<stem>/<id>` for a list directory) and optionally `while_waived` for a mutation, `program` and `apart` for a flow check. Any other key is refused, naming the key.
- `while_waived`, when written, is a nonempty array of nonblank program ids, none twice, each written as an expectation waiver writes its `program`: the programs whose waived expectations explain why the corpus cannot kill the mutation yet (a waived program kills only where its baseline reaches what its waiver states and the mutant's ends miss the ruling too, "A waived program's kill", so a mutant it cannot kill there, or one it would kill if its baseline met the ruling, survives on its account). Any other shape is refused at decode, naming the key or the entry. Decode checks the shape only; whether each still has an expectation waiver is `run`'s to judge ("Every survivor is accounted for").
- `cites` is required and nonblank: a string, or for an obligation waiver a string or a nonempty array of strings, none twice. `reason` is required and nonblank. `ticket`, when written, is nonblank: one whole name of the work that would make the waiver lapse (a tracker's ticket), which kink never parses and never reads as a citation. All three are reported beside the waiver (`ticket` null where none is written), never compared, and none is in a lock.
- One determination is waived at most once: a program's expectation, an obligation's item, an (implementation, program, view), a mutation, a (check, program).
- Under `[citations] form = "kk"`, the catalogue's form, an expectation, a view or a check waiver accepts a difference in meaning, and a mutation waiver a gap of the corpus the catalogue rules on, so each cites a catalogue entry by its full id, `kk:` then `t` or `c`, digits, `-` and a name of lowercase letters and digits joined by single hyphens (`kk:t241-layout-kitem`); kink checks the shape, refusing the manifest otherwise, and whether the entry exists is the catalogue's to say. An obligation waiver argues from the specification's own structure, so it cites the coverage ids of the obligations its reason rests on, never the item it waives (refused); `coverage` checks that each is an obligation of the definition, and a cite that is none fails the waiver (`summary.failed_waivers`, check `citation`; "Waived obligations"). A ticket is never a citation. Without `form` a citation is any nonblank string, and nothing checks it.

**A waived program's kill.** A program whose expectation does not hold counts towards no kill, since a mutant whose ends differ from a baseline the ruling refutes may be the one that is right there. Where the flow waives the expectation and the baseline reaches what the waiver states (the expectation's waiver outcome is `waived`, as `reaches` is judged against the baseline's ends above), the waiver says what the baseline is, and the ambiguity is gone on that side. Such a program kills a mutant where all of these hold:

1. the waiver's outcome is `waived`: the baseline's ends meet its `reaches` (a program whose waiver is `not-waived` or `lapsed` kills nothing, as before);
2. the mutant's answer differs from the baseline's by the comparison every kill uses (the same slots, projections, settled-end rules and data judgement: a proved `Distinguish`; nothing of the kill is relaxed);
3. the mutant's ends do not meet the ruling, the expectation the waiver waives: the case's expectations the flow checks are checked against the mutant's ends exactly as against a baseline's (every end of the mutant's request, when they are every end of its run and data under the baseline's definition, each projected by the second slot as the whole-term or cells side a baseline's expectation reads is; a request with no such record, a run the clock or its bounds cut or a failed one, is `inconclusive`, while a crash end, an undefined step's pre-step configuration and the empty set of a proven divergence are ends, checked as they stand, where a baseline of that kind would not be comparable), with no waiver read, and the verdict is `does-not-hold`. A mutant whose ends meet the ruling (`holds`) is a candidate fix: the edit may be the specification's correction, so it is never a kill, and it is reported loudly, on the row (`waiver_fixes`, the programs), in the run document (`waiver_fixes: [{mutation, program}]`) and as a stderr line, so that its author can apply the edit and lift the waiver. A mutant whose ends the check cannot judge (`inconclusive`: a run with no complete side, a one-sided kill) is neither, and is listed on the row (`waiver_undecided`).

`run`'s search runs such programs after the counting ones, outside O: the first-kill search once none kills, `run --full` on every row (so every cell is held). Every waived program is judged by one decision (`search::waived`, `Search::waived_verdict`) of its test's outcome and the mutant's ends; those its valid records decide are read, the rest run in one call, in `FLOW.toml`'s order, under the full schedule (so a candidate fix does not hide a later program's kill), and the fold is the counting programs' plan then the waived programs' kills alone: an agreement, an undecided or failed run, a candidate fix or a difference the ruling cannot judge moves no status, since the rule says only when such a program kills. A waived program's kill is therefore the row's only where no counting program kills, and its killer is the first such program in `FLOW.toml`'s order, under first-kill and `--full` alike (`--full`'s `killed_by` lists it in corpus order); the row's `executed` and `calls` list its cells. Its outcome is cached as any program's: the outcome record and the mutant ends record are functions of their keys (the mutant, the program, the build), not of the expectation, so the waived programs' are written and read under tier 1's and the ends store's keys, and conditions 1 and 3 are judged on read, from the current expectation and waiver. A record that is no difference decides no kill whatever the expectation says; a `killed` record decides only beside the mutant's ends record that serves its bound of polls, else the program runs live. Condition 3 reads the ends in one form whichever way they came, the record of the mutant's request (`MutantEnds::of_request`) projected by the second slot as a baseline's whole-term side is, so a warm row is the cold one, and a row tier 1 and those records decide makes no call. A row a counting program kills has no `waiver_fixes`, under `--full` too, whose waived phase runs there: a candidate fix is an edit only the ruling tells apart from the specification, and there a counting program's answer differs as well, so the edit is no correction to apply, as first-kill, which runs no waived program there, says; its `waiver_undecided` stays, as every cell of a full row does. `run --full`'s kill matrix has an entry, marked `waived`, for each waived program at its `reaches`, so every program `killed_by` names has one (the `matrix` member, below). `run --verify` and `run --full --verify` run the waived phase where `run` and `run --full` run it, with tier 1 off: every waived program live, judged by the same decision, its kills folded after the cold call's plan, so the row's status, killer and `killed_by` are `run`'s; each waived program's valid outcome record and mutant ends record are re-proved against that run as O's are (`outcome-mismatch`, `ends_sha256`), a waived record the phase did not run (a row a counting program kills under first-kill) by a call of its own, and none is written. The comparison of the cached path's status reads O's records and the cold call alone, since the waived programs' are compared record by record. Where the difference is proved and the mutant's ends record holds no end (a request whose mutant run diverged: `MutantEnds::of_request` records it complete and empty), kink's own matcher of ends (`crate::expect::ends`, used where the front end checks no expectation itself) calls an empty set of ends inconclusive, as for a baseline run with no end, so the waived program neither kills nor is a candidate fix there, and the row lists it in `waiver_undecided`; a front end that checks expectations itself (krs's `check_expectation`) gives its own check's verdict on the empty set, which is not stated here. Under `[[projection]]` each listed projection judged per program reads its domain's waived programs after its O part, as the row's fold does: where that part kills nothing (`survived`, `unknown`, `timeout`, or a domain holding no program of O), the projection is `killed` by the first waived program of its domain, in `FLOW.toml`'s order, that kills under it, by the same decision under the projection's view (`Search::waived_verdict_under`): the program's verdict under the projection is a kill (condition 2), and the ruling does not hold of the mutant's ends as the projection's cells show them, each projected by those cells, a cell it leaves out read as stating nothing (condition 3, `crate::expect::ends`), so a mutant whose visible cells meet the ruling is a candidate fix under that projection and kills nothing there. A projection whose view holds no cell of the end the ruling's patterns can be read against (a `trace` projection, an `accepts` projection, a definition metric, a front end's `views`) leaves the ruling undecided, so no waived program kills under it: what it observes cannot tell a fault from a correction. A row whose waived phase did not run (a counting program killed it under first-kill) runs it for such a projection, its cells listed in `projection_search`. A selection of programs (`run --full --program`) runs the waived phase over the selected waived programs, as O holds the selected counting ones, and that holds where it holds no counting program too: its O is empty, the fold over no counting cell kills nothing, and the waived phase decides the row as it does after an O that kills nothing (`Search::waived_alone`), with its `waiver_fixes`, `waiver_undecided`, `executed` and `calls` as on any row, and its listed projections judged per program (the waived cells are programs that ran, so no projection merely copies the row's status), each O part empty and its waived programs read after it; the waived call is then the mutant's only run, so its mutant-scope failure (a refused or equivalent mutant, say) is the row's status and reason, as an O call's would be, and a baseline with unassumed findings gives `baseline-findings` before the phase runs (folded over the selected waived programs, as an O's is over O). Such a row is `killed` by the first selected waived program that kills, else `not-killed-on-selection` with reason `no-selected-counting-program` ("A selection of programs"). Under a selection with no counting program the floor of polls is 0, since it is taken over the selection's counting programs alone, so a waived cell may be cut where a run with a counting program selected is not: never a kill, only an undecided cell. Open: a whole-corpus run whose O is empty (every program refuted or waived) is still the corpus error `no-comparable-program`, its waived programs unjudged, under first-kill, `--full` and `--verify` alike; and a listed projection whose O part is empty and whose waived programs kill nothing under it keeps `error` `no-comparable-program`, on a selection too, rather than a status of the selection. A row's kill cells (`report::kill_cells`, which `prune` reads) list a waived program its `waiver_undecided` names as an unknown cell, as the kill matrix does. `prune`'s cells asked one at a time ("Lazy cells") read a waived program's cell from the waived phase over that program alone, as a selection of it would (DEEPREVIEW K015, K020, 2026-12-11), so lazy and `--full` prune read the same cell. Not yet converted, and open: `compare --explain`, grammar mutations (a grammar row runs no waived phase: a waived program's case is not parsed again under the mutant's grammar) and `prune`'s per-projection domains judge without the waived programs, so on those paths one still kills nothing, and a row whose only kill is a waived program's is `killed` under `run`, `run --full` and their `--verify` but not there. `coverage` and `check --mutations` read no waived program for an obligation or a witness, which is the rule, not a gap.

What became of a waiver against the determination it names is its outcome, one vocabulary for every check: `waived`, the check does not hold as the waiver states (status 0); `lapsed`, the waiver accepts nothing, since the check holds, the item is no obligation, or a mutation waiver's `while_waived` names a program whose expectation the flow no longer waives, so it should go (status 1, whether or not the check is required); `not-waived`, the check does not hold otherwise than the waiver states, or is inconclusive (the check's own status).
An expectation's, a view's, a mutation row's and a check row's `waiver` member states it as `outcome`; an obligation's item states it by its status (`waived`), `waiver_lapsed` or `waiver_failed`.

## Exit status

Every command exits with what its caller does next, one of four statuses, as krs's executing commands do:

| Status | Meaning | What to do |
| --- | --- | --- |
| 0 | yes: the command answered its question | rely on the answer |
| 1 | no: the answer is a finding | act on the finding |
| 2 | the question could not be asked | fix the input or the command |
| 3 | no answer | retry with more budget or another approach |

A command that answers for several parts (programs, mutations, pairs of a pattern and a program) exits 2 when one part could not be asked, since the answer is then incomplete; else 1 when one is a finding; else 3 when one has no answer; else 0.
Each part is a check (`reference/checks.toml`), a proposition relating a subject to its oracle, and each of its words carries a determination: it holds, it does not hold, it is inconclusive, or it does not hold under a waiver the author wrote. A word may also say that the check did not run, with the status that gives. A check's stake in a command decides what its determination does to the status. An asserted check (a case's expectation in `coverage`, a mutation's `expect` in `run`, a lock under `--locked`) exits 1 where it does not hold and 3 where it is inconclusive. An asked check, whose answer the command is run to give (a mutation's verdict in `run`, a pattern's answer in `query`), exits 3 where it is inconclusive. A measured check, which the command only reports (a coverage obligation or flip, a baseline in `run`), moves nothing. A check that did not run because of the author's error exits 2.
A usage error exits 2 with its message on stderr, then the usage line of the verb the command line names (every command line's shape when it names none) and the command that lists the verb's options: the whole help would bury the message, and the verb's usage line is what a misspelt option, a missing operand or a bad value is corrected against.
Every refusal exits 2 too, and the document names it with its stage and reason: a manifest that does not decode, a refused specification, program, mutation list, lock, mutation, pattern list or template, a failed run, and a cache file or lock that cannot be written.
A `--verify` mismatch (a stored record that differs from the live value) is a finding, 1, in every command that takes `--verify`.
So is a lock a command's `--locked` (`run`, `coverage`, `compare`, `query`) would change: the lock is a stored record too. A lock whose only differences rest on runs the clock stopped is no answer, 3 ("What decides a verdict").

What else is a finding, or no answer, follows from what each command asks:

| Command | It asks | 1 (a finding) | 3 (no answer) |
| --- | --- | --- | --- |
| `check` | whether every verdict the corpus promises is possible before any mutant runs, and whether each gated definition-sourced metric stays within its accepted baselines | a program every baseline run of which is `excluded`, or a baseline without data (`spec.baseline_findings`); a gated definition-sourced metric that regressed beyond its `max_regression` | a case of a gated definition-sourced metric with no baseline accepted or no value (`pending`, `value-undecided`, `no-record`) |
| `coverage` | what the corpus covers, whether each program's baseline run can count, and whether it meets its expectation | a `does-not-hold` expectation; an end in no declared class the case does not expect (`undeclared-end`, "Declared ends"); a lapsed waiver (a waived item a program covers, or that is no obligation); a failed waiver (an invariant whose connection or evidence fails, or under `[citations] form = "kk"` a cite that is no obligation, "Waived obligations"); under `--locked`, a coverage lock the command would change (an open obligation is no finding) | a program that is `timeout` or `unknown` (a `comparable-prefix` program is an answer); an `inconclusive` expectation; an end whose declared class is not decided (`end-undecided`); a waived item whose standing is `unchecked` ("Waived obligations") |
| `run` | each selected mutation's verdict, and whether every mutation is killed or accounted for | a `does-not-hold` expectation (`expect`, "`MUTATIONS.toml`"), with or without `--locked`; a survivor nothing accounts for (no `expect`, no waiver: "Every survivor is accounted for"); a lapsed mutation waiver; a lapsed `pending` marker (the mutant has a verdict: "A mutation pending on a ticket"); under `--locked`, a lock the run would change (a stored record that differs from the live value, as a `--verify` mismatch is) | a mutation that is `timeout` or `unknown`, or `not-admitted` with reason `consistency-open` (k-rust's consistency check could not decide a pair of its equations, which is not shown to be the author's error) unless its mutation is `pending` on a ticket, which accounts for it (0); an `inconclusive` expectation |
| `report` | what the last `run` answered | as that run | as that run |
| `query` | whether each asked program reaches a state matching each pattern, and whether each pattern's obligation is discharged ("Checking a pattern") | a refuted claim (`no` for a program the pattern claims); a `does-not-hold` expectation (`expect = "no"` on a hit); under `--locked`, a `[query]` section the query would change (an `open` or `undecided` obligation is no finding) | an `unknown` answer; an `inconclusive` expectation; under `--locked`, a section whose only differences rest on runs the clock stopped |
| `compare` | whether each implementation ends as the definition does on every program, under each required view, and whether its record of the `[observe]` channels agrees with the definition's up to the definition's horizon, under each required trace view ("Comparing implementations") | a `different` verdict of a required view | a required view `not-compared` with no answer (`several-ends`, `several-paths`, `observed-nothing`, `undecided`, a baseline `timeout` or `unknown`); a required trace view `agree-up-to` a horizon the implementation's answer set; a `timeout` of an implementation with a required view |
| `prune` | which programs are redundant, from what the corpus discharges ("Redundant programs") | none: the report refutes nothing | none: an unknown cell makes the report conservative, and the report it states holds |
| `admit` | what the flow says of each candidate case and what its baseline run would newly discharge, and with `--compare` what the implementations answer on it ("Admitting a case found elsewhere") | a `does-not-hold` expectation of a candidate; never a `--compare` difference, which is an answer | a candidate whose outcome is `unknown`; an `inconclusive` expectation; under `--compare`, a verdict not decided (`exhausted`) |
| `accept` | the value of each selected case under a snapshot projection or a definition-sourced metric, written as its snapshot ("Accepting snapshots") | none: a value written is an answer | a case with no value to accept (`not-accepted`) |
| `fuzz` | which hole values of the template are a witness of the job | a witness of a kill job whose mutation expects to survive (it refutes the expectation); otherwise none: a witness and `equivalent` are answers | a search that ended without a witness kink accepts (table under "The document") |

Every check's answer in a document is one determination (kink/terminology.toml, "determination"): `holds`, `does-not-hold` or `inconclusive`, or `waived` where a waiver the author wrote covers a `does-not-hold`. kink-flow's `reference/checks.toml` names each check, its proposition and oracle, the member that holds its word, and the determination each word carries. Where the word is exactly one of the three (an expectation, a claim, a pair), the member holds the determination itself. Where it says more (a program's `class`, a mutation's `status`, an obligation's `status`, a pattern's `answer`, a view's `verdict`, the lock's `status`), the object that holds it also has `determination`; a word that says the check did not run has none. The lock records the words alone.

`check`'s warnings, and a case's expectation in `check` and `run`, decide no status: `check` runs nothing and asks only whether verdicts are possible, and `run` asks about the mutations.
The rows of a definition-sourced metric with `max_regression` are the one part of `check` read from records that decides a status, by `compare`'s metric view statuses ("`kink-flow check`").
A mutation's expectation, stated or implied, joins `run`'s status from its row's status on every run, cached or live, whatever the schedule: `run` exits non-zero and prints one line on stderr (`mutation ID: ...`) for each expectation that does not hold or is inconclusive, and for each lapsed waiver, whatever the output format.
In `run`, `invalid-mutation` and `not-admitted` name a mutation its author must fix before it is judged, 2, as does an `error` that is not a `--verify` mismatch (a corpus error that stopped the run, no comparable program, a failed run), except a `not-admitted` mutation with reason `consistency-open`, which has no answer, 3, since the check could not decide its consistency and no error of the author is shown, or 0 where its mutation is `pending` on a ticket that names the work that would decide it (a marker on a row with a verdict has lapsed, 1; on any other row it moves nothing); a mutation waiver of any `not-admitted` row is 2, since it has no verdict to waive; a program that times out or is unknown on the baseline only cannot kill, which the mutations' verdicts already show.
`report` exits with the status its document gives as `run` reads it, so that it exits on the answer as the run did; 2 when there is no stored document.

## What decides a verdict

A verdict, a killer and a lock entry are functions of the definition, the corpus, the lock before the run and the counted budgets, never of the host's load.
The bounds that can decide a verdict are counted: `budget.max_depth` (rewrite steps), `budget.work_factor` (a mutant's run, in the backend's polls: `max(work_factor × P, P_max)`, `P` the program's baseline polls and `P_max` the corpus's largest, on by default), `budget.baseline_max_work` (a baseline's run, in states visited), and, under the Z3 profile, the solver's resource units (`budget.smt_resource_limit`, with the Z3 build that counts them); each stops a run at the same point on every host, so the `unknown` it gives is cached under a key that names it.
The work budget counts the work inside a step too, so a mutant whose function equation applies itself for ever, which the clock alone would stop at a load-dependent point, is `unknown` by the budget, the same on every host; an exact self-application (a function applied to the same argument again) the backend decides without it, as a stuck leaf that holds the application unevaluated, which is no value (`open-application`).
A run the work budget cuts is `unknown` (or a one-sided kill the part it ran justifies), never a kill or a survivor it would not be without the budget, so the budget decides how many verdicts are decided, never which way one goes, and the lock names it (`work_factor`): raising it re-runs only the outcomes it cut, since a run it did not cut is the run without it.
`budget.time_ms` is not one of them: it is a wall clock, which only cancels a run, and a run it cancelled has no outcome, since a faster host could have ended it with any.
So a `timeout` is never cached ("Programs and the result cache"), and a cancelled run is reported as not decided on this host, never as a fact about the corpus.

An entry of a lock is decided on this host only when it would be the same whatever each cancelled run would have given; a run the clock cancelled changes no recorded status, killer or obligation (kink-flow `clock`):
- A run the clock stops is a program's baseline run (the program is then `timeout` and not comparable, so it can kill and cover nothing on this host), its run on a mutant (its executed entry is `timeout`), or a waived item's evidence run of a program (the item's `waiver_check.evidence.clock_stopped` names it), which leaves the evidence unread there.
- A mutation's status decided before any run (`equivalent`, `unkillable`, a refusal, `error`) depends on no run, and neither does a kill by its recorded killer: that run ended and distinguished.
- Any other kill is still a kill, since the program that killed ended, but the killer is not decided when the clock stopped the recorded killer's run (it could have killed: the killer rule's first case), a run of a program before the killer in the search order, or any program's baseline (that program would be comparable, somewhere in the order).
- Every other status (`survived`, `unknown`, `timeout`) depends on every program whose run on the mutant or baseline the clock stopped, since each could have killed.
- A flip's entry in the coverage lock follows the same rule (`distinguished` is a kill; `undistinguished`, `unreached`, `waived` and an `unknown` of a survivor, unknown or timeout depend on the stopped runs), its row naming the programs whose run on its mutant timed out (`timed_out`).
- An obligation is covered when some comparable program covers it, so a covered obligation is decided, and one that is not depends on every program whose baseline the clock stopped. So is a waived item's standing (its evidence reads the comparable programs' runs), unless it is `text`, and so is a standing one of whose own evidence runs the clock stopped.
- A `compare` row rests on the implementation's run of its program and on the program's baseline and depth-0 runs: where the implementation's run gave no answer (it failed, or its `time_ms` cancelled it) or the clock stopped a definition run, the rows of that implementation and program keep their recorded values ("Comparing implementations").

Where an entry depends on a stopped run, the lock keeps its recorded value: the lock compared and written is the rendering with that value, and the document's `lock.kept` lists each entry kept over another value (`{mutation | flip, recorded, now}`, `{family, obligation, recorded, now}`, `{argument, recorded, now}`), and `lock.clock_stopped` each stopped run some entry depends on (`{program, run: "baseline"}`, `{program, run: "mutant", mutation | flip}`, `{program, run: "evidence", argument}`).
The exceptions are facts the runs that ended decided against the record: a kill where the lock records none (a recorded survivor killed now by a program that ended), a recorded status no run could give, and a row the lock does not have, which is written from the run.
Under `--locked` a lock that differs only in kept entries is not a difference: its `lock.status` is `undecided`, exit 3, and `kink-flow` prints on stderr one line per stopped run and per kept entry, such as `kink.lock: countdown-escapes: the clock (budget.time_ms) stopped the run of countdown on its mutant: its entry is not decided on this host` and `kink.lock: countdown-escapes: kept killed (killer countdown) unverified: this host gives killed (killer one)`; a decided difference still makes it `stale`, exit 1.
Without `--locked` the same lines say what the written lock kept unverified, and the run's exit status is what its rows give.
A lock does not list a covered obligation, so it cannot tell one it recorded covered from one that was no obligation when it was written: after a definition edit on a host whose clock stops a program, a new obligation that shows open stays unlisted, and `--locked` says the lock is not decided, until a host on which every run ends writes it.

## `kink-flow check FLOW.toml [FLOW.toml]... [--mutations MUTATIONS] [--cache DIR]`

Admits the specification through kink's admission stages (kink-corpus's `admission` module, the library kink-flow is built on):
`manifest` (this crate: the manifest does not decode), `refused-case` (a below-floor conformance case), `load`, `semantic-input`, `compile`,
`representation`, `declaration-census`, `result` (this crate: the compared cells, above under "Which cells are compared") and `inputs` (which also refuses a definition that declares a plain symbol no written sentence states to have one value, reason `plain-one-value`: "Plain symbols" below), then `stop` (this crate: the rules of `[stop]` on the input backend, "Where a run ends") and `assume-joined` (this crate: the definition's full
critical-pair check on the input backend, against `[spec] assume_joined`), then `syntax` (this crate: a front end's syntax selection names one template binder under its axiom's `UNIQUE_ID` and again under its label, reason `binder-selected-twice`; the same binder named twice under one name, with two caps, is refused by `FlowManifest::with_syntax`).
The declaration census passes a hooked symbol whose hook its reference declares with the same argument and result sorts (rule H), or one whose hook the reference does not declare and k-rust has no evaluator for (inert); any other hooked symbol is refused (`vi-t13`).
Rule H also passes K's two token conversions at a token sort of the definition: `STRING.token2string` at `(T) -> String` and `STRING.string2token` at `(String) -> T`, where `T` has a `[token]` declaration, no sort hook and is no builtin sort, since K's text states these hooks at any token sort ("The hook `STRING.token2string` allows conversion of any token to a string", and the inverse, `user_manual.md:620-631`; kk:t405-hook-attribute, statement (A) and reason (1)), where the reference declares `STRING.token2string` only at `Id` and `STRING.string2token` only at `Id` and `KVar`; at any other sort they stay rule H's finding, whose expectation names both signatures (kink-native `census::natural_token_hook`).
The reference is k-rust's embedded builtin files and blockchain-k-plugin's `plugin/krypto.md` at `651a2db5` (kink-native `census::KRYPTO_REFERENCE_TEXT`, pinned by digest), so a declaration of one of the plugin's `KRYPTO` hooks with its documented sorts is admitted whichever file or symbol declares it, and one with other sorts is refused, also for a hook k-rust does not evaluate (`KRYPTO.sha512`).
Sorts are compared by name: a builtin sort's name is backed by its sort hook, but the point sorts `G1Point` and `G2Point` are not, so the BN128 hooks are admitted on any sort of that name, and their value is k-rust's reading of the point constructor (the definition's only constructor of that sort with two, or four, `Int` arguments; `docs/compatibility.md` "Cryptographic hooks", which states k-rust's contract for these hooks against this revision of `krypto.md` and is pinned by kink-native's `the_krypto_reference_is_k_rusts_crypto_contract`).
Admission is not a verdict: until k-rust records the values `krypto.md` leaves open on each run, every hook k-rust evaluates stays in the exclusion census, so a definition that declares one has no kill and no `no` (`implementation-chosen-hook`), and `fuzz` refuses it at `exclusions`; a query's `hit` through such a hook stands (query "Answers" below), and rests on k-rust's evaluation as that contract states it (lowercase hex, the ECDSA failure values, the point constructor by signature).
Then each program is admitted on its own (file read: stage `load`; typed inputs: `inputs`/`typed-inputs` or `inputs`/`input-value`; an expectation: `inputs`/`typed-expectation` or `inputs`/`expectation-value`; parse: `inputs`/`parse`;
a program text on a definition without `$PGM`: `inputs`/`stray-program`; a text k-rust's checked sort inference (`KRUST_TYPE_INFERENCE_MODE=checked`) does not decide, its two engines disagreeing in some attempt at it: `inputs`/`inference-disagreement`, never a parse rejection; a text whose lexing k-rust stops, in some attempt at it, at a token that may depend on an open point of K's text (`ParseError::LexingHalt`, the program text's or a variable's): `inputs`/`lexing-halt`, never a parse rejection; other assembly failures: `inputs`/`assemble`; the concrete-state check and the input check: `inputs`/`input-refused`;
an initial configuration with no value: `inputs`/`initial-undefined`).
A refused specification skips the programs; a refused program never stops the others.
A program whose entry states that it must be rejected before it runs ("Programs rejected before they run") is not refused when it is rejected at that stage or admitted, and runs nothing, so it is left out of whether every program can be judged.

A test's expected result is what the specification computes from its inputs.
When the baseline's initial configuration has no value (an input divides by zero, directly or through a function), the specification computes no start, so the case has no expected result: a kill by it would be false.
Admission runs each program's initial configuration on the baseline to depth 0, bounded by `budget.time_ms`, and refuses it (`initial-undefined`, listing the case's inputs) when that run ends in vacuous leaves only, whether the inputs are text or typed.
The bound is part of the rule: admission runs no step of a program, and a case whose start has a value and whose later step has none is admitted, since that step is the program's behavior, which its run reports.
The refusal needs the run to be evidence: where the initial configuration is excluded (below) or the depth-0 run is (a contradicted `total` claim, ...), whether the start has a value depends on what the definition leaves open, and the program is admitted and reported as excluded instead.
An input whose definedness the definition leaves open (a partial function applied outside its equations) is not refused either: its run reports what it finds.

A mutant's initial configuration is not checked at admission: it is part of what the program observes of the mutant.
Where the mutant's run of a program ends in vacuous leaves at depth 0 only (its start is decided to have no value, as `krs run` reports `undefined`), with no diagnostic and within the time bound,
the mutant computes no start where the specification computes one.
That is an end undefined after 0 steps, which reaches no configuration (kink-campaign runner `no_start`; a later undefined step reaches its pre-step configuration, which is an end):
every state slot holds no end (`exit-stop` `[]`, `whole-term` `final_configurations: 0`), which the baseline's end distinguishes,
and every observation channel is closed by `undefined` at 0.
Where the mutant's start is not decided to have no value (an application no equation reduces, a solver's unknown, a timeout, a backend failure), the program decides nothing, as before.

Beside the data facts, admission reads the definition exclusions of the input backend's load, the facts the campaign runner reads for every run (kink-native `DefinitionExclusions`; kink's `trust.md`, "What a kill trusts"),
and decides for each admitted program whether every run of it on the baseline is excluded before it runs a step:
by the definition exclusion, which excludes every run on the specification, or by the exclusion of the program's initial configuration (it applies a hook whose value the definition leaves open, or it applies a function or operator whose value depends on the short-circuit reading and its depth-0 run, the normalization every run of the program starts with, lists a reading that counts against it).
A rule the short-circuit analysis flags is no definition exclusion: the campaign runner judges each run of such a definition by k-rust's list of that run's short-circuit readings (kink's `trust.md`, the short-circuit bullet), so whether such a program's run is excluded is known only once it runs, and `coverage` names the step that excluded it.
An initial configuration that applies a reading-dependent function is judged by the same list, on every definition: where its normalization lists no reading that counts, the run starts from the same state in both readings.
Neither refuses anything: `coverage` still runs such a program and gives it no comparable class; its cause says this exclusion as `check` says it, unless a reason only the run shows comes first (a timeout, or a run that contradicts a claim).

**When `check` fails.** `check` fails when a fact known before any mutant runs makes a verdict impossible.
`check` is the compile step of the loop: passing it and then reporting no verdict is the outcome it exists to prevent.
Two kinds of fact are known then, and each is an instance of the rule, not a special case:

- A program that cannot be judged on the baseline takes part in no verdict: no run of it can kill a mutant or show that one survives.
  A program is judged on the baseline when `coverage` can give it a class from its baseline run, and it cannot be when the specification is refused, when the program is refused, or when every run of it is excluded.
  A definition exclusion makes every program `excluded`.
- A baseline with no data gives no mutation a verdict but `unknown`.
  When the baseline's full critical-pair check has a finding that `[spec] assume_joined` leaves unnamed, or did not read the whole definition, no end of the definition is data (kink's `trust.md`, "What a kill trusts"): every mutation with a program to run is `unknown` (`baseline-findings`), no comparable program can kill, and no query answers `no`.
  The programs are still judged (`coverage` gives each its class and marks it `unable_to_kill`), so they stay `ok`; `spec.baseline_findings` names each finding with what to do about it.

What only a run shows (a timeout, a final configuration kink does not compare, an exclusion a run's own lists give) is `coverage`' class, not `check`'s: `check` runs no program.

It prints one JSON document:

```json
{"schema": "kink-flow-check", "k_rust_revision": "...", "profile": "no-z3",
 "spec": {"outcome": "admitted", "stage": null, "reason": null, "detail": null,
          "files": [{"name": "calc.k", "sha256": "..."}], "exclusion": null,
          "short_circuit": null, "baseline_findings": null},
 "programs": [{"id": "add", "outcome": "ok", "stage": null, "reason": null, "detail": null}],
 "data": {"assume_joined": [], "has_data": true, "incomplete": null, "findings": []},
 "result": {"slots": ["exit-stop", "whole-term"], "compared": ["k"], "not_compared": [],
            "unobservable": []},
 "mutation_list": null, "mutations": null, "coverage": null}
```

A program's `outcome` is `ok`; `refused`, with the stage, reason and detail of the refusal; `rejected` or `accepted`, for a program whose entry states that it must be rejected before it runs: rejected at that stage (the refusal's stage, reason and detail) or admitted (null), each with its `expectation`, `holds` or `does-not-hold`, `detail` saying why and `difference` null; or `excluded`: admitted, but every run of it on the baseline is excluded, with stage `definition` (the definition exclusion) or `initial-state` (its initial configuration's), the exclusion's name as `reason` (`implementation-chosen-hook`, `equals-condition`, `load-stack-stop` at stage `definition`; `implementation-chosen-hook` or `short-circuit-reading` at stage `initial-state`) and why as `detail`.

`spec.exclusion` is the definition exclusion, null when there is none (or the specification is refused): `{exclusion, detail, causes}`.
`detail` says what makes it hold, naming each sentence with its position (`file:start_line:start_column-end_line:end_column`, the file as the load named it; a builtin's is `krust-builtin://...`), at most eight causes; `causes` lists every one.
`spec.short_circuit` names the rules the short-circuit analysis flags, null when it flags none: `{detail, causes}`, the places where a run can read the definedness of an operand a short-circuiting backend may skip; they make no program `excluded` and `check` does not fail on them.
Each cause is one rule's chain `{rule, effect, part, links}`:
`effect` is `applicability` (whether the rule applies can differ between a backend that evaluates every operand and one that skips an operand a short-circuit operator does not need) or `result` (its result can be undefined in k-rust's reading where a skipping backend gives a value);
`part` is where in the rule the first link sits (`{part: "condition", leaf}` or `{part: "right-side"}`);
and `links` go from the rule to the operator, each `{link: "function", function, dependence, equation, part}`, a function applied there with the equation (and the part of it) through which it depends on the reading (`dependence` `valued` or `undefined`),
or `{link: "operator", operator, position, operand, term, term_symbol}`, the short-circuit operator, the position of the operand a backend may skip, the operand, and the application in it that may be undefined.
A sentence is `{name, module, label, id, source, location, authors}` (`id` its compiled `UNIQUE_ID`, `module` its KORE module), where `authors` lists the baseline sentences it was compiled from, each named as `coverage` names a rule (`{module, index, label, file, start_line, end_line}`), and is empty for a sentence a compiler pass generated; a symbol `{id, module, label, hook, source, location}` (`id` its KORE name), and a term (`leaf`, `operand`, `term`) is printed as kill evidence prints a value (`{text, rendering, truncated}`, below under "Kill evidence").
For `implementation-chosen-hook` a cause is `{sentence, symbol, hook}`, for `equals-condition` `{sentence}`; a `load-stack-stop` has none (`detail` gives the count).
`coverage` and `run` print the definition exclusion with the same formatter (kink-flow `exclusion`), `coverage` the flagged rules too, and `fuzz` the exclusion's `detail`.

`data` is the baseline's full critical-pair check under `[spec] assume_joined`, as the run, `coverage` and `query` documents print it (`{assume_joined, has_data, incomplete, findings}`, below under `run`); null when the specification is refused.
`spec.baseline_findings` is null when the baseline has data (or the specification is refused), else `{detail, findings, incomplete}`:
`findings` lists each finding no name assumes, `{name, verdict, description, next}`, with `next` saying what to do about it by its verdict;
`incomplete` is null, or `{detail, next}` when the check did not read the whole definition;
and `detail` says both in one text, naming at most eight findings.
A name assumes a finding away, so naming one is right only where the definition is right and the checker could not show it:
for an `undecided` finding, review it: name it in `[spec] assume_joined` if it does not hold of the definition (the pair joins; for an equation, it agrees with its hook or applies as written; for a precondition, it is met), or else fix the definition;
a `genuine` finding is a pair a ground input of which has two normal forms, so fix the definition (its name is refused, `decided`: the premise would be known to be false);
a `decided` finding, or one with no name, cannot be named, so fix the definition;
and no name can assume what the check did not read, so an incomplete check is a limit of k-rust's checker to report.

A program whose initial configuration applies a reading-dependent function is `excluded` at stage `initial-state` only when its depth-0 run lists a reading that counts against it; before, every such program was, and on a definition the analysis flags none was.

A flow that declares a metric with `source = "definition"` ("Metrics") has `definition_metrics`, one entry per such projection in the order declared, `{projection, count, direction, max_regression, cases, counts}`.
`cases` holds each case of the projection's domain, `{case, snapshot, verdict, reason, detail, status, metric}`: its value is read from the case's current result record without running it, as an expectation is, and judged against the baseline a user accepted (`snapshot`, `snapshots/<projection>/<case id>.json`, `{metric, value}`, which `accept` writes).
Each row is the row `compare` gives a metric view, with its `status`:

- `improved`, `regressed`, `stayed`: the value against the baseline in the projection's direction, `metric` `{value, baseline, change, exceeded}` (`change` the value less the baseline, `exceeded` whether a regression is beyond `max_regression`, null without one); a regression beyond it is status 1, every other 0.
- `pending`: no baseline is accepted (status 3); `metric` has the value, and a null `baseline` and `change`.
- `not-compared` `snapshot-unreadable` (status 2): the baseline file cannot be read, or is not `{metric, value}` of this count.
- `not-compared` `value-undecided` (status 3): the record decides no count (`detail` says why), as `compare` gives a view whose baseline has no end or several paths.
- `not-compared` `no-record`: the case has no current record (status 3: `compare` would run the baseline, `check` runs nothing; run `coverage` or `accept`), or it is refused (status 2, as `compare` refuses it); `rejected-before-run` (status 0): its entry states that it is rejected before it runs, so it has no run to count.

`counts` counts the cases per verdict (`not_compared` for `not-compared`) and the regressions beyond `max_regression` (`exceeded`).
As in `compare`, where only a view of a projection with `max_regression` may be `required`, only the rows of a projection with `max_regression` decide the status: `check`'s status is joined with theirs (2 over 1 over 3 over 0); a projection without it is reported only.
Each case's expectation and the coverage warnings are read from result records, whose classes and coverage the baseline runs decided by asking the solver, and a record is read only under a key that names the Z3 build ("The cache directory"), so under Z3 what `check` says is a function of the build as much as of the profile.
The document every verb prints for a manifest that does not decode is built from the check document's header, so it names the build too.

Exit status ("Exit status"), joined with the statuses of the rows of each definition-sourced metric with `max_regression` (above): 0 when every program is `ok` (so the specification is admitted), `spec.baseline_findings` is null and, with `--mutations`, the list decodes and no mutation is refused (warnings do not count);
1 when a program is `excluded` or the baseline has no data (`spec.baseline_findings`), and nothing is refused;
2 when the manifest, the specification, a program, the mutation list or a mutation is refused, which `run` would refuse too, when another flow the command line names is refused, or on a usage error (message on stderr); a check of several flows exits 2 when one of theirs would, else with the highest of their statuses.

### Plain symbols

A plain symbol is one no attribute gives a value: it carries none of `constructor`, `sortInjection`, `function`, `functional`, `macro` and `alias` (`total` without `function`, `anywhere` and `injective` state no fact of it).
It denotes a relation: an application has exactly one value only where a written sentence of the definition states so, form F1, `\exists{R}(V:S, \equals{S, R}(V:S, f(X1, ..., Xn)))`.
Where no sentence states it, an application may have no value or several, and a step that treats it as one value is not justified by the definition: `f(a) ==Int f(a)` is not valid when `f(a)` has two values.
Some places in k-rust still treat every plain application as one value, so a run over a definition with such a symbol can take an unjustified step mid-run that its end does not show.
Until k-rust's ticket `krust-plain-one-value-assumptions` removes them, kink draws no verdict from such a definition (kink-native `plain::plain_without_one_value`, the one predicate every refusal below uses):

- the specification is refused at stage `inputs`, reason `plain-one-value`, the first stage that holds the loaded definition every run executes on; the detail names each such symbol by its KORE name, the ticket and the expiry. kink-corpus's admission refuses a corpus definition the same way, and a kink-campaign call over such a baseline is refused (`BaselineInvalid`, detail `plain-one-value: ...`);
- a claim-free mutant that declares such a symbol (a KORE edit that drops `function` and keeps `total`, say) is `not-admitted` with reason `plain-one-value`, before kink's consistency gate reads its equations: outside the score, never killed or survived, as an `inconsistent-mutant` is. Its row carries the reason only; the symbols are not named in the row.

A plain symbol whose one value a written sentence states is admitted (KRS's `.kore` texts state it of their constants), and so is every constructor and function: their one-value reading is the attribute's, not the reading at issue.
An equation head kompile emits, an `anywhere` head included, is declared `function{}()` and is not plain, and kompile refuses `total` on a production without `function`; no K source is known to give a plain symbol, so in practice the class comes from hand-written KORE.
The refusal goes when `krust-plain-one-value-assumptions` lands and k-rust confirms its plain closed-world audit; after that, symbols whose reading is decided are compared under it, and those under an unrecorded reading (kk:t464 `total` alone, kk:t493 `injective` alone) get universal answers only until their registry rows land.

### Other flows on the corpus root

`check FLOW.toml OTHER.toml...` names other flows on the corpus root by their manifests, so a shell glob names them (`kink-flow check layers/*/FLOW.toml`).
A flow names its corpus root by a path relative to its own directory, which may climb above it, so a flow in any directory can name the root, under any file name, and no search of a directory finds every flow that reads it ("The corpus root").
The command line states the flows instead, and what `check` says from them is a statement about the flows given.

Each K flow named is checked as `check FLOW.toml` checks it, once (a flow named twice, by paths that resolve to one file, is one flow), and the other paths are its other flows.
A KRS flow (`[spec] krs`), which only `krs kink` binds, is an other flow of each flow checked and is not checked itself, unless every flow named is a KRS flow, when each is checked and refused, naming `krs kink`.
One flow gives its check document; several give `{schema, flows}`, each of `flows` a flow's check document with its `flow`, the path as given.
`--mutations` and `--cache` name one flow's list and cache, so with several flows they are a usage error: each is checked against its own cache.
A flow named twice is a check of that flow whose other flow is itself, which states the flows on the root as that one flow.

Each other flow is decoded as `FLOW.toml` is and not built for the flow checked: its specification is not loaded, so the check of a K flow reads a KRS flow's definition name and cases.
`check` reads its definition name ("Expectations": a K flow's `[spec] main_module`, a KRS flow's facet) and the ids of the cases of case documents it reads.
An other flow that does not decode, or whose cases are read from another directory than the checked flow's corpus root (the two compared with links resolved), is refused, and `check` exits 2.

A case scopes an expectation to a definition (`expect_for`, "Expectations"), and a flow checks it exactly where the flow has that definition and reads the case.
So when no flow given has the definition and reads the case, no flow given checks the expectation, and the case's row gives the warning `unread-scope`.
The definition of the flow checked is never warned about, since that flow reads the case.
The warning decides no exit status, as an expectation decides none in `check`, and its detail says that a flow not given may still read the expectation.
No warning is given while another flow is refused, since the flows on the root are then not known, nor when the command line names one flow once.

The document of each flow checked gains:

- `with`: one entry per other flow, in order, `{flow, outcome, definition, detail}`: `flow` the path as the command line gives it, `outcome` `ok` with the flow's `definition`, or `refused` with why in `detail`.
- On a case's row, `warnings`: `{reason, definition, detail, next}`, `reason` `unread-scope`, `definition` the definition the case scopes the expectation to, and `next` what to do (correct a misspelt name, or name the flow of that definition that reads the case beside this one).

Both are absent when the command line names one flow once, and `warnings` is absent from a row without one.
`krs kink check` names one flow; several flows under `krs` are a later change.

### Checking mutations

`check FLOW.toml --mutations MUTATIONS` resolves every mutation of the list against the current specification, exactly as `run` resolves it, and runs no program: no mutant is compiled and nothing is written.
It is the compile step of an author's loop: run it after every edit of the list or of the specification, before `run`.
`MUTATIONS` is a `MUTATIONS.toml` or a mutations directory (`MUTATIONS.toml` below).
The check compiles no mutant, so `ok` means that the mutation resolves, not that `run` will judge it:
a mutant that kink does not compile (a replacement with an unbound variable, say), whose equations may have no model (`inconsistent-mutant`, a pair shown to differ, or `consistency-open`, a pair the check could not decide), or that declares a plain symbol no written sentence states to have one value (`plain-one-value`) is found only by `run`, which gives it the status `not-admitted` and exits 2 (3 for `consistency-open`).

The command is library code in two steps, so that a front end can add findings of its own between them and print the document `kink-flow check` prints:
`kink_flow::cli::check_corpus_mutations` admits the specification and the programs, reads the cached coverage and checks every mutation, returning all of it as data (each mutation's resolution and findings: `kink_flow::check::MutationCheck`);
`kink_flow::cli::check_mutations_document` renders the document and decides the exit status.
A finding a front end adds with `refusal: true` refuses its mutation as a resolution failure does.
A resolved mutation gives each edit as it was applied (`ResolvedMutation::edits`: the edit's byte range in the file's K view, its replacement, and where the replacement lies in the edited view), beside each edited rule's before and after, which merge the edits of one rule.

The document is the check document above, with:

- `mutation_list`: `{outcome: "ok" | "refused", detail}`; a list that does not decode is refused with the key at fault, and `mutations` is then null.
- `mutations`: one row per mutation, in list order, `{id, misunderstanding, outcome, digest, rules, refusals, warnings}`, then the rows each generated grammar set expands into, each with `generated` and no warning ("A generated grammar set"), or the set's one refused row.
- `grammar_sets`, only where the list names a generated grammar set: per set `{id, grammar, modules, forms, refusal}`, `modules` the syntax module's import closure, `forms` per form of the set `{form, effect, rows, rejected}` (the ids of its rows, and each generated variant that is no mutant, `{site, variant, reason}`), `refusal` the set's `{reason, detail, next}` or null (a refused set lists no form only on an id collision; a KRS flow's lists none, since nothing is generated).
  `outcome` is `ok`, `refused`, or `error` for a resolution the host refused (`host-stack-refused`, which is not the mutation's fault).
  `rules` are the edited rules, as in the run document: `{module, index, file, label, start_line, end_line, edits, before, after}` (null when the mutation does not resolve); an edited grammar declaration has `kind: "grammar"` besides, `module` and `index` name the item its edits address, `label` the production's name (or null) and the lines and texts are the declaration's ("Grammar edits").
  Each refusal and warning is `{reason, edit, rule, detail, next}`: `edit` the index of the edit at fault (or null), `rule` the baseline sentence `{module, index}` it is about (or null), and `next` one sentence saying what to do.
- `coverage`: `{decides, without_record, incomplete, detail}`, what the cached results (`coverage`, read from `--cache DIR` or `.kink-flow/`, never written) say about which rules the corpus uses: `decides` is true when every program that runs has a current result record and every comparable program's coverage is complete; `without_record` and `incomplete` name the programs that keep it false. A program whose entry states that it is rejected before it runs ("Programs rejected before they run") runs nothing, met or unmet, so it has no record and witnesses no rule: it is never in `without_record`, and a flow that holds one can decide.
A program whose result is never cached (a timeout, an error, an `unknown` the host caused) has no record, so it keeps `decides` false however often `coverage` runs: which programs are comparable is then a fact of the host's run, not of the cached results, and `detail` names the remedy (`budget.baseline_max_work` makes a run that does not finish a cached `unknown`).

A refusal is a reason of the table below (`MUTATIONS.toml`) with its next step: a stale anchor (`unknown-label`, `find-not-found`, `line-outside-rules`, `source-changed`), overlapping edits (`overlapping-edits`), a sentence that is neither a rule nor a grammar declaration (`non-rule-sentence`), an edit that changes nothing (`no-change`), and the others.
A refused mutation is one `run` reports as `invalid-mutation`.

Warnings refuse nothing:

| Warning | Meaning |
| --- | --- |
| `line-anchor` | The edit addresses its rule by `line`. A line moves whenever anything above it changes; the edit then fails, or lands on whichever rule holds that line and the text. `next` names the rule's label to address it by, when it has one (for a grammar declaration, `production = NAME` when the line lies in one production). |
| `text-anchor` | The edit addresses its rule by its `find` text alone. After an edit of the specification the text can occur once in another rule, and the edit then lands there. `next` as for `line-anchor`. |
| `unmatched-rule` | (This and the coverage, stop and observe warnings below are about rules, so a grammar declaration gets none.) No comparable program matched this rule (k-rust `matched`: began to decide a matched instance of it) in the cached results, so no program of the corpus exercises it. `run` reads which programs witness an edit from the compiled mutant (step 3), and `check` compiles none, so this is the coverage of the edited rule, not `run`'s witness rule. It is given per edited rule: a mutation that edits several rules may still be killed by a program that matches another of them, and an edit (such as a widened left-hand side, or a claim it withdraws) can make a program that never used the rule use the mutant's. Given only when `coverage.decides`. |
| `unapplied-rule` | Some comparable program matched this rule but none applied it (k-rust `applied`: built a candidate of it, defined or rolled back) in the cached results, so every program that matches it refutes its `requires`. An edit of only its right-hand side or `ensures` keeps its left-hand side, condition and attributes, so every program's run of the mutant refutes the edited rule where its baseline run refuted the rule: no program of the corpus can kill such an edit except through a claim the edit withdraws, or through another rule the mutation edits. The warning is about the rule, not the edit: an edit of the `requires` can still be killed by the programs that match it. Given only when `coverage.decides`. |
| `stop-hides-edit` | `[stop]` stops before this rule, and some program's run ends before the rule's step: without `when`, some program's count is 1; under `when`, the coverage decides and no comparable program fired the rule (each arrival at it was the event that ended its path). An edit of only its right-hand side or `ensures` then changes no end of that program ("Where a run ends"). The warning is about the rule, since `check` compiles no mutant to tell which part an edit changes: an edit of its left-hand side, `requires` or attributes moves the stops, and a program with a count above 1, or under `when` an arrival where the condition fails, takes the rule's step. The run document repeats it on a survivor (`stop_hides_edit`). |
| `stop-rule-deleted` | The mutation deletes a rule `[stop]` names. A K label names one rule, so no rule of the mutant has the label, the stop states no observation of the mutant, and `run` reports it `not-admitted` (`stop-unresolved`) rather than judging it. Given in place of `stop-hides-edit` for that rule. |
| `no-coverage-signal` | k-rust's coverage cannot record the rule (a macro, alias, `smt-lemma` or non-executable rule, as in `coverage`), so no program can be shown to match it. |

`kink-flow --version` prints `kink-flow VERSION (k-rust REVISION)`, where `REVISION` is k-rust's build identity (`k_rust::build_identity`: its version and a digest of its sources, such as `0.8.0+src.<hex>`), the value every document's `k_rust_revision` names (GUIDE-USABILITY 5, KINK-R4: within each document's version, since the field's shape did not change; before, every document but `fuzz`'s named the version alone), and exits 0.
`kink-flow --help` (or `-h`) prints the usage line, the loop, the mutation format and the exit statuses on stdout, and exits 0;
after a verb, anywhere among its operands and options (`kink-flow run --help`), it prints the verb's help instead: its usage line, what it asks, and each of its options with what it does (`kink_flow::cli::verb_help`, which a front end such as `krs kink` prints for its own verbs).

## Coverage predicates

A program's coverage is k-rust's run coverage of its baseline run, and each predicate over it has one name in every kink-flow document, flag and output, the name k-rust and `krs run --coverage` give it.
Each predicate implies the one above it.

| Predicate | A program's run of a rule or equation | Named in |
| --- | --- | --- |
| `matched` | began to decide its condition for an instance whose left-hand side matched, whatever the verdict, or applied it (k-rust `matched`) | a `coverage` rule item's `matched_by` and status `matched`, the result record's `coverage.sentences`, `check`'s `unmatched-rule`, `fuzz --matched` |
| `applied` | built a candidate of it, defined or rolled back because its result was undefined, or found the step undefined; for an equation, an instance gave a result (k-rust `applied`) | the result record's `coverage.applied_sentences`, `check`'s `unapplied-rule`, `run`'s witness rule (step 3) |
| `committed` | took a step by the rewrite rule on some path: the step's successor was committed, its own normalization having shown it defined (k-rust `committed`) | `krs run --coverage`; in kink-flow only inside `fired` |
| `fired` | for a rewrite rule, `committed`; for an equation, `applied` | a `coverage` rule item's `fired_by` and status `fired`, which covers the rule, the result record's `coverage.fired_sentences`, `fuzz --fired` |

`fired` is kink-flow's own predicate: a rewrite rule fires when a path takes its step, and an equation, which no path takes as a step, fires when it gives a result.
A rule is covered when it fires, not when it matches: a rule whose left-hand side matched and whose condition never held never built its right-hand side on a path, so no program can tell a change of its result apart.
The programs whose coverage witnesses a mutant's compiled edit (`run` step 3: applied for an edit confined to a rule's right-hand side or `ensures`, matched for any other site-local edit, every program otherwise; a definedness claim kink withdraws adds none through coverage) are a mutation row's `witnesses`.
The result record names the matched sentences `coverage.sentences`: it is a cache record, read only by kink-flow, and renaming its keys would miss every result cache without changing what any record means.

## `kink-flow coverage FLOW.toml [--tier 1|2] [--depth N] [--verify] [--lock FILE [--locked]] [--cache DIR] [--output json|text|verdicts]`

Asks what the corpus covers of the obligations the specification states.
An obligation is an item derived from the definition alone, before any program runs, so each family's universe is a function of the definition, and the document states its size.
An obligation is covered when the baseline run of some comparable program shows the family's predicate.
Only comparable programs count: a program that cannot be compared can kill nothing, so it tests nothing, and an item that only such programs touch lists them as `touched_only_by`, its target then being to make one of them comparable.
Nor does a program whose run ends, on any path, at an end the flow declares incomplete ("Incomplete ends"; its row's `incomplete`): there the definition gives the program no value yet, so no value tests what the run went through, and its run's coverage merges its paths, so no part of it can be counted apart. Such a program is open, not coverage: it covers no item of any family and kills no flip (the kill search of the flips family leaves it out of the programs it tries, the bound of polls staying the corpus's); an item it alone touches lists it in `touched_only_by`, its target saying that it ends at an incomplete end; `summary.incomplete` counts such programs (absent where none does) and `--output text` names each. Nor does such a program kill in `run` ("Tickets and kills"): its baseline is no reference, so its every pair is unknown; `check --mutations`' coverage still reads it, since it says where a mutant's edit is reached, not what a run is compared with.
Each family's coverage is set arithmetic over the programs' result records, so a command runs only the programs whose record is not current, and adding a program runs that program alone.
The command replaces `results`, whose program rows and rule rows it holds: two documents listing rule statuses would be two answers to one question.
`kink-flow results` is a usage error that names `coverage`.

`--tier 2`, the default, asks for both tiers: the families read from the baseline runs, and tier 2's one family, condition flips, whose mutants the kill search runs.
`--tier 1` asks for the first alone, and runs no mutant.
The flips come from a front end that derives them from the definition's source and judges each (`FrontEnd::derived`, "Front ends"); kink-flow's own command line reads K alone, so it derives none, and its flips family says so.
A document states only the tiers it computed: `settings.tiers` is `[1, 2]` where the flips ran, else `[1]`.
`--depth N` computes depth N in place of `[coverage] depth`, to explore another depth without editing the manifest; `settings.depth` is the depth computed.
`--lock FILE` and `--locked` keep the `[coverage]` section of the corpus record, the coverage lock ("The corpus record").
`--output text` prints a summary for a reader: the covered, waived and open counts; where some program has an expectation, one line of the programs whose expectation holds, does not hold, is waived (where one is) and is inconclusive, and of those that state none their flow checks (`expectations: 2 holds, 1 does-not-hold, 0 inconclusive; 1 program states none`; every program that states one has its `expectation`, so none is stated and unchecked as a mutation can be in `run`; a corpus with no expectation prints no such line); one line per family with covered / obligations and the measure, the programs that count for nothing with their causes, each waived item with its reason, each lapsed and each failed waiver, and one line per open target with its position, its pattern and its fuzz job; its wording may change with no coverage changing, so it is no lock.
`--output verdicts` is the lock format ("Verdicts").

### Programs and the result cache

Each program runs on the baseline as its own zero-mutant campaign (kink-campaign's runner),
with two oracles: the exit stop (no exit-code cell) and the final configuration without the cells left out (`whole-term` or `cells`, above under "Which cells are compared").
The document's `result` names the slots and the cells compared, and, where the slot is `cells`, a comparable program's final configurations (its baseline row's `cells` side) and `ends` are the projected ends.
A program's class is

| Class | Meaning | What to do |
| --- | --- | --- |
| `comparable` | The run ended and its final configuration is a value kink compares. | Nothing: this program can kill mutants. |
| `comparable-prefix` | Under `[observe]`, `budget.max_depth` or `budget.baseline_max_work` cut the run before it ended, and every other path of it is complete: it has no end, and its observation channels are compared up to their horizons ("What a run observes"). | Nothing: this program can kill mutants by its channels; raising the bound observes more of a channel whose opening is `bound`, and of no other. A prefix program none of whose channels kept an element is `unknown` (`observed-nothing`). |
| `timeout` | The run did not end within `budget.time_ms`; `cause` gives what k-rust returned when the bound fired (see below). A timeout depends on the host's load, so it is never cached: every command runs the program again. | Make the program terminate, raise `time_ms`, or set `budget.baseline_max_work` (states) or `budget.baseline_max_polls` (polls, the work inside a step included) to bound the run by work, which gives a cached `unknown` instead. |
| `unknown` | The run ended without a comparable value (for example a collection holding a `Float`, `budget.max_depth`, `budget.baseline_max_work` or `budget.baseline_max_polls` reached, an undecided step), or the run is excluded (`cause` then names the exclusion, such as `contradicted-claim`); `cause` says which. | Write a program whose final configuration kink can compare; for a `contradicted-claim` exclusion fix the claim the row's `specification_diagnostics` names, not the program; for a `short-circuit-reading` exclusion write a program whose run does not read the operand the row's `short_circuit_readings` names (or make that operand defined in the specification). |
| `refused` | The program was not read, parsed or assembled; `cause` is the refusal. | Fix the program. |
| `rejected` | The program's entry states that it must be rejected before it runs, and admission rejected it at that stage ("Programs rejected before they run"); `cause` is the refusal. It has no run, and every command but `compare` skips it; `compare` reads it as a program the definition rejects. | Nothing. |
| `accepted` | The program's entry states that it must be rejected before it runs, and admission admitted it; `cause` says what admission admitted, and the row's `expectation` is `does-not-hold`. It has no run, and every command skips it (`compare` asks no implementation about it). | Fix the specification's grammar or decoder, or the statement. |
| `error` | The run or the runner failed. | Report it. |

Only comparable programs can kill a mutant; the others are reported and never count as covering an obligation.

The cache is `.kink-flow/` next to `FLOW.toml` (or `--cache DIR`); deleting it is always safe.
One JSON record per program, `results/<execution digest>/<program digest>.json`, holds its key
(result schema version `kink-flow/result/v30`, the evaluation identity `evaluation` ("The cache directory"), kink's semantics identity `kink`, the execution digest `execution: {kind, digest}`, the program digest, the budget, with `[stop]` the program's `stop`, its rules, its count and, under `[stop] when`, the condition's identity `when`, and, where a front end gives the syntax family's selection, `syntax`, its authored sorts and template binders), class and cause,
the writer's specification digest `spec_digest` (outside the key: it only tells a reader that a record was written under other bytes),
the baseline row exactly as the campaign report encodes it with the digest of its `run` part
(`run_sha256`, comparable programs only), whose whole-term (or `cells`) side holds the final configurations as KORE text (an undefined step's pre-step configuration is one of them since v29, kink R1-UNDEF-REVERT, classified as any end is; from v7 to v28, under kink27 R1-UNDEF, it was none), each end once: since v12 a comparable record does not repeat them in `final_configuration`, which holds the final state of each leaf of an `unknown` program's diagnostic run (`results::record_final_configuration` reads either), since v33, where the projections compare fewer cells than are observable, `observable_ends`, the run's ends with only `unobservable` cells left out, which declared ends are read on ("Declared ends"; `results::record_observable_configuration`), the rule
coverage (each sentence `{module, index, label}`: documents render file and lines from the current load), `wall_ms`, the wall time of the program's live baseline run (outside the key and
the run digest; it orders the kill search, see `run`), and, since v5 (re-pin adoption A-1),
`specification_diagnostics`, the baseline run's contradicted-claim records (see `run`), and
`smt_unknowns`, its count of undecided solver answers (both outside the key and the run digest),
and, since v9 (CF-16), for a comparable program, `ends`: each final configuration's `{head, class}`, in the order of the final configurations (outside the key and the run digest),
and, since v11 (CF-03), `short_circuit_readings`: for a run excluded as `short-circuit-reading`, each entry of its list of short-circuit readings that counts against it, `{operator, outcome, head, operand, written, open_atom, rule, observed_in}` (the operator whose operand after the deciding one the run read, `undefined` or `undecided`, the operand's head symbol and one instance of it as KORE text (for an operand written otherwise, its simplified result), the operand as the application wrote it where k-rust names one that differs (the right operand of `andBool`, `orBool` or `impliesBool`) and the subject of the definedness atom left open that made an `undecided` reading, each as `operand` is or null where k-rust names none, the rewrite rule whose work read it `{id, label, source, location}` or null for work of no rule, and `run` or `load`), the step that excluded the run, which the row's `cause` also names; empty for every other run (outside the key and the run digest).
Since v23 the record's coverage holds `windows`, the rule windows the baseline run took, each a list of `{module, index}` in step order, null for a run that asked for none, whose windows of length 1 are its fired rules.
Since v24 it holds `depth`, the depth the run asked for, the longest rule window and syntax path it collected (1 for a run that asked for neither), which every depth-dependent family reads, and `bindings.paths`, the syntax paths of length up to that depth its fired instances touched, per sentence `{module, index, label, paths: [{symbols, positions}]}` (`positions` 0-based), null for a run of depth 1.
A record of a comparable (or `comparable-prefix`) program some path of whose baseline run takes an undefined step also holds `undefined_steps: true`, and so does the program's row; both are absent where no path takes one (outside the key and the run digest, a function of the key; `--verify` compares it). It is a fact of the run: the step's pre-step configuration is one of the ends, and no acceptance reads the flag (since v29; under kink27 R1-UNDEF the configuration was no end and acceptance rested on the flag).
Since v25 its `guards` hold, at each function application, the entries of every equation of the deciding priority group whose left-hand side matches, also those the run did not try ("Guard outcomes"); a v24 record holds the tried entries only.
A record collected at depth `D` answers a command of any depth up to `D`, for the rule windows and the syntax paths alike; a command of a greater depth runs the program again and replaces its record with one at its own depth ("Rule windows", "Syntax paths").
An end's `head` is its computation head, the first item of its computation cell (or the cell's content when that is no sequence of items), printed as one line of K text (`{text, rendering, truncated}`, below under "Kill evidence"); null when the end has no computation cell.
The computation cell is the first cell, from the top, whose production has the `maincell` attribute: k-rust gives it to a cell named `k`, and a configuration may declare it on a cell of another name (`<code maincell="">`).
Its `class` is the class the exit-stop slot projects it to, `normal` for every end under the flow's classifier.

#### Declared ends

A definition may declare ends (krs: `#[k::end(finished)]`, `#[k::end(refused)]`; a K flow: `[[end]]`, below): each a Bool function of the configuration, true exactly on the end, and for a refused end a function giving its reason.
The front end gives each end's class: a front end that reads the definition at its own level by its renderer (`EndRenderer::declared_ends`), kink-flow's own front end by evaluating the K functions a K flow's `[[end]]` names (below); kink's judgement computes none, and the definition's own end functions are the only source of a class.
A declared end is a statement about a state at which no rule applies, so only such an end has a class: without `[stop]` every end, and with it every end whose `halt` is `own`; an end reached at a stop is not known to be one, and has none.
In a definition that declares ends, each such entry of a program row's `ends` adds:

| Key | Meaning |
| --- | --- |
| `declared` | `finished`, `refused`, `none` (no declared end holds: a gap), `undecided` (an evaluation stopped or ended short of `true` or `false`, or the class depends on a cell the slot leaves out), `overlap` (ends of both classes hold), or `several-ends` (a K flow: several refused ends hold, each its own refusal; the class is `refused`) |
| `declared_by` | the item of the declared end that holds (krs: `crate::machine::halt`; a K flow: the K label of its function), for `finished` (the first, where several hold) and `refused` |
| `declared_ends` | for `several-ends`, each refusal, in the order written, as a refused end's members: `{declared_by, reason, reason_text, incomplete}`, and `facts` where its end declares some (a K flow); its `reason` is the document as a refused end's is under a K flow, and null under krs (whose entries hold their reason's K text alone) |
| `reason`, `reason_text` | a refused end's reason, as the front end writes it: `reason` a document at the reason's declared type, `reason_text` its K text (krs: both; a K flow: the document where the reason's value is a string, a domain value of a sort hooked `STRING.String` whatever its name, whose document is that string, decoded from the term, and null for any other value, below); both null where the end has no reason function, which states no reason (not a reason of empty text) |
| `incomplete` | for `refused`, `true` where the flow declares the end `incomplete` (a K flow's `[[end]]`, below): the run states that the definition gives the program no value yet, and `reason` is the ticket of the work that would give it one, so the end is no rejection of the program; `false` for any other refused end, and always under krs, which declares no incomplete end |
| `declared_detail` | why it is `undecided`, `overlap` or `several-ends` |
| `facts` | a K flow: the facts of the end `declared_by` names, for `finished` and `refused`, where its `[[end]]` declares some: each fact's name and the document of its value there (below); absent otherwise |

The krs front end evaluates each end's function with `krs run`'s default budget of polls on the end's observable cells: the ends leave out only `unobservable` cells (and a collection cell whose key holds one), never a cell merely because no projection compares it, so what the projections compare changes no end's class, reason or facts. Each left-out cell's `\top` is a variable of its sort, so a class decided there holds whatever the cell holds, and one that depends on it is `undecided`.
The class is computed again by every command, from the ends the result record holds (its `observable_ends` where the projections compare fewer cells than are observable, "The cache directory"): it is in no record, digest or key.

**A K flow's declared ends: `[[end]]`.** A K definition can define its end functions in K, so a K flow names them in `FLOW.toml`, and kink-flow's own front end evaluates them at each end, as the krs front end evaluates its own:

```toml
[[end]]
class = "finished"     # or "refused"
function = "done"      # the K label of a Bool function of the configuration, true exactly on the end
                       #   syntax Bool ::= done(TCell) [function, total, symbol(done)]

[[end]]
class = "refused"
function = "failed"
reason = "why"         # optional, a refused end only: the K label of a function of the configuration giving its reason

[[end]]
class = "refused"
function = "unsupported"
reason = "ticket"      # required beside `incomplete`: its value is the ticket of the work that would give the program a value
incomplete = true      # optional, a refused end only, default false: a run that ends here states that the
                       #   definition gives the program no value yet (`unsupported`)
facts = { kind = "answerKind", count = "answerFinalCount" }
                       # optional, an end of either class: named functions of the configuration whose
                       #   values are reported where the end holds
```

Any number of each, in the order written: the order decides which end `declared_by` names where several `finished` ends hold, and the order of a `several-ends` end's `declared_ends`.
An end's class is a property of the state where no rule applies, so each function takes the configuration and nothing else, as the definition's own sentences name it: its top cells, one parameter per top cell in the order the configuration declares them (one `TCell` for a configuration wrapped in `<T>`, the usual case); the generated counter compilation adds beside them is no part of it, since no sentence names it and every end kink-flow reads has its content erased.
A function is named by its K label, so give it one with `symbol(..)` (else its label is the generated one, `done(_)_ENDS_Bool_TCell`).
Decoding refuses a class that is neither word, a `reason` or `incomplete = true` on a `finished` end, an unknown key, and two entries of one function (an end is the set of states its function holds at, so they would be one end).

*Facts.* `facts` names functions of the configuration whose values a reader wants reported where the end holds (what kind of answer the end is, a count, a point), each by a free name, a lower-case letter or `_` then lower-case letters, digits and `_`; decoding refuses any other name, and a label that is no non-empty string.
Admission resolves each as it resolves a `reason` (`end[i].facts.NAME`, the same refusals), and each is evaluated where its end holds exactly as a reason is.
An end summary writes them as `facts`, `{NAME: document}`, for the end `declared_by` names (`finished` or `refused`), and for each refusal of `several-ends` in its `declared_ends` entry. A fact's document is its value's element where the value is a domain value of a sort the definition hooks (by hook, under any name): a string (`STRING.String`) is the JSON string, decoded from the term as `reason` is; an integer (`INT.Int`) is a JSON integer where its magnitude is at most 2^53 - 1, which every JSON reader reads exactly, and otherwise the JSON string of its decimal digits, so that no reader rounds it; a Boolean (`BOOL.Bool`) is a JSON Boolean. Any other value is `{"text": K text}`.
A fact that does not evaluate where its end holds is reported as `{"undecided": <why>}` and leaves the end's class as it is. A fact reaches no verdict: neither its value nor its failure to evaluate decides a class, an acceptance, a comparison, a lock row or a finding. That is the difference from a reason, whose failure to evaluate makes the class `undecided`: a refusal compares by its reason, so the class needs it, while a fact is only reported beside the end.
Facts are in no digest, key or context: like the class, they are computed again by every command from the ends a record holds, never stored, and evaluating a function at an end changes no run; the reason's and the end function's labels are in none either. An equation only fact functions reach is `declared-end` in `coverage`, as one only reasons reach.

*Incomplete ends.* `incomplete = true` says that a run ending there states that the definition gives the program no value yet, and its reason names the ticket of the work that would give one (kore.k's `unsupported(T)`).
It is a fact about the end, stated once on it, and every reader reads it alike; it changes no run, so it is in no digest or key, and where it is false it is left out, so a flow that leaves it out keeps its bytes:

- a view on which a side ends at an incomplete end compares nothing: `agree-incomplete` where both sides do, whatever their tickets, and `incomplete` where one does and the other answers ("Verdicts"), status 0, never `different`;
- an implementation silent there is silent whatever the definition's side: where the definition's acceptance of the program is not decided (the class of an end of its run is `undecided`, its run is cut before it ends, or it has no end), the answer still gives no value, so no difference can follow whatever the definition gives, and the view is `incomplete` naming the implementation, its `detail` saying that whether the definition gives a value is not decided and why. The definition is named silent only where it rejects the program at incomplete ends alone, which is decided acceptance, as a check reads both;
- where the definition is the silent side of such a gap and the answer states `picks` ("The protocol"), the answer's value rests on values the definition names none of: the row carries `registry: [{row, pick}, ...]`, sorted, and its `detail` adds one clause per pick, `the definition names no value; the answer picks <pick> (<row>)`; the verdict and the status are unchanged. A gap applies only where every end of the definition's run is incomplete, so an answer against a run that also ends elsewhere stays compared, `equal` or `different`;
- a check's subject that ends at one (the specification at that end, an implementation whose `rejected` answer's `refused.end` names it) gives no value of the check's projection, stands beside the classes (`incomplete`) and splits nothing ("Checks between subjects");
- a program whose run ends at one, on any path, covers nothing in `coverage` and kills no flip there ("Coverage predicates");
- a ticket answer is never a kill in `run`, and the same ticket on both sides agrees (a8's ruling, 2026-12-01; "Tickets and kills", below), but where the program owes a value (a8's ruling Q30, 2026-12-09; "Owed values", below).

*Tickets and kills.* A kill shows that the mutant's semantics is wrong; a ticket is the definition saying it has no value yet, so a difference against a ticket pins a placeholder, never a meaning.
So every `killed` row is either a value against the baseline's value, a value against the program's stated end where the baseline is a ticket, or a ticket against the baseline's value on a program that owes that value ("Owed values").
One mechanism enforces it for both sides of every program of O: kink-campaign's ticket rule (`Campaign::tickets`, a `TicketJudge` kink-flow gives every mutant call). After a pair's ends are judged across the two definitions, each side's own ends (those no path reached at a stop) are classed by the baseline definition's declared-end functions, each projected by the second slot, the one observer a baseline's `incomplete` is read by.
Where both sides end in the same ticket, the pair is compared as any pair: a slot that agrees stands, and one that distinguishes is `Unknown`, the mutant's evidence naming the cause (`same-ticket`). The same ticket is the same declared end read with the same ticket, as that one observer reads both sides (kink-campaign `Ticket::same`); an end whose reason names no ticket is the same ticket as no other end. The observer reads a side's first ticket, an end of several refusals by its first, and a ticket's text as printed, so it can call two answers one ticket where they differ in what it leaves out; the slots compare the ends themselves, so such a pair does not agree.
Otherwise (a ticket against a value, either way, or two tickets) a side at a ticket has its slot sides `Unknown`, for that pair only, the mutant's evidence records the cause (`ticket`, naming the end and its ticket), no slot of the pair distinguishes (end slots, one-sidedly, the observation and determinacy slots), and every slot that agreed is `Unknown` too. First-kill, tier 1, `--full`'s matrix, `--verify`, the run's own projection, and the `accepts` and cells projections (which read the ends record, whose `across` names the ticket) follow from the slots. An `accepts` or cells projection compares a pair at the same ticket (the ends record's `across` has `same_ticket: true`, beside each side's own cause, which the ticket does not hide) by what it observes, as any pair: an agreement stands, and a kill is `unknown` (`projected::at_same_ticket`). So an `accepts` projection, which observes whether each side accepts and not the refusal's parts, agrees where both sides end at one ticket, the ticket's end a refusal on each side. Open: a count or flow projection that reads a channel of the mutant's request on its own (kink-campaign `Outcome`, past the run's first difference) reads no ticket yet. Tier 1's context names the flow's incomplete ends (`incomplete_ends`), so a `killed` record decided before the rule does not decide.

- *The baseline ends at a ticket* (its row has `incomplete`): the baseline is no reference, and a difference from it kills nothing. The program stays in O, never dropped: for a mutant whose run of it ends elsewhere (a value, or another ticket) it is unknown, and a mutant whose only differences are on such programs is `unknown`, its reason naming the ticket, not `survived`; for a mutant whose run of it ends at the same ticket with the same ends, it agrees, and one that differs beside the same ticket is unknown. This holds where the case states no end, and where it states the ticket the run reaches (the expectation is met, and the stated end is itself a ticket).
- *The exception: the case states a value.* Where the program's case states a value (`[expect]`), the baseline at a ticket misses it, and the flow waives the expectation with a `[[waiver]]` whose `reaches` states the ticket, the program kills by value: this is "A waived program's kill", unchanged, with the ruling as the reference the baseline cannot be. A mutant whose value contradicts the stated end is killed; one whose value meets it answers where the definition does not, a candidate fix (`waiver_fixes`), never a kill. A case whose stated value the baseline misses with no waiver stays a finding about the specification and kills nothing, as any refuted program.
- *The mutant ends at a ticket:* the mutant is incomplete on that program, not wrong, so the program never kills it, whatever the baseline says: on a program of O its pair is `Unknown` by the ticket rule, under every projection. On a waived program, which the ticket rule leaves to the waived phase (its reference is the stated value, not the baseline's slot), a difference whose mutant ends hold an end at a ticket (read by the same observer, and under `[stop]` only the ends no path reached at a stop) is undecided, listed in `waiver_undecided`, and neither a kill nor a candidate fix.

- *The mutant ends at a ticket where a value is owed* (a8's ruling Q30, 2026-12-09): the one exception to the bullet above. Inside the boundary of the values the definition owes, a program whose argued end is a value owes that value, so a ticket there is no placeholder but a value the mutant fails to give, and the program kills it ("Owed values", below). It applies only where the flow names the program in its `[owed]` list and the baseline itself gives the argued value; everywhere else a mutant's ticket is still never a kill.

*Owed values.* `[owed] programs = "OWED.toml"` names a list, a path relative to the manifest's directory that stays inside it, of the programs that owe a value:

```toml
# OWED.toml
source = "kompileBoundary slice 3 (k-rust-kore kore::boundary, main a4318cc16f); argued ends of kind finals"
programs = ["native/controls/c1250-kdt764val-t764-rest-pair/kore-k.toml"]
```

The list is precomputed: which programs are inside the boundary, which program's run is the one the boundary owes a value of (a default run, say, not one under a stated reading) and which recorded end is a value are facts of the definition and its corpus that kink does not compute, so kink reads them from the list's producer rather than computing them again on every run.
`source`, a nonblank string, names the producer (the boundary checker and its revision); `programs` lists program ids of this flow, each once.
Decoding refuses a list that names a program the flow does not have (stale, or another flow's), names one twice, has a blank `source` or another key, or cannot be read, naming `owed.programs`.
A program the list leaves out owes nothing: an Outside program, where a ticket is an accepted answer, and an Unjudged one, which owes nothing until judged, are left out, and a mutant's ticket there stays unknown.

A listed program owes a value in a run only where kink sees the list's premise hold of the baseline (`results::owes`): it counts (a comparable record, its expectation neither unmet nor waived), its case states an expectation the flow checks that its baseline meets (`holds`; a lapsed waiver's included), so the argued end is what the baseline reaches, no end of its run is incomplete, and every end of its run with a declared class is `finished`.
A listed program that fails the premise owes nothing, and the run document names it with why (`owed.not_owing`).
A waived program is one: its baseline misses the argued value (it reaches the waiver's ticket or another value), so a mutant that does not give the value either is told apart from the specification by nothing. A waiver whose `reaches` names a ticket therefore changes nothing: the program kills by value against the stated end, a mutant at a ticket there stays undecided (`waiver_undecided`), as above.

On a program that owes a value, kink-campaign's ticket rule (`Ticket::owed`, set by kink-flow's ticket judge from the runner's set of owing programs) leaves a pair whose mutant ends at a ticket and whose baseline ends at none as it is: its slots compare the two ends as any pair's, a slot that distinguishes kills, and the mutant's evidence records the cause `CrossCause::OwedTicket`, after the judgement's own causes. A one-sided terminal at a ticket is still dropped: a run its work budget cut gives no answer, owed or not. The baseline at a ticket, two tickets and the same ticket are judged as before, owed or not. Every path that follows the slots follows: first-kill, tier 1, `--full`'s matrix, `--verify`, and the `accepts` and cells projections, which compare the pair as any pair (the ends record's `across` has `owed_ticket: true`).

Such a kill is reported apart from a kill by value, so that it can be counted (the in-boundary `unsupported` answers a mutant produces):
- the killing program's executed entry has `owed`, `{end, ticket}` (the ticket as the evidence names it), live and cached alike (the outcome record keeps it, as `owed`, a member of the record and its digest only where present);
- a `killed` row with such an entry has `owed`, `{killer, programs}`: whether the row's killer is such a program, so that the row would not be `killed` without the rule, and each such program in the entries' order;
- the run document has `owed`, `{programs, source, sha256, listed, owing, not_owing: [{program, why}], kills: {count, by_killer, rows: [{id, killer, programs}]}}`, absent where the flow declares no `[owed]`.
Under first-kill a row's entries end at its first kill, so a kill by value before an owed one hides it; the count over every cell is `run --full`'s.

The programs that owe a value are an input of every outcome: the tier-1 context names them (`owed: {programs, sha256}`, the count and the digest of the sorted ids), and with it the mutant ends store's, so a record decided under another set, or before `[owed]`, decides nothing. A flow without `[owed]` keeps its context's bytes, digest and records. The list's bytes are not in the context, only the set it gives in this run; a change of the set misses every record of the flow, which is coarser than one program's record would need.

*Programs judged by their ruling.* `[ruled] programs = "RULED.toml"` names a list of the same form as `[owed]`'s (`source` and `programs`, decoded and refused alike, naming `ruled.programs`) of the programs a mutant kills only where its ends do not meet the program's ruling, never by a difference from the baseline's value alone.
A kill is a proved difference from the baseline because, on a program whose ruling states one end, the baseline meeting it makes every other end wrong.
Where a ruling accepts several ends that are each as right as the others (each allowed by every obligation the definition has on that program), a mutant end that differs from the baseline's and still meets the ruling shows nothing the ruling requires: the two definitions give two acceptable answers, and only an end the ruling refutes is a defect the program detects.
Which rulings are of that kind, rather than merely loose about a value, is the list producer's judgement, a fact of the corpus kink does not compute; krs's native kore.k flow lists its P3_BESIDE documents, a `nomodel` end beside its P3 record, where every answer that claims nothing about model existence is vacuously sound as far as its claims quantify over models, and no value is owed; the document holds the answers' arguments to what is claimed apart from the models (a ticket that is a row, an open set of undecided points), so it accepts exactly the sound answers.
Decoding refuses a program that `[owed]`'s list names too: an owed value is one value.
A ruling that accepts a ticket beside a value is of that kind too (KILLDOC, 2026-12-10): on a program where the definition owes no value (krs's native flow lists the programs outside its boundary whose document states a value-bearing end: `finals`, `undetermined` or `unwritable`, each a claim about the end that a mutant's value can contradict), the document accepts the end it states, `unsupported(_)` and an `open` answer whose ids the registry leaves undecided (none while every point is decided), and refutes every other value and open set. Listed, such a program kills where the document refutes the mutant's answer, also where the baseline answers the ticket, which kills nothing otherwise ("Tickets and kills"): a mutant that turns the baseline's ticket into a wrong value is killed, one that gives the stated value or a ticket the document accepts is beside, and one at a ticket the document refutes is killed too: the document names the tickets it accepts, so a ticket it refutes is a wrong answer by the document (the rule that a ticket answer is never a kill is about a difference from a baseline, where a ticket carries no value to compare, not about an answer a document excludes). On such a program whose baseline gives the value, a different value is still killed, by the document instead of by the difference, and a mutant's `unsupported`, or an `open` the document accepts, is beside, as the boundary accepts it. A case that states only the ticket is not of that kind: it states no value, a mutant's value meets nothing it says, and its list leaves it out.
An entry of either list (`[owed]`, `[ruled]`) is the program's id or a table `{ program = ID, why = WHY }`, where `why` is the producer's nonblank reason for listing it (krs's native flow tags `p3` and `ticket-value`), so that its counts can be told apart; kink reads nothing from `why`, which enters the list's digest with the rest of its bytes.

A listed program is judged by its ruling in a run where kink sees the list's premise hold of its baseline (`results::rules`): it counts, and its expectation `holds`.
Such a program is outside O, beside the waived programs at their `reaches`, in `FLOW.toml`'s order, and the waived phase judges it with the same decision ("A waived program's kill", `search::waived`): a proved difference whose mutant ends the ruling refutes kills (first-kill and `--full` alike, `killed_by` listing it), one whose mutant ends meet the ruling kills nothing and is listed on the row (`ruled_beside`) and in the run document (`ruled.beside`), and one the ruling's check cannot judge (the mutant's ends incomplete, say) is listed on the row (`ruled_undecided`), an unknown cell of the kill matrix and of `prune`'s reading.
A mutant at a ticket is judged by the ruling like any answer, since the ruling states which tickets it accepts: one it accepts is beside, one it refutes kills.
One cell kills whatever the document says (a8's ruling, 2026-12-11, DEEPREVIEW Q3): under `[run] determinacy`, a mutant whose run reads a host-chosen open value where the baseline reads none distinguishes on the determinacy slot ("Determinacy kills"), and on a listed program that is a kill as on any other, since the answer then depends on the host and not on the input, a defect of the run that no document's acceptance of answers excuses; its end slots, which have no side, are not read.
Every cell of a listed program is one of three: killed where the document refutes the mutant's answer, beside where it accepts it, and undecided otherwise, that is where the mutant's run gave no answer (a slot `unknown`, `timeout` or `error` and no slot distinguishing, or a failed run) or gave one the document neither accepts nor refutes. An undecided cell is listed in `ruled_undecided` and folds into the row as an undecided cell of a program of O does (a difference the document cannot judge as `unknown` in each slot that distinguished), so where nothing kills the row is `unknown` (or `timeout`, `error`; under a selection `undecided-on-selection`), never `survived`; under a listed projection, a cell whose verdict there is `unknown`, or whose difference the document cannot judge under the projection's view (a `trace` projection, an acceptance, a count), likewise keeps the projection `unknown` (reason `ruled-undecided`) where nothing kills under it.
The program still counts: `coverage` keeps it in its obligations and its flips' O, and its baseline polls stay in the floor of polls, so no mutant's bound of polls moves with the list.
A listed program that fails the premise is judged as any program of its kind, and the run document names it with why (`ruled.not_ruled`).
The set is an input of every outcome of `run`: the tier-1 context names it (`ruled: {programs, sha256}`), since the ticket rule leaves a ruled program's pairs to the waived phase, so a record decided under another set decides nothing; `coverage`'s context does not, since its O holds them. A flow without `[ruled]` keeps its context, rows and documents.
The paths that judge without the waived programs ("A waived program's kill", "Not yet converted") judge without the ruled ones too: on them a ruled program kills nothing.

Decoding refuses an `incomplete` that is no boolean, and `incomplete = true` without a `reason` (`end[i].reason`): without a reason function no run could name its ticket.
A program row whose run ends at an incomplete end has `incomplete`, `{end, ticket}`: the first such end, by its function's K label, and its reason as `reason` writes it, the document where it has one (a string's, decoded) and else its K text (null where it states none).
A view row's `incomplete` names each silent side's ticket in the same form: the definition's from its ends' summaries, each distinct ticket once (a document and its K text are one ticket), and an implementation's from its answer's `refused.reason`, read as a term of the end's reason sort and written as the string where it is one; a ticket is reported and never compared, so its form moves no verdict and no lock row, whose canonical refusal keeps the reason's K text.
A reason that is a domain value with no character but white space (`""`) names no ticket, and a summary states none for it.
Admission resolves each label against the compiled definition and refuses, stage `ends`: a label that names no symbol (`unknown-function`), one that names no function or a function with sort parameters (`not-a-function`), a function of another number of parameters than the configuration has top cells (`arity`), a parameter not of its top cell's sort (`parameter-sort`), and an end's function that does not return `Bool` (`result-sort`); and `[[end]]` in a flow a front end binds (`front-end-declares-ends`: krs declares its ends in Rust, which its front end reads, so a second declaration of one definition's ends would be a second answer to one question).
At an end each function is applied to the end's top cells and evaluated with the definition's own equations, on the proof route (no implementation-chosen value: a class is a consequence of the definition), within 30 000 000 polls of the backend's interruption point each, `krs run`'s default budget, which only work that does not end spends.
Simplification preserves a term's meaning, so a function that ends at `true` or `false` has that value at the end; any other outcome (a residual, a condition left, a spent budget, a term the definition does not hold, such as a mutant's symbol) leaves it undecided.
The evaluation reads the registry of KCore's open parameters as the run that reached the end does (kink `trust.md`, "What every verdict holds under"): it is made taking no reading first, so a value found there holds under every reading; where that ends short of a value by the definition's own outcome (a residual or a condition left; never a spent budget or the host, which no reading lifts), k-rust has withheld the steps that rest on a reading (a set of a hookless sort's tokens is two elements only under kk:t440's `distinct-elements`, a `functional`-alone symbol's one value rests on kk:t397's `functional-axiom`), and the function is evaluated again in k-rust's default mode, its value counting only where every reading it and the definition's load took is decided; that evaluation has a budget of 30 000 000 polls of its own. The class answers only under decided readings but lists none: an end's `readings` are its leaves' alone.
One that needs a reading no registry choice takes (an undecided parameter's, or krust's own pick at a row decided `rest`), or meets a point that takes none, stays undecided, its `declared_detail` saying so.
The class follows: `undecided` where some function's value is undecided, whatever the others answer (the undecided one may be of the other class or the first in order); else `overlap` where ends of both classes hold; else `none` where none holds; else `finished` where `finished` ends hold, naming the first (which of them holds decides no verdict: an accepted end is compared by its cells, never by the end that accepts it); else `refused`.
A refusal's answer is its end and its reason, as an implementation's `refused` states both, so where one refused end holds its refusal is the end's, and where several hold (each a function of its own, since decoding gives a function one entry) they are several refusals, even where their reasons are one value: the definition gives several refusal answers at one configuration, and picking one by the order written would be a choice it does not make.
Such an end is `several-ends`, its refusals in `declared_ends`; its class is `refused`, so acceptance reads it as a rejection, and it is no `declared_end` finding of its own (the definition contradicts nothing there, it gives several answers of one class).
Each refusal is its end's own, so one at an `incomplete` end whose reason gives no ticket is `unticketed-end`, as where that end holds alone.
Compare reads it as it reads a run with several ends: an answer whose refusal is one of them is one answer against several (`not-compared`, `several-ends`), one that is none of them is `different`; a `[[check]]` sets the specification beside the classes (`several-ends`).
An end whose refusals are all at `incomplete` ends is an incomplete end, and only such a one: the definition gives the program no value there, so a view compares nothing (`agree-incomplete` or `incomplete`), a check's specification is `incomplete`, and the program covers nothing; the row's `incomplete` names the first of its refusals.
A refused end's reason is its reason function's value there, decided where the evaluation ends at a term that no longer applies the function, and written as K text (`reason_text`); one that does not evaluate, of any refused end that holds, makes the class `undecided`, and a refused end with no `reason` states none, so its `reason_text` is null too.
Where that value is a string, a domain value of a sort the definition hooks `STRING.String` (the hook states the sort's domain, under any name; a sort with no hook holds tokens, not strings), its document at the reason's type is the string itself, which `reason` writes: the domain value's stored string, taken from the term, never read back from `reason_text` (`"reason": "KK-1"` beside `"reason_text": "\"KK-1\""`).
Any other value, a domain value of another domain, an injection of a string into a supersort, or a constructor's term, has no document a K flow writes, and its `reason` is null; a reader that needs it reads `reason_text` with a K reader.
The class reads neither: `reason` changes no verdict, and a view row's or a check's definition reason is `reason` where it is not null, else `reason_text`.
An end of an implementation's answer gets no facts: a K flow's answer states a refused end and its reason, never a configuration of the definition, so no fact function has anything to apply to; a mutant's ends are configurations, and `compare --explain`'s mutant summaries carry their facts as a program row's do.
The functions read the end's observable cells, as under krs: a cell no projection compares is kept, and each `unobservable` cell's `\top` is a fresh variable of its sort, so a class or reason that depends on an unobservable cell is `undecided`; one that depends on a cell no projection compares is decided, and an `accepts` view compares it (it compares the reason, never the cell).
Every reader of a class reads it as it reads krs's: program rows' `declared` and `declared_end` (and `coverage`'s exit status by them), `run`'s acceptance under an `accepts` projection and a grammar row's stated cases (a declared `finished` end makes an end off the stop of no class a rejection, `crate::compare::ends_acceptance_of`), `admit`'s candidates, and `coverage`'s `declared-end` status of an equation only the named functions reach.
A K flow without `[[end]]` reads no class, as before.

A row whose classes are a finding has `declared_end`, `{finding, detail}`: `undeclared-end` for an end of class `none` that the case does not expect (no expectation its flow checks, `expect` or its flow's `expect_for`, states `class = "none"`), `end-classes-overlap` for one of both classes, `end-undecided` for one whose class is not decided, `unticketed-end` for an end the flow declares incomplete whose reason gives no ticket (none, or a blank one: the silence names no work that would close it, so it is never accepted as one); where several ends are findings, the first of the most severe (overlap or unticketed, gap, undecided).
`coverage` and `run --baselines-only` exit by it, as by an expectation: 1, 2, 3 and 2 respectively ("Exit status"); `run` and `query` keep `undeclared-end` and `end-undecided` measured (since they ask about the mutations and patterns) while still exiting 2 on the `not_run` author errors (`end-classes-overlap` and `unticketed-end`), and `compare` reports it beside its views.
This answers a case as `krs cases` answers one that states no expectation; unlike `krs cases`, an expectation that states no class does not replace the finding, since it says nothing of whether the definition accounts for the end.

The class is evidence and a finding, never part of a compared observation.
The slots compare final configurations, which an edit of only a declared end's function does not change, so such a mutant cannot be killed by any program: its equations are no obligation (`declared-end`, "Families"), no flip is derived from them, and a mutation of one in a list survives whatever the corpus holds.
Putting the class into the exit-stop slot would need the classifier, a function of the term alone that every campaign call shares, to evaluate the mutant's own end functions with its backend at each leaf, which it cannot.
`evaluation` is the evaluation identity ("The cache directory"; `kink_build`, the executable's SHA-256, until 2026-11-30), so a record that other result-computing code wrote, or one without `evaluation`, is recomputed: the code that decides a result class mostly has no version constant, and only the identity tells that it changed.
When the executable cannot be read, no record is read or written, and each row says so (`cache_error`).

A record may be stored only under a key that names every input its value depends on, and only when the value is a function of those inputs on every host.
So only `comparable` and `unknown` records are written, and of `unknown` only one whose cause is not a host event.
A `timeout` depends on the host's load; an `error` can come from the host (a refused stack segment, a solver that could not be created), and kink cannot tell when; a run excluded for a stack stop, a load stack stop or an allowance refusal is excluded for a fact of the host; and an `unknown` whose live run the watchdog stopped, or that failed without naming an exclusion, took its class from a second run, as did one that second run excluded for a fact of the host.
None of these is written: the row says why (`not_cached`, for example `timeout: the watchdog stopped the run at time_ms = 500; a timeout depends on the host's load, so the next command runs this program again`), the command's exit status is unchanged (an `error` row still fails it), and a stored record of such a class, one another writer left or a hand edit, is never read.
An `unknown` whose live run failed but whose campaign named an exclusion of the definition or the program is written: that exclusion, which the second run reached without a host exclusion, decides its class, not the failure.
Under the Z3 profile every solver query a command asks is bounded by Z3 resource units (`budget.smt_resource_limit`): a run's, and kink's own outside a run (leaf feasibility, the observation decider), which judge the run.
Whether such a query is decided is a function of the query, the units and the Z3 build, which the key names (below), never of the host's load or of what the backend asked before (k-rust's `docs/compatibility.md`, "Execute", clock-free solver mode), so a class is a function of its key and the result cache is on, as it is without Z3.
A record counts the undecided answers, k-rust's in the run (`smt_unknowns`) and kink's in its judgement of the run (`decider_smt_unknowns`), and every program row carries both.
They are reported, never an exclusion: an undecided answer can make a leaf or a comparison unknown, never a kill, and a stored class is the class the same run gets again; a nonzero count says where a larger `budget.smt_resource_limit` could decide more.
The cache is off under Z3 only where the key cannot name the solver: a Z3 build that cannot be named (below), and solver queries bounded by the clock, whose answers depend on the host's load (kink's own commands never build such a backend; a library caller may).
The document says whether the cache is on (`result_cache: {enabled, reason}`).

The execution digest (kind `kink-flow/execution/v1`, `digest::execution_digest`) is the digest of the loaded definition without positions: each module's header (name, imports, attributes) and each sentence, in definition order, by its position-free fingerprint (kink-patch's, which tier 1's mutation identity uses) with the two origin facts kink's judgement reads (whether it is located, and its source when that is builtin); with the k-rust revision, the solver profile, the main module, the syntax module the loader resolved, the names, in the K spelling, of the findings `[spec] assume_joined` assumes (a name holds no position, so a line inserted above the named equations leaves the execution digest as it was), and the cells the projections compare when they narrow the record (`result_cells`).
So a comment, a blank line, a rustdoc comment KRS emits as a K comment, or any other layout edit keeps every record, and editing a rule, an attribute, the order of two rules or an `unobservable` declaration misses.
A definition with a sentence that has no fingerprint (a context alias) falls back to the specification digest (kind `kink-flow/spec/v1`), which only costs misses.
The specification digest covers the k-rust revision, the solver profile, how the
specification is loaded and every source file the load reads, every byte; it names the specification in every document (`spec.digest`, beside `spec.execution_digest`) and keys the memos.
The program digest covers the
program's bytes (when it has a program, whichever variable the front end binds them to and however), start sort, variables and typed inputs, never its id.
A typed input enters by what it denotes: the variable's K name and the SHA-256 of the KAST JSON of
the term the decoder gave (`{name, kast_sha256}`), so editing a value in a file an input reads reruns
the program and reformatting the file does not; a program with no typed inputs has the digest it
had before typed inputs existed.
A declared default the case takes enters by its value (`defaults`, `{name, kore_sha256}`), since the execution digest, the loaded K definition's, does not see a default.
The budget in the key is the bounds a stored class depends on, `{max_depth, max_simplification_iterations, max_breadth}`, and `baseline_max_work` and `baseline_max_polls` each when it is set (a key without them is the key it was before they existed): each stops a run deterministically.
Under the Z3 profile it also names the solver, `smt: {resource_limit, retries, z3: {version, library_sha256}}`: whether a query is decided within `budget.smt_resource_limit` depends on the Z3 build that counts the units, and two builds of one Z3 version can count them differently, so the key names the build by the digest of the library file its code comes from (the shared library of a dynamic link, the archive a static link took), not only by its version. When that file cannot be named (a shared library replaced or deleted since it was mapped, a static link whose archive the build could not name), every such build would share one key, so the caches are neither read nor written.
`time_ms` is not in it: a run the watchdog stopped is never stored, and a run it did not stop is the uncancelled request, whose result does not depend on the bound, so raising `time_ms` to get past timeouts keeps every record.
A record is used only when its key is
the current key, so editing a program reruns that program, and editing the meaning of the specification,
a bound in the key or kink's result schema reruns everything. So does a kink build with another semantics
identity (packet CACHE-ID): the identity (kink-campaign `identity`) names every kink algorithm a
program's class can depend on (the definition exclusions, the execution request, ...), and a
record written by a build before CACHE-ID has no `kink` in its key, so it is recomputed.

Within one command each program's baseline runs at most once: every campaign call of the command
(the zero-mutant campaigns here, the kill search's calls in `run`) goes through one in-memory
baseline session (kink-campaign `BaselineSession`), which reuses a baseline run this command made
live for a later request with the same program, oracles, module and budget. Nothing of it is
written to disk, so every command runs the baselines it needs live again; the document's
`baseline_runs: {live, reused, diagnostic}` counts them (outside every digest and key).

When the zero-mutant campaign refuses a baseline, the class and the cause come from this command's
live run of it if that run stopped on time: the class is `timeout` and the cause continues with the
run's leaf census. k-rust answers a cancelled run with an error and returns no leaves (re-pin L1-1,
`cancelled_result: error`), so the census reads `the run did not finish within time_ms = 500; when
the bound fired k-rust returned no leaves, so neither the paths nor the depth reached are known`; a
census with leaves, depths and applied rules is given for runs that ended otherwise (a depth bound,
a work bound, an undecided end). The cause ends with `a timeout depends on the host's load and is not cached: the next command runs this program again`, and, without `budget.baseline_max_work` and `budget.baseline_max_polls`, `set [budget] baseline_max_work to bound the run by work instead`.
Likewise when the live run reached `budget.baseline_max_work` or `budget.baseline_max_polls` and the campaign named no exclusion: the class is `unknown` and the cause is `the run reached baseline_max_work = N; ` (a `work-bound` leaf) or `the run reached its bound of polls, baseline_max_polls = N; ` (a `poll-bound` leaf) with the run's leaf census; a poll-bound stop is no host event, and the result is cached as a work-bound one is. No second run is
made in either case. For any other refusal (an `unknown` or `error` run) one diagnostic run of the initial state, the campaign's request (the same budget, `baseline_max_work` and `baseline_max_polls`),
supplies the class, the cause, the final states and the coverage (`diagnostic` counts them). When
the campaign named the exclusion of the baseline run, the cause says that exclusion and why it
holds, never a guess from the shape of the leaves (an excluded run's leaves can all be values); for
`contradicted-claim` it points at the row's `specification_diagnostics` and says to fix the claim,
not the program (re-pin adoption A-1b). An exclusion that holds for every run of the program, the
definition exclusion or its initial configuration's, is said as `check` says it (its program
`detail`), and the document's `spec.exclusion` is the definition exclusion with its causes, as in
the check document (null when there is none; added to version 4 without a new version, since it is
additive). When no exclusion is named and every path ended, the cause
names why a final configuration is not a value kink compares (fz26 KINK-CAUSE-SUBTERM): in the first
leaf whose state's term has no terminal value, the first node, in pre-order, that fails its own test
with its children ignored (a head that is not a free constructor, an overload application k-rust does
not judge data, a domain value without a trusted codec, a collection node, ...), its cells and
collection entries (`<T>/<store>/Map entry 1 value`), the test, and its KORE cut after 160
characters; for an overload application, also the first node inside it that fails its own test.
Naming the first subterm without a value would always name the root. The judgement is kink-native's
`ObservationDecider::first_non_value`, from the walk the runner's terminal value takes, with the
decider built as the runner builds the baseline's (collection trust, the baseline's data facts). It
judges the baseline alone: whether an end is data under a mutant's definition is decided for each
pair by the runner, never in this cause. Only the campaign admitting a baseline makes a program
`comparable`.

`--verify` reruns every program that has a current record and compares: a different class,
a different `run_sha256`, or a record whose `run_sha256` is not the digest of its own baseline
row is a mismatch. Mismatches are listed (program, record path, detail) and records are never
rewritten by `--verify`; delete a mismatching record (or the cache) to recompute it.

### Families

Every family shares one scope, a function of the definition, the front end's marks and the manifest's `[[coverage.invariant]]` tables, read before any program runs.
A sentence is no obligation of any family when it is, in this order, a simplification, `symbolic` or ceil equation (`out-of-scope`), a rule none of whose compiled ids a run's coverage can name (`no-coverage-signal`), an equation of a function only claims apply (`claim-helper`), an equation of a function only the manifest's invariants reach (`invariant`), or an equation of a function only the definition's declared ends reach (`declared-end`).
A declared end's function is applied by the front end to a run's last state to read its class ("Declared ends", below), never by a step of a run, and the slots compare final configurations, not classes: an edit of such an equation changes no end any slot compares, so no program can tell it apart.
The front end names those functions (`FlowManifest::with_end_functions`), and the reach is the one invariant-only functions use (below), seeded with them.
The rules family gives such a sentence that status; the requirements, syntax, field-value and syntax paths families read the rules statuses, so they count none of its conditions, touches or paths; the rule windows family's may-follow graph has no node for it; and a front end's flip that changes only such sentences is listed under the flips family's `not_generated`, never resolved, run or counted, while a flip that also changes a sentence in the scope is that sentence's obligation.

A claim helper is outside the scope whatever the programs did.
No initializer, program production or sentence a run can take applies it, so a run reaches it only through an input that applies it, and an edit of it changes no step of any run that does not.
The claims it serves are what tell its equations apart, and a proof of the claims checks that; no case of the corpus can close an obligation on it.
An item that became an obligation because a typed input applied it would make the universe depend on the corpus: a case that applies a helper would raise the measure without testing any run of the definition, and a corpus would not be done until it did.

An invariant-only function is outside the scope for the same reason.
An invariant ("Waived obligations") is read off a run's states by the waived items' checks, after the run and outside it, never applied by a step: no run of the semantics applies its function, nor a function only it applies, except through an input that applies one, so their equations are no behaviour a program exercises, and an edit of them changes no step of any other run.
The reach is that of the compiled equations, the relation kink's consistency gate reads (kink-native `consistency::EquationReach`): evaluating an application of a symbol can apply every symbol its equations and its `simplification` and ceil lemmas apply, in their sides and conditions, transitively, both ways within an `overload` family, and whatever an equation indexed at no symbol or a predicate lemma applies.
A run of a result record can evaluate everything that reach gives from: every rewrite rule of the compiled definition (heating, cooling and stream rules included), `initGeneratedTopCell` and the `configuration` sentences, every labelled production of the syntax module programs are parsed in and of the modules it imports, every symbol the rules of such a production's macro apply (`macro`, `macro-rec`, `alias`, `alias-rec`, transitively through the macros those rules apply: a macro is expanded before the run and has no equations, so the reach of its label gives nothing, while every program that writes it applies what its expansion applies), and the front end's functions of an observer, `[stop] when` and the `[observe]` views, components, filters and log elements, as the front end names them (taking these in keeps more sentences obligations, since an observer is not the definition being run; a front end that cannot name them leaves no sentence invariant-only).
A function is invariant-only when the reach from the resolved invariants' functions gives it and the reach from those does not, and a sentence is `invariant` when every compiled id it authored is an equation or lemma of such a function, with its `reason`.
A function the semantics also applies stays an obligation: `inRom` in `rule outsideRom((K |-> _) _, E) => false requires inRom(E, K)` is an obligation wherever a rule's condition applies `inRom` too.
Its guard states no requirement, and a front end's flip that changes only its sentences is `not_generated` with reason `invariant`.
A `[[mutation]]` an author writes on such a sentence runs as written, as one on a claim helper does: it is the author's question, which coverage does not count, and it survives wherever no program's input applies the function.
Removing an invariant table (with the entries that name it) makes its functions' equations obligations again, which a coverage lock shows as obligations opening.

**Rules.** Every authored rewrite rule and function equation (`owise`, `anywhere` and the authored equations of an overloaded function included), in sentence order, each an item `{id, module, index, label, file, start_line, end_line, status, obligation, covered, matched_by, fired_by, touched_only_by, uncounted, rewrite, guard?, reason?}`.
Its status is named for the predicate it tests:

| Status | Obligation | Meaning |
| --- | --- | --- |
| `fired` | yes, covered | some comparable program fired it |
| `matched` | yes, open | some comparable program matched it and none fired it: its left-hand side matched and its condition was entered, but its right-hand side was never built on a path |
| `unmatched` | yes, open | no comparable program matched it |
| `out-of-scope` | no | a simplification, `symbolic` or ceil equation: it states a fact of the definition's functions, which the definition means the same without, so no step computes it and no program needs to run it |
| `claim-helper` | no | an equation of a function only claims apply (below) |
| `invariant` | no | an equation of a function only the manifest's `[[coverage.invariant]]` functions reach (above) |
| `declared-end` | no | an equation of a function only the definition's declared ends reach (above); `counts.declared_end`, present where there is one |
| `no-coverage-signal` | no | none of its compiled ids can appear in a run's coverage: it compiles to no axiom, or it is a `non-executable`, macro, alias or `smt-lemma` rule; `reason` says which |

The statuses partition the rules with the precedence `out-of-scope`, `no-coverage-signal`, `claim-helper`, `invariant`, `declared-end`, `fired`, `matched`, `unmatched` (firing implies matching); the first five are the shared scope above.
A program matched a rule where its run began to decide the rule's condition for an instance whose left-hand side matched, or applied it (k-rust `matched`), or entered its condition ("Guard outcomes"): a function equation is matched wherever an application's arguments matched its left-hand side and its priority group decided the application, whether or not the run tried it there, which is a fact of the arguments and the equation and not of the order in which the backend tries a group's equations (of the complementary `f(A) = .. requires A <Int 32768` and `f(A) = .. requires A >=Int 32768`, a corpus that applies `f` below 32768 only matches both, in either order).
The measure is `fired / (fired + matched + unmatched)`; `counts` gives each status.
`uncounted` lists the programs that are not comparable and match or fire the rule; `touched_only_by`, on an open rule, those of them that would raise its status.
`rewrite` says whether the rule compiles to a rewrite rule, which a fuzz job can target.
A front end that reads a sentence's match at its own level gives `krs.status`, which takes the place of `status`.

A claim helper is an equation of a function that, within the definition, only claims apply.
Claims are proof obligations outside the executable definition, so a claim helper serves a proof, which checks it, and not the definition's runs.
No program text reaches it, but that does not set it apart: no program text reaches a function nothing applies either, and the K alone cannot tell the two apart.
Only a front end that sees the claims beside the definition names the claim helpers (`FlowManifest::with_claim_helpers`; the krs front end names the sentences its emission marks so, and a K corpus has none).
A function nothing applies stays `unmatched`: neither a run nor a claim accounts for it.
A claim helper is `claim-helper` whatever the programs did, with its `reason`, and no guard row: one a typed input applied lists the programs that matched and fired it (`matched_by`, `fired_by`) as information, and is still no obligation (above).

The family also has the heating rules the compile generates, each an item of `kind` `heating` (an authored rule's `kind` is `rule`) at the authored sentence it was generated from: a `strict` or `seqstrict` production has one per argument position its attribute names and per context alias it uses, and a `context` sentence has one.
A context says: evaluate the subterm at the hole before the construct around it.
The compile states it as two rewrite rules, heating, which moves the subterm to the front of the computation while it is not a result, and cooling, which plugs the result back.
The obligation is the heating rule: it fires exactly where a run put a term that is not a result at the position, the one situation the attribute governs, so a corpus whose runs never heat a position cannot tell the definition from one without that position's strictness.
Cooling follows from heating wherever the subterm's evaluation reaches a result, and where it does not, the step after it (the authored rule that reads the result) is open on its own, so the cooling rule is shown and not counted.
The item's status is its heating rule's: `fired` where some comparable program took the step, `matched` where some matched its left-hand side and its condition never held (the subterm was a result there, or, for `seqstrict`, a position before it was not yet one), `unmatched` where no comparable program brought the construct to the front of the computation.
An item is `{id, kind, module, index, label, file, start_line, end_line, status, obligation, covered, matched_by, fired_by, touched_only_by, uncounted, rewrite, pattern, heating, reason?}` with `heating` `{attribute, production, position, alias, heat: {axiom, label}, cool: {axiom, label, matched_by, fired_by, uncounted}}`: `attribute` `strict`, `seqstrict` or `context`, `production` the production's K label and `position` its 1-based argument position (both `null` for a `context`), `alias` the context alias sentence (`null` for the default one), `cool` `null` where no cooling rule pairs with it.
Its id is `rule:<production>:heat:<position>` (with `:<alias>` where it uses one), a front end's name of the production and the position where it gives them (`rule:crate::Arith::Add:heat:lhs`), and `rule:<context>:heat` for a context, the context named as a rule is.
The two rules of one context share their input sentences, and their labels differ only in the suffix (`-heat`, `-cool`); the label the compile gives a production's context, `MODULE.label` followed by the position, names the position, and a context without a label has one heating and one cooling rule, so its sentence alone pairs them.
Every heating rule of one production has the production as its sentence, so the sentences a record lists cannot say which position a run heated: a record keeps the heating and cooling rules its run matched and fired by compiled id (`coverage.strictness`, `{matched, fired}`).
`counts.heating` (`{obligations, fired}`) gives the heating items apart, and the text rendering's rules line says `heating N of M fired`.
A heating item does not count in the syntax family: its step touches its own production by construction, which the item already states; what the syntax family adds is whether the definition's rules took a step with the production.

**Requirements.** For each guarded rule of the rules family whose condition has an authored conjunct ("Guard outcomes"), each distinct pair of a node and a truth: the condition's root with each outcome (`held`, `refuted`) and each authored operand node with outcomes of its own (an atom, or an exclusive connective) with each truth (`true`, `false`), each an item `{id, rule, node, truth, text, file, line, status, covered, covered_by, undecided_by, touched_only_by, entered_by, reaching?, node_truth?}`.
A node's truth is covered when some comparable program reached the node with that truth, a node being reached, in written order, only where the operands before it decide nothing yet: in a conjunction where every operand before it is `true`, in a disjunction where every one before it is `false`, the right operand of an implication where the left one is `true`.
So the reached truths per node encode the short-circuit outcome classes of every connective, and one unit serves them all.
Where the root's outcome is reached exactly where a node is reached with a truth, the two are one obligation, listed once as the root's `held` or `refuted` with the node (`node`, and `node_truth` its truth) and the programs of both: a root that is itself an atom (its `held` is its `true`), a condition's last conjunct (the condition holds exactly where it is reached `true`), a condition's only conjunct (also for `refuted`), through a negation (with the other truth) and a disjunction's last operand or an implication's right one (for `refuted`).
For `A && B` the items are A's `true` and `false`, B's `false`, the root's `held` (B reached `true`) and `refuted` (A or B reached `false`): the outcome classes A `false`, B `false` and `held` are three of them, and the other two hold wherever those do.
A condition that is one atom `A` has two items, `held` (A `true`) and `refuted` (A `false`).
Undefined and undecided outcomes, the tests a front end inserted and a pattern's templates are shown apart and never counted; `undecided_by` beside an open item says that the gap may be the report's and not the corpus's (an untried entry the evaluation left open is undecided with cause `untried`, not covered).
A function equation's condition is reached at every application its left-hand side matches whose deciding priority group is its own, tried or not ("Guard outcomes"), so its requirements do not depend on the order in which the equations of a group are declared or tried: two complementary equations have the same covered and open requirements in either order.
`entered_by` lists the comparable programs that entered the condition, the rule's `matched_by` (a front end's `krs.matched_by` where the templates moved its match into the condition, which reads the guard's own nodes), so also one that applied the function by another equation of the group and never tried this one; a requirement's target names them as `programs`.
Two kinds of equation still depend on the trial order, because the backend makes no untried entry of them: an equation holding a literal whose element the definition leaves open (k-rust's implementation-chosen hook values), and an equation whose attempt failed in an earlier evaluation of the same application. Where the run did not try such an equation, it has no entry there, so it is neither matched nor its condition reached at that application.
`reaching` lists the truths of the author's earlier nodes that reach the node, which its target states.
The universe is a function of the definition: the nodes come from the definition's skeleton of each condition, so a guard no program entered has its requirements, all open.
A condition whose skeleton the definition cannot give (an atom the backend cannot encode as KORE) shows no node, whichever programs entered it, and its guard's `operands_reason` says why: its requirements are its root's alone.
The measure is covered / obligations.

**Unique-cause MC/DC (opt-in, per rule).** The outcome classes are the default level of the requirements; `[coverage] mcdc` adds a deeper one to the rules it names (`true` names every rule whose condition states requirements).
A selected rule gains one requirement per authored atom of its condition, an item `{id, rule, level: "mcdc", node, text, file, line, status, covered, covered_by, pair, needed, truncated_by, entered_by}` with id `requirement:<name>:<operand>:mcdc`, listed after the rule's outcome-class items and counted with them.
An atom is covered by a unique-cause pair: two valuation combinations the comparable programs' baseline runs recorded ("Guard outcomes", `guard.combinations`), one where the condition held and one where it was refuted, in which the atom has the two truths and every other atom has one decided truth, the tests a front end inserted and the conjuncts the compile added included; `pair` gives each side's `valuation` (each operand's `{node, text, truth}`), `outcome` and `programs`, and `covered_by` the programs of both.

- Why every other atom is fixed: on a pair, the condition differs from the condition with the atom replaced by either constant, so a corpus with the pair tells the condition from both conditions in which the atom decides nothing.
  A pair in which another atom changes too does not: for `A andThenBool B`, (true, true) held and (false, false) refuted cannot tell the condition from `B`, although A is reached `false`.
  Letting a masked atom differ, as the short-circuit reading would, gives the pairs the outcome classes already count; fixing it states what they cannot.
- A combination holds every atom's truth under the strict reading, also an atom the short-circuit reading did not reach, so the pairs are read from the records with no run; an `undecided` atom has no known truth and fixes nothing.
- An atom without a pair is `open`, and its target names the valuation needed (`needed`, each `{valuation, outcome, against}`): a recorded combination with the atom's truth negated, where the condition, evaluated on the definition's skeleton of it, takes the other outcome, against the combination it pairs with (`a case that enters MCDC.both with A:Bool false and B:Bool true, where its condition is false: against one's A:Bool true and B:Bool true, where it holds, A:Bool alone decides it`, the mcdc fixture's).
- An atom whose truth is a function of the others (`X >Int 0` beside `X >Int 10`, which implies it) has no possible pair; its target says so, and the obligation is waived ("Waived obligations"), as any other.
- Where a comparable program's record of the condition left a combination out (`truncated_by`: the record keeps the least combinations up to a bound, "Guard outcomes"), an atom without a pair is `undecided`: the pair may be among those left out.
  An undecided requirement is neither covered nor open (`counts.undecided`); it keeps its target, which says why, and counts in `summary.open`, since nothing has settled it.

Under a selection the requirements family has `mcdc` (`{rules, obligations, covered}`, `rules` the selected rule ids) and `counts.undecided`, and a selected rule's guard keeps its `combinations`; every other guard drops them, so without a selection the document is what it was.
A name that selects no rule whose condition states requirements (a misspelling, a rule the definition no longer has, an unconditional rule) is refused at stage `coverage`, reason `mcdc-stale`, before any mutant runs.
Selecting rule by rule is the author's judgement: a unique-cause pair per atom multiplies the obligations, and operands that coupling makes inseparable are common, so the level belongs where each operand deserves to be shown deciding.

**Syntax (depth 1).** Each production of an authored sort, an item `{kind: "production", id, module, index, file, start_line, sort, production, symbol, text, status, covered, reached_by, inspected_by, operand_of, built_by, uncounted, touched_only_by, inspecting, building, inspecting_rules, building_rules}`.
The authored sorts are the front end's where it gives them (`FlowManifest::with_syntax`), else every sort the specification's own sentences declare and no library sentence declares: a library sort's meaning is the library's, so a production an author adds to it is not counted.
A production is an obligation when it builds a term with a constructor of the compiled definition: a function's application is evaluated away, a token is a domain value, a bracket and a subsort are erased, a macro is expanded and a cell is the configuration's, so none of these is.
The universe is a function of the definition and the front end's selection.

A production is `reached` when a fired instance of a sentence of the rules universe (status `fired`, `matched` or `unmatched`), in some comparable program's baseline run, touched it:
- inspected: the production is at a non-variable position of the sentence's left-hand side (`inspected_by`);
- an operand: it is the head, through injections, of a value the instance bound to a variable of its left-hand side that the sentence reads elsewhere: in its right-hand side, `requires` or `ensures`, twice in its left-hand side, or under a concreteness attribute (`operand_of`);
- built: it is at a non-variable position of the right-hand side (`built_by`).

An axiom with several alternatives touched only what the alternative its instance took inspects and builds: k-rust loads one rule per disjunct of a left-hand side `A #Or B` (and per reading of a function equation's argument binders), all under one `UNIQUE_ID`, and a rewrite rule with a disjunctive right-hand side builds one successor per alternative, so the sentence's fired status cannot tell them apart, and the backend records the alternatives the fired instances took (the record's `coverage.bindings.alternatives`).

A production elsewhere in a state was carried, not touched, and stays `unreached`, and so does a value a sentence binds and never reads, such as the old value of a cell a rule overwrites (`<c> _ => v </c>`): the step is the same whatever it holds, so it carried the value to its end and dropped it. The initial state holds the whole program, so "anywhere in a reached state" would read every production of a branch no run took, and a value in a cell no rule reads, as reached; "at the head of `<k>`" would miss the values a step passes to a function or keeps in a cell, and would depend on how strictness presents a term.
Only the head of a bound value counts, so a continuation, which binds a sequence, never counts the rest of a program; the one over-claim left is a statement a sequencing rule takes as an operand and nothing runs afterwards, whose own rules stay unfired in the rules family.
Inspected and built are static per axiom alternative, read from the loaded axioms once (kink-native `syntax_facts`; a function equation's argument patterns are in its left-hand side) and joined with the record's fired sentences, and, for an axiom with several alternatives, with the alternatives its fired instances took; the operand heads are what the backend recorded at the fired instance (the record's `coverage.bindings`).
A production of a sentence whose syntax facts the backend's definition could not give is not counted: the family then has its `reason`, and null `obligations`, `covered`, `measure` and `counts`, as has its entry of `summary.per_family`.
`inspecting` and `building` list the sentences of the rules universe that inspect and build the production (`inspecting_rules` and `building_rules` by rule id), whichever programs ran: what an author makes fire to reach it.
The measure is reached / obligations; `counts` gives `reached`, `unreached`, and productions and field values apart (`productions`, `field_values`: `{obligations, covered}`).

Field values are a front end's: a value of a field of a `k::bits!` template is reached when some fired instance of the template's sentence bound its binder to a value with that field.
K has no notion of such a template, so kink-flow selects no binder and builds no field-value item.
A front end that has templates names their binders in its selection (`SyntaxSelection::binders`, `(axiom, variable, cap)`), every baseline run records the values they took, and the family lists them (`binders`: per binder `{axiom, variable, sentences, values: [{value, programs}], truncated_by, nonliteral_by, uncounted}`); the front end adds an item of kind `field-value` per field value of its universe, with its `status` and its target's text (`krs.target`), before `coverage::derive` counts them.

**Flips.** Tier 2: each condition flip a front end derives from the definition's source is an obligation.
A flip negates one condition atom, or toggles one bit of an encoding, in a closed set of sentences that the atom keeps apart, so the flipped definition is one the source language admits and the question is whether the corpus notices the swapped outcomes.
Generating the flips needs the source language's guard families and admitting each needs its judge, so the front end supplies the list: each entry with its id, its operator (`flip` or `bitflip`), the atom's text, its judgement (the K patch, in `MUTATIONS.toml`'s edit format, or the judge's refusal) and the occurrences it changes, each a node of a sentence's condition (by its path in the rule item's `guard.operands`) or a sentence's match.
A flip every occurrence of which changes a sentence outside the shared scope (a claim helper, an invariant-only equation or an equation only declared ends reach, above) is no obligation: kink-flow moves it to `not_generated` as `{reason, id, atom, sentences, pair, detail}`, `reason` the status (`claim-helper`, `invariant`, `declared-end`) of its first occurrence's sentence, in occurrence order, and `detail` each sentence's status, before any run, whatever the front end gave, so the list stays a function of the definition and no mutant is spent on it.
A flip that changes some sentence in the scope stays an obligation of those sentences, with all its edits, and keeps only its occurrences in the scope: the scope sets a sentence aside, not a flip, and an edit outside it adds nothing a family counts, so a program that reaches only an occurrence outside the scope meets no obligation.
Each obligation is an item `{id, operator, text, atom, occurrences, sentences, status, kink_status, judge, reason, next, detail, digest, killer, killer_source, recorded_killer, killer_change, witnesses, horizon, causes, waits_on, live_runs, calls}`:

| Status | Counted | Meaning |
| --- | --- | --- |
| `distinguished` | yes, covered | the kill search killed the mutant; `killer` is the coverage lock's recorded killer while it still kills, else the first killing program in the search's order ("The corpus record") |
| `undistinguished` | yes, open | the search ran the mutant on every comparable program, and none told it apart |
| `unreached` | yes, open | no comparable program reached an occurrence in the scope (below): deduced, with no mutant run |
| `unknown` | yes, open | the search gave no verdict (kink's `unknown` or `timeout`, or an error), with kink's reason where one holds for the whole search, and each executed program's cause (`causes`, `[{program, cause}]`, in the search's order; empty for every other status) |
| `refused` | no | the front end's judge, or kink-flow's resolution or admission of the patch (`judge`), refused it, with the reason: a disagreement between the generator and an admission, which a definition's tests pin to zero |
| `equivalent` | no | kink proves no program can tell the mutant apart (its `equivalent` or `unkillable` status) |

These are not kink's `killed` and `survived`: an `unreached` status rests on a deduction, not on runs, and the family reports what the corpus covers.
The measure is distinguished / (obligations − refused − equivalent); `counts` gives each status and `not_generated` the flips the generator does not generate (listed apart with their reasons, never counted); `search` gives the search's `outcome_cache` counts and its `live_runs`.
Every admitted flip is resolved first: one kink-flow cannot resolve is `refused`; one whose occurrences no comparable program reached is `unreached`; every other one runs, in the list's order, through `run`'s kill search, first-kill, with its outcome cache.
An outcome record is keyed by the mutation's patch digest, never by its id or its list, so a flip equal to an authored mutation shares its records: what `run` learned of a program, `coverage` decides from the cache, and the other way round.

The unreached deduction reads the comparable programs' cached records.
A condition node is reached where it took an outcome (`true`, `false` or `undefined`) in the rule's guard row; a match is reached where the sentence was entered at the front end's level (`krs.matched_by` where the front end reads templates, else `matched_by`).
An occurrence is undecided, and counts as reached, where the records cannot say it was not evaluated: a node a program left undecided, a guard a program left undecided or stopped in or the solver refuted (the solver reads every atom of the condition), a program whose recorded coverage is not complete, and an occurrence the rows do not place (no rule item, no guard, an unreadable skeleton, no node at the path; `unplaced` says why); a flip that names no occurrence is undecided too.
A flip is `unreached` when it names occurrences in the scope and none is reached or undecided.
It is sound for the flip of the sentences in the scope: the flip changes only those occurrences, in place, and the operands before each are unchanged, so the mutant's run reaches the same positions with the same states, and by induction on the steps of a baseline run that never evaluates an occurrence, the mutant's run takes the same steps, every guard verdict and every function value it uses agreeing; for a bit flip the closed set of arms has a domain the toggle maps onto itself, so an input no arm of it matched matches none in the mutant either.
So no comparable program can tell the flip apart, and running it would say no more; the deduction saves the costliest outcome, a survivor run on every program, and points at the tier-1 obligations that explain it (`waits_on`: the open requirements of a node, else the rule).
Each occurrence lists `reached_by`, `undecided_by`, `unplaced`, a node's `true_by` and `false_by`, and its `rule`.

Under `--tier 1`, or where the front end derives none, the family is `{tier: 2, run: false, obligations, reason, items: []}`: `obligations` is the derived count under `--tier 1` (null where none is derived) and no status is shown, since a status read from the cache alone would depend on what the cache holds.
kink-flow's own front end derives none: it reads K alone, which gives neither the guard families nor a judge, and the family's `reason` says so.
krs's front end derives and judges a definition's condition flips and gives coverage every one, refused ones too, each with the guard nodes or the arms it changes; a definition with no flip has `run: false` and krs's reason.

A `refused` flip whose `kink_status` is `not-admitted` and `reason` is `consistency-open` may be accounted for by a `[[coverage.pending]]` entry (`flip`, `ticket`, `reason`, each nonblank, unique per `flip` and mutually exclusive with `[[waiver]] check = "obligation"` on the same flip), mirroring `pending = { ticket, reason }` on authored mutations ("A mutation pending on a ticket"). It changes no verdict, digest, cache key or lock row: the flip keeps `status: "refused"` and `reason: "consistency-open"` outside `counted`, carries `pending: {ticket, reason, outcome, detail}` (`outcome: "pending"`, status 0), and is listed under `families.flips.pending` (`{count, rows, lapsed, not_pending}`, absent when no `[[coverage.pending]]` is declared). A `[[coverage.pending]]` entry naming no derived flip is refused before running mutants (`stage: "coverage"`, `reason: "pending-stale"`, exit 2) under both tier 1 and tier 2; one whose flip gains a verdict (`distinguished`, `undistinguished`, `equivalent`) lapses (`outcome: "lapsed"`, exit 1); one whose flip has any other status or refusal reason fails (`outcome: "not-pending"`, exit 1), each with a stderr line (`flip ID: DETAIL`). Under `--tier 1`, valid entries are checked for staleness only and do not lapse.

**Rule windows (depth above 1).** At depth `d` above 1 (`--depth`, else `[coverage.rule_windows] depth`, else `[coverage] depth`; "`[coverage]`"), the windows of length `2..=d` of the may-follow graph are the family's universe; at depth 1 the family is `null`.
The universe is counted, never enumerated: its number of windows of each length is a count of walks (`obligations_by_length`, `{"2": n, ...}`; `saturated` true where a count reached the largest number the count holds, the counts then lower bounds, and the text rendering says `at least`).
The family lists the windows the corpus bounds, not the universe: every covered window, every window on the frontier (below), and every window a waiver or a waiver's cite names, each an item `{kind: "window", id, length, rules, rule_ids, status, covered, covered_by, uncounted, touched_only_by, frontier, pattern}`, `rules` the window's sentences `{module, index}` in step order and `rule_ids` their rule ids, by length then in the rules' order.
An open window off the frontier that no waiver names is counted and not listed: it extends an open rule or window, whose target comes first.
A window is in the family's scope when its first rule is (`[coverage.rule_windows] scope`, a root being a rule its module or label selects; without a scope, every rule): the universe and the covered windows are both restricted to it, so a covered window whose first rule is outside it is neither listed nor counted.
A window is a sequence of rewrite rules some path took as consecutive committed steps (k-rust `coverage.windows`; under a state set, a path merged into a state explored earlier takes the windows that go on into that state's successors, so the windows are those of the path set).
Its windows of length 1 are the rules family's fired rules, so the family starts at length 2; equations take no step, so none is in a window, and neither is a heating or cooling rule, whose sentence is a production or a `context`, not a rule: a window with such a step between two authored rules is no window of theirs.
The universe is the walks of the may-follow graph over the rules family's authored rewrite rules: rule `B` may follow rule `A` when `A`'s right-hand side unifies with `B`'s left-hand side, every function application, builtin-domain value, collection and conjunction read as a fresh variable, each occurrence of a variable its own, through injections, a variable unifying with a constructor its sort may hold, and conditions ignored (kink-native `coverage::may_follow`).
The successor of a step of `A` is the normal form of an instance of `A`'s right-hand side, and normalization leaves every free constructor in place, so wherever the right-hand side has a free constructor below free constructors, the successor has it, and a rule whose left-hand side matches the successor unifies with the right-hand side: the universe over-approximates what can follow, and never omits a window a run can take.
A `K` sequence whose first element is a `K`-sorted variable or computed term is read as a fresh variable too: that element may be the empty sequence or several items, which shifts every later element.
A window of authored rules that a comparable record holds and the graph lacks would be a failure of that argument: it is listed in `outside_universe` and not counted.
A window is `covered` when some comparable program's record holds it, else `open`.
The measure is covered / obligations over every length, the obligations being the whole universe, and `counts` gives `covered`, `open` (the obligations neither covered nor listed as waived), `waived` (the listed waived windows), `frontier` (every open frontier window, listed or not), `unlisted_frontier` and `by_length` (`{"2": {obligations, covered}, ...}`); `nodes`, `roots` and `edges` give the graph's size.

The universe's size is computed from the graph before any program runs, as a count of walks, so no depth is too deep to measure: the count grows with the graph's branching to the power `d - 1`, and the listing with the corpus.
`max_obligations` (the family's own, else `[coverage] max_obligations`) bounds the listing, not the universe: where the covered windows, the named ones and the frontier together outnumber it, the frontier windows that come last in item order leave the listing and their targets with them, until it fits or no frontier window is left.
Those left out are counted (`counts.unlisted_frontier`, `listing: {max, listed, unlisted_frontier}`), stay open targets of `summary.open`, and the family carries a `warning` saying what the bound left out, which the text rendering prints; the measure, the counts, `summary.open` and the exit status are those of the whole listing.
The covered windows and the named ones are listed whatever their number, since the measure, the lock and `prune` read the covered ones and a waiver must find its item; the warning says so where they alone exceed the bound.

A target is listed only for a window on the frontier (`frontier`): an open window whose first `length - 1` rules are covered, as a window, or, for a window of two rules, as a fired rule; the measure still counts every window.
A window off the frontier extends an open rule or an open window, whose own target comes first, so an agent extends what the corpus already does.
The target asks for a case whose run takes a step of the window's last rule right after its other rules, names the programs that took those as its templates (`programs`), and carries as `pattern` the unifier of the right-hand side of the last rule but one with the left-hand side of the last rule, every abstracted subterm and every variable a fresh variable (`W0`, `W1`, ...), printed as K: a `PATTERNS.toml` pattern of the configurations a step of the one leaves that the other can match, which `query` and `fuzz --pattern` take; null where the printer cannot print it.
Its `fuzz` is `null`: no fuzz job's facts name a window.
A window no run can take is waived (`[[waiver]] check = "obligation"`, by its id); the waiver's window is listed wherever it is in the universe, its id read by walking the graph from each root whose name starts it. A listed window containing a part (a rule, or a shorter window) that a waiver waives while no program covers it is `waived` too, with `waived_by` naming the part and carrying its reason: a path that takes the window takes each of its parts as consecutive steps.
The waived windows are counted over the whole universe, listed or not: the windows containing a rule a waiver names that did not fire, or a window a waiver names that no program covers, less the covered ones (a waiver on a covered window lapses), counted from the graph by walking it with the waived parts' automaton (`waived_parts`, `waived_by_length`). So `counts.waived`, `counts.open` and `summary.per_family` do not depend on `max_obligations`; where a part's waiver fails its check (a finding), the family counts its listed waived windows alone.
Each window id is `window:<rule>,<rule>,...`, each rule by the name its rule id gives it, so a front end's names are in it (`window:crate::step,crate::stop`).

**Equation windows (depth 2).** At depth `d` above 1 (`--depth`, else `[coverage.equation_windows] depth`, else `[coverage] depth`), the family's universe is the edges of the may-call graph of the rules family's function equations, each a window of two equations; at depth 1 the family is `null`.
An equation window `(A, B)` is an application of equation `B` while a run evaluated the `requires` or the right-hand side of an instance of equation `A` (k-rust's equation edges, `coverage.equationEdges`, which every run that collects coverage reports and the result record keeps as `coverage.equation_edges`, by sentence).
It is `covered` when some comparable program's record holds the edge, else `open`.
k-rust's edges are defined by the reports the run made: an evaluation a memo serves, a ground term the simplifier marked evaluated and does not simplify again, and an application that reported to no collection (a suspended or speculative one) can leave an edge unobserved, and none is ever invented. So the family is conservative: a window applied in a context the run did not report may show `open`, and a window shown `covered` was applied there.
An application behind a simplification lemma has the lemma as its parent: the lemma is outside the scope (below), so no window is read through it, and the window from the equation around it stays open.
The chain stops at two equations: k-rust reports each pair once per run, without the applications it joins, so two pairs `(A, B)` and `(B, C)` of one run do not show that the application of `B` under `A` is the one `C` was applied under, and a chain of three read from them could be covered by no run. A chain of two is one reported application, so exact; a `[coverage.equation_windows] depth` above 2 is refused at its key, and a shorthand or `--depth` above 2 computes the family at 2 (`settings.families` then states each family's depth). A longer chain needs k-rust to report which application each edge joins.
The universe is a function of the definition and the family's scope: equation `A` may call equation `B` when a symbol `A` applies once its left-hand side matched, one its right-hand side, `requires` or `ensures` writes, is the symbol `B` is indexed at (kink-native `EquationReach::calls` and `EquationReach::head`, the compiled equations' reach that the shared scope reads), self-calls included. Its nodes are the rules family's function equations in the shared scope (a simplification, `symbolic` or ceil equation, a claim helper, an invariant-only or declared-end equation is none), so an id names the same sentences in both families.
An instance's right-hand side, once its left-hand side matched, holds the symbols the sentence writes and the values its variables bound, so an edge whose child is indexed at a symbol the sentence does not write (one a bound value carried unevaluated, or one a ceil lemma's side wrote under the instance's scope) is listed in `outside_universe` and not counted.
A window is in the family's scope when its first equation is (`[coverage.equation_windows] scope`, `module:` or `label:` as for the rule windows; a rule has no sort); a scope that selects no equation warns as the other families' do.
The universe is the graph's edges from its roots (`obligations_by_length: {"2": n}`, `nodes`, `roots`, `edges`), counted before any program runs. The family lists every covered window, every window on the frontier and every window a waiver or a cite names, each an item `{kind: "equation-window", id, length, rules, rule_ids, status, covered, covered_by, uncounted, touched_only_by, frontier}`, bounded by `max_obligations` as the rule windows' listing is, with the same `counts`, `listing` and `warning`.
A window is on the frontier when it is open and its first equation fired; its target asks for a case whose run applies the second equation while it evaluates the condition or the right-hand side of an application of the first, is placed at the first equation, which writes the application, and names the programs that fired it; its `pattern` and its `fuzz` are `null`: no fuzz job's facts name an equation window.
A window no run can show is waived by its id; a window one of whose equations a waiver waives while it did not fire is `waived` by it (`waived_by`): a run that shows the window applies both. The waived windows are counted over the whole universe (`waived_parts`, `waived_by_length`), less the covered ones.
Each id is `equation-window:<equation>,<equation>`, each equation by the name its rule id gives it.

**Syntax paths (depth above 1).** At depth `d` above 1 (`--depth`, else `[coverage.syntax_paths] depth`, else `[coverage] depth`), the paths of length `2..=d` of the grammar graph of the syntax family's productions are the family's universe, counted as the rule windows' is (`obligations_by_length`, `saturated`); at depth 1 the family is `null`.
The family lists every reached path, every path on the frontier and every path a waiver or a waiver's cite names, each an item `{kind: "path", id, length, symbols, positions, status, covered, covered_by, uncounted, touched_only_by, frontier}`, `symbols` the productions' symbols outermost first and `positions` the 0-based argument positions between them, bounded by `max_obligations` as the rule windows' listing is.
A path is in the family's scope when its outermost production is (`[coverage.syntax_paths] scope`, a root being a production its module, sort or K label selects; without a scope, every production), the universe and the reached paths both restricted to it.
A scope that selects no root (of either family) leaves the family empty and is no refusal: `coverage` warns on stderr and in the document's `warnings` (`{family, warning: "scope-selects-nothing", detail}`).
A path `(P1, i1, P2, ..., Pn)` is a sequence of productions along consecutive argument positions, `P(j+1)` at argument `ij` of `Pj`.
It is `reached` when a fired instance of a sentence of the rules universe, in some comparable program's baseline run, touched it, else `unreached`; a sentence outside the shared scope (a claim helper) is no sentence of the rules universe, so its fired instances reach no path.
The terms an instance touched are its left-hand side and the right-hand side alternative it built, under its substitution: it inspected the left-hand side's own positions, built the right-hand side's, and took as an operand the value of each variable it reads (as the syntax family reads it).
A path is touched when it starts at one of those positions (a non-variable position of either side, or the root of a read variable's value) and descends through argument positions of those terms, so its first production is reached in the syntax family, and its paths of length 1 are the syntax family's reached productions.
Only those starts count: a step touched the root of a value it took and none of the positions below it, which it carried, so no path starts below a value's root, and a value a sentence binds and never reads gives none; a path reaches into a value no further than `d - 1` positions below the position it starts at.
A function application, a cell, a `K` sequence, a collection and a builtin value break a path: the paths through a list stop at the list, and its elements start paths of their own where a sentence writes them; a function's argument is the function's to evaluate, not a position of the production around it.
k-rust records the paths at the fired instance (`collectBindings` with a `depth`, the record's `coverage.bindings.paths`), and reads each length the same way at every depth, so a record collected at `D` answers every depth up to `D`.

The universe is the walks of the grammar graph (kink-native `coverage::grammar_graph`): production `Q` may stand at argument `i` of `P` when `Q`'s sort is at or below the sort of `P`'s argument `i`.
A well-sorted term holds an application of `Q` at that argument directly or below a subsort injection, so every path a run records is a walk of the graph, and the graph, which reads sorts alone, over-approximates what a run can touch: it never omits a path a run can take.
A path a comparable record holds and the graph lacks would be a failure of that argument: it is listed in `outside_universe` and not counted.
The universe's size is computed before any program runs, as a count of walks (a production that may stand at two argument positions of another continues a path at each), and the graph's size is `productions`, `roots` and `edges`; `max_obligations` bounds the listing as for the rule windows ("Rule windows"): the frontier paths that come last leave it, are counted (`counts.unlisted_frontier`), and stay open targets, with a `warning`. A front end's joint field values are listed whatever the bound, since its front end lists them.
The measure is reached / obligations over every length, the obligations being the counted paths and the front end's joint field values, and `counts` gives `reached`, `unreached`, `waived` (listed), `frontier`, `unlisted_frontier`, `by_length` (`{"2": {obligations, covered}, ...}`), and the paths and the joint field values apart (`paths`, `field_values`: `{obligations, covered}`). As for the rule windows, the waived paths are counted over the whole universe: the paths starting at a production a waiver names that no step reached, or extending a path a waiver names that no program covers, from the walks from each part's last production, less the reached ones.

A target is listed only for a path on the frontier (`frontier`): an unreached path whose first `length - 1` productions are reached, as a path, or, for a path of two, as a production of the syntax family.
It asks for a case in which a fired step touches the path's first production holding the next at its argument, and so on (`a case in which a fired step touches exec holding neg at argument 0; the comparable cases that reach exec: mov`), names the programs that reached its prefix (`programs`), and is placed at its first production's declaration; its `pattern` and its `fuzz` are `null`: no fuzz job's facts name a path.
A path off the frontier extends an unreached path or production, whose own target comes first.
A path no run can take is waived (`[[waiver]] check = "obligation"`, by its id); a path whose first production, or one of whose prefixes, a waiver waives while nothing reaches it is `waived` too, with `waived_by` naming that item and carrying its reason: an instance records only paths that start at a position it touched, and with a path each of its prefixes. A later production of a path waives nothing: it lies below a touched position without being touched itself, so a production no step touches can still be reached by a path.
Each path id is `path:<production>/<position>/<production>...`, each production by the name its syntax id gives it, so a front end's names are in it (`path:crate::Instr::Ld/0/crate::R8::B`).

The joint values of a template's fields are a front end's, as its field values are: kink-flow builds none.
A front end that has `k::bits!` templates adds, at a depth above 1, one item of kind `field-values` per combination of a template's field values its arm domain gives, for a template with several fields (the paths of length 2 through the template, whose fields are its arguments), `{kind, length: 2, status, covered_by, uncounted, frontier, programs, krs}`, with its own frontier, its target's text (`krs.target`) and the field values it joins by name (`krs.parts`); kink-flow names it `path:<krs.item>`, and a field value waived while unreached waives every combination that holds it.

The measure is per family: no weighted total is given, since nothing weighs a rule against an operand's truth.
`summary.open`, the count of open targets, is the one scalar, and zero means done: every obligation is covered or waived ("Waived obligations"); an open rule window off the frontier has no target, but it extends an open rule or window, which has one, or a waived part, which waives it, and so does an unreached syntax path off the frontier, which extends an unreached production, path or field value, or a waived one.

Every item has a stable `id`: `rule:<name>`, `requirement:<name>:<detail>`, `syntax:<production>`, `window:<rule>,...`, `path:<production>/<position>/<production>...` and `equation-window:<equation>,<equation>`.
A rule's name is its KRS item where a front end named it (`krs.item`), else its label, else its `file:line`, with `:<label>` added where two rules share a name; a requirement's detail is `held`, `refuted`, or the node's text (the front end's source text where it gives one, else the K text, with `@<path>` added where two nodes of one condition share a text) and its truth; a production is named by its front end (`krs.item`) where it names it, else by its K label, with `@<sort>` added where two share a name, `@<symbol>` where two share a name and a sort, and `#<n>` for the `n`th of items that share all three; two declarations of one label build terms of one symbol and are one production, listed at its first declaration.

### Waived obligations

Some obligations no program can cover: a requirement whose truth no reachable state gives, a rule kept as a defence against a state the definition never builds, a flip whose atom no reachable state decides.
The corpus's author waives such an item instead of chasing it, with a waiver of the obligation in `FLOW.toml` ("Waivers"):

```toml
[[waiver]]
check = "obligation"
item = "requirement:GUARDS.wake:held"
cites = ["rule:GUARDS.halted"]
reason = "no program halts the machine, and only a halted machine wakes"
```

`item` is the obligation's `id` as the document names it, in any family: a rule, a requirement, a syntax production or field value, or a flip (a front end's ids where it names the items, such as krs's `syntax:crate::Instr::Jump`).
`reason` is a nonempty text for the reader, which nothing parses; `cites` is what the reason rests on, a string or an array, which under `[citations] form = "kk"` names obligations of the definition (below); a waiver of an obligation takes these keys and, optionally, `invariant` (below), and an item is waived at most once.
`settings.waivers` lists them as written, `{check: "obligation", item, cites, reason, invariant}`.

- A waived open obligation has status `waived`, keeps the status it would have as `unwaived_status`, and carries the waiver as `waiver` (`{cites, reason, ticket}`, the shape a waived expectation or view carries); a window or path waived through a part it contains (`waived_by`) carries that part's.
  It stays in its family's obligations, so the measure, covered / obligations, does not move: a waiver is not a program, and the measure states what the programs cover.
  It is neither covered nor open, so it has no target; each family has `waived` and `counts.waived` (taken from the count of the status it had), and the summary counts it apart.
- A waiver whose item no family lists refuses the command at stage `coverage`, reason `waiver-stale`, naming each such waiver, before any mutant runs: it is a misspelt id or an item the definition no longer has, and its reason is about no obligation the document counts.
  A flip's id is listed where the front end derives the flip, under `--tier 1` too, so a manifest is valid under one tier where it is under the other.
- A waiver whose item a program covers, or that is listed but no obligation (an out-of-scope rule, a refused or equivalent flip), has lapsed: the item keeps its status and carries the waiver's reason and cites with `waiver_lapsed` (`covered` or `not-an-obligation`), `summary.lapsed_waivers` lists it (`{family, item, reason}`), and the command exits 1.
  A waiver kept on a covered item would turn its next regression into `waived` instead of `open`, hiding the gap coverage exists to show; and where the waiver claimed the item cannot be covered, the program refutes it.
  Remove the waiver.
- A flip's waiver is judged where the flips run; under `--tier 1` the family shows its obligations alone.
- Under `[citations] form = "kk"`, each cite is the id of an obligation of the definition: an item of a family of the derived document that is an obligation (a rule, a requirement, a syntax production or field value, a rule window or a syntax path not marked `obligation: false`), or a flip the front end derives, under `--tier 1` too.
  A waiver one of whose cites is none fails its citation: the item is not waived but keeps its status and its target, and gains `waiver_failed`, `{check: "citation", detail}`, the detail naming each such cite (`` `rule:x` is no obligation of the definition ``); `summary.failed_waivers` lists it and `coverage` exits 1, as for a refuted invariant (below), which is named instead where both fail.
  A waiver whose item a program covers has lapsed whatever it cites.
  The id of the waived item itself is refused when the manifest is read: a waiver rests on other obligations, not on the one it waives.

A waiver's reason can rest on an invariant, a property claimed of every state the baseline definition reaches, which the waiver names:

```toml
[[coverage.invariant]]
name = "memory-outside-rom"
function = "crate::machine::MemoryOutsideRom"   # krs: a KRS path; kink-flow's K front end: a K label
cells = ["memory", "rom_end"]                   # krs: Rust field paths; K front end: K cell names

[[waiver]]
check = "obligation"
item = "requirement:crate::micro::read_z:refuted"
cites = "the ROM's write rule"
reason = "a write into the ROM region stores nothing, so memory never holds a ROM address"
invariant = "memory-outside-rom"
```

- A `[[coverage.invariant]]` table has exactly `name`, unique among the tables, `function`, a Bool function of the cells compiled into the baseline definition, and `cells`, the cells it reads, one per parameter, nonempty and without repeats; a waiver's `invariant` names a table the manifest declares.
  Waivers share an invariant by its name.
- An invariant supports the `rule:` items of rewrite rules and their held, refuted and node requirements: it is a property of states, and a waiver's reason rests on it through the rule's left-hand side, a whole configuration whose cells the invariant reads, with the valuation that defines the item.
  A waiver that names one on any other item is refused at stage `coverage`, reason `waiver-invariant-unsupported`, naming each such item with what it is:
  `equation`, whose left-hand side binds a function's arguments, not cells;
  `out-of-scope`, `claim-helper`, `invariant` or `no-coverage-signal`, a rule that is no obligation, or a requirement of one;
  `mcdc`, a unique-cause requirement, whose obligation is a pair of runs showing one operand's independent effect, not a valuation at one left-hand side;
  `syntax`, `rule_windows` or `syntax_paths`, none of which is one left-hand side with a valuation;
  `flip`, which changes the definition, of whose runs an invariant of the baseline says nothing.
- A table no waiver names is refused at stage `coverage`, reason `invariant-unused`: it would be resolved and checked on no item's behalf.
  Where both apply, the first refusal also names the tables that only its refused waivers name, which removing those waivers' `invariant` would leave unused, so that one run names both.
- Each waived item has `waiver_check`, what its reason rests on, and its `standing`: `text` where its waiver names no invariant (`{standing: "text"}`); under an invariant, `{invariant, standing, reason, function, connection, evidence, proof}`.
  The standings are `text`, `connected` (the connection holds and the evidence is vacuous), `checked-on-runs` (both hold), `proved` (also a proof) and `unchecked` (a check did not decide, or did not run).
  An item waived by a part (`waived_by`) has the part's `waiver_check`.
- Once every waiver names an item an invariant can support, the front end resolves each table's `function` and `cells` to the definition's KORE symbol and cell paths, before any mutant runs.
  kink-flow's own front end reads K: the function by its K label, the cells by their K names; `krs kink` reads KRS: the function by its KRS path, the cells by Rust field path, through krs-exec's resolver, as `[stop] when` is.
  Refused at stage `coverage`: a function or a cell the front end cannot resolve (reason `invariant-unresolved`, with the front end's message: a function the definition does not hold, not a function, parametric, or not one parameter per cell; a cell the configuration does not have, or one that is or lies below a `*`, `?` or unobservable cell), a function whose result is not Bool (`invariant-not-bool`), and any invariant where the front end resolves none (`invariant-unsupported-front-end`).
  `settings.invariants[].identity` is what the checks are about: `{definition, symbol, cells}`, the execution digest, the KORE symbol and the cell paths, and under `krs kink` also `function`, the KRS path it resolved to, and `definition_ir`, the Definition IR digest.
- The connection checks each waived item under an invariant: a run covers the item with one of the facts `fuzz --cover` searches for (a guard node reached with a truth, a guard outcome, a firing), each a valuation of one compiled axiom at its left-hand side; for a `rule:` item, which only a firing covers, its condition holding, whether or not the rule was matched.
  A fact that names its rule otherwise than by its `UNIQUE_ID` is kink-flow's own error, which refuses the command (`internal-error`).
  For each fact, kink-native asks whether the invariant applied to the left-hand side's cells and the valuation have a model there.
  `waiver_check.connection` is `{status, axioms, reason, model, cached, smt_unknown}`: `holds` where no fact has one, `fails` where kink shows a state the axiom matches that satisfies the invariant and the fact, else `undecided` with `reason`, the first undecided fact's cause; `axioms` lists each fact `{axiom, valuation, answer, reason, cached}`, `model` is null (no model is reported), and `smt_unknown` counts the solver's `Unknown`s.
  Each rule's decision is bounded by a budget of the backend's polls, kink-native `invariant::EVALUATION_POLLS` (10,000,000; kink-native `invariant`, "The work bound"): the simplifier's iteration budget does not count a determined step of a ground function application, so without it a question that applies a function rewriting a ground term without end would never be answered; a decision that spends it is undecided, with a reason naming the bound.
  Each answer is kept in the cache's connection memo under the execution digest, the axiom, the valuation, the symbol and the cells, kink's build and the solver, where each of its rules' answers is connected, not connected, or the solver's `Unknown` (a missing solver, a solver or simplification failure, a stop, the work bound, an approximate model or an instance not shown is asked again); `--verify` reads and writes none, and `cached` is true where every answer was read from it.
  `proof` is null.
- A connection that holds shows only that the invariant excludes the item at its rule's left-hand side, not that the invariant holds of any state the definition reaches: an invariant false everywhere excludes everything.
  Its premise, that the invariant holds at every reachable state the left-hand side matches, is tested on the corpus's runs by the evidence.
  At a state the left-hand side matches, some rule takes a step and its left-hand side matches too, so it unifies with the item's (kink's may-follow unification, every function application, builtin value and collection read as a fresh variable), or the state is an end.
  So a state of a path where the left-hand side matches is before a step of a rule of `S_R`, the rewrite rules whose left-hand side unifies with one of the item's axioms', or an end, or the last state of a path that ends at an undefined step, or the state at which a bound cut the path.
  The evidence reads the invariant at the initial state, before every step of `S_R` and at every end; it reads no state of the last two kinds, so a run with an undefined step, or a `comparable-prefix` program's run, leaves it incomplete.
- One evidence run per invariant and comparable or `comparable-prefix` program, over the union of the `S_R` of its waivers whose function check is not `not-shown` (below): the program's baseline run with the corpus's `[stop]` and budget, observing one point class per rule label, each before its rule's steps, every event an element, whose content is the invariant evaluated in the baseline definition with its equations on the proof route; a value is decided only at a ground `true` or `false`.
  The corpus's `[observe]` plays no part, and the run is not the program's result record: no invariant channel takes part in a comparison, and editing a waiver changes no record `run` reads.
  The budget's `time_ms` bounds the program's run, not the reading of it: each evaluation of the invariant is off the run's clock, so a program the baseline ran within its bound is read at the states of that run, whatever the invariant costs to evaluate; an evidence run the watchdog stops all the same gives no sides, and the reason says so, with how many evaluations the run made and their time, and the evidence's `clock_stopped` names the program, so that the coverage lock keeps the standing it recorded ("What decides a verdict").
  Each evaluation, at a point, at the initial state and at an end, is bounded instead by its own work bound, the connection's budget of polls: the simplifier's iteration budget does not count a determined step of a ground function application, which every evaluation of ground cells takes, so it bounds nothing here.
  The bound is spent by the evaluation's own polls, not by the host's time; an evaluation it cuts is undecided, and the state leaves the evidence `incomplete`, never `fails`.
  It is a bound per evaluation, not a total of the run: a total would make whether a state is read depend on what every evaluation before it cost.
  A cut leaves every item the state serves unchecked (the items whose `S_R` holds its rule; every item, for the initial state and an end), and only a `false` could still change their answer, so after it a state is not evaluated where every item it serves is unchecked already: its element is undecided, the reason counts the states and ends not read, and where the initial state is cut the evidence run is not made.
  A state an item still checked is served by is read as before, so a `false` found before the cut or at such a state refutes as before; each cut leaves one more item unchecked, so a program's run makes at most one cut per item, besides one at the initial state or an end, whatever its length.
  An undecided state's reason says why the evaluation did not decide (a condition left, a spent simplification budget, the work bound, which it names, no `Bool` value).
  Only states of real, clean paths count (the channels' leaf rule, "What a run observes").
  A run of several paths is read through its prefix sets, which keep only the nearest index at which some path stops being explored: where a channel has one, what the other paths hold past their own such point is not known, and the channel is undecided.
  What each run reads is kept in the cache's evidence memo under the program's result key, the invariant's identity and the labels observed, except a record with an evaluation the work bound cut or the host decided (the simplifier ran out of native stack, or the system refused a stack): where the bound cuts is the count of the evaluation's polls, which is not shown to depend on the cells, the definition and the bound alone (kink-flow `coverage::evidence`, "The cache"), so such a record is computed again by the next command; `--verify` reads and writes none, and `summary.invariant_runs` is `{run, cached}`, the evidence runs this command ran and read from the memo.
- `waiver_check.evidence` is `{status, rules, states, steps, programs, stepped_by, failure, reason, cached, clock_stopped}`: `rules` the item's `S_R` (labels, or `UNIQUE_ID`s of rules with none), `states` the states read for the item (each program's initial state, its steps of `S_R` and its ends), `steps` those before a step of `S_R`, `programs` the programs read, `stepped_by` those of them whose run read a step of `S_R` (since coverage document version 24), `cached` whether every program's record was read from the memo, `clock_stopped` the programs whose evidence run the clock (`budget.time_ms`) stopped (since coverage document version 21), and `status`:
  `fails` where some state read gives `false`, with `failure`, `{program, at, rule, index, cells, cells_missing}`, the first such state in path order (the initial state, the steps, the ends; `at` `initial`, `step` with the rule's label and its arrival index, or `end` with the end's index; `cells` the cells read there as KORE, or null with `cells_missing` saying why: in a run of several paths, whose record orders no state across rules, or where the run's log of its evaluations is not its record, the failure is the first `false` of the first rule in label order that has one);
  `incomplete` otherwise where a state of the item's set is undecided, a program is not comparable or its evidence run gave no sides, a bound cut a prefix program's run, a path of a run of several paths stops being explored, or a rule of `S_R` has no label a run observes it by, with `reason`;
  `holds` where every state read gives `true` and one is before a step of `S_R`;
  `vacuous` where every state read gives `true` and none is: nothing tested the premise at a state the item's rule can match.
- Both checks evaluate the invariant's function with the backend's choice of matching, and the connection also the functions of the item's valuation, the rule's guard functions among them, since it simplifies the whole question; each check presupposes that the equations it uses define functions: one value at each input, whichever equation and whichever binding of a collection pattern is chosen.
  `waiver_check.function` is `{status, findings, reason}`: `findings` lists every finding of the baseline's full critical-pair check (the document's `data`) that involves an equation of a function the item's connection question applies, the invariant's function and its valuation's, or that such a function reaches (the reach of "Families"), `{name, verdict, assumed, description}`; `status` is `shown` where there is none and the check is complete, `assumed` where each is assumed by a `[spec] assume_joined` name, and `not-shown` where one is not, or the check is incomplete, with `reason` naming each function of the question whose reach holds such a finding, the findings, and for the invariant's own function the canonical form below.
  An item not shown to rest on functions is `unchecked` with that reason (so `coverage` exits 3), and refutes nothing: a failing connection or evidence read the functions at one choice, and another could give them other values there.
  The function is checked before the evidence, and such an item's evidence is not read (`waiver_check.evidence` is `{status: "not-run"}`): no state's value could refute or credit it, so the evidence runs of an invariant observe only the rules of its other items, an invariant whose every item is `not-shown` makes none, and `summary.invariant_runs` counts only the runs made.
  An `assumed` function keeps the standing the checks give, which rests on that premise besides: the verdicts rendering, so the coverage lock, names it (`{ id = "<id>", standing = "checked-on-runs, assuming joined <name>, ..." }`), so that a premise added or removed moves the lock.
- The standing is `checked-on-runs` where the function is not `not-shown` and the connection and the evidence hold, `connected` where the connection holds and the evidence is vacuous, and otherwise `unchecked`, with `waiver_check.reason` naming the function's, the connection's or the evidence's cause (what each standing trusts: kink's `trust.md`, "What a waived item's standing trusts").
  An `unchecked` item makes `coverage` exit 3: a corpus whose waiver rests on an invariant no check confirmed is done only by its own claim, so the answer is inconclusive.
- A connection that fails refutes the waiver, and so does an evidence that fails: the invariant is false at a state of a run, so it is no invariant of the definition.
  The item is not waived but keeps its status, its target, and its waiver's reason and cites, and gains `waiver_failed`, `{check, detail}` (`check` `connection` or `evidence`, or `citation` above); `summary.failed_waivers` lists it, `{family, item, check, detail}`, and `coverage` exits 1, with or without `--locked`. A waiver stands in for a program, and a failed one stands in for nothing.
- `summary.waived_by_standing` counts the waived items by standing, `{text, connected, checked_on_runs, proved, unchecked}`, adding up to `summary.waived`.
- The text rendering lists each waived item under `waived:` with its standing, and its invariant where it names one (`  requirement:x:held [unchecked, invariant ordered]: <reason>`), each lapsed waiver under `lapsed waivers:` (`  rule:x: a program covers it; remove its [[waiver]]`), and each failed one under `failed waivers:` (`  rule:x [the connection fails]: <detail>; it is open again`).

Write an invariant that holds of every binding of a collection as its violation: one equation that gives `false` where some binding breaks it, under a condition on that binding, and an `owise` equation that gives `true`.
In K, for a memory whose keys lie outside a ROM region below `E`:

```k
rule outsideRom((K:Int |-> _) _, E) => false requires inRom(E, K)
rule outsideRom(_, _) => true [owise]
```

and in KRS:

```rust
#[k::requires(InRom(rom_end, addr))]
#[k::equation]
fn memory_in_rom(k::term![MemoryOutsideRom(map![addr -> _, ..], rom_end)]: Term<Bool>) -> Term<Bool> { false }
#[k::equation(owise)]
fn memory_outside_rom(k::term![MemoryOutsideRom(_, _)]: Term<Bool>) -> Term<Bool> { true }
```

Why it is a function: the map pattern can match one map at any of its bindings, so the critical-pair check pairs the first equation with itself; its result, `false`, reads no variable the choice binds, so every choice whose condition holds gives the same value, and the check joins the pair by that syntactic rule, with no premise.
The `owise` equation is a priority group of its own, applied only where no binding satisfies the condition, so it overlaps nothing.
The connection decides it at a rule's map pattern: the `false` equation applies at the rule's own binding under the obligation's condition.
A recursive walk, `outsideRom((K |-> _) M, E) => notBool inRom(E, K) andBool outsideRom(M, E)`, reads the binding the pattern chose, and the check's model does not join its two-binding peak: in it a total function's stuck application is a normal form and `andBool`'s executable equations are literal-first, so `g1 andBool (g2 andBool F(R))` and `g2 andBool (g1 andBool F(R))` are distinct normal forms.
The walk is reported as a finding, which leaves every waived item on it `unchecked`, and makes every mutation `unknown` (`baseline-findings`) unless `[spec] assume_joined` names it.
The same violation form covers several bound entries, pairwise properties and nested collections; combine two invariants as a function `G(..) andBool H(..)` of two such functions rather than two `false` equations in one function.
The invariant's function and any function only it applies are no obligation of any family ("Families"); a function the semantics also applies (`inRom`, which a read rule's condition applies) stays one.

The verdicts rendering lists each family's waived ids beside its open ones (`waived`), each with its standing (`{ id, standing }`), and a waived flip's status `waived` with its `standing`, so adding or removing a waiver, or a standing that moves, moves the coverage lock; rewording its reason or its cites does not ("Verdicts").

### Targets

`targets` holds one entry per open obligation, in tier, family, then sentence order: `{family, item, text, file, line, programs, pattern, fuzz}`, and a syntax target also `rules`.

- An `unmatched` rule asks for `a case whose run reaches a state that <rule> matches`, with `fuzz`, the `fuzz --matched` job of a rewrite rule (of a function equation, `fuzz --cover <item>`), and `pattern`, the rewrite rule's left-hand side as a `PATTERNS.toml` pattern (below).
- A `matched` rule asks for `a case where <rule> is entered and its condition holds`, naming its open requirement `held`, with the programs that entered it (`programs`, the templates of a fuzz job) and the `fuzz --fired` job of a rewrite rule (of a function equation, `fuzz --cover <item>`).
- An open heating rule asks for `a case whose run brings <production> to the front of the computation with a term that is not a result as its argument <position>, so that heating evaluates it` (for `seqstrict`, with results as the arguments before it; for a context, `reaches a state the context <context> matches with a term that is not a result in its hole`), adding, for a `matched` one, that the comparable runs that reached it did not, with those programs, and the `fuzz --cover <item>` job; `pattern` is `null`.
- A requirement asks for `a case that enters <rule> with <valuation>`: the truths of `reaching`, then the node's own; each step of `reaching` is an author's node and its truth, a negation restated as its operand with the other truth, so an `else` reads as the condition before it `false` (`a case that enters f with x < 0 false, y < 0 true`), and a negation inside a compound step is written `!` before its operand (parenthesized unless one token); for the root, its condition holding or false, with the valuation of its node where it has one; with the `fuzz --cover <item>` job, except for a unique-cause requirement, whose `fuzz` is `null`.
- An unreached production asks for `a case in which a step takes <production> as an operand, or inspects or builds it`, naming the rules that inspect it and those that build it (`rules`, both), each a thing to make fire; a production no rule writes says that only a step that takes it as an operand reaches it. A field value states the front end's text. Both have the `fuzz --cover <item>` job, a field value only where its item names the binder it reads (`binder: {axiom, variable, encodings}`, the front end's).
- An item with `touched_only_by` adds the programs that touch it but are not comparable, and asks to make one comparable.
- An `undistinguished` flip asks for `a case whose result changes when <atom> is negated in <rules>` (`toggled` for a bit), naming the values of the atom the corpus reached in each rule, with the programs that reached an occurrence (`programs`, the templates of a fuzz job) and the `fuzz --kill <flip id>` job.
- An `unreached` flip asks for `a case that reaches <atom> in <rules>`, naming the tier-1 obligations it waits on, the open ones then the waived ones.
- An `unknown` flip asks for a comparable run of its mutant, with why kink gave no verdict: kink's reason, else its status where it is not `unknown` (`timeout`, `error`), then each executed program's cause (`kink gave no verdict (timeout; p1: <cause>; p2: <cause>)`).

`file` and `line` are the front end's position of the rule where it gives one, else the K source's.
`pattern` is, for an `unmatched` rewrite rule, its left-hand side as K text that `query` and `fuzz --pattern ID --patterns PATTERNS.toml` take ("Checking a pattern"): the rule's body as written, each rewrite replaced by its left side, without the `requires`, each variable written without a sort given the sort the rule's parse inferred for it, and, where the compile places the rule in the main cell (a body of one item that is no cell, for a rule that is not `anywhere`, macro-like or a simplification), placed at the head of that cell's contents, as the compile places it.
The sorts keep what the right side and the condition told the parse about the variables, which a pattern without them would not know, so the pattern matches what the rule's left-hand side matches; a pattern denotes its left side, and a variable only on a right side is refused there, so the right sides are left out.
It is `null` for every other target, where the rule's text cannot be read, and for a sentence a front end matched through templates (`krs.templates`), whose K left-hand side is a bare variable.

### The document

`{schema: "kink-flow-coverage", k_rust_revision, profile, result_schema_version, spec, settings, programs, families, targets, summary, mismatches, baseline_runs, data, result, lock, stop?, observe?}`.
`settings` is `{tiers, depth, mcdc, max_obligations, invariants, waivers, pending?, source}`, and, where the manifest has a `[coverage.rule_windows]` or `[coverage.syntax_paths]` section, `families` (`{rule_windows, syntax_paths}`, each `{depth, max_obligations, scope, declared}`: what the command computed the family at) (`mcdc` the names as written, or `true`; `invariants` the tables as written, `{name, function, cells, identity}`, `identity` what the checks are about once the front end resolved the invariant, null on a document refused before that; `waivers` the obligation waivers as written, `{check: "obligation", item, cites, reason, invariant}`, `cites` an array, `invariant` null where the waiver names none; `pending` the `[[coverage.pending]]` entries as written, `[{flip, ticket, reason}]`, absent when none is declared) (`source` `manifest` when `FLOW.toml` has a `[coverage]` section, else `default`).
`programs` lists every program `{id, digest, class, cause, cached, verify, wall_ms, specification_diagnostics, smt_unknowns, decider_smt_unknowns, ends, short_circuit_readings, expectation?, provenance?, observations?, not_cached?, cache_error?, unable_to_kill?}` (`observations` under `[observe]`, "What a run observes") (`ends` from the result record, null unless comparable; `short_circuit_readings` the readings that excluded the baseline run, empty for every other run; `specification_diagnostics` and `smt_unknowns` absent on a `refused` row; a `comparable` row has `unable_to_kill: "baseline-findings"` while the baseline has a finding `[spec] assume_joined` leaves unnamed, its class and coverage being facts of the run k-rust made).
`families` holds each family by name: `{tier, obligations, covered, waived, measure, counts, items}` where built.
`summary` is `{programs, comparable, computed, mismatches, covered, waived, open, per_family, lapsed_waivers, waived_by_standing, failed_waivers}`, `per_family` giving each built family's `{obligations, covered, waived, open}` (the flips' where they ran, their obligations less the refused and equivalent ones), `open` being obligations less covered less waived; `covered`, `waived` and `open` are the sums over the families computed, `open` the number of targets.
The exit status is `coverage`'s (above), joined with 2 for a flip whose search ended in an error and 1 for a `[[coverage.pending]]` flip that has lapsed or is not `consistency-open` (`families.flips.pending.lapsed` or `not_pending`). A flip is measured, as every coverage obligation is ("Exit status"), so an `unknown` flip, like an `undecided` obligation, moves no status; an unaccounted refused flip is no finding about the corpus.
`baseline_runs` counts the command's baseline runs (`coverage --verify` runs every program live: `live` is the number of programs, `reused` 0).
`spec.execution_digest` (`{kind, digest}`, the result cache's key, beside `spec.digest`), `spec.exclusion`, `spec.short_circuit` and `result_cache: {enabled, reason}` are as in the run document.
A refused specification has `families` null.
Under the Z3 profile the document also has `z3`, the Z3 build its classes were decided on, as the run document has, which the verdicts rendering's header names.
The families, the targets and the summary are derived from the rules' items as the front end annotated them (`coverage::derive`), so a front end's names are in every id, target and count.

### `[coverage]`

```toml
[coverage]
depth = 1                # the length of the sequences the deeper families count; default 1
mcdc = []                # the rules whose requirements gain unique-cause obligations, by name, or true for every rule
max_obligations = 100000 # the most items a family of depth above 1 lists; never a refusal

[coverage.syntax_paths]  # optional: one deep family's own settings, each overriding the shorthand
depth = 3
scope = ["sort:Pattern"] # module:<glob>, sort:<glob> (syntax paths only), label:<glob>
max_obligations = 20000

[coverage.rule_windows]  # optional, as above; a scope by module or label (a rule has no sort)
depth = 2

[coverage.equation_windows] # optional, as for the rule windows; depth at most 2
depth = 2
scope = ["label:t407-*"]

[[coverage.invariant]]   # any number, each named by an obligation waiver; "Waived obligations"
name = "spin-bounded"
function = "spinBounded"
cells = ["k", "counter"]

[[coverage.pending]]     # any number: a consistency-open condition flip tracked by a ticket
flip = "flip--ruleA+ruleB--IntEqual"
ticket = "krust-confluence-..."
reason = "k-rust's consistency check leaves the flipped pair open"

[[waiver]]               # top level, any number; an obligation's: "Waived obligations", "Waivers"
check = "obligation"
item = "rule:LOOP.spin"
cites = ["requirement:LOOP.spin:held"]
reason = "a defence against a state the definition never builds"
invariant = "spin-bounded" # optional: the invariant the reason rests on
```

Every command decodes the section, and refuses a malformed one as it refuses any manifest key.
`depth` and `max_obligations` are the shorthand for every deep family (rule windows, syntax paths, equation windows): a `[coverage.<family>]` key overrides it for that family alone, and `--depth` overrides every family's depth, its own or the shorthand's (precedence: `--depth`, then `[coverage.<family>] depth`, then `[coverage] depth`; `[coverage.<family>] max_obligations`, then `[coverage] max_obligations`). A family section takes `depth`, `max_obligations` and `scope` alone; a `[coverage.requirements]` section is refused, since the requirements deepen through `mcdc` alone, and so is any other subsection the section does not know.
`scope` is a list of patterns, each `module:<glob>`, `sort:<glob>` or `label:<glob>`, the glob matching a whole name with `*` for any run of characters and `?` for any one: an item is in scope when its root (a window's first rule, a path's outermost production) matches some pattern, and without a scope every root is. A rule has no sort of its own, so `sort:` is refused for the rule windows; a pattern named twice, a pattern of another form, and a `scope` or `max_obligations` for a family computed at depth 1 (which lists nothing) are refused at their key.
`max_obligations` bounds a deep family's listing, never its universe, which is counted whatever its size ("Rule windows", "Syntax paths"): no depth is refused for its size.
The equation windows count chains of two equations at most ("Equation windows"): their own `depth` above 2 is refused, and the shorthand or `--depth` above 2 computes them at 2. Every run reports its equation edges, so their depth asks no deeper collection.
`mcdc` names rules as the document's ids do (`rule:<name>`), each once; `false` is the empty list. A name that selects no rule whose condition states requirements is refused at stage `coverage` (`mcdc-stale`) once the rules are named, before any mutant runs ("Unique-cause MC/DC").
The other commands read the depths only to collect the rule windows and syntax paths of every baseline run they make up to the deepest family's (the greatest of `[coverage] depth` and each family's own), so that their records answer `coverage`; they read nothing else of the section.

### Guard outcomes

A rewrite rule or function equation with a `requires` (not a simplification) whose status is `fired`, `matched` or `unmatched` carries `guard`: what the comparable programs' baseline runs saw of its condition (kink-flow `guards::row_guard`, from the result record's `coverage.guards`, which the baseline run collects with k-rust's `collect_guards`).

- `held_by`, `refuted_by` (with `undefined_by`, the refutations whose false conjuncts are all an undefined Boolean, and `solver_refuted_by`, those only the solver or the path condition refuted, the evaluation finding no conjunct false; any false conjunct refutes the condition, whatever the others are, since each is two-valued), `undecided_by` (`{program, causes}`, the attempt's causes: `no-solver`, `solver-unknown`, `untranslatable`, `inconsistent-path`, `solver-error`, `simplification`, `open`, and `untried` for an entry the run did not try whose solver-free evaluation left the condition open) and `stopped_by`; `never` lists `held` and `refuted` where no program saw them.
- A function equation's entries are those of every application its left-hand side matches whose deciding priority group is its own (the first, in priority order, that applies or blocks), whether or not the run tried the equation there.
  An equation states its value where its left-hand side matches, its condition holds and no higher group applies, so its condition decides something at exactly those applications; the backend tries a group's equations, and the instances of a left-hand side that matches in several ways, in an order the definition does not state, and stops at the first instance that applies, and k-rust enters every instance of the group whose match is decided and whose guard it did not decide as an untried entry (`coverage_guards_untried`, which kink-native requires of a run that collects guard outcomes), evaluated as a tried entry is, with a guard outcome classified as a tried entry's is.
  So the outcomes do not depend on the order in which the equations are declared: of `f(A) = .. requires A <Int 32768` and `f(A) = .. requires A >=Int 32768`, both are seen `held` and `refuted`, by a corpus that applies `f` on both sides, in either order.
  A lower group, `owise` included, states nothing where a higher group applies and has no entry there, and a function applied inside an untried entry's evaluation is applied by the record, not by the run, and counts for nothing; a rewrite rule has an entry only where a step tries it.
- `operands`: the written condition's nodes in preorder, each `{path, kind, connective?, operands?, text, true_by, false_by, undefined_by, undecided_by, never?}`. `path` indexes the written condition (`0` its root, `0.1` the root's second operand); a left-nested chain of one conjunction or disjunction is one node; `kind` is `conjunction`, `disjunction`, `implication`, `exclusive`, `negation`, `equals` or `atom`; `text` is the node printed as K; `never` lists `true` and `false` where no program saw them.
  Only an atom and an exclusive connective carry `never`: a conjunction is `true` where its last operand was reached `true` and `false` where some operand was reached `false`, a disjunction dually, an implication reads `notBool A orBool B`, and a negation restates its operand, so their gaps are their operands' gaps; the operands of `xorBool` and `\iff` are both reached on every entry, and its truth is a function of their joint values, which the per-node outcomes do not hold.
- A node's outcome counts only where the node is reached, in written order: in a conjunction where every operand before it is `true`, in a disjunction where every one before it is `false`. So for `A andThenBool B` the outcomes "A false", "A true and B false" and "both true" are A's `false`, B's `false` and the guard's `held`, and `andBool`, which K reads as `andThenBool` wherever either is defined, reports the same.
- An operand the solver-free evaluation leaves open is undecided with its cause (`symbolic`, `unevaluated`, `stopped`) and adds no `true` or `false`, nor any outcome to the operands after it; a `never` next to undecided entries may be the report's and not the corpus's.
- `compiled` lists, apart, the conjuncts of the loaded `requires` that are not the written condition, and `operands_reason` says why there are no operands when there are none: the sentence compiles to conditions of different shapes, or the condition binds variables of its own (one atom).
- The nodes are read from the definition: admission takes the skeleton of every guarded axiom's written `requires` from the loaded definition (kink-native `coverage::guard_skeletons`, k-rust `guard_skeletons`), the nodes a run that entered the axiom would report, so a guard no comparable program entered shows its nodes with no outcome, and what a guard can show does not depend on which programs entered it.
- `uncounted`: the outcomes the programs that are not comparable saw (`held_by`, `refuted_by`, and per node path `true_by` and `false_by`), null when none entered the condition; no outcome above counts them, and an open requirement lists them as `touched_only_by`.

The record also holds each guard's distinct valuations of its atoms with the guard outcome (`combinations`, bounded: the least ones in their order, with `combinations_truncated` where a run made more), each atom's truth under the strict reading, also where the short-circuit reading did not reach it.
Under `[coverage] mcdc` a selected rule's guard shows them as `combinations` (`{atoms, rows, truncated_by}`): `atoms` the display path of each atom of the record's combinations in preorder (`null` for an atom of a conjunct the compile added), `rows` each distinct combination of the comparable programs (`{truths, outcome, programs, flipped}`, `flipped` the outcome the condition takes with one shown atom's truth negated, evaluated on the skeleton, `null` where another atom has no two-valued truth), and `truncated_by` the programs whose record left one out; the unique-cause requirements read them ("Unique-cause MC/DC").
The requirements family reads these outcomes ("Families").
A front end that groups a guard by its own constructs (krs's `guard.krs`: the author's operands by source text, its inserted tests and a pattern's templates apart) gives the reading the family uses: its authored operands and its reading of the author's condition; a rule's `krs.status` and `krs.matched_by`, which read a sentence's match at the front end's level, take the place of `status` and `matched_by`.
The grouping's `held_by`, `refuted_by` and `never` read the author's condition alone, since a template that did not match or an inserted test that was `false` refutes nothing the author wrote: a guard with no authored conjunct has `held_by` and `refuted_by` `null` and no gap, and states no requirement (`guards::authored_condition`).
Whether a condition has an authored conjunct is a fact of the definition, so the front end groups every guard, also one no program entered: one with an authored conjunct then has `held_by` and `refuted_by` empty and `never` both outcomes.

A rule's coverage is k-rust's run coverage of each comparable program's baseline run (kink-native
`coverage`, `kink/coverage/v2` since re-pin L2-1, v3 since L2-1-tail, v4 since a rewrite rule edit is witnessed by `applied` only when it is confined to its right-hand side or `ensures`), rewrite rules and equations alike: `matched_by` lists the
programs that began to decide one of the rule's conditions for an instance whose left-hand side matched, or
applied it (k-rust `matched`), or entered its condition (an entry of its guard, tried or untried, above), and `fired_by` those that fired it: for a rewrite rule, some path of the run takes its
step (`committed`: a step built a successor of the rule that its own normalization showed defined), and for an
equation, an instance gave a result (`applied`). Since result schema v6 (KINK-R4) a rewrite rule's `fired_by` no longer
lists a program whose candidate of it was rolled back because its successor was undefined, or whose step by it was
undefined (both are in `applied`, and no path takes either): it reads the predicate `fuzz --fired` targets (k-rust
`committed`, k-rust-fuzz's goal `covered`), so a program `fuzz --fired` confirms is one `fired_by` lists, although
`fuzz` offers one program, found under its own budget, not every program `fired_by` lists.
Neither is an over-approximation of what can change a result: a
higher-priority rule whose left-hand side never matched is not matched, although its failure is what lets a
lower-priority or `owise` rule fire. The record holds the matched, applied and fired sentences (`coverage.sentences`,
`coverage.applied_sentences`, which orders `run`'s programs, and `coverage.fired_sentences`).
Since result schema v17 it also holds `coverage.bindings`, what the baseline run's fired instances bound (k-rust `collectBindings`, kink-native `ResultRun::bindings`): `operands`, per sentence `{module, index, label, symbols}`, the syntax family's production symbols that were the head of an operand of a fired instance of it, and `binders`, per template binder a front end selected and some fired instance bound, `{axiom, sentences, variable, values, truncated, nonliteral}`; null for a diagnostic run, which collects none.
Since v19 an operand head is recorded only for a variable the sentence reads beside its left-hand side, and `bindings` also holds `alternatives`, per alternative of an axiom with several that a fired instance took, `{axiom, lhs, rhs, sentences}` (`lhs` and `rhs` null where the side has one alternative).
Since v24 `bindings` also holds `paths` at a depth above 1 (above).
A `non-executable` rule is one k-rust never runs (it internalizes executable axioms only), so no program can match it:
since re-pin L2-1-tail it has status `no-coverage-signal` with reason `a non-executable rule: k-rust never runs it, so no
program can match it` (`reach` for `match` before version 7), never `unmatched`; before, it was listed `uncovered`, as a next program to write.
What coverage is meant to cover, what it is not and why, and what is not built yet are stated once in [kink's README](../../README.md#what-coverage-covers), "What coverage covers".

Exit status ("Exit status"): 0 when every program is `comparable` and meets its expectation, if it has one; 1 when an expectation is `does-not-hold` or `--verify` found a mismatch; 3 when a program is `timeout` or `unknown`, or an expectation is `inconclusive`; 2 when the manifest, the specification, a `[coverage]` value or a program is refused, a run failed, a record could not be written, or on a usage error.
An open obligation is no finding: coverage states the gap, and the corpus's author decides what to write.
A timeout or unknown program is no error: it covers nothing and cannot kill.

## `MUTATIONS.toml`

A mutation is one or more text edits of the specification's rules, applied together or not at all
(several edits make a correlated mutation), and the plausible misunderstanding of the specification it writes:

```toml
[[mutation]]
id = "add-becomes-sub"
misunderstanding = "addition evaluates as subtraction"   # required prose; `note` is its alias
expect = "kill"            # optional: "kill" or "survive", the verdict the corpus gives it
# pending = { ticket = "krust-confluence-complement-as-written", reason = "the check does not refute C against notBool C" }
                           # optional, not beside `expect`: the consistency check cannot decide the
                           # mutant until the ticket lands ("A mutation pending on a ticket")

  [[mutation.edit]]
  file = "calc.k"            # optional when the spec reads one file, or when rule is given
  rule = "add"               # optional: a rule label ("add", "CALC.add"), or a unique suffix of its components
                             # (or `production = "mul"`, a production's name: a grammar edit, below)
  line = 21                  # optional: any line inside the rule
  find = "I1 +Int I2"        # exact text, exactly once in the addressed rule
  replace = "I1 -Int I2"

  [[mutation.edit]]          # a second edit of the same mutation
  rule = "CALC.mul"
  delete = true              # removes the addressed rule
```

An edit has `find` and `replace` (`find` non-empty, `replace` may be empty), or `delete = true` (which needs `rule`, `production` or `line`).
With neither `rule` nor `line`, `find` must occur exactly once in the file, inside one rule.
A `find` may begin with the layout (spaces, tabs, newlines) just before its rule's `rule`, as when the whole indented source line is copied (`find = "  rule [add]: ..."`): layout before `rule` is no part of the rule's meaning, so when the rest of the occurrence lies inside the rule and `replace` begins with exactly the same layout, the edit is that of `find` and `replace` without it, and changes nothing outside the rule.
The occurrence is still counted on `find` as written.
A `replace` that changes that layout, any other text before `rule`, and anything past the rule's end (layout after the rule included: it is not the indentation a copied line begins with) stay `edit-outside-rule`.
A label is `MODULE.x` or the bare `x` for both of K's label forms: k-rust stores `rule [x]:` as `MODULE.x`
and `[label(x)]` as the bare `x`, and either input addresses either form in module `MODULE`.
The anchor also addresses a label it is a suffix of, in whole components, components being separated by `.` or `--` (the separator of KRS's labels):
`plus_zero` addresses `nat--plus_zero` (and `NAT.nat--plus_zero`), `mul--plus_zero` addresses `nat--mul--plus_zero`, and `zero` addresses neither.
The anchor must address exactly one label, whether as the label itself or as a suffix of it: no label takes precedence over another.
A mutation is stored and replayed after every edit of the specification, so a precedence would move an anchor silently: `plus_succ` addressing `nat--plus_succ` would move to a rule that later comes to be labelled `plus_succ`; instead the anchor is refused there, as a stale anchor is.
(`krs prove --claim` lets the whole label win, which suits a filter typed once.)
An anchor that several labels match is `ambiguous-label`, naming each with its module-qualified label (`NAT.plus_succ`, `NAT.nat--plus_succ`), the fullest anchor a label has; one that matches none is `unknown-label`, naming the labels that contain its last component.

`misunderstanding` says, in prose, which mistake an author could make that the mutation writes down: a mutation is meant to be one, a reviewer judges it by what it says, and the next program for a survivor follows from it.
It is required (`note`, its former name, is accepted as an alias; giving both is an error), and it enters no digest or key; the run document's row keeps it under `note`.
`expect` states the verdict the author claims the corpus gives the mutation, and `run` fails when the corpus does not give it.
`expect = "survive"` makes the mutation a control: a claim that no program of the corpus distinguishes the mutant from the specification, such as an edit of a cell the definition never lets a run observe.
`expect = "kill"` claims that some program does: a misunderstanding the corpus must catch.
Without `expect` the mutation is held to be killed, or accounted for ("Every survivor is accounted for"): a mutations run is a check, and a survivor nothing explains is an obligation of the corpus it does not meet, so `run` exits 1 on it, as a test runner does on a failing test while the test is being made to pass. (Until landing 7 a survivor without `expect` was read as the normal state of the loop and implied nothing; that is how an invariant every survivor should meet came to be kept outside kink.) A list has no file-level `expect` either: an expectation is a claim about one edit, and moving a mutation between files must not change it.
`run` checks the expectation against the row's status, which no schedule moves (`--full` and first-kill give one verdict), on every run, cached or live, and never from the lock:

| Status | `expect = "survive"` | `expect = "kill"` |
| --- | --- | --- |
| `killed` | unmet (1): a kill is a difference in every model, so the control's claim is false of this corpus | met |
| `survived` | met; with `horizon` or `stop_hides_edit`, met only within what the runs observed (no program observed past the horizon, or took the edited step), which the detail says, and the row keeps its action | unmet (1): the corpus misses a misunderstanding it must catch |
| `equivalent`, `unkillable` | met, and the row says it is vacuous: no program of any corpus can kill the mutant, so the control tests no observation | unmet (1): no program of any corpus can kill it |
| `timeout`, `unknown` | inconclusive (3): kink could not decide whether some program distinguishes, so the claim is neither confirmed nor refuted | inconclusive (3) |
| `not-admitted` with reason `consistency-open` | inconclusive (3): k-rust's consistency check could not decide the mutant, so the claim is neither confirmed nor refuted | inconclusive (3) |
| `invalid-mutation`, `not-admitted` (any other reason), `error` | inconclusive; the row's own status gives the run 2 (1 for a `--verify` mismatch) | the same |

A mutation that states `expect` takes no `pending` marker (refused at decode, `mutation "ID".pending`): `expect` claims the verdict the corpus gives the mutant, and `pending` that the mutant has none yet, so the two contradict each other. The table of a pending mutation is the next section's.

An unmet expectation is a finding: fix the specification, the corpus or the expectation.
An inconclusive one is no finding, since nothing shows the definition wrong, but it is no answer either: an undecided program may be exactly where a control's edit is observable.
The expectation changes no verdict and enters no digest, key, memo, outcome record or lock: adding one moves no lock line, and the lock still records the verdicts.
A run that fails on an expectation still writes its lock (without `--locked`), which states the current verdicts; the next run fails again on the same expectation.
`check --mutations` decodes `expect` (a value other than `"survive"` or `"kill"` is an error naming `mutation "ID".expect`) and checks no expectation, since it runs nothing.

`expect` may instead state the verdict per projection, a table from projection names to `"survive"` or `"kill"`:

```toml
expect = { writes = "survive", full = "kill" }   # survives under `writes`, killed under `full`
```

Each name must be a projection the flow declares (`default` for a flow that declares none) and no snapshot projection, which `run` never judges ("Kills under each projection"); a list that names another is refused by `run` and by `check --mutations` (`mutation "ID".expect.NAME: names no projection of the flow`, or ``mutation "ID".expect.NAME: `NAME` is a snapshot projection``), since its claim could never be checked.
`run` checks each against the row's entry under that projection ("Kills under each projection") by the table above, the entry's status in place of the row's (a survivor's limits being the row's `stop_hides_edit` and the horizons of the programs that agreed under that projection); an entry `undecided` is inconclusive, and so is a projection `[run] projections` does not list.
The row's `expectation` is then `{verdict, detail, projections}`: `projections` gives each named projection's `{name, verdict, detail}`, `verdict` is the worst of them (unmet, then inconclusive, then met) and `detail` the details of those with that verdict, each prefixed `under NAME: `.
The string form keeps its meaning: it is checked against the row's own status, which in a flow that declares projections is the search's own, over the union of what they observe.

Unknown keys, values of the wrong type, duplicate or empty ids, a mutation without edits and one without its misunderstanding are errors naming the key, and so is a `pending` marker that is not one ("A mutation pending on a ticket").
`testdata/flow/calc/MUTATIONS.toml`, `testdata/flow/register/MUTATIONS.toml` and `testdata/flow/markdown/MUTATIONS.toml` are complete examples.

### Every survivor is accounted for

A mutation without `expect` is held to be killed (its row's `expectation` is `{verdict, detail, implied: true}`), and a survivor is accounted for in one of three ways:
- **a proof:** kink shows that no program of any corpus can kill it (`equivalent`, `unkillable`), and the implied expectation holds;
- **a control:** the mutation states `expect = "survive"`, with the argument in its `misunderstanding`, because no corpus should kill it, such as an equivalent mutant kink cannot prove equivalent. A kill refutes the claim (the table above);
- **a waiver:** the flow states `[[waiver]] check = "mutation"` ("Waivers"), because the corpus should kill the mutation and does not yet, citing what it rests on and why, optionally with the `ticket` that will kill it. A kill makes the waiver lapse, which is good news: drop it.

A control and a waiver are opposite claims, so a mutation that states `expect` takes no waiver: `run` and `check --mutations` refuse the list (exit 2, key `waiver of mutation "ID"`). They also refuse a waiver that names no mutation of the list, since it would accept nothing unseen. One that names a mutation of another list the flow names (`[mutations] lists`) is not judged by this run, nor is one whose mutation `--only` leaves out. A waiver names a row: a generated grammar set is refused (waive one of its rows, `<set id>/...`).

| Row status | no waiver | a waiver | `pending` |
| --- | --- | --- | --- |
| `killed` | holds | holds; the waiver has `lapsed` (1) | holds; the marker has `lapsed` (1): drop it |
| `survived` | does-not-hold (1): unaccounted | `waived` (0); with `while_waived`, only while each program it names has an expectation waiver, else does-not-hold, unaccounted, and the waiver has `lapsed` (1, `expectation-restored`) | does-not-hold (1), unaccounted; the marker has `lapsed` (1) |
| `equivalent`, `unkillable` | holds | holds; the waiver has `lapsed` (1): the proof replaces it | holds; the marker has `lapsed` (1) |
| `timeout`, `unknown` | inconclusive (3) | inconclusive, `not-waived` | inconclusive (3), `not-pending` |
| `not-admitted` with reason `consistency-open` | none; the row's own status (3): the check could not decide the mutant | inconclusive, `not-waived`; the run is 2: a mutant kink did not admit has no verdict to waive | `pending` (0): the ticket accounts for it |
| `invalid-mutation`, `not-admitted` (any other reason), `error` | none; the row's own status (2) | inconclusive, `not-waived`; the run is 2 | inconclusive, `not-pending`; the row's own status (2; 1 for a `--verify` mismatch) |

The rule judges the row's own status, which in a flow that declares projections is survival under the union of their observations, and so under every one; a kill under one projection is an obligation `prune` reads ("Kill obligations under each projection"), not `run`'s finding. A waived row's `expectation` has `waiver: {cites, reason, ticket, outcome}`, with `while_waived` as written where the waiver writes it, and the run document lists the unaccounted, waived and lapsed rows (`expectations`). As `expect` does, a waiver enters no digest, key, memo, outcome record or lock, so adding one, or its `while_waived`, moves no lock line.

**A waiver that rests on a waived expectation.** A waived program kills only as "A waived program's kill" says: where its baseline is off the waiver's `reaches` it kills nothing, and where it is at it, a mutant whose ends meet the ruling is a candidate fix, never a kill, so a case whose expectation the flow waives may not kill the mutant its run would distinguish, and the survival may be accepted for that reason alone. Where the waived program does kill the mutant (its baseline at the waiver's `reaches`, the mutant's ends off the ruling), the row is `killed`, and the mutation waiver lapses as for any kill: it accepts nothing, so drop it. Such a waiver must not outlive the expectation waiver it rests on: once the expectation is restored and the mutant still survives, the mutation waiver would otherwise stay `waived`, silently, though its ground is gone. So a mutation waiver may name those programs, `while_waived = ["<program>", ...]`, and on a `survived` row it stays `waived` only while every program it names still has a `[[waiver]] check = "expectation"` in the same flow (whatever its `reaches`), matched by program id as the expectation waiver writes it. Where one has none, the waiver has lapsed: the row's implied expectation does not hold (the survivor is listed in both `unaccounted` and `lapsed`), its `waiver` carries `lapse: {reason: "expectation-restored", programs}` naming each program without one, the stderr line says so, and `run` exits 1. Its author kills the mutant with the case now that it counts, or, if it still survives for another reason, waives it afresh with a new reason. A program id that names no program, a typo, has no expectation waiver either, so it lapses on the first run, loudly. The rule is stateless: it is read against the flow's own expectation waivers on every run, and recorded nowhere. Every other status is judged as without the key: a kill, or a proof, makes the waiver lapse as it always does, with no `lapse`. `ticket` is never read for it.

#### Declared insertions

A mutation may add sentences, declared in its row, where the misunderstanding it writes is no edit of an existing rule (a reading whose default adds no sentence, so there is no rule to flip):

```toml
[[mutation]]
id = "add-doubles-left"
misunderstanding = "addition doubles its left operand"

  [[mutation.insert]]
  file = "calc.k"            # optional when one source file declares the module
  module = "CALC"            # written just before this module's `endmodule`
  text = """
  syntax Int ::= twice(Int) [function, symbol(twice)]
  rule twice(I:Int) => I *Int 2
  rule I1:Int + I2:Int => twice(I1) +Int I2 [priority(10)]
"""
```

A mutation may have insertions and no `[[mutation.edit]]`, or both (rule edits only: insertions beside a grammar edit are `insertion-refused`).
The structure check becomes: every sentence of the specification is untouched, replaced one-for-one or deleted, plus exactly the declared insertions, each new, with the program parser unchanged.
The sentences of the edited load whose span lies in a declared text are the insertions; every other sentence must pair with the specification's as without insertions, so an extra sentence no insertion declares stays `structure-changed`.
An insertion is `insertion-refused` in the syntax module or a module it imports, when it loads to no sentence or into another module, or when an inserted sentence carries a rule label or a unique id (write inserted rules unlabelled); an inserted sentence equal, up to positions, to one of the specification's or another inserted one, or a production declaring a `symbol` or `klabel` the specification declares, is `insertion-not-new`.
Each inserted sentence is an `InsertSentence` of the mutation's patch, so the mutation's digest, its memo key and the list identity cover the insertions; a mutation without insertions keeps the identity it had before they existed (`tests/all/mutation_identity.rs`).
An inserted function is read by the claim analysis as adding no value to any sort (kink-patch `fresh_function`), provided it is fresh and carries no claim: write inserted productions without `total` or `functional`, which no mutant backs (a claim the patch writes leaves the mutant `unknown`, `unsupported-claims`).

#### A mutation pending on a ticket

A mutant k-rust's consistency check cannot decide is `not-admitted` with reason `consistency-open`: two of its function's equations apply at one instance and the check neither shows that they agree there nor that they differ, so the mutant may have no model and no run of it would mean anything. The row has no answer, 3, whose meaning is "retry with more budget or another approach" ("Exit status"). Where the author knows that no retry helps until the check itself can decide such a pair, the mutation says so and names the work:

```toml
[[mutation]]
id = "pos-widened"
misunderstanding = "pos also applies to -5 .. -1, where neg gives -1: two values for one input"
pending = { ticket = "krust-confluence-complement-as-written", reason = "the check does not refute C against notBool C" }
```

- **It changes no verdict.** The marker is kept beside the mutation, not in it (`MutationList::pending`), so resolution, the digests, the cache keys, the memos, the outcome records and the lock never read it: the mutation runs exactly as without it, and adding or removing it moves no lock line, as `expect` moves none.
- **It holds on a `consistency-open` row:** the row's `expectation` is `{verdict: "pending", detail, implied: true, pending: {ticket, reason, outcome: "pending", detail}}`, and the row gives 0 in place of 3. The exit status is the caller's next step, and the next step for this row is already written down: the ticket's work, which no retry of the run replaces. So 0 is honest for the same reason `coverage` accepts an incomplete end only with a ticket ("Declared ends", `unticketed-end`): the silence is accounted for by named work, and it stays visible. The row is never counted killed, waived or accounted for by a verdict (it is in none of `expectations`' lists), `counts` still counts it `not-admitted`, and the mutation score, which counts verdicts, leaves it out of both its numerator and its denominator, as it leaves every `not-admitted` row. The document lists it, with its ticket, in `pending` (`{count, rows: [{id, ticket}], lapsed: [{id, ticket}]}`, present only where a marker names a row of the run).
- **It lapses on a verdict** (`killed`, `survived`, `equivalent`, `unkillable`): the check decided the mutant, so the work the ticket names appears to have landed, and the marker accounts for nothing. That is a finding, 1, with a stderr line (`mutation ID: it is pending on `TICKET`, but the mutant now has a verdict (STATUS): the ticket appears to have landed, so drop `pending``), and the row is listed in `pending.lapsed`. The row keeps its verdict and its expectation as without the marker (a survivor nothing else accounts for is still unaccounted), since the marker never claimed a verdict.
- **Any other row keeps its own status** (`not-pending`): `inconsistent-mutant`, where the check shows a pair to differ, is the author's error, 2, and a ticket about undecided pairs does not excuse it; another refusal, `invalid-mutation` and `error` stay 2 (1 for a `--verify` mismatch); `timeout` and `unknown` stay 3, since they are no answer for another reason than the one the ticket names. A row with no expectation is given an inconclusive one, as a waived row is, which moves no status that 2 or 1 already gives.

The marker is refused at decode, exit 2, naming `mutation "ID".pending` or the key under it: a value that is not a table, a key other than `ticket` and `reason`, a missing or blank (empty or whitespace) `ticket` or `reason` (a blank ticket names no work, and a blank reason says nothing a reviewer can judge), a marker beside `expect` (the opposite claim, above), and one on a generated grammar set (its rows are judged one by one). A marker on a mutation that a `[[waiver]] check = "mutation"` also names is refused where the list is read with its flow, at the same key: a waiver accepts a survival, which is a verdict, and a pending row has none, so the two cannot both be about one row. `run` and `check --mutations` refuse alike; `check` checks nothing else of a marker, since it runs nothing.

### Grammar edits

An edit may edit a grammar declaration instead of a rule (PJ-34): a `syntax` declaration of productions (a token definition among them), `syntax priority`, `syntax left|right|non-assoc` or `syntax lexical`.
It is addressed by `production = NAME`, a production's name, or by a `line` or a `find` inside the declaration and inside no rule; `rule` and `production` exclude each other.
A production's name is its label: the `symbol` (or `klabel`) it declares, else the label K derives from its text (`_+__D-SYNTAX_Exp_Exp_Exp`), matched as `rule` matches a label.
A separate key keeps rule anchors as they were: K writes a rule label and a production symbol alike (`rule [add]` and `symbol(add)`), and an anchor naming two sentences is refused.
Every constructor production KRS emits declares the symbol KRS derives from the production's own item (`lowerCamel(Enum)` and the variant, `natSyntaxSucc` for `NatSyntax::Succ`), which no other production has, so it is anchored by item as a rule is; a token or bracket production KRS emits declares none, and is addressed by `line` or `find` inside its declaration.

```toml
  [[mutation.edit]]
  production = "mul"
  find = "[left, symbol(mul)]"     # once in the declaration that declares `mul`
  replace = "[right, symbol(mul)]"
```

A `syntax` declaration lowers to several sentences: one per production, a priority sentence for its `>`, an associativity sentence for each `left:` group and each `[left]` attribute; the parser reads priority and associativity only from those sentences.
An edit therefore edits the whole declaration: `find` occurs exactly once in the declaration (not only in the production), and the edit may change, add or remove any sentence the declaration lowers to (`[left]` removed deletes its associativity sentence; `>` made `|` changes the priority sentence).
`delete = true` deletes the whole declaration; a declaration of several productions is refused (`structure-changed`): remove one alternative by a find/replace of its text and its `|` or `>`.
A mutation may edit rules beside grammar declarations (work package PJ-35).

A grammar mutant changes which program text parses to which term, and the rules it does not edit keep their terms: the mutant is the baseline with its grammar sentences replaced, whose unedited rules are the baseline's.
A grammar edit is therefore not read by an edited load, which would parse every rule again under the edited grammar (a rule that uses an edited literal would not load):
every source file's K view, the edited views in place of the edited files, is read by k-rust's outer parser and lowered as one source set, which parses no rule's body. Then:

- each edited file has the baseline's modules, imports and requires, and its declarations less the deleted ones, of the same kinds, each unedited one where the edits move it and each edited one starting where they move it and ending there or earlier by whitespace (`structure-changed`, `span-changed`);
- every declaration no edit edits lowers as before (a tag of a priority declaration elsewhere could otherwise resolve differently: `structure-changed`), and the loaded specification's sentences of each edited declaration are what the outer lowering reads from its text (`unread-declaration`: a sort synonym, which the load resolves after lowering, is such a case; so is a priority or associativity declaration that names a tag declared only in the prelude);
- the sentences of each edited declaration are paired before and after by kind, productions by label and the others by equality, then in order: a pair that differs is replaced, a baseline sentence left over deleted, an edited one left over inserted at its module's end;
  a production that declares no `symbol` or `klabel` keeps the baseline's label, and its declaration's priority and associativity tags name it so, since the label K derives from the literals names the constructor the rules' terms use and the edit changes its text, not the constructor (refused, `structure-changed`, when another production already has the derived label); a declared label the edit changes is `label-changed`;
- the patch applies (a definition that does not resolve is `edited-load-failed`) and its mutant gives a program parser for the syntax module (kink-patch `Mutant::program_parser`): otherwise `no-program-parser`, with k-rust's reason (an invalid regex, a token two productions rank differently, a priority cycle);
- a rule edited beside the grammar edits is, in the pairing and span checks above, the declaration its text is, and its text after the edits is parsed under the mutant's grammar, since an edited rule may use the edited syntax: the parse the load makes of every rule, with the rule grammar of its module (k-rust `parse_rule_content`), over the baseline with the grammar edits applied.
  That reading is checked on the rule before the edits, which parsed so under the specification's grammar must be the loaded rule (`unread-declaration`); an edited rule that does not parse under the mutant's grammar is `edited-load-failed`, one that is no longer one rule `structure-changed`, a changed label `label-changed`, and one equal to the baseline's up to positions `no-change`.
  Its replacement, or its deletion, joins the patch, which is admitted again as above; every rule the mutation does not edit keeps the specification's term.

`check --mutations` shows a resolved grammar mutation as it shows a rule mutation (an edited rule's entry as a rule mutation's, beside the grammar entries, in sentence order): its `rules` entry has `kind: "grammar"`, the addressed item's sentence (`module`, `index`), the production's name as `label` (null for a declaration that names none), and the declaration's lines and text before and after (`after` null for a deleted declaration).
A patch that replaces a production in place (a literal, a regex or an attribute changed, the label kept) changes the production's content identity, so kink-patch points every term built with the baseline's production at the replacement, in each module that sees the replacement and no longer sees the replaced production: a rule's term is the same constructor's application, and keeps its term.
A deleted production's terms are not pointed anywhere: a mutant whose rule still applies a production it does not declare where the rule is (kink-patch `Mutant::dangling_applications`) is `not-admitted` (`rejected`, the reason compilation's refusal gives), the detail naming the applications, before anything compiles or runs it.

`run` judges every mutant by one judgement (work packages PJ-34, PJ-35): each case is parsed again under the mutant's grammar (`kink_flow::reparse`), then the cases both grammars parse are run, each from the configuration the mutant's own grammar gives it, and a difference of the runs kills, whatever its cause.
A program's parse is k-rust's assembly, which reads the grammar sentences and the macro rules, with which it expands the program's macros: every rule that carries `macro`, `macro-rec`, `alias` or `alias-rec`, or whose left-hand side's head is a production with one (expansion applies only such rules).
A rule mutant whose patch writes no such rule, before or after its edit, has the specification's input pipeline: every case parses alike and every program stating `rejected = "parse"` is rejected alike, so its reparse is skipped (never built), every program of O runs from the specification's configuration, and its row is the search's, with no `grammar` or `direction` member.
A rule mutant that edits a macro or alias rule is judged as a grammar mutant is, from the reparse on (a case whose expansion differs runs from the mutant's configuration), and is refused where a grammar mutant is (`grammar-not-run`, below); its row has `grammar` and `direction`, and a survivor of it is no grammar target, since it edits no declaration (its action is a rule survivor's).
Its outcome records are keyed by its patch's identity wrapped as `{reparsed: identity}`, so a record made before the reparse, of a run from the specification's configuration, is not served for it.
The mutant's input grammar is built once per mutation from the mutant's definition, with the specification's modules, configuration variables and start sort, which no grammar edit changes; the specification's own grammar is never replaced.
Each case's initial configuration is assembled again from its inputs as admission read them, its program text and every `variables` text, and compared with the baseline's:

| Case | Mutant's reparse | Verdict |
|---|---|---|
| a program of O (a comparable program) | the baseline's initial configuration (`same`) | judged by the mutant's run of the baseline's test case, which is its own parse of the program, as for a rule mutation: a kill is direction `runs-differently` |
| a program of O | rejected at parse (an ambiguous text is rejected) | killed, direction `mutant-rejects`, where the baseline accepts the program; agrees, and is not run, where the baseline rejects it; `unknown` (`grammar-acceptance-not-decided`; an `accepts` projection names `no-finished-end` where a gap without a declared `finished` end is why) where whether it accepts is not decided, as where the baseline's run takes an undefined step beside ends it accepts at |
| a program of O | another concrete configuration (`different`) | judged by the mutant's run from that configuration beside the baseline's run of its own test case: a kill is direction `parses-differently` |
| a program stating `expect = { rejected = "parse" }`, met | rejected at parse | agrees |
| a program stating `expect = { rejected = "parse" }`, met | another concrete configuration | judged by the mutant's run alone from that configuration, with no run of the specification: killed, direction `mutant-accepts`, where the mutant's whole pipeline accepts it; agrees where it rejects it; `unknown` (`grammar-mutant-acceptance-not-decided`) where whether it accepts is not decided |
| either | refused otherwise (no parser for a variable's module, a missing variable, a text k-rust's checked inference does not decide, a text whose lexing k-rust stops at a token that may depend on an open point of K's text), or a configuration that is not concrete | `unknown` (`grammar-mutant-refuses`) |

Acceptance is the whole pipeline's and ignores the stage (projections package, D2): the baseline accepts a program when its run's ends are accepted, by the rule of `compare`'s acceptance view (an end reached at the `[stop]`, or of a declared `finished` class), so in a flow that declares no ends a mutant that fails to parse a program is killed by it only where the program's every end is reached at the `[stop]`; a parse-stage difference alone kills nothing.
The baseline rejects it by the same rule (every end of a declared `refused` class, or a gap where the definition declares a `finished` end), so without a `finished` end a gap is no rejection and such a program is `unknown`, not an agreement.
The direction of a kill is a fact of its witness, never of the edit's form.
A program stating `rejected = "input"`, an unmet statement, and a program that is not comparable are not parsed again: the first is rejected by the decoder on both sides, which reads no grammar of the mutant, and the others kill no mutant.
The row's cases are in its grammar order: O's order, then the stated programs in corpus order.
The row is killed by the recorded killer while it kills, else by the first kill in that order, and O is decided first: by the first killing program of O the reparse decides (`killer_source` `reparse`, the mutant compiled and nothing run), else by the search below.
The stated programs are run alone only where O kills nothing (below), and a recorded killer that is a stated program is run first.
The row is `unknown` with the first undecided case's reason while a case is undecided and none kills; a mutant that does not compile is `not-admitted` (`rejected`) whatever its cases parse to, and an empty O and a baseline with unassumed findings give the rows they give a rule mutation (`no-comparable-program`, `baseline-findings`).
Otherwise every case agrees or is run.
A program of O both sides reject agrees with no run, and the call leaves it out, since the mutant's pipeline never runs it (it does not parse it); where every program of O so agrees, no call is made and O survives (the mutant must compile, else `not-admitted`).
The search judges the mutant's runs of the other programs of O as for a rule mutation (the outcome cache included): a program parsed alike runs the baseline's test case on both sides, and one parsed to another configuration runs that configuration on the mutant's side and the baseline's test case on the baseline's (kink-campaign `run_campaign_multi_started`), so the baseline's run, its record and the drift check stay the baseline's, and the mutant's run is bounded by the polls of the baseline's run of its own test case.
The mutant's configuration passes on the mutant's definition the input check a baseline's passes; one it refuses fails the program's mutant run (failure `input-refused`, `unknown`), never a kill or an agreement, and the run judges its exclusions and a start with no value on the mutant's definition, as any mutant run.
The call's row is read for a grammar mutant: a kill is killed, with the search's killer and `killer_source`, direction `parses-differently` by a program parsed to another configuration (both parse it, to different terms, and the runs differ under the run's slots) and `runs-differently` by a program both grammars parse alike (both parse it to one term, and the runs differ: an edited rule, a production attribute that reaches the compiled semantics, or a hook that reads the grammar at run time); a kill by any other program, which the call does not run, is `unknown` (`grammar-killer-not-a-case`); a mutant whose compilation is the baseline's runs no test, so it is `survived` (`same-parse-equivalent-compilation`, never `equivalent`, since its parser differs) where every case parses alike, and `unknown` (`grammar-run-not-supported`) where a program is parsed to another configuration.
A kill states only that the specification's observation of the program and the mutant's differ, whatever the cause ("trust.md", "What a kill trusts").
A `strict` or `seqstrict` edit of a production (`find = "strict(1)"`, `replace = "strict"`) is such a grammar mutation: it changes no parse, so every case is `same`, and its mutant runs with the heating and cooling rules of its own strictness, so an evaluation-order or short-circuit misunderstanding is killed `runs-differently` by a case whose run reaches the position (on IMP, `&&` made strict in both operands by `int x; if (2 <= 1 && 1 / 0 <= 1) {} else {}`).
Its claim removal withdraws nothing where both definitions keep a strict production with two or more nonterminals and no context of the edited production shares its freezer's name with another (a written `context` of the same head and hole position), and the comparison reads an end holding a freezer only one side declares, as a run stuck in a position strict on one side only leaves it (a mutant end under the specification's definition, or a specification end under the mutant's), as a value; a freezer whose name may denote another context on the other side (a written `context` of the same head and hole position) is not read so, and its slot is `unknown` ("trust.md", the freezer premise and the freezer reading).

A stated program the mutant's grammar parses has no run of the specification, whose statement says it has no state to run, and it is never in O, a call over O or a rule mutant's run.
Where O kills nothing (the row is `survived`, `unknown` or `timeout`, a row the reparse leaves undecided included), the mutant runs alone on each such program from the configuration its grammar gives (kink-campaign `run_mutant_alone`), in one call per mutation: the mutant's input check, its run on the claim-free mutant bounded by the corpus's floor of polls (there is no specification run to scale), and its ends judged under the specification's definition.
The run's acceptance is read by the rule of the specification's side (`accepts` projection; `kink_flow::projected::mutant_acceptance`): every end reached at the `[stop]` or of a declared `finished` class accepts, every refused end rejects, a gap (an end off the `[stop]` of no declared class) rejects where the definition declares a `finished` end, and anything else (a gap where it declares none, a run a bound cut, an undecided leaf, no listed end, an undefined step beside an accepting end, a failed run) is not decided.
So in a flow that declares no `finished` end only a `[stop]` the mutant's run reaches, or a declared refused end, decides it.
The first stated program the mutant accepts kills the row, direction `mutant-accepts`, `killer_source` `alone`; a survivor some stated program leaves undecided is `unknown` (`grammar-mutant-acceptance-not-decided`; an `accepts` projection names `no-finished-end` where a gap without a declared `finished` end is why), a program the run alone gave no evidence of among them.
A mutant that compiles to the specification's definition (an edit only the program parser reads, such as a token's regex loosened) runs each such program alone on that definition, which is its own: its compiled semantics is the specification's, so it withdraws no claim and runs a start as the specification's definition does, and only its parser, which gave the start, differs.
So a malformed case kills a widening confined to the lexer where the mutant's pipeline accepts it, as it kills any other widening.
Each run alone is an executed entry with `alone` true, `acceptance` (`accepted`, `rejected` or null) and the outcome `distinguish` (a kill), `agree`, `unknown`, `timeout` or the failure's, and its call is listed in `calls` with `alone` true; the runs alone are made again by every command (they are not in the outcome cache), so a warm row equals the cold one.
The row carries `grammar`, each case's `{program, stated, reparse, verdict, direction, reason, detail}`, and `direction` (null unless killed); the lock records the status and the killer, as for a rule mutation.
A grammar mutation survives when every case agrees (status `survived`; an `unknown` row is undecided, not a survivor).
Its survival names a case the corpus lacks, one whose parse differs under the mutant: where the mutant adds texts, a malformed case, a program stating `expect = { rejected = "parse" }` whose text the mutant's grammar parses and the specification's does not, as a rule survivor names a missing valid case.
The run document lists each such row in `grammar_targets` (`{mutation, declarations, rejected, action}`: the declaration before and after the edit, the programs stating `rejected = "parse"` the mutant rejects too, and what to write), and the row's `action` says the same.
The edit's form does not decide which case is missing (the direction of a kill is its witness's), so every grammar survivor is listed, and the case may also be a program the specification accepts and the mutant parses apart.
A stated program the mutant parses is run on the mutant alone (above): where the mutant's pipeline accepts it, the row is killed (`mutant-accepts`) and is no target; where whether it accepts is not decided, the row is `unknown` (`grammar-mutant-acceptance-not-decided`), not a survivor; so a survivor's stated programs are ones the mutant rejects too, at parse or later.
A survivor no case can tell apart is one whose added texts every later layer of the mutant rejects (a production the edit adds that no rule reads and no macro expands away: a run that must evaluate it stops there, at an end outside the accepted ones): acceptance is the whole pipeline's, so the mutant is the specification at the language level, and is argued as a rule survivor is (`expect = "survive"`).

kink-patch generates a default set of grammar mutants (`GrammarForm::DEFAULT`, `generate_default_grammar`): the widening forms (an alternative added without a literal, `alternative-without-terminal`; a token loosened, `loosen-regex`, `drop-anchor`) and token-level narrowing (`narrow-regex`), since valid cases are forced by rule and syntax coverage and malformed cases by nothing, and a narrowed token's edge is held by no case coverage forces.
A widening is worth generating only where the text it adds means an existing construct: text that every later layer rejects is the specification at the language level (D2).
So `alternative-without-terminal` inserts the production's copy without the literal as a macro of the production (`macro`, with the rule rewriting the copy's application to the production's with the same arguments), and its text parses to the production's own construct once macros are expanded: `n = 1` without its `;` is IMP's assignment, which a malformed case `n = 1` kills where acceptance is decided.
No form inserts a copy at another sort: its text would parse to a fresh constructor no rule reads, and no macro can give it a meaning, since a term of the other sort that is the production's application exists only where the production's sort is below it, and there the text already parses.
Deleting a production and changing or dropping a literal (the old text is gone, and closed syntax coverage forces cases that write it) and editing a priority or associativity declaration (cases the specification accepts, parsed apart or made ambiguous, tell it apart) are off by default.
A list runs the default set, or the forms it names, by naming them ("A generated grammar set", below).
`run` judges a grammar mutation (or a rule mutation of a macro or alias rule) in its search: first-kill or `--full`, with or without `--verify`, in a flow with or without `[[projection]]`.
So does a kill cell asked alone, the full row over an O that holds one case (`admit --mutations`): its cases are that program's alone, a program of O judged as above, or a program stating `expect = { rejected = "parse" }` judged by the mutant's run alone (its O empty, under the corpus's floor of polls, which a cell does not change), and a mutant that edits no grammar and no macro rule has no cell of such a program, since its pipeline rejects it as the specification's does.
Coverage flips and a `fuzz` kill job give it `error` with reason `grammar-not-run`, not a verdict and not a fault of the mutation, and compile or run nothing for it:

- `run --verify` re-derives a grammar row as a rule row: its calls run each program parsed apart from the mutant's configuration, as the search's did, the reparse is made again by every command and the runs alone are never cached, so every record the row read is compared with a live run of the same configuration.
- `run --full` gives a grammar row the first-kill row's status, killer, reason and direction, so the two write one lock ("The corpus record"): the reparse decides first, and a row a case of which the reparse leaves undecided is `unknown` without asking O, so a full row keeps that status even where one of its run cells kills.
  Its cells are every case's: every program of O both grammars parse runs in one call, also where the reparse decided the status, and every stated program the mutant's grammar parses runs alone.
  `killed_by` lists every case whose cell kills, in the row's grammar order (a reparse kill, a run that distinguishes, a run alone that accepts); `executed` holds the run cells in corpus order, then the runs alone; a case the reparse decides has no executed entry, and its cell is its `grammar` verdict (the matrix's `undecided` lists a case whose reparse is `unknown`).
- In a flow that declares `[[projection]]`, the row's own status is judged as in a flow without projections over the same slots, and nothing judged under a projection moves it.
  Each listed projection is judged over the cases its domain holds ("Kills under each projection"):
  - A verdict the reparse or a run alone decides from acceptance alone (`mutant-rejects`, `mutant-accepts`, an agreement of two rejections, an `unknown` reason of either) holds under every projection `run` judges whose domain holds the case: a program rejected at parse has no end, no trace and is not accepted, so every projection tells it from one that is accepted.
  - A program both grammars parse is judged by the projection's comparison of the two runs, as a rule mutant's runs are, each run from the configuration its side's grammar gives it: a kill is `parses-differently` where the two parses differ and `runs-differently` where they are alike, and a different parse alone kills nothing.
  - The projection's status follows the row's rule over those cases: its recorded killer while it kills ("The corpus record"); else, of O, the first reparse kill of its domain in O's order; else `unknown` where the reparse leaves a case of its domain undecided; else a survivor where both sides reject every program of O of its domain; else the search under the projections over the programs of its domain both grammars parse, with tier 1's rule; a domain holding no case is `error` (`no-comparable-program`), as for a rule mutation, and one holding stated programs alone is judged on them, its O part killing nothing.
    Where its O kills nothing, the first stated program of its domain the mutant's run alone accepts kills it (`mutant-accepts`), and a survivor some stated program of its domain leaves undecided is `unknown`.
  - A projection judged as the run's own with no `domain` has the row's status, killer, reason and direction; a projection `run` does not judge has its `unknown`, as for a rule mutation; a row whose status no program decides (`not-admitted`, a corpus error, a mutant-scope failure, `same-parse-equivalent-compilation`, `grammar-run-not-supported`) has its status under every projection.
  - Each `projections` entry of a grammar row has `direction`, null unless the mutation is killed under that projection.
  - The search under the projections runs each program parsed apart from the mutant's configuration; where the reparse decided the row with no call, it makes the calls a projection needs, and a mutant-scope failure that stops such a call gives the projections that needed it the status a grammar row's call gives (`survived` with `same-parse-equivalent-compilation`, or `unknown`).
    The runs alone are made once per mutation, where the row or a projection needs them; those made only for projections are listed in the row's `projection_search` (`calls` with `alone` true, `executed`), never in its own `executed` or `calls`, and a corpus error of them is `projection_search.error`.
- `prune` reads a grammar row whole and asks none of its cells ("Grammar mutations" under `prune`).
- A `fuzz` kill job fills a template's holes on its term, which no grammar of the mutant parses, and a search near a grammar's boundary is a later work item; a mutation of a macro rule is refused there before the campaign, ahead of its assembly check (`mutant-assembly-differs`).
- Coverage flips edit rules, so no flip is a grammar mutation; the refusal guards it.
The krs front end judges each sentence a grammar edit of `definition.k` changes by what it does to the parse function (decision M1, the grammar ruling).
Editable, in the program grammar's modules (`<MAIN>-SYNTAX` and its imports): a production's literals, nonterminal sorts and result sort, its `group`, `left`, `right`, `non-assoc`, `avoid`, `prefer`, `bracket`, `token` and `prec`, the syntax of a function declared there, a priority or associativity sentence, and an added or removed production.
`format`, `color` and `colors` only print: a `format` the mutant writes must compile, each `%N` at most the production's item count (`derived-mismatch`).
A constructor's `strict` or `seqstrict`, which KRS authors (`#[k::strict]`, `#[k::seqstrict]`) and never inserts, is editable on a production with a `symbol` and no meaning attribute besides `strict`, `seqstrict` and `result`, no list item: its positions, `strict` for `seqstrict` or back, strictness removed or added, `result` and every other attribute left as they are.
Each position must name a nonterminal of the mutant's production, once, not of sort `K` (else KRS's code, `krs::syntax::invalid-strictness` or `krs::analysis::invalid-strictness`), checked where the strictness changes and where a strict production's arguments change (their sorts, number or list-ness), so an edit of a kept strictness's arguments is checked too; there a strict production with a list item, and a strictness naming a context alias, is `not-judged`. A kept strictness over unchanged arguments (a list's separator edited, say) is the specification's and is not checked again.
A strictness written another way that lowers to the same evaluation contexts (`strict` and every position written out, `strict`'s positions reordered, a `seqstrict` of one position and that position's `strict`: k-rust's contexts are named by the production and the position, and only `seqstrict` makes one require the earlier positions to be results) is refused `no-parse-change` where nothing else of the production changes.
A strictness edit beside a parse edit of the same production is admitted; kink-patch then withdraws the production's claims (its strictness-only reading does not apply), the cautious direction.
KRS writes `result(R)` beside every strictness; k-rust reads a production's `result` only to lower that production's strictness, its contexts' result sort being `KResult` where none is written, and emits it to no KORE, so a strictness removed with `result` kept compiles as the source without the attribute, and one added without `result` as the reference form `#[k::strict(sequence = [..], result = k::KResult)]`.
The `symbol` is kept (`label-changed`); any other attribute (`result`, `hybrid`, `function`, `private`, `klabel` on an added production, ...), a new subsort, a parametric declaration or `syntax lexical` (not judged yet), an ambiguous change of productions with no symbol, and any change in a module the program grammar does not import is `not-judged`, whatever else the mutation changes.
A mutation whose changes are print-only (`format` or colors, or the tags of a group reordered) is refused `no-parse-change`.
A mutation that edits grammar declarations and rules together has each sentence judged by its own rule and is admitted only when every sentence is: its grammar declarations as above, on the specification with only their edits applied, and each rule by the re-derivation of a rule mutation, its text and authored content read under the mutant's grammar (KRS renders a rule's constructors in their concrete syntax, so an edited rule may be written in the mutant's syntax) and KRS's rendering under the specification's; a print-only grammar half beside a rule edit is `no-parse-change`, and a rule half equal to the specification up to renaming beside a grammar edit is `no-change`.

### A generated grammar set

A `[[mutation]]` with `grammar` names a generated set of grammar mutations instead of writing edits:

```toml
[[mutation]]
id = "grammar"
grammar = "default"     # the default set (kink-patch GrammarForm::DEFAULT)
note = "..."            # optional: prefixes every row's note

[[mutation]]
id = "literals"
grammar = { forms = ["alternative-without-terminal", "drop-terminal", "change-terminal"] }
```

`grammar = "default"` is the default forms (`alternative-without-terminal`, `loosen-regex`, `narrow-regex`, `drop-anchor`).
`grammar = { forms = [...] }` names the forms, any of kink-patch's: those four, `drop-terminal`, `change-terminal`, `delete-production`, `merge-priority-groups`, `swap-priority-groups`, `change-associativity` and `delete-relation`.
Each gives grammar mutants judged as any grammar mutation, whose kill direction is the witness's; the forms the default leaves out are left out because coverage or valid cases already tell them apart, not because they cannot be judged.
The list is not empty and names each form once; an unknown form, a repeated one, or another key is a decode error that lists the forms.
The forms are generated in kink-patch's order whatever order the list writes, so `grammar = "default"` gives the rows of `forms` naming the default forms.
There is no site selector: the sites are those below, and `--only` selects rows.
It has no `[[mutation.edit]]` and no `expect` (one claim cannot hold for every row it gives).
Once the specification is admitted, it expands into one mutation per patch its forms generate, each a row of `check --mutations` and of `run` after the written mutations, in the set's order (forms in kink-patch's order, then sites in definition order).
The sites are the authored grammar sentences of the syntax module and of every module it imports, transitively: programs are parsed with that grammar, so a sentence outside it changes no case's parse.
A builtin module's sentences (K's own, such as `INT-SYNTAX`'s token) are no site, even where the syntax module imports them: their grammar is K's, shared by every definition that imports it, so a definition that wants its tokens mutated declares its own.
A variant that does not apply or gives no program parser for the syntax module is no mutant and gets no row; `check` lists it.
Each form's entry in `check`'s `grammar_sets` (`{form, effect, rows, rejected, no_rows}`) says why the form gives no row where it gives none: `no_rows` is `{reason, detail}`, the first of `every-variant-rejected` (it generated variants, each in `rejected` with kink-patch's reason), `no-variant` (the modules have authored sentences of the form's kind and the form writes no variant at any of them: a production with `format` for `drop-terminal`, a production a rule is built with for `delete-production`, a regex with no line anchor for `drop-anchor`, ...), `no-authored-site` (the modules' only sentences of the form's kind are a builtin module's or generated ones, as the regex forms find where the only tokens are `INT-SYNTAX`'s) and `no-site` (the modules have none of the form's kind); it is null where the form gives a row.

A set targets the grammar of a language people write, whose cases are texts a person may get wrong.
On a machine encoding (a serialization another tool writes, which no person edits), a mutant that drops, loosens or adds an alternative without a terminal accepts more texts, and only a case whose text is malformed, one the encoder never writes, shows the difference: so most rows are expected to survive a corpus of well-formed texts, and each survivor asks for a hand-written malformed text (a parse negative, `expect = { rejected = "parse" }`, "Programs rejected before they run").
For such a grammar, name the forms worth running (`grammar = { forms = [...] }`) and select rows with `--only`.
Each row is judged as a written grammar mutation is ("Grammar edits"): by `run`'s search (first-kill or `--full`, with or without `--verify` and `[[projection]]`), and refused `grammar-not-run` elsewhere.
Its `rules` entry (`kind: "grammar"`) gives the site sentence's text as `before`, and as `after` a description of what the patch writes, the edited or inserted sentence rendered as K (k-rust prints no production), not a text the list could write.
For `alternative-without-terminal`, `after` is the site followed by the macro copy and its rule.
Its note says what the form does at the site, and its `generated` member is `{set, grammar, form, effect, site, variant}`, `grammar` the value as written (`"default"` or `{"forms": [...]}`).

A row's id is `<set>/<form>/<module>/<site>/<variant>`, for example `grammar/alternative-without-terminal/GRAMMAR-SYNTAX/print/2`:
the site is a production's label, `lexical-<Name>` for a lexical declaration, `<Sort>-token-<the first 8 hex digits of the SHA-256 of its regex>` for a token with no label, `priority-<the same of its groups>` for a priority declaration and `<left|right|non-assoc>-<the same of its tags>` for an associativity declaration (two sites with one key in a module take `#2`, `#3`);
the variant is `start` or `end` for `drop-anchor`, `<item>.<literal>` for `change-terminal` (the literal it writes, percent-encoded outside `[A-Za-z0-9_-]`), the associativity set for `change-associativity`, `whole` for a deletion, and otherwise kink-patch's variant path joined by `.` (the dropped terminal's item index; a regex node's preorder index and the choice made there; a group boundary).
No part is a sentence's position, so an edit elsewhere in the definition keeps every row's id, and with it its lock row ("The corpus record"); an edit of the site itself may give the id to another mutant, whose recorded killer is kept only while it kills.
Two rows of a set never have one id.
After the set's id, a row's id is the form, the module, the site and the variant; a form's name and a K module's name hold no `/`, and neither does a variant (numbers joined by `.`, `start`, `end`, `whole`, an associativity, or `<item>.` and a literal percent-encoded outside `[A-Za-z0-9_-]`), so the id gives back the form and the module from the left, the variant from the right and the site between them, even a label that holds `/`.
At one form and site the variants differ (distinct paths, or at one item distinct literals; one patch from several origins is one row).
In one module the sites' keys differ: equal keys (two tokens of one sort and regex, a shared hash prefix, a label spelt as another kind's key) take `#2`, `#3`, and a key that is still another site's (a label that is itself `x#2` beside two sites keyed `x`) stays with the first site in module order while each later one takes the smallest `#N` appended to it that no site of the module has, so a key one site has never moves (such a set was refused `grammar-set-id-collision` before, so no lock holds a moved id).
A row's outcome records are keyed by its patch, as every mutation's are; its rows are made again by every command, and an inserted alternative, as a written insertion, has no tier-1 record.
`--only SET` selects every row of the set (nothing where it expands into none), and `--only ROW` one row (the command line accepts any id under `SET/`, since only the expansion knows the rows; one that names no row selects nothing).

A KRS flow gets no row: its front end judges a written grammar edit, but not a generated row, which has no text edit to judge, and an unjudged row would run, so the set is one row refused `grammar-set-not-judged`.
A set one of whose rows has the id of another mutation of the list is one row refused `grammar-set-id-collision`.

### A mutations directory

Every command that reads a mutation list (`check --mutations`, `run`, `fuzz --mutations`) takes a file or a directory.
A directory, such as a KRS package's `kink/mutations/`, holds one `<topic>.toml` per topic, each with one or more `[[mutation]]` in the format above:

```text
kink/mutations/add-carry.toml    [[mutation]] id = "ge" ...   -> mutation add-carry/ge
kink/mutations/add-carry.toml    [[mutation]] id = "gt" ...   -> mutation add-carry/gt
kink/mutations/sub-borrow.toml   [[mutation]] id = "lt" ...   -> mutation sub-borrow/lt
```

Every regular file directly in the directory whose name ends in `.toml` and does not start with `.` is read, in byte order of the names; subdirectories and other files are not.
A mutation's id is qualified by its file's stem, `<stem>/<id>`, so that ids are unique across files (a stem holds no `/`) and agents adding mutations to separate files never conflict; `--only` and `--kill` take the qualified id.
An error names the file (`add-carry.toml: mutation "ge".edit[0]: ...`).
The id names the row and the lock's record of the mutation ("The corpus record"): a mutation resolves and is cached the same under either id, and a renamed id is a new row of the lock.

### Markdown sources: the K view

Every text an edit addresses, every occurrence count, every line and every rule text the report shows
is in the file's **K view**, the text k-rust parsed: a `.k` file's text, or for a `.md` file the extraction
of the fences `spec.md_selector` selects, in which prose and fence lines are whitespace.
Lines are the Markdown file's lines and columns on code lines are its columns, so `line` is the line an editor shows;
a `find` that occurs only in prose is `find-not-found`, and `before`/`after` are K text.
kink-flow never edits the Markdown file: the edits apply to the K view, and the edited view is loaded as a new
Markdown text with one fence around it (the envelope), which k-rust's extractor must turn back into the edited view.
`testdata/flow/markdown/spec.md` is a literate example, and `spec-view.k` beside it is its K view written as a `.k` file.

Resolution (`kink_flow::mutation::resolve`) builds the K view of each source file it touches and checks it against
the baseline's source table (the loaded definition must hold that extraction of the file), addresses every edit to one
authored rule (a rule's span is its offset attributes, which must name the same text as its location),
applies the edits to the views (a grammar edit is resolved otherwise: "Grammar edits"; a delete removes the rule's text: a one-line rule keeps its line, a rule over several lines leaves one, so later sentences move up; only their `Location` changes), loads the edited views with the
specification's load options, and checks that the edited load has the baseline's modules and sentences, in order and
with equal fingerprints, except at the addressed rules: a replaced rule is still exactly one rule sentence with the
same label, a deleted rule is gone. In every edited file each sentence must also start where the edits move it, and
end there too unless it is a replaced rule (which may end earlier by whitespace only), so an edit cannot rewrite the
text of a neighbouring sentence even into an equal one. The edited rules then become one pinned kink-patch `Patch`
(`ReplaceSentence`, `DeleteSentence`) whose digest is the mutation's identity; the mutant is always the patched
baseline, never the edited load. Rules and grammar declarations are editable ("Grammar edits"). Every program runs on that mutant without the trusted claims
the edit leaves unbacked (re-pin R0c-fix-2; kink's `trust.md`, "What a kill trusts"): the `total` and other claims of every
function whose equations reach an edited equation, the lemmas about them and the `preserves-definedness` of the rules
that apply them. A mutation whose edit leaves a claim no removal takes away (for example a replacement that writes a
claim, or edits a lemma or an equation's `ensures`) is `unknown` with reason `unsupported-claims`; one whose claim-free
mutant does not compile is `unknown` with reason `stripped-claim-compile-failure`. The claim-free mutant must also be a
theory with models (re-pin R0c-fix-3): a mutation that makes two equations of one function apply to one input with
different values, or whose pairs of equations k-rust's critical-pair check does not show to join, is `not-admitted` with
reason `inconsistent-mutant` when the check shows some pair to differ, and `consistency-open` when it could decide none (a
limit of the check, not shown to be a slip in the mutation); its row's `inconsistent_pairs` names the pairs, each with
`differs`. A claim-free mutant that declares a
plain symbol no written sentence states to have one value (a KORE edit that drops `function` and keeps `total`, say) is
`not-admitted` with reason `plain-one-value`, before the critical-pair check ("Plain symbols" below). A mutation that only weakens the
specification (it deletes equations of functions or lemmas, or replaces one by an instance of itself) is `unkillable`
before either check and builds no mutant (kink's `trust.md`). The functions whose pairs are read
are those whose compiled equations the edit changes or reaches (a `#let` or `#fun` lambda included), with kink-patch's
source reading as a fail-closed cross-check (re-pin R0c-fix-4): a sentence the edit touches that compiles to an
equation of a function the source reading does not redefine makes the mutation `unknown` with reason
`unsupported-claims`, and the row's `removed_claims.unsupported` names each such equation (key `unread-equation`,
value `{head, equation}`; re-pin R0-tail).

A mutation that fails any check is `invalid-mutation`, with the offending edit (`edit[i]`) when one is at fault,
a reason and a detail; it is never compiled. `check --mutations` gives each reason's next step (`InvalidReason::next_step`). Reasons:

| Reason | Meaning |
| --- | --- |
| `unknown-file` | `file` is not a source file of the specification. |
| `file-required` | The specification reads several files and the edit names neither `file` nor `rule`. |
| `unknown-label` | No rule has the label, and no label ends with it as whole components: the rule was renamed, moved or removed (a stale anchor), or the anchor is misspelt. The detail names the near labels, at most five, by the last component of the label: one that is the anchor's up to case and `_` (a respelling, `plusZero` to `plus_zero`), contains the anchor's (a moved item keeps its last component), shares a word of three or more characters with it (words are separated by `_`), or is within a third of its length, and at least one, in single-character edits; respellings first, then containing, then by edit distance; or it says that none is near. |
| `ambiguous-label` | The anchor names several rules, as their label or as a suffix of their labels' components; write more of the label: more of its components, or the module-qualified label the detail gives for each. |
| `line-outside-rules` | No sentence covers the line, and it lies in no grammar declaration. |
| `line-ambiguous` | Several rules share the line; address one by `rule`. |
| `address-mismatch` | `rule`, `line` and `file` name different rules. |
| `non-rule-sentence` | The edit addresses a sentence that is neither a rule nor in a grammar declaration: a sort declaration, a sort synonym, a configuration, a claim or another sentence. |
| `find-not-found` | `find` does not occur where the edit looks. The detail says what is there now (see below). |
| `find-ambiguous` | `find` occurs more than once there; make it longer. |
| `edit-outside-rule` | `find` occurs in the file but not inside the addressed rule (or inside no rule); layout just before `rule` that `replace` keeps is allowed (`MUTATIONS.toml` above). |
| `overlapping-edits` | Two edits of one rule overlap, or a deleted rule is also edited. |
| `source-changed` | A source file changed since the specification was loaded. |
| `source-view-mismatch` | The file's K view is not what k-rust parsed: for a `.md` file, the view under `md_selector` differs from the extraction of the same bytes under the selector the load used (for example `md_selector` changed since the load); or the loaded definition holds no such extraction of the file; or an addressed rule's spans index another one. Since k-rust 501f18b9 every extraction's offset map is the identity, so only the text comparison tells two selectors' views apart. |
| `markdown-envelope` | A Markdown file's edited K view cannot be loaded as K text: an edit makes a line a Markdown fence line (three or more backticks or tildes after at most three spaces), or the envelope does not extract to the edited view. |
| `edited-load-failed` | The edited sources do not load (parse or sort error); the detail is k-rust's message. |
| `structure-changed` | The edit changed something besides its rule: a sentence split, merged, added, removed, changed kind or changed elsewhere. |
| `span-changed` | In an edited file a sentence does not start (or, unless it is the replaced rule, end) where the edits move it: the edit's text reaches past its rule: a replacement that ends in a comment, or one that comments out a neighbouring rule and writes a copy of it. |
| `label-changed` | The edit changes the rule's label. |
| `no-change` | The edited rule loads to the same sentence as the original, or an edit's `replace` is its `find`: the edit changes nothing. A loaded sentence keeps no layout or comment, and a rule without `requires` or `ensures` loads with `true` there, so an edit that only adds `requires true` changes nothing either. |
| `edited-rule-too-deep` | An edited rule is too deep for kink: its patch's document would nest deeper than kink-patch `MAX_JSON_DEPTH` (two JSON levels per term level: terms about 300,000 levels deep in a release build, 64,000 in the unoptimized test build), so the mutation has no encoding and no identity. This is kink's limit, not a fault of the mutation. A patch holds each edited rule whole, so the detail gives the rule's depth as a whole and the specification's rule's: when the specification's rule alone is already past the limit, it says that no mutation that keeps the rule's deep part can be judged in this build (target other rules, or replace the deep part by a shallow one; re-pin L1-4); otherwise a mutation that keeps the whole rule within about half the limit in term levels is judged (re-pin L1-3-tail). Below the limit a rule's depth decides nothing: its typing and its patch's encoding run on a stack sized from that depth, on any thread (re-pin L1-3-fix-2; before, a rule about 230,000 terms deep aborted the whole run in typing). |
| `host-stack-refused` (status `error`) | The host refused the native stack that encoding the mutation's patch needs: the system would not map a stack segment of the size the patch's depth needs (an address-space limit such as `ulimit -v`, or memory it will not commit). It is the host's limit, neither a fault of the mutation nor a verdict, so the row is `error`, not `invalid-mutation`; rerun where the host grants the stack. Only a deep patch needs a segment: the segment is sized from the patch's own document depth (re-pin L1-3-tail; at L1-3-fix-2 every patch more than 48 term levels deep took a segment sized for `MAX_JSON_DEPTH`, 768 MB in release, and a refusal was reported as `patch-rejected`). |
| `no-program-parser` | The edited grammar declarations give no program parser for the syntax module; the detail is k-rust's reason ("Grammar edits"). |
| `unread-declaration` | kink-flow reads a grammar edit with k-rust's outer lowering, and an edited declaration's loaded sentences are not that reading, or the declarations do not lower apart from the load ("Grammar edits"). |
| `grammar-not-run` (status `error`) | Given by coverage flips and a `fuzz` kill job, never by `check` or `run`: only `run`'s search (first-kill or `--full`, with or without `--verify` and `[[projection]]`) judges a grammar mutation ("Grammar edits"). |
| `grammar-set-not-judged` | A generated grammar set in a flow whose front end judges written grammar edits only (a KRS flow): kink generates no row it would run unjudged ("A generated grammar set"). |
| `grammar-set-id-collision` | A row a generated grammar set expands into has the id of another mutation of the list ("A generated grammar set"). |
| `no-usable-span`, `patch-rejected` | Defensive: a rule's offsets and location name different text of its K view, or kink-patch refused the patch for a reason other than typing (a stale pin, a patch that does not resolve); not expected on rules k-rust loaded. No typing error refuses a mutation (re-pin L2-2-fix-1): a mutant is valid when it compiles, so compilation decides, and kink-patch records the edited rules' errors in compilation's typing view (`SentenceTyper::for_compilation` with `typing_in`) as the row's `typing_diagnostics`. k-rust documents that view's errors as errors compilation stops at, but at 501f18b9 it refuses shapes compilation accepts: a local function with a variable in a cell with children (`CellCompletion`), and a rule `a(X) => b(X)` whose sorts `A` and `B` have a second common supersort in the main module (a non-unique least upper bound). At the pin 8f8ad57c5 that view types the second shape (k-rust KINK-21/1), so its rows carry no typing diagnostic; the first remains. |

A stale anchor is a broken input, and kink does not re-anchor it: a respelled text need not be the text the mutation meant, so the author chooses.
The detail of a stale anchor is written so that the choice takes one look.
An `unknown-label` detail names the near labels, as above.
A `find-not-found` detail names the text nearest `find` in the addressed rule (with neither `rule` nor `line`, in the file):
the substring fewest single-character edits away, of equally near ones one as long as `find` and then the first,
with its `file:line` (or lines), when it is within a third of `find`'s length in edits (at least one) and keeps some character of `find`;
otherwise it says that no text is that near.
For an addressed rule it then quotes the rule's text now, whole up to 400 characters, else 400 characters from the line of the nearest text, marked `...` where cut.
Each text is quoted as Rust's `{:?}` prints it, which a TOML basic string holds as printed when the text has no control character but tab, carriage return and line feed, so it can be copied into `find`.
A search longer than 16 million cells (characters of `find` times characters searched) is not made, and the detail says so.
The detail is the document's free text: a lock and the `verdicts` rendering keep the reason alone, so neither changes with it.

## `kink-flow run FLOW.toml MUTATIONS [--only ID]... [--verify] [--full [--program ID]... [--programs-from SUMMARY]] [--lock FILE [--locked]] [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] [--no-memo] [--prune on|off] [--progress] [--cache DIR] [--output json|verdicts] | kink-flow run FLOW.toml MUTATIONS --from DOCUMENT... --lock FILE [--locked] [--cache DIR] | kink-flow run FLOW.toml [MUTATIONS] --baselines-only [--lock FILE [--locked]] [--jobs N|auto [--memory-reserve GIB]] [--no-memo] [--progress] [--cache DIR]`

Runs the kill search: for each mutation of the list (in file order; with `--only`, only the named ones),
is there a program of the corpus whose result the mutation changes?

`--only` also limits which written mutations are resolved: outside `--verify` the run resolves only the ones it selects, since each resolution loads the edited specification and a row is a function of its own mutation's resolution alone (a generated grammar set is still expanded whole, its rows resolved by the expansion, so that `--only SET` and `--only SET/ROW` name them; a flow with a `definition` refuses a set before generating any row).
What only the whole list's resolution gives is then not computed, and the document says so rather than reporting it as empty: `untargeted_rules` is null, and `not_checked.untargeted_rules` says why (the rules the other mutations, and the refused ones, target are not known; a run without `--only` lists them).
A refused mutation `--only` selects is not resolved either (its row is its refusal's), and a mutation it does not select writes no resolution memo record.
The selected rows, the outcome records, the lock (read, and never written under `--only`; compared under `--locked` on the selected rows) are as before.
`run --verify --only` still resolves every mutation of the list, since `--verify` re-proves every resolution memo record of the list, the unselected mutations' too, and so lists `untargeted_rules`.
A run without `--only` resolves the whole list, as it always did.

`--progress` prints a line on stderr before the result cache is brought up to date, naming how many mutations and programs the run has;
one as the specification's admission starts (its load, compile and checks, `kink-flow: run: admitting the specification (its load, compile and checks)`), and one as the baseline runner's preparation starts (`kink-flow: run: preparing the baseline runner`), the two phases before the first program;
one as each program gets its baseline row, with its place, its id, its class and `stored` when its record was already in the cache (``kink-flow: run: baseline of program 2 of 20, `t2`: comparable, stored``);
under `--jobs`, before those rows, one naming how many baselines run live (``kink-flow: run: 71 baselines to run live, up to 8 at once``), one as each such job ends, in the order they end, with the jobs ended, the records they wrote, its program, how long it ran, how long the jobs have run, their rate per hour and the time the jobs left take at that rate (``kink-flow: run: baseline 3 of 71 done (3 stored), `t2` in 4m 10s, 25m 02s elapsed, 7.2/h, ETA 9h 05m``), and while they run a heartbeat every 60 s (``kink-flow: run: 3 of 71 baselines done (3 stored), 8 running, 25m 02s elapsed``);
one before the list's mutations are resolved (`kink-flow: run: resolving the list's 81 mutations`; under `--only`, `kink-flow: run: resolving 2 of the list's 81 mutations (--only)`), one naming how many of them the resolution memo settled when it settled any (`kink-flow: run: 3 of 81 mutations settled from the resolution memo`), and one as each other is resolved, counted in order whatever thread resolved it (`kink-flow: run: resolved 7 of 78`; under `--jobs` they are resolved on the command's jobs before the first mutation runs), then, when any was resolved live, one line of what the process's rule-bubble parse cache did meanwhile (kink-patch `bubble_parse_cache`: each resolution loads the edited specification, and a bubble whose module grammar and text the edit left alone is taken from an earlier load), its counts depending on which loads ran first (`kink-flow: run: bubble parses while resolving: 5600 hit, 40 missed, 0 not cacheable, 78 self-checked, 0 evicted, 0 loads uncached (checked inference); 5680 cached`);
one as each slice of a mutation's live call finishes (under first-kill and `--full`, "Slices of a first-kill call" and "The full matrix" below), with the programs of the call it has run, the programs the mutant ran in that slice, the programs per minute the run's slices ran over the last ten minutes, and the time the call's remaining programs take at that rate (an upper bound under first-kill, which stops at the first kill) (``kink-flow: run: mutation 3 of 81, `calc/add-sub`: slice 2 of 5 (64 of 150 programs), 32 live this slice, 7.4 programs/min over the last 10 min, ETA for this mutation 11m 37s``);
before that line, one per program of the slice whose run on the mutant made more than one request (a chain, "How far a mutant's request goes"), with its requests, the run's wall time and its last request's (``kink-flow: run: mutation 3 of 81, `calc/add-sub`: program `t7`: 3 requests in 38.2s, the last 12.9s``; under `KINK_FLOW_PROGRESS` without `--progress`, the same text after `kink-flow progress: `), which no output, record or key reads;
while a slice runs, a heartbeat at least every 60 s, with the call's programs run before the slice and those of the slice and how long the slice has run, and with `--jobs` how many of the slice's programs finished (``kink-flow: run: mutation 3 of 81, `calc/add-sub`: 64 of 150 programs done, 32 running; this slice 4m 10s in, 17 of 32 finished``), so a long call is never silent for more than a minute, and a slow slice is told from a stopped one (with one job at a time the call runs its programs in one piece and the line says only how long);
one as each mutation gets its row, with its place, its id and its status (``kink-flow: run: mutation 3 of 81, `calc/add-sub`: killed``), followed by the run's rate since its first mutation started and the time its remaining mutations take at that rate (`kink-flow: run: 3 of 81 mutations, 12.5/h, ETA 6h 14m`);
the command line prints them without the flag when stderr is a terminal.
The slice, heartbeat and rate lines read the clock (an ETA is `unknown` at no rate yet); every other line is a function of the corpus and the cache, and nothing reads any of them.
The lines depend on the corpus and the cache alone, never on time, and stdout is the document with or without them, so a caller that reads stderr (a CI step, an agent) asks for them, and its other stderr lines stay the refusals and notes.

1. The result cache is brought up to date first (`coverage` without `--verify`).
   Only `comparable` programs can kill; the others are never run.
   No stored record is a `timeout` (a timeout depends on the host's load and is never cached), so a program whose baseline timed out was run live by this update.
2. The mutation is resolved into one patch (see `MUTATIONS.toml`); an `invalid-mutation` stops there.
   A mutation whose edit only weakens the specification (it deletes equations of functions or lemmas, or replaces one by an instance of itself, a narrower pattern or `requires`) is `unkillable` and stops there too (kink's `trust.md`), unless a program is in O (step 3) and the baseline has a finding `[spec] assume_joined` leaves unnamed: then it is `unknown` with reason `baseline-findings`, as every such mutation is, since the weakening argument reads the baseline's normal forms as a model of the specification, which such a finding puts in doubt, and fixing the specification comes first.
   When every edited equation only adds to its `requires` conjuncts that hold under every valuation of their variables (the sort predicate of a variable of that sort, written or inferred, `isNat ( N:Nat )`: kind `valid-condition`), the equation is the specification's own and the mutant has exactly its models, so the mutation is `equivalent` with reason `valid-condition` instead, on the same terms.
3. The programs O are the comparable programs in the manifest's order.
   Each live call runs first the programs of its call whose cached coverage witnesses the mutant's edit, then the rest, each group in O's order: the search order C.
   The order is fixed: a project that wants cheap cases tried first lists them first in `FLOW.toml`, which is an input, so the order stays a function of the inputs.
   The edit is read from the compiled mutant, once it compiles, as kink-campaign's coverage selection reads it (`CompiledEdit::between` of the compiled baseline and the claim-free mutant every program runs on; kink's `trust.md`), but for one change: when kink withdrew only definedness claims from the mutant (a symbol's `total` or `functional`, a rule's `preserves-definedness`), the edit is read from the mutant as written (kink-campaign `CompiledEdit::for_ground_tests`).
   A withdrawn `total` or `functional` changes a declaration, which the claim-free side's edit reads as not site-local, and a withdrawn `preserves-definedness`, a rule attribute, makes the claim-free side edit rules the author did not edit, or edit beyond the right-hand side one whose right-hand side alone the author edited.
   But a program is ground, and a ground program whose complete coverage reaches no sentence the author's edits change applies the specification's sentences to the same terms on the claim-free mutant, where each application its equations evaluate is defined by its value with no claim, and one they leave unevaluated in a step's result is a contradicted claim or an end that is no data, on either side.
   One case escapes coverage: an application in an operand a short-circuit operator skipped in the baseline run (the right operand of `orElseBool` after `true`) was trusted defined by the claim and never evaluated, so the program's coverage holds none of its equations; without the claim k-rust's strict reading must establish its definedness, and can do so through an equation the author edited, so the claim-free mutant's run can differ from the specification's (it is judged as any run is: where the mutant's short-circuit analysis flags the rule that read the operand, which the withdrawal makes partial, the run is excluded as `short-circuit-reading`).
   Such a program is no witness, and runs after the witnesses.
   So the withdrawal adds no witness through coverage, and a row's `witnesses` are the programs whose coverage reaches an edited rule, while its `removed_claims` still names each withdrawn claim; witnesses order programs and decide no status.
   Any other withdrawn claim (`injective`, `smt-hook`, `smtlib`, `smt-lemma`, or a `simplification` lemma, whose deletion can make a run that used it evaluate an edited equation) keeps the claim-free side's reading.
   Each removed compiled axiom whose edit is confined to its right-hand side or `ensures` is witnessed by a program that applied a baseline sentence behind it (`applied`: a step built a candidate of it, defined or rolled back; wider than `coverage`' `fired_by`, since an edit can make a rolled-back candidate defined), since the axiom is tried, matched and decided as before and a program that only refuted its guard never runs what it builds; every other removed axiom of a site-local edit (a rewrite rule's `requires`, left-hand side or attribute, a deleted rewrite rule, a rewrite rule kink cannot pair with its edited form, an equation's `requires` alone or with its right-hand side or `ensures`) by one that matched such a sentence (k-rust `matched`: it began to decide the condition), since the edit changes whether the axiom applies at a state its left-hand side matches: after an edit of the `requires` or the left-hand side, a program that matched it and refuted its old guard can take the edited axiom's step; an attribute edit or a deletion keeps the guard wherever the rule stays, and a rule whose guard is refuted takes no step and blocks no lower priority group wherever it is placed, so at a state the rule matched such an edit shows only where a program applied the rule or left its guard undecided, and `matched`, which holds the rule whatever the verdict, is the smallest recorded superset of those programs. A widened left-hand side, or an attribute edit that raises a rule in its site's trial order (a higher priority, a removed `owise`), can also show at a state where the old rule was not tried or its match was left undecided, and a deletion, or an attribute edit that lowers the rule (a lower priority, an added `owise`), at a state where its match was left undecided, since such a match blocks the lower priority groups of its site; only k-rust's `offered` names those states, and kink does not collect it, so such a program still runs, after the witnesses.
   An edit that is not site-local (an equation's left-hand side or attribute, an edit of an `owise` or `smt-lemma` equation, the `requires` of a `concrete` or `symbolic` equation, a deleted or inserted equation, a changed declaration, claim, macro, syntax or rewrite order) is witnessed by every program, so that call keeps O's order, and the row's `witnesses_global` is true: an equation whose pattern changes can match terms no baseline run tried, an application no program's coverage holds anything of.
   An alias of a left-hand side (K's `P #as V`, written `\and(P, V)` in KORE, which k-rust's compiler also writes for a subterm of the left-hand side that the right-hand side builds again) is read as the pattern it names, with `P` for `V` in the rest of the axiom: the alias matches exactly the terms `P` matches and binds `V` to `P`'s instance, so the axiom has the same instances, and an edit whose result reuses a subterm of the left-hand side (`plus(s(M), N) => s(plus(s(M), N))` for `plus(s(M), N) => s(plus(M, N))`) is confined to its result, whatever its mutant then does.
   A program whose cached coverage is not complete (the record's `coverage.complete` is not true) witnesses every edit, as kink-campaign's coverage selection counts it (`coverage_selected`): its coverage lists only what its run explored before it stopped, so it does not show that the program misses the edit.
   The coverage records list baseline sentences, so a removed axiom is read through the compiled baseline's rule authors, where kink-campaign reads its tests' coverage by compiled id. The two readings differ only in the order: a removed axiom with no baseline sentence (one a compiler pass generated) is witnessed by no program, and a sentence behind several compiled axioms is witnessed by a program that matched or applied any of them, not only the removed one.
   The mutation's outcome file keeps the compiled edit so read ("The cache directory", `witness`), so a row tier 1 decides with no compile still has its `witnesses`.
   What is decided before any mutant compiles (tier 1, step 4, and which mutants are compiled ahead) depends only on the set of programs in O, not on their order.
   C is a function of the inputs: the witness set is computed from the compiled edit and the result records' coverage, both keyed facts, by the one predicate a live call and tier 1 share, so the outcomes written are reproducible byte for byte.
   In either profile, while no `budget.time_ms` bound fires, the order never changes a status: a kill outranks every other outcome under first-kill, and a mutant that fails as a whole
   fails before any program runs; it changes which killing program a call finds first and the cost.
   That needs each program's outcome to be independent of the programs run before it in the same call. Without Z3 k-rust's Execute promise gives it; under Z3 it gives it for the resource-bounded queries kink asks (`budget.smt_resource_limit`), whose answers, decided or not, are functions of the query, the units and the Z3 build, so the mutant's backend, reused for every program of a call, cannot answer a query otherwise because an earlier program asked it.
   Under a solver bounded by the clock it would not hold: a query could time out, and an answer an earlier program cached could turn a program that times out alone into a kill or an agreement, so the order could move a status between `killed`, `unknown` and `survived` (never to a false kill: a kill is still a proved difference); tier 1 is off for such a solver for the same reason.
   A run near its `budget.time_ms` bound can time out in one order, while caches are cold, and finish in another, in either profile; a `timeout` is host- and timing-dependent anyway (review L2-1-tail-1 D1, D2).
4. **Outcome cache, tier 1.** Each program of O may have a cached outcome for this mutation: `killed` (a proved difference), `agree`, or `unknown` (since CF-33d: an inconclusive outcome that is a function of its key, step 8).
   A cached outcome is used only when its key is exactly the current one (see "The cache directory" below) and the program's
   current result record has the baseline run digest the outcome was compared with.
   The cached outcomes decide with no compile and no run when they decide the killer the row must name ("The corpus record": the recorded killer k while it kills, else the first killing program in C).
   A cached kill of k decides: the killer is k. If k is a program of O with no cached outcome, they do not decide: k must run (step 5).
   Otherwise (no record, a record naming no program of O, or a k whose cached outcome is not a kill) they decide when every program of O has a cached outcome (with no cached kill, the status is the fold of the cached outcomes: `survived`, or `unknown` when one of them is),
   or when C is known from the compiled edit the outcome file keeps and every program before the first cached kill in C has a cached outcome (that kill is the killer, and the row lists that prefix, the kill and k's cached outcome),
   or when every program has a cached outcome and exactly one of them is a kill.
   With several cached kills, every program cached and no stored compiled edit, the row runs as if nothing were cached, so that the killer is still the first in C (outcome files are written with the edit, so this does not arise from the files `run` writes).
5. **The recorded killer, tier 2.** If k is a program of O with no cached outcome, the mutant runs on k alone; if it kills, that is the verdict (`killer_source` `record`).
   Otherwise the canonical call runs every program of O with no cached outcome, k included, in C, cut before the first cached kill in C when C is known (from k's call or the outcome file); the killer is the earlier in C of the call's first kill and the first cached kill.
   The cut is a saving only: the call ran every uncached program before its own first kill in C.
6. Every status is the one kink-campaign's own fold (`derive_mutant_report`, under the run's schedule) gives over the cached outcomes
   followed by the last runner call's tests. kink-flow compares no terms; only a proved difference of the exit stop or the
   final configuration without the cells left out kills, live in this command or cached under an exactly matching key.
   A cached agreement is the fold's bottom, so the status is the one a run without any cache gives.
7. Each program's baseline runs live at most once per command: the result update and every runner call share one
   in-memory baseline session, so a program the update ran, or an earlier call ran, is not run again on the baseline;
   its live run of this command is reused where the runner produces baseline evidence (`baseline_runs` counts both).
   After every runner call, each program's baseline run is checked against its cached result (`run_sha256`).
   A difference is a corpus error: the mutation gets status `error` with reason `baseline-mismatch:<program id>`
   (or `baseline-count-mismatch`), nothing of that call is cached, and the run stops (exit 2). Run `coverage --verify`.
   (Under `--full`, the outcomes of the row's earlier slices, step 8, stay cached: each slice's check compared the baseline run its records name.)
   A cached agreement next to a mutant that no longer compiles is the corpus error `outcome-conflict`: run `run --verify`.
   A mutant that fails as a whole for an infrastructure reason (`reason` `infrastructure`: the equivalence check or the
   mutant's backend failed while it was prepared) is not a conflict: its status is `error`, as without any cache, and its
   cached agreements are left out of the row and the counts.
8. Every live program outcome that is a function of its key is cached: `killed`, `agree`, and (CF-33d) `unknown` when every slot is `agree` or `unknown` and kink judged the mutant's run.
   When records are written: as each slice of the row's canonical call finishes, under first-kill and `--full` alike (below, "The full matrix", and "Slices of a first-kill call"), so a row that runs for hours caches its cells as it goes, and a run stopped mid-mutation keeps every cell of every slice that finished; the next run reads them and runs only the rest. A slice's outcome records and mutant ends records are published (written, synced and renamed into place) before the next slice starts. The records of the recorded killer's call alone (step 5) are written after the row's verdict, as before, but for a program a slice of the canonical call ran, whose record is that slice's.
   **Slices of a first-kill call.** The canonical call runs in consecutive slices of its order C, by `--full`'s rule (at most four programs per `--jobs` job, at least 32 per slice; one slice where tier 1 is off or for a grammar mutant), and stops at the first slice that kills (or whose mutant is refused).
   The first slice is the unsliced call itself, over the same programs (so the same baseline requests, drift check, lead and witness order), with the mutant running only the first slice's places of C (kink-campaign `BaselineSession::set_mutant_test_limit`; its `--jobs` pool queues no program past them); each later slice is a call over the next places of C.
   A record is a function of its key, and a program's outcome does not depend on which programs ran before it in the call (step 3), so each program a slice runs gets the outcome and record the unsliced call gives it; the slices run exactly the places of C up to and including the first kill, as the unsliced call does, since a slice runs only once every place before it ran with no kill; and a run of consecutive places of C is witnesses then the rest, each in O's order, so a later slice's own witness order is the order it is given.
   The slices fold into the row's one call (its plan lists C, the places past the kill skipped, with the first slice's baseline evidence), so where C is cut changes no row, record, document or lock; the later slices' baseline requests, which ask again for runs the first slice asked for, are left out of `baseline_runs`.
   As under `--full`, a row that ends in a corpus error after a slice (a later slice's drift, the waived phase's error) keeps the records the slices before it wrote, each a function of its own key.
   Such an unknown comes from the run's leaves and kink's judgement of them, never from the clock (the watchdog makes a run or a path a `timeout`): a run the work budget cut (`work_factor`: `max(work_factor × P, P_max)` polls; a poll-bound mutant run is one-sidedly killed or stays unknown by the `one_sided` rule of kink's identity), a depth, simplification or breadth bound, a leaf left indeterminate (one stopped at an open point is one-sidedly killed or stays unknown by the same rule, since its v8) or a state left undecided (under Z3 every query is bounded by resource units, so an undecided answer is a function of the query, the units and the Z3 build), an end that is no value kink compares or is not data under the other definition (on the mutant's side or, through the pair's judgement under the mutant's definition, on the baseline's, whose run the record's `baseline_run_sha256` names).
   Each counts work or reads the run, and the context names every input but the work budget: the bounds (`budget`), the solver's units and Z3 build (`budget.smt`), the stop, the projection, the definition and kink's build and identity ("The cache directory", the context).
   The work budget is in the record instead (`polls: {count, bound, cut}`: the polls the mutant's run counted, the bound it ran under and whether it ended there): a record of a cut run serves exactly the bound it was cut at, and one of a run that ended serves every bound from the smaller of its bound and its count up, since it is the run without the bound. So raising `work_factor` re-runs only the cut runs, lowering it re-runs only the runs that used more than the new bound, and neither touches another record.
   Its record keeps the live entry's `cause`, so a cached unknown says why as the live one did, and whether the program is undecided by open applications of an edited function (`open_application`, below), so a row's `reason` `open-application` is the same whether its unknowns ran live or were read from the cache.
   Never cached: a timeout, an error or incomparable slot, every failed run (the watchdog's clock, an infrastructure failure, a host exclusion such as a stack stop, a load stack stop or an allowance refusal, an exclusion of the definition or the run, whose row's `reason` the live call gives, and, conservatively, an `indeterminate` or `resource-limit` failure, which the runner does not produce), an unknown of a run whose judgement kink could not make for a reason that need not be the run's (kink-campaign `RunNotes::unjudged`: the backend refused the decider, a pattern judgement, the definition's facts or the pair's judgement of ends, through a refused stack segment, solver initialization or prelude, which can be the host's doing, or a definition's full check ran out of native stack, so it admits no end as data), a skipped run, and every outcome of a call whose mutant failed as a whole.
   Every solver query of the kill search, the mutants' runs included, is bounded by `budget.smt_resource_limit`, the units the context names.
   The run document is written after every mutation (a corpus error included), so an interrupted run keeps its finished work, and the outcomes it cached make the next run's canonical decisions cheap; the lock is settled once, at the end ("The corpus record").

**The full matrix (`--full`).** The steps above are the first-kill search, which stops at the first killing program: right for finding whether a mutation survives and naming one killer, but it leaves the other cells unrun.
`--full` runs every comparable program on every selected mutation, in corpus order, under kink-campaign's full schedule (kink-corpus's `schedule = "full"`), so that the document holds the whole kill matrix:
- O is every comparable program in `FLOW.toml`'s order, and a live call keeps that order (step 3; `witnesses` still names the witnessing programs of the compiled edit, in that order).
- Tier 1 (step 4) decides with no call only when every program of O has a cached outcome: a cached `killed` outcome does not decide a full row, which needs every cell. The cached outcomes, kills and agreements alike, are not run again, and the mutant runs once on all the others, in corpus order.
- No one-program call is made for the recorded killer (step 5): every program with no cached outcome runs in the one call anyway.
- That call runs in consecutive slices of its programs, in corpus order (at most four programs per `--jobs` job and at least 32 programs per slice; one slice where tier 1 is off or for a grammar mutant), each a runner call followed by its baseline check (step 7), after which the slice's outcomes are cached (step 8) and the mutant runs its workers made for it are released.
  A record is a function of its key, and a program's outcome does not depend on which programs ran before it in the call (step 3), so a slice gives each cell the record the whole call gives it; the slices fold into the row's one call, so where the programs are cut changes no row, record or lock.
  It bounds what a stopped run loses, and the workers' runs a mutation holds at once, to one slice; the row still keeps each live cell's evidence until its verdict, which its entries and projections read. A mutant-scope failure in a slice ends the row there with that call's status, as one call would; the outcomes earlier slices cached stay.
- The status (step 6) is kink-campaign's fold under the full schedule over the cached outcomes and the call's, with the same `outcome-conflict` and `infrastructure` rules (step 7), except that a cached kill does not decide alone: a cached kill next to a mutant that no longer compiles is an `outcome-conflict` too (its next step is `run --full --verify`), and an infrastructure failure leaves the cached kills out of the row as it leaves the agreements; outcomes are cached as in step 8, so a full run caches every cacheable cell.
- Each row carries `killed_by`, every killing program in corpus order, cached or live; `killer` is the recorded killer when it is among them, else the first of them in C (the first-kill row's killer: "The corpus record"), so it is not always the first of `killed_by`; `killer_source` is `outcome-cache` when that cell was cached and `search` otherwise; `executed` lists every program of O in corpus order; the document carries the per-program `matrix` (below, "The report").

A full row's status is the first-kill row's: both are the same fold over the same per-program outcomes, in which a kill ranks above every inconclusive outcome, and under first-kill the fold only reads fewer of the outcomes below a kill.
A cached outcome is the outcome of one executed test, and the schedule decides only whether a test is executed, never what an executed test's request, sides or slots are; a program's outcome does not depend on which programs ran before it in the call (step 3).
So an outcome does not depend on the schedule, the tier-1 context does not name one, and the outcomes a first-kill run cached serve a full run and the reverse: a full run after a first-kill run calls, per mutation, exactly the programs that have no cached outcome.
`killed_by` is a function of the specification, the corpus, the mutation and the budget (no `budget.time_ms` bound firing; under Z3 the budget names the solver's units and build), complete over the comparable programs: one absent from it agreed or was undecided, and the matrix's `undecided` names the latter.
The killer is a function of the lock and of the same inputs under both schedules ("The corpus record"), so a first-kill run and a full run name the same killer and write the same lock.
A first-kill row's `killed_by` is null, not a one-element list, because first-kill establishes one killer, not every one.
A known limit of `--full`: the command holds every row, each with an `executed` entry per cell (about 2.7 KB of JSON each), until its document is written, so its memory grows with mutations × programs (about 3.6 GB of text for 890 × 1500); a first-kill run holds every program's entries only for its survivors. Beside the rows, each mutation holds its call (under `--full` its slices merged; every program's tests, evidence and recordings) until its row is built, about 2.3 MB per program it runs (about 3.5 GB for a survivor over 1500 programs), under first-kill too.
A grammar mutation's full row has the first-kill row's status and killer by construction, its reparse deciding first, and its cells are its cases' (`killed_by` every case whose cell kills, "Grammar edits").
`run --verify --full` runs the cold call over every comparable program under the full schedule, so every cached outcome is compared with a live cell, and the status the cache would have given is the fold of every cached outcome with the live outcomes of the others (no killed-outcome shortcut).

**A selection of programs (`--full --program ID`, `--programs-from SUMMARY`).** On a corpus whose runs take minutes per program, the whole matrix takes far longer than the cells a reader needs, such as those `compare --explain` lacks ("Explaining a difference").
`--program ID` (repeatable) runs the mutants on the named programs only, and `--programs-from SUMMARY` on every program a saved `compare --summary` document (format `kink-compare-summary/1`) lists under its `unexplained` and `open` differences; given together they select the union.
Both need `--full` (they select cells of the kill matrix), and neither takes `--verify` (it re-proves every record, of every program) or `--locked`; an id that names no program of the corpus refuses the run before anything runs, as does a summary that does not read, is no summary, or was made from a document without `--explain` (exit 2).
- Only the selected programs' baselines run or are read from the result cache, under the keys any run gives them (no key names the corpus's other programs), so a one-program confirmation is one program's work. O holds the selected counting programs, in corpus order, and a live call is the full call restricted to them, through the same `--jobs` pools; a program's outcome does not depend on which programs ran before it in the call (step 3), and every outcome record names the bound of polls its run was made under, so a record the run writes serves exactly the requests that make that run.
- The floor of polls. The one corpus fact a cell rests on beyond its program is `P_max`, the floor of each mutant's bound `max(work_factor × P, P_max)` (`budget.work_factor`). By default a selection takes it over its own counting programs (`poll_floor_over = "selection"`), at most the corpus's, so a bound is at most a full run's: a cut is never a kill and polls are deterministic, so a kill on the selection is the full run's kill and a decided not-killed the full run's, and only a run the smaller bound cuts may be undecided here where the full run decides. Such a row says so: `undecided-on-selection` with `undecided_at = "undecided at the selection floor"`. Where the selection holds the corpus's largest `P` the floor, and so every cell, is the full run's. `--poll-floor corpus` takes the floor over the corpus's counting programs instead (`poll_floor_over = "corpus"`), reading each left-out program's stored baseline record from the result cache before any baseline of the selection runs; it never runs a baseline for the floor, and where a left-out program has no current record it refuses the run, naming them (`poll_floor: {outcome: "refused", over: "corpus", absent, detail}`). `--poll-floor N` sets the floor to N polls (`poll_floor_over = "given"`); a floor above the corpus's may decide a cell the full run leaves cut, so such a row is the given floor's, not the corpus's. The same floor bounds the chain runs that resolve a listed projection's behavioral domain (`domain = { hits, excludes_hit }`, resolved over the selected programs alone): their `max(work_factor × P, P_max)` takes the selection's floor, the corpus's under `--poll-floor corpus` (read and refused alike) or N. The document always records `poll_floor` and `poll_floor_over` of the mutants' bound, and, where a behavioral domain was resolved, `domain_poll_floor: {poll_floor, poll_floor_over}` of the chain runs' (on a run of the corpus both are the corpus's), and an undecided row's `undecided_at` names the floor it was undecided at.
- A mutation some selected program kills is `killed`, `killed_by` naming the selected killers. One none of them kills is `not-killed-on-selection`, never `survived`, since a program left out may kill it, in its status and under each listed projection; its kill check is not run (exit 0) and its expectation is not checked. Where the selection holds no counting program but some waived program at its `reaches`, O is empty and the waived phase alone decides the row ("A waived program's kill"): `killed` by the first selected waived program that kills, else `not-killed-on-selection` with reason `no-selected-counting-program`, the waived programs judged and none killing (`waiver_fixes`, `waiver_undecided` name the candidate fixes and the undecided cells). Where no selected program can kill at all (no counting program and no waived program the phase judges, such as one whose baseline is off its waiver's `reaches`) but the corpus has comparable programs, a row is `not-killed-on-selection` with reason `no-selected-comparable-program`, and the mutant ran on none. A `timeout` or `unknown` that rests on the mutant's runs of the selected programs (its `executed` lists some) is `undecided-on-selection` for the same reason, with `selected_status` naming the status those runs give and its reason kept: its kill check is not run (exit 0) and its expectation is not checked. A `timeout` or `unknown` decided before any program runs (a mutant-scope failure such as `baseline-findings`) is the mutation's own and keeps its status.
- The lock is read (each row's `recorded_killer`, and the killer where that program is selected and kills) and left unwritten, uncompared: its verdicts are of the whole corpus (`lock: {status: "not-written", reason: "programs"}`). `--lock` itself is accepted, since a front end names it by default (`krs kink run`).
- The document names the selection (`programs_selected: {programs, from}`, the ids in corpus order and the summary read), counts `not-killed-on-selection` and `undecided-on-selection` in `counts`, and its `matrix` lists the selected programs alone, each member of the selection.

**Each mutation's own candidates (`--full --candidates FILE --no-sweep`).** A kill search that has reasoned out, for each mutation, the few programs that can tell it apart (its recorded killer, the controls that apply its edited rule) runs each mutant on those alone, in one run.
FILE is a TOML list of `[[mutation]]` tables, each an `id` (a mutation's, a generated grammar set's, whose rows take its list, or such a row's) and `candidates`, program ids, possibly none; `why`, `equivalent` (strings) and `missing` (a table of `start`, `rule` and `end` strings, a killer not yet written) record the reasoning and are not read. Any other key, a repeated id, or a program listed twice in one list refuses the run, as does an id of no mutation or a program of no program of the corpus.
- The run is a selection of programs whose programs are the union of the lists and whose mutations are the listed ids (as `--only`): one admission, the baselines of the union alone, and the floor of polls over the union (`--poll-floor` applies as to any selection). Each row's O and its waived phase hold its own list alone, so its `executed` and `killed_by` are the full run's for those programs, in corpus order; a call guessed or compiled ahead for a later row holds that row's list.
- A mutation none of its candidates kills is `not-killed-by-candidates` (counted in `counts`; with reason `no-selected-counting-program` where its list holds waived programs alone and none kills, `no-selected-comparable-program` where it holds no program that can kill, an empty list's), and one some candidate leaves undecided with none killing is `undecided-on-selection`. Every row names its `candidates`; nothing else is run, so no row is `survived`, its kill check is not run (exit 0) and its expectation is not checked. The document's `programs_selected` names the file (`candidates`), and the lock is read and never written, as for any selection.
- It needs `--full` and `--no-sweep` (no program off a list runs: the corpus is never swept), and refuses `--only`, `--program`, `--programs-from`, `--try`, `--from`, `--locked`, `--verify` and `--baselines-only`.

### The baselines alone: `--baselines-only`

`run --baselines-only` is step 1 alone: every program's expectation verdict (the definition's own baseline run judged against the program's stated expectation: `expect`, the flow's `expect_for`, or a statement that the program is rejected before it runs, waivers of expectations included) with no mutation list judged.
It needs no `MUTATIONS` operand (`kink-flow run FLOW.toml --baselines-only`), and one given (as a front end's layout gives it, `krs kink run`) is never read, so a list that does not exist or does not decode changes nothing.
- The specification is admitted and each baseline is run or read from the result cache, and judged, by the code a run of a list uses, under the same keys, so a later run of a list reads those records and runs no baseline again for its result update (each program row `cached`).
  The run then returns: no tier-1 store is opened, no mutation is resolved, compiled or run, and no outcome, mutant ends or resolution memo record is written.
- Nothing a mutation list decides is checked, and the document says so rather than reporting it as passed: `scope: "baselines-only"`; `mutations`, `counts`, `survivors`, `expectations`, `untargeted_rules`, `outcome_cache`, `matrix` and `schedule` null (never empty or zero); and `not_checked`, naming the list (`mutations`), each `[[waiver]] check = "mutation"` of the flow (`mutation_waivers.waivers`, which no list was read to check against, so a waiver naming a mutation of no list is not refused, as a run of a list refuses it: "the waiver would accept nothing"), and, given a lock, its mutation rows (`lock_mutation_rows`).
  Every program row, its class and its expectation are the ones a run of a list gives.
  stderr gets one line, whatever the output: `kink-flow: baselines only: N baselines judged, M against a stated expectation (...); no mutation list was judged, ...`.
- The lock is never written, since no list was judged. Without `--locked` it is read and left alone (`lock: {status: "not-written", reason: "baselines-only"}`); `--lock` is accepted because `krs kink run` names the corpus's lock by default.
  `--locked` compares the `[run]` section's `[[run.program]]` expectation rows with the program rows, and nothing else: `stale` (exit 1) where a verdict moved (`program_changes`, one stderr line each, as a run of a list names it), `undecided` where a recorded verdict rests on a baseline the clock stopped (the recorded verdict is kept, as under a run of a list), else `unchanged`, with `reason` `baselines-only`.
  The mutation rows and the section's header (the solver build and `work_factor` the mutation verdicts were decided under) are not compared; a full `run --locked` still owes them.
- It stores no `report.json`: the cache's last run report stays the last run of a list, which `report` prints and `fuzz --kill` reads.
- The exit status is `run_status` with stake `baselines-only` (`reference/checks.toml`): since no mutation is judged, each program's baseline class, stated expectation (including lapsed expectation waivers) and declared-end finding are asserted (`does-not-hold`, lapsed waiver or `undeclared-end` exits 1; `inconclusive`, `end-undecided`, `timeout` or `unknown` exits 3; `refused`, `error`, `end-classes-overlap` or `unticketed-end` exits 2), joined with `--locked`'s lock status and 2 for a refused specification or an unwritten record. Under a full `run` of a mutation list, a program's baseline class and expectation remain measured (only `not_run` errors such as `end-classes-overlap` and `unticketed-end` move its status).
- `--only`, `--full`, `--program`, `--programs-from`, `--verify` and `--output verdicts` (the lock section a run of a list writes) are refused with it (exit 2); `--jobs`, `--memory-reserve`, `--no-memo`, `--progress` and `--cache` work as in any run.

### The definition's whole text: a report, not a refusal

Once per loaded definition, after admission and before any program runs (so outside every run's clock and poll budget), `run` asks k-rust for its whole-text answer about the definition the input backend loaded (`Backend::text_sentences` of the compiled KORE text, for the main module): the sentences of the definition's own theory that k-rust decides false of every model, and those it finds and does not decide (k-rust `whole_text`).
A theory with no model has no final configuration in any model, so where a sentence is decided false every answer about the definition's runs is vacuous.
k-rust's library execute, which every kink run uses, does not apply that answer (krust's command line and RPC do, `TextAnswer`), and kink-flow only reports it: it refuses nothing, and it changes no row's class, no verdict, no expectation, no record, no digest and no cache key, so it is in no lock and no `--verify` comparison.
It is not cached: each `run` of the corpus asks it again (on kore.k's text the read takes one to two minutes). A `run` on a selection (`--only`, `--program`, `--programs-from`), such as the confirm of one mutant on its expected killer, does not ask it, since its answer is the corpus run's, and its document has no `definition_whole_text`.

- The run document's top-level `definition_whole_text` (absent where the specification is refused) is `"none"` where no sentence is decided false or undecided; `{decided_false: [id, ..], undecided: [{id, form}, ..]}` otherwise, each `id` the sentence as k-rust names it and each `form` k-rust's name of the undecided form (`UndecidedForm::name`, such as `hook-not-joined`), in k-rust's order; and `{not_read: "<error>"}` where the backend holds no text to read, which is not `"none"`.
  `definition_whole_text_counts` is `{decided_false, undecided}`, the length of each list, where the text was read.
- Each program row has `definition_nomodel: true` where `decided_false` is not empty, and nothing otherwise, so a definition with a model gives the rows it gave before. The rows the result cache stores are not marked.
- stderr gets one line, whatever the output, where a sentence is decided false (`kink-flow: the definition's whole text: N sentences decided false (no model: every answer is vacuous), M undecided`) or the text was not read (why). Undecided sentences alone print nothing: the document lists them.
- A K definition's text carries the prelude's ceil equation at `MAP.concat`, which k-rust finds and does not decide (`hook-never-paired`, a form it measures and does not refuse), so a K flow's answer is a list, never `"none"`; with no sentence decided false it prints no line.
- `undecided` is not yet the same on every run of k-rust on one text (k-rust lane NMWHOLE-3: 444 and 455 sentences on two runs on kore.k), so a reader compares `decided_false` alone.
- `compare` and `query` build their own documents and do not carry the report.
- Open: the same report per mutant definition, as a `definition_whole_text` member on a mutant's row where it differs from the baseline's. Asking it of every mutant costs the read once per mutant, and k-rust exposes no test of whether an edit touches a sentence the check reads (the hook pairs' joins evaluate the definition's other equations, and the existence check reads every equation at a symbol whose existence sentence is written), so no mutant row carries it yet.

### Kills under each projection

`[run] projections` names the projections `run` judges every mutation under, in the order written, each a projection of the flow; by default every projection the flow has but its snapshot projections and the metrics an implementation states, which is `default` alone for a flow that declares none.
A definition-sourced metric ("Metrics") is a projection of the definition's run, so it is listed by default, may be named in `[run] projections` and in a mutation's `expect`, and is judged as below.
A snapshot projection relates an implementation's answer to a value a user accepted ("Snapshots"), which no mutant of the definition gives, so `run` judges none: naming one in `[run] projections` is refused (`run.projections[i]`), and so is naming one in a mutation's `expect` (MUTATIONS.toml); a flow whose every projection is a snapshot judges its mutations under none (each row's `projections` is empty), and its search compares no cell of the end, since a snapshot projection keeps none in the record ("Which cells are compared").
A flow that declares no `[[projection]]` is judged as it was before projections existed: its one projection is the search's own observation, and no row names it.

A flow that declares projections gives each row `projections`, one `{name, status, killer, reason}` per listed projection (a grammar mutation's adds `direction`, and is judged over the cases its domain holds, "Grammar edits"), and each executed entry `projections`, the verdict of its program under each listed projection (`killed`, `agree` or `unknown`; `outside-domain` where the projection's domain does not hold the program, which is then neither judged nor counted under it, as `compare` leaves a view outside its domain out).
An `end` or `trace` projection observes a function of what the search's slots compare (some of the record's cells, functions of those cells evaluated in one observer, some of the channels), so a difference under it is a difference of the search's slots and an agreement of the slots is an agreement under it: such a projection can turn a kill into a survival, never the reverse.
An `accepts` projection need not: under `[stop]` whether an end is accepted depends on how a path reached it (`halt`), which no slot compares, so a mutant that is stuck where the baseline stopped agrees on every slot and may still be killed under it.

- A projection whose observation is the search's own (kind `end`, no `views` or `observer`, the cells the record keeps, every channel of `[observe]`) has the row's status, killer and reason; where it has a `domain`, the search's verdict of each program of its domain is folded as below.
- Any other `end` or `trace` projection is judged per program, live or from tier 1, from the mutant's request, which went on past its first decided difference wherever the projection needs it (below, "How far a mutant's request goes"): the request's exit stop slot (read by an `end` projection) and each channel the projection reads (by its `channels`), judged alone, give their outcomes; a decided difference on a channel the projection reads kills, wherever the search's first difference was; where the request's cells slot distinguished, an `end` projection compares the baseline's ends, as its result record keeps them, with the mutant's request's, as the live call gave them or the mutant ends store keeps them ("The cache directory", `mutant-ends/`), under its own cells and views: by the front end's comparison (`krs kink`: as `compare` compares two sets of ends, the views evaluated at both sides in the projection's one observer), or, under kink-flow's own front end, by the projection's own cells as the second slot projects them.
  A program is killed under the projection where a slot or channel it reads proves a difference, `unknown` where one it reads is undecided (a mutant run that is not complete or whose ends are not data under the other definition, an inconclusive comparison, a failed run, a request a bound or the clock stopped before it reached what the projection reads), and `agree` otherwise.
  A one-sided kill (a mutant run its work budget cut, `budget.work_factor`) is never re-judged through the projection's cells or views, since the cut run's ends are not every end it has: where the search's cells slot distinguished one-sidedly, the program is `unknown` under the projection.
  A one-sided difference of the exit stop slot, which an `end` projection reads as the search does, kills under it (kink's `trust.md`, "What a kill under a projection trusts").
- An `accepts` projection is judged per program from both sides' ends, whatever the slots say: the program kills under it where the baseline and the mutant differ in whether they accept it.
  Each side's acceptance is `compare`'s acceptance of the definition's ends ("Acceptance: acceptance views and `rejected`"): an end some path reached at the corpus's stop, or of a declared `finished` class, is accepted; one of a declared `refused` class is rejected; a gap (an end off the stop of class `none`, or of no class where the definition declares no end) is rejected where the definition declares a `finished` end, and decides nothing where it declares none (`no-finished-end`: a completed run is then not told from one with no rule); every end accepted, the program is accepted, every end rejected, it is rejected, and ends of both kinds, or one whose class is `undecided` or `overlap`, decide nothing.
  So over a definition with no `finished` end a program both sides end at the stop agrees, and one a declared refused end ends on one side and the stop on the other kills.
  The baseline's ends are its program row's; the mutant's are its request's (an `accepts` projection lets no difference end it, so it runs to its end), the live call's or the mutant ends store's, each projected as the record's second slot keeps the baseline's, and classed by the baseline definition's own declared-end functions (one fixed observer: an edit of a declared end's function changes no class).
  An undefined step is read alike on both sides: the baseline's program row states one (`undefined_steps`), and a side that takes one beside ends it accepts at is not known to accept the program, one beside ends it rejects at rejects it.
  The refusal's parts (the refused end, its reason) are not compared: a mutant that rejects at another refused end agrees.
  The program is `unknown` under it where either side's acceptance is not decided, where the mutant's run is not complete (a one-sided kill is never taken through it), where its ends are not data under the other definition, where it lists no end (every path takes an undefined step, or its one path is proven never to end: no rule defines the acceptance of the empty set of ends) or takes an undefined step beside ends it accepts at (an undefined step is no end in kink's record, and whether it rejects is not stated), and where the mutant's run failed or gave no ends to read; a run that takes an undefined step beside ends it rejects at rejects.
  A cached program with no ends record, whose slots would not refuse one, runs again where the projection needs it.
- A definition-sourced metric is judged per program from both sides' counts of its channel: the program kills under it where both counts are decided and differ, agrees where both are decided and equal, and is `unknown` otherwise, with the reason.
  The baseline's count is its result record's, decided as "Metrics" says.
  A metric lets no difference end the mutant's request, so the counted channel is judged alone on the run past the search's first difference (below), given the baseline's count `c`:
  where the request is one path that closed the channel by its end or by a proven cycle that observes nothing new (a return at a settled leaf with the run's sides; each keeps its elements for good), the mutant's count is that path's number of elements, and the program kills where it is not `c` and agrees where it is;
  where the request's one path held element `c + 1` at a point (Foldiboy round 3), the program kills, on the facts known at that point, whatever later ended the request (the work bound, the clock, a crash): a channel's count only grows along a path, so the path's count, if it has one, exceeds `c`, and if it has none the channel is not closed at `c`; kink-campaign marks that point as it marks a latched difference ("How far a mutant's request goes"), so a slower host whose clock stops the request before it is `unknown` there, and the lock's clock rule applies; whether the count is greater or smaller is `check`'s concern (`direction`), not the kill's;
  otherwise the channel's verdict is read: an agreement of the channel to its end is an agreement of the counts, every path of the mutant closing the channel as the baseline's does after the same elements;
  a first difference on the channel, of the two sides' one paths, at index `c`, where the baseline's channel closes and the mutant's path holds a content (a difference read during the run, not where the path ended), kills: the mutant's count exceeds `c` whether or where its run ends;
  a first difference on a point class's channel, of the two sides' one paths, at an index `k` below `c` read where the mutant's path ended is the mutant's channel closed after `k` elements: it kills where the closure is by the path's end or by a cycle, and is `unknown` where the mutant's path takes an undefined step, which is no end in kink's record (the definition does not say what the run does there, so the count is not decided by it, as the baseline's count needs a closure by its end);
  every other difference is `unknown`: below `c` read during the run (a content, the count unknown), a log's read where the path ended (a log is read again at the end, and the record keeps the position, not whether the element there was a content or the closure), at `c` read where the path ended (maybe another closure after the same elements), or of prefix sets; and so is a channel the request left open (a bound or the clock stopped it, or it split into several paths, which have no one count).
  Where the request went on past the search's first difference, an `unknown` count names the count the request reached and the baseline's, and, where the work bound, the clock or a failure cut the request, what cut it (below).
- An `accepts` projection over a definition that declares no `finished` end (under kink-flow's own front end, every K flow whose `[[end]]` declares none) is judged as above, program by program: a program whose ends decide both sides' acceptance (at the stop, or of a declared `refused` class) is killed or agrees, and one with a gap on either side is `unknown`, reason `no-finished-end` (a code, not a sentence), which a row's `unknown` status under the projection then carries where that program is its first undecided one.
  A program whose baseline's acceptance is not decided (a gap without a `finished` end, or any other reason) is `unknown` under it whatever the mutant does, so it is judged so with no run: the search under the projections never runs it for an `accepts` projection, and the projection does not empty its stop set (below).
- A program whose entry states that it is rejected before it runs and whose statement is met (`expect = { rejected = "parse" | "input" }`, class `rejected`) is rejected by a rule mutant too, at the same stage: neither stage reads a rule, and a rule mutant's grammar and inputs are the specification's.
  A grammar mutant rejects a program stated rejected at `input` as the specification does: the decoder reads the program's inputs before any parse and reads no grammar.
  Under an `accepts` projection each such program is an agreement, so a row whose domain holds only such programs is `survived` under it, never `error` (`no-comparable-program`); a grammar row judges a program stated rejected at `parse`, which its mutant may parse, by its reparse and its run alone (above).
  An `end` projection compares ends, which such a program does not have, so a domain of only such programs is still `error` (`no-comparable-program`) under it.

A row whose status no program decides (`invalid-mutation`, `unkillable`, `equivalent`, `not-admitted`, an `error` no program gave, such as a corpus error, a mutant-scope failure, or a row no program ran) has that status under every projection.
A `timeout` or `error` row its programs decide is judged under each projection as any other row, on the programs of its domain: a program outside the domain that the clock stopped, or whose run failed, moves nothing under it.
Otherwise a projection judged per program is decided by tier 1's rule over the programs judged under it (step 4 above, "Outcome cache, tier 1"), with the programs of its domain as O and its own kills as the kills: `killed` by its recorded killer while that program kills under it (decision U2, per projection: the killer the lock's row records under that projection, "The corpus record"), else by the first program of its domain in the search order C that kills under it, once every program of its domain before that one in C is judged; `timeout` when every one is judged, none kills, and the clock (`budget.time_ms`) stopped the mutant's run of some program judged under it, as the row's own status is `timeout` where no program kills and a run did not finish (the lock then keeps a verdict it records there, "The corpus record"); `survived` when every program of O in its domain is judged and agrees; `unknown` when every one is judged, none kills and some is unknown (the reason of the first in C); `error` with reason `no-comparable-program` when its domain holds no program of O.

`[run] executed_cells_only = true` (default `false`; DECISIONS, 2026-12-10, "The layer-5 campaign stops a row at its first kill") changes what a first-kill row judges once a projection kills: a mutant is detected once any listed projection kills it, and another projection's verdict on a detected mutant is a diagnostic, so the search under the projections stops there rather than run the programs every other projection still needs.
The row's search under the projections runs as above until some listed projection is decided `killed` (by tier 1's rule over the programs judged under it, or, for a projection whose observation is the search's own, by the row's killer); the *cut* is then the position in C of the earliest killer some projection is decided killed by.
From there it runs only each projection's preferred killers alone (decision U2: its recorded killer, and a `--try` hint), never the rest of a domain.
Every listed projection judged per program is then judged by tier 1's first-kill rule over the programs of its domain in C up to the cut and its preferred killers judged under it: `killed` by the killer that rule decides, else `not-judged`, with no killer and no reason.
`not-judged` says neither that the projection kills the mutant nor that it does not: the programs after the cut were not run for it. It is never `survived`, `unknown` or `timeout`, not even where every program of its domain was judged (a row no program kills but some projection kills, say), so that a verdict does not depend on how far a row ran; a domain holding no program of O is still `error` (`no-comparable-program`).
Taking the cells up to the cut, not every cell judged, makes the verdict the same whichever way the row reached its kill: a cold search of C, valid records (which may hold cells past the cut), or the lock's killers run alone (a projection's recorded killer is one of those up to the cut, or it was `not-judged`).
A row no listed projection kills is judged as without the key, its search sweeping every program, the survivor evidence; so is every row under `--full` (every cell runs), under `--verify` (which judges no projection), and of a grammar mutation (judged by its cases, "Grammar edits").
No waived program runs for a `not-judged` projection, since its O part did not decide that nothing kills.
The run document counts `not-judged` in `projection_counts` (only where some row has it, so a document without one is the bytes it was), the lock writes the entry `{ name, status = "not-judged" }` with a comment saying what it is and counts it in no `[[run.projection]]`, `prune` reads its programs with no verdict as unknown, as under an `undecided` entry, and the lock's clock rule reads it as an `unknown` entry (a run the clock stopped up to the cut might have killed).
The key enters no digest, record key or lock header: it changes which programs run, never what a run of one gives.

#### How far a mutant's request goes

A mutant's request of a program ends at its first decided difference only where that difference decides every projection judged on the program; otherwise it goes on until every one is decided, or until its paths end, a return, a bound or the clock stops it.
The projections judged on a program are the search's own observation, which reads every channel, and each listed projection whose domain holds the program (a program of undecided membership is judged as one outside it) and that observes something.
A decided difference on a channel `c` kills under the search's own observation and under every `end` or `trace` projection reading `c`, whatever the mutant does next: a kill rests on facts of a prefix of the mutant's path.
It decides nothing under a projection that does not read `c`: an `end` projection reads the mutant's ends, which only the run past the difference reaches, and another channel it reads may still differ; an `accepts` projection reads the ends alone; a definition-sourced metric reads its channel's count, which only the channel's closure fixes.
So a program's *stop set* is the channels every projection judged on it reads, empty where one of them is an `accepts` projection (over a program whose baseline's acceptance is decided; over another it reads nothing), a definition-sourced metric, or an `end` projection reading no channel (a `trace` projection reading none constrains nothing); a difference on a channel of the set ends the request, as today, and a difference on another channel is *latched*: kink-campaign keeps it, with the facts of its point (a *mark*: the leaf a request ended there would have made, the diagnostics of the path up to it and the run's facts known there), and the request goes on.
A difference ends a request only where it is decided, its point's leaf settled with the run's sides up to it (Foldiboy round 3): a difference at a point whose facts do not decide it closes only that channel's comparison from there on, while the other channels and the end slots still carry facts, so a request that ended at one is made again, latching it (and the earlier ones of its set), and goes on; a request therefore ends only at a decided difference on a channel of its set, at its paths' ends, at a return, or at a bound or the clock, and a channel whose first difference is undecided stays `unknown` under every projection that reads only it.
The run's last request is found by scouting, not by making the request again once per undecided difference, each time from the program's start (a cost that grows with the square of their number): where the first request ended at an undecided difference, one more request, the *scout*, latches every difference of the set, each at a mark.
A request is a function of the program and the probe's answers up to each point, so the request latching `j` differences of the set repeats the scout up to its `j`-th such mark and ends there, and the mark's judgement (on the facts known at its point, the leaf that request ends at included) is that request's: whether its difference is decided.
The first of the scout's marks past the first request's end whose difference is not known to be undecided (decided, excluded, or its analysis cut) is the end of the run's last request, which is then made once; where there is none, the scout is itself the last request.
A run therefore makes three requests (the first, the scout and the last; two where the scout is the last) where one latch at a time would make `K + 1`, `K` being the undecided differences the last request latches: one more at `K = 1`, as many at `K = 2`, fewer from `K = 3` on; a run whose first request ends decided makes that one request, as before. (A last request whose own judgement leaves its end undecided, as only a cut analysis can, is scouted past again, and a scout that tells nothing goes on one latch at a time, below.) Its evidence and verdict are those of the request made again one latch at a time, by construction, wherever neither the clock nor a bound of an analysis stops it: no clock bounds the requests but `time_ms` (no step has a time limit, and each solver query is bounded by Z3's resource units, `smt_resource_limit`, not by time; under the no-Z3 profile no solver runs).
A scout that fails, or that completes short of the first request's end, tells nothing, and the run goes on one latch at a time.
The program's run on the mutant is the whole chain of its requests, so the clock (`budget.time_ms`) bounds the chain, not each request: the run has one deadline, its start plus `time_ms`, which also bounds the analyses of its cell, and each request is given only the time left to it.
A chain the deadline stops is a `timeout`, as a single request the clock stops is (never cached), and is that chain's furthest request stopped there: where the clock stops a request before the end of the previous one, or stops the scout past the end of the run's last request with no kill at a mark up to that end, the last request then having no time left, the chain is the previous request stopped by the clock at its end, its marks judged as they were, so a kill decided at a mark the chain reached holds, as it does whatever later ends a request.
The scout is a request too: where the clock stops it past the end of the run's last request and one of its marks up to that end kills (a mark of the set whose difference is decided, or an earlier one), the run is the scout stopped there, killed at its first such mark.
It is the request the clock stopped right after the mark at that end: it keeps its marks up to that end, each judged on the facts known at its point, its channels as they stood right after it, and no leaf or fact of its own, so nothing the scout met past that end (a later mark, a channel's later element, a path's end) is read, under any projection.
A request decided before the deadline keeps its verdict; only a run that would have outlasted `time_ms` becomes a `timeout`.
A flow whose every listed projection reads every channel (the implicit `default`, or projections with the search's observation) makes the requests a flow without projections makes.
`--verify` makes the requests `run` makes, and a derived search (`coverage`'s list) judges under no projection, so its requests end at their first difference.

Every projection is judged on the facts known up to its own decision point (Foldiboy round 3): how far a request goes depends on every projection judged on the program, so a verdict that read facts past its own point would depend on the other projections the flow lists, and a flow's verdicts under a projection are the same whatever other projections it lists.
The decision point of the search's own observation, and of a projection reading channels, is its first decided difference on a channel it reads (where it has none, the point below that its other reads have); of an `end` or `accepts` projection, the request's end (its paths' ends, or a return that stands for the empty set of ends); of a definition-sourced metric, where its count is decided: at the channel's closure, or where the mutant's one path passes the baseline's closed count.
The facts at a point are the step facts and the definition's facts known up to it (the diagnostics of the path, the contradicted claims seen so far) and the leaves the run had made: what a request ended there would have held, which kink-campaign keeps at the point's mark.
So the search's own status, killer and reason are those of the request cut at its first decided difference, in every flow, and a bound, the clock, a crash or a failure the request meets later revokes no kill: a latched kill is today's kill.
A contradicted claim of the definition (a `total` or `preserves-definedness` claim, or an unconditional `\ceil` equation that an equation or a builtin of the definition refutes, claim `ceil-equation`, that is false) that the request finds after a kill's point never moves the kill; the whole run's claims count only where the decision point is the request's end, so the run past the point is excluded there (an `end` projection is then `unknown`, and its reason says the run past the first difference is excluded).
Such a claim is reported as a warning on the row: the program's executed entry has `contradicted_later` (the claims the completed request found, as `specification_diagnostics` lists them), the run document lists it in `kills_contradicted_later` (`{mutation, program, search}`, `search` `row` or `projections` for an entry of the row's `projection_search`), and `kink-flow` writes one line to stderr for it: a finding about the definition's claims, which the flow that went past the point saw.
Where the work bound, the clock or a failure cut the request past its first difference, its executed entry has `cut_past` (`{by: "work-bound", polls, bound}`, `{by: "clock"}` or `{by: <failure>}`), live and cached, and a projection left `unknown` there gives the cut as its reason, with the program and the first difference (`the work bound (195 polls) cut the mutant's run of `go` past its first difference at `emits` 0`), followed for a metric by the count reached and the baseline's (`; count 41, baseline 1`); a verdict the cut did not leave undecided keeps its own reason (a metric whose baseline has no count, a point the projection reads that the request reached but whose facts are not decided).
Where the clock stopped the request past its first difference, its executed entry also has `stopped_past` (true): the search's own status is decided at the first difference, but a projection that reads past it depends on that run, and the lock's clock rule reads it as a run the clock stopped under such a projection ("The corpus record"), whose reason says the run was stopped past its first difference.

A request of one path that returns to an earlier state of itself with nothing new observed (kink-campaign's cycle) never ends: every instance of its start follows that path, so its set of ends is empty, as for a run whose every path takes an undefined step.
"Nothing new observed" counts only what a later judgement rests on (Foldiboy round 3): a channel that differs from the baseline's closed channel and whose count passed the baseline's is settled, and its further elements are not new, so a loop that emits only on settled channels (a boundary channel per instruction, say) returns; such a channel is not closed by the return, its count being the one decided at the pass, while a channel silent in the loop is.
States are compared with the content of each `List` cell no rule reads blanked (a log the rules only append to, k-rust's unread cells), except a cell a channel, a log or an observer function of `[observe]`, or a `[stop] when` condition, reads; an end projection's views read ends after the run and protect no cell.
A rule that holds a cell group by an alias (k-rust's frontend writes one for a rule that reads a cell of the group and puts the group back unchanged) reads no cell of it by that alone (Foldiboy round 4, R4-1).

That empty set differs from a baseline's ends, so such a mutant is killed by the search's exit stop and cells slots and under every `end` projection where its baseline has ends; it agrees with a baseline whose ends are empty (all undefined steps), which only a channel tells from a divergent run; and an `accepts` projection is `unknown` there, since no rule defines the acceptance of a run with no end.
A definition-sourced metric reads the cycle's closure as a decided count.

The first-kill search stops at the first program the search's slots kill, which a narrower projection may not kill.
The search under the projections then judges what each projection still needs: first every valid outcome record of O, the ones the row did not read included, from its slots and, where its cells slot distinguished, from the mutant ends store; then, while some projection needs a program no record decides, one campaign call (under the row's schedule) runs, in C, the programs of its domain that are not judged under it, cut before its first judged kill in C, or its recorded killer alone while that is not judged.
Where its decision needs C and no record gives it (several kills are judged and the outcome file keeps no compiled edit), the call runs its first judged kill in corpus order, which gives C, as tier 1 runs a mutant live when no compiled edit is stored.
Each test of the call is judged under every listed projection, its outcome and ends records are written as the row's calls write theirs, and the next call follows until every projection is decided.
A program runs at most once per command whatever the number of projections, since every projection judges the same run; a program whose outcome record has a distinguishing cells slot and no ends record runs again where a projection needs it.
A second run with the same inputs makes no call for the projections.
None of this enters the row's own status, killer, reason, `executed` or `calls`: the row has `projection_search`, `{calls, call_wall_ms, executed}`, where the search under the projections made a call or read a record the row did not read (each entry with its `projections` verdicts; a live one shows no KORE; a grammar row's runs alone made only for its projections, `alone` true, "Grammar edits"), and `error`, `{reason, detail}`, where one of its calls met a corpus error (the run then stops after the row, which keeps its own status, and exits 1).
A projection stays `undecided`, reason `projection-search`, only where a call failed to judge a program it needs (such a corpus error, the host's `infrastructure` failure of the mutant, or a lowering time limit): an event of the host, never a function of the run's inputs, so the lock keeps the verdict it records there ("The corpus record").
Any other mutant-scope failure of such a call stops the mutant before a test, a fact of the mutant, which the row's own search ran (its call or its valid outcome records): the two contradict each other, and the call is a corpus error, `outcome-conflict`, as for the row's own calls.
A row the resolution memo decides whose projections need a call is resolved live (a memo's facts carry no mutant to run).

Nothing of this is cached as a verdict: each verdict under a projection is recomputed from the stored records on every run, so no key names a projection; the records the search under the projections writes are tier-1 records and mutant ends records like any other, keyed by the mutant and the program.
A tier-1 record names how far its request went (`extent`): `cut` where it stopped reading its channels at a difference (a difference of its stop set ended it, or, with every channel in its set, it found one where a path ended or at a return, where a request without a set stops reading the other channels), `complete` where it went as far as its paths, a return or a bound of polls let it and read every channel there.
A complete record serves every request (a complete request is the same whatever stop set it ran under, since every difference outside its set was latched and every channel is read to its end), and keeps the request past the first difference (`request`: its end slots, whether it diverged, each channel judged alone with its count), which the judgement under a narrower projection reads; its mutant ends record holds the request's ends.
A cut record serves exactly the stop set it was made under: one of a request with every channel only a program whose stop set has every channel, and one of a request under a narrower set that a difference of the set ended names that set (`stops`, in its key, `<program digest>@<set digest>`) and serves only that set, since under another set the difference that ends the request comes earlier or later; a program with another set runs again.
A request under a narrower set that neither completed nor stopped at a difference of its set (a bound, the clock or a failure past its first difference) is not recorded; a cut record does not replace a complete one of the same run, and a complete one removes the cut records of its run.
A cache never changes an answer: a record serves a request only where it gives exactly what that request would.
The most complete record decides within a flow, whose projections fix how far its requests go; across flows sharing a cache a complete record serves a program whose stop set has every channel (the kill at its first mark is the cut kill), and there a narrower projection reads the run's own slots, not the request past them, wherever the request found a difference, as the flow's own request (cut there) would.
A request whose run past its first difference contradicts a claim is excluded there and, as every excluded run, writes no record: the kill at its point stands in every flow, and the claim surfaces in the flow that went past the point (`kills_contradicted_later`).
Adding or editing a projection that changes the record's union of cells changes the second slot, which tier 1's key names, so every mutant runs once again; the mutant ends store, keyed without the slots, cannot stand in for the slots' outcomes.
`run --verify` re-proves a complete record by a request with the empty stop set and a cut one by a request with every channel, and re-derives, in a flow that declares `[[projection]]`, each mutant ends record a run would read (the one beside each valid outcome record, where it serves the program's bound of polls) from the program's live run: a record of another run (any member but the bound of polls it was asked under differs, or the live run stores none) is a mismatch, as an outcome record's is.
A flow that declares none reads no ends record, and its `--verify` reads none.
`--verify`, and the searches `coverage` and `prune` make, judge under no projection.

Where a listed projection has a `domain`, the run document has `projection_domains`, by projection name the ids of the programs its domain holds, which the lock's clock rule reads ("The corpus record").
Where a listed projection's domain names patterns and leaves the membership of some program undecided ("Projections"), the document also has `projection_domains_undecided`, by projection name `[{program, detail, clock_stopped}]` in manifest order (`clock_stopped` `baseline` or `search` where the answer the membership rests on is of a run the clock stopped, else null).
Such a program is not in `projection_domains` and is judged under the projection as one outside the domain is: its executed entries name it `domain-undecided` there.
Since it may be held, a status that rests on every program of the domain does not stand: a projection some program of O of which has undecided membership is `unknown`, reason `domain-undecided`, where it would be `survived` or `error` (`no-comparable-program`); a kill by a program the domain holds, a `timeout` and an `unknown` stand.
A grammar row judged under the projection reads it alike.
The run document of a flow that declares projections has `projection_counts`, one `{name, counts, survivors}` per listed projection in the listed order: `counts`, the rows per status under it (each status of `counts`, then `undecided`), and `survivors`, the ids of the rows that survived, timed out or are unknown under it, in row order, as `survivors` lists the rows' own.
They count the run's rows, as `counts` does; the lock counts the rows its section holds ("The corpus record").

#### What a run compares where it looks for a return

Under `[observe]` the check and run documents have `cycle_cells` (check version 23, run version 51; Foldiboy round 4, R4-2), the baseline's report of what the runs compare their states up to: `{cycle_states, cells}`, `cycle_states` the states a run keeps to recognize a return (0: none, so no return is recognized), and one entry per candidate cell of k-rust's analysis (a `List` cell some rule's left-hand side holds), `{cell, path, status}`, `cell` its K name and `path` its KORE cell symbols from the top cell down:

- `blanked`: no rule or equation reads it and nothing the run reads keeps it, so a return is recognized up to its content;
- `read`, with `reader`, the first sentence k-rust found to read it: `{kind: "rule", rule_label, position, clause, variables, at, text}`, `clause` the part of the check it breaks (`root`, `pattern` at the position `at`, `repeated`, `existential`, `requires`, `ensures`, `right-side`, `right-side-shape`), or `{kind: "equation", theory, key, equation_label, position, text}`, `key` `{symbol}` (rooted on the cell's path), `variable` or `conjunction` (rooted nowhere in particular), or `{names}` (a predicate equation naming a cell of the path);
- `kept`, with `kept_by`, every read of the run that keeps it, each `{kind, cell}` (the cell read: the cell, an ancestor or a part of it) with `kind` `point` or `log` (and its `channel`), `observer-functions` or `stop-condition`.

The status is k-rust's rule, the one every run's cycle watch applies (k-rust-backend `BackendDefinition::blanked_cell_paths`), so the report and the runs agree. A mutant's runs compare their states up to the mutant's own unread cells, which its edit may change. Under `krs kink`, each entry and each `kept_by` entry has `krs_cell`, the declared path (`cpu.bus`), and a `reader` names its rule by KRS item (`krs_rule`).
Why a particular request found no return is not recorded: what the report says per flow is what a run's states are compared up to, and a run's own facts beyond it (states not compared because they are symbolic, the room full, the progress changing) would be a new member of the outcome record, whose store every corpus would then rebuild.

**What time a definition can return with** (Foldiboy round 5, R5-1). A return is a state equal to an earlier one up to the blanked cells. A definition whose state holds a quantity that only grows therefore never returns, and a looping mutant of it runs to the work bound, leaving `unknown` every projection that needs its end. Such quantities include a step or cycle count since the start held in a cell, or a log whose length or contents a rule reads (`read` above). A definition returns where its time is relative to now: a count of steps until the next event, which stops changing once nothing is pending. A counter that wraps returns too, but only after a full period, so only where the work bound allows that many steps. The period need not fit `cycle_states`: a run keeps the first `cycle_states` states after its probe's progress last changed, and compares every later state with them, so a return to one of them is recognized however long the loop. What must fit is the path's entry into the loop: it must reach the loop before those states are all kept. `cycle_cells` reports a log that a rule reads, but an `Int`, `Map` or other cell that only grows is no candidate and is not reported. To check a loop by hand, take two configurations a pass of the loop apart (with `krs run --stop-before` and two stop counts, say): the run returns there where they differ only in cells `cycle_cells` reports `blanked`.

### Determinacy kills

`[run] determinacy = true` is for a corpus whose specification must never rest on a host's free choice: it gives every pair a slot more, `determinacy`, after every other (after `observations` under `[observe]`), which kills a mutant whose run reaches a value the definition's decisions leave open where the baseline's run reaches none (kink `trust.md`, "What a determinacy kill trusts", states what such a kill rests on).
A run reaches one where k-rust's `implementationChosenValues` list of the run holds an entry, or a leaf of it stopped at an open point.
The slot `distinguish`es where the baseline's run is complete (every side a value or a crash) and reads no open value and nothing else excludes it, and the mutant's run is ground (on a definition with no rule that introduces a variable), did not time out, reaches an open value, and has no other exclusion; it `agree`s where both runs are complete and read none, and is `unknown` otherwise.
On a symbolic run the read could sit on a path no instance of the program takes, so only a ground run shows the read reached.
A mutant whose run reached an open value gives no side to its end slots; under the key its program is compared on the slot (its end slots `unknown`), so a determinacy kill is a kill like any other: the executed entry's `slots` has `determinacy` `{outcome: "distinguish", subjects: {"baseline": "decided", "mutant": "open"}}`, its `difference` is null (the two runs' ends are not what differs), and first-kill order, `--full`, `--jobs` and tier 1 read it as any kill, on a program judged by its ruling (`[ruled]`) too, whose document judges answers and not this ("Programs judged by their ruling").
A baseline that itself reads an open value keeps today's verdict: its program is not comparable.
Without the key nothing changes: no pair has the slot, the program of a mutant whose run reached an open value is `unknown` with reason `implementation-chosen-value`, and every tier-1 context, record and verdict is the one before the key existed.
The tier-1 context names the key (`determinacy: true`) only when it is set, so a record under it, which has one slot more, is never served to a command without it, nor the reverse.
A projection judged per program ("Kills under each projection") reads only the slots its observation is a function of, never the determinacy slot, so a determinacy kill is `unknown` under it; a projection whose observation is the search's own has the row's status, the determinacy kill's included.

### The killer record, compile workers and memos

`--lock FILE` names the corpus record, whose `[run]` section is the killer record: one recorded killer per killed mutation, kept while it still kills, which the search tries first ("The corpus record", which states the killer rule, when the section is written and what `--locked` compares).

**The lock of a list run in parts (`run FLOW.toml MUTATIONS --from DOCUMENT... --lock FILE [--locked]`).**
A run of `--only` never writes the lock, since it judged only its selection.
A list measured in parts (several `--only` runs, on one host or several) gets its lock from their documents, without running anything: `--from` builds the run of the whole list where the lock reads it (every mutation's row, in list order, with the parts' header and program rows) and settles `FILE` with it by the writer a whole run uses, clock rule included, so the section is the bytes `run --lock FILE` writes after a run of the whole list from the same record (`tests/all/lock.rs`, two halves against one whole run); with `--locked` it compares instead.
A row is a function of its own mutation's resolution and of the run's inputs, not of what else `--only` selected, so parts compose where they share those inputs.
Each run of `--only` records what composing needs (`selection`: the ids `--only` named, `list_sha256`, the identity of the written list, and `list`, every id the run judged, generated rows included, in list order); a document without it (one written before it) is refused.
`--from` refuses, exit 2 and `FILE` untouched, with a reason naming the document and member or the mutation, unless every document is a run of `--only` of the list given (its `list_sha256`, and the same `list` in each), not stopped, not narrowed by `--program`, with an admitted specification and no `--verify` mismatch; agrees with the first on the specification (`spec.digest`, `spec.files`, `spec.execution_digest`), `kink`, `k_rust_revision`, `result_schema_version`, `profile`, `z3`, `work_factor`, `schedule`, `projections`, `projection_domains` and `definition`, and on each program's expectation verdict and whether the clock stopped its baseline; and the documents together hold every mutation of the list, a mutation two of them hold having the same verdict in each (status, reason, horizon, killer, `killed_by`, projection entries, the clock-stopped runs on the mutant).
`kink_build` may differ between documents and each is printed: the section states no kink build, and the solver build it does state (`z3_version`, `z3_library_sha256`) is compared.
Run the parts against the record `FILE` holds: each part tries the recorded killers first, so parts run against another record may name another killing program (still a lock the next run keeps, but not the whole run's bytes).
The rules no mutation targets are not in the lock, and the output's `not_checked.untargeted_rules` says the parts did not compute them.

**What it costs.** With a lock, a killed mutation whose cached outcomes are gone (a fresh checkout, a specification edit) costs one cell, its recorded killer's run; a survivor costs every program, with or without a lock.
Adding a case runs, warm, only the new case for each survivor and nothing for a killed mutation, whose recorded killer still kills; with the full rendering as the lock, every mutation would run the new case.
Without a lock, a run after a specification edit computes the canonical prefix of C up to each killer again.

**Compile workers.** `--compile-workers N` (4 by default) compiles mutants ahead of their turn on up to N threads, capped at the host's parallelism and at half the process's memory allowance, counting for each worker one compile in flight and the at most 8 compiled mutants it keeps (kink-native `NativeValidator::compile_workers`; re-pin L1-3, L1-3-fix-1).
The mutations are taken in chunks of 4 N; for each chunk the mutants of the mutations that would make a live call given the stores at the chunk's start (each mutant and, when claims are removed, its claim-free definition) are compiled, every worker is joined, and then the chunk's mutations run exactly as with one worker, one at a time in list order, every load, consistency check and execution on the calling thread.
A worker thread runs only two steps: relinking an applied mutant and compiling it, which k-rust documents as independent of the thread; each patch is applied (and its edited rules typed, a recursion with no stack guard) on the calling thread, before the workers start (review L1-3-1 D1).
A mutant compiled ahead is the mutant its call would compile (k-rust documents relinking and compiling, and nothing after them, as independent of the thread: `docs/compatibility.md`, "Concurrency"); a refused or panicking patch or compile is not kept, so its call applies and compiles it again on the calling thread.
A guess that a mutation would call costs a compile when it does not, and the call compiles as usual when it does not guess, so no row, outcome, lock or report depends on N (`tests/all/compile_workers.rs`, cold and warm, 1, 2 and 4 workers).
On `examples/imp`, cold, mutant compiles are about 28 % of the run's wall time; a warm run, which tier 1 decides, compiles nothing.

**Jobs.** `--jobs N` (`auto`: the host's available parallelism; 1 by default) runs the programs' live baseline result runs, the slowest part of a cold run, on up to N worker threads, before any row is judged, and the mutant's runs of each campaign call over several programs and of the mutations to come (below); the mutations still run one at a time, every call still on the calling thread, and the compile workers compose with it.
A run waiting for a thread starts only when the host's available memory (`MemAvailable` on Linux, or Mach `host_statistics64` `(free - speculative) + external + purgeable` pages on macOS) holds its charge beside the charge of every run in flight and the reserve (`--memory-reserve GIB`, a tenth of the host's total by default), as `compare --jobs` admits an implementation's run; with no `memory_mb` every run is admitted on the reserve alone (charged 0), and the document says so (`admitted_on_reserve: true`, only with N above 1).
A run's charge is `[budget] memory_mb`, the declared peak of one job, until four runs of the pool have ended; from then on it is what the pool measured a run to hold, with a margin: one and a half times the most the process's resident memory (`VmRSS` on Linux, `ri_phys_footprint` on macOS) stood above its value when the pool began, divided by the runs in flight, read as each run ends; at least 512 MiB and at most `memory_mb`.
The runs of one process share the loaded specification, so a run adds far less than the declared peak of a run of its own; the reading is no bound: it is taken after the ending run's work has returned, so the runs in flight can hold more at their peak than it says, and the margin and the reserve hold the difference (on the 30 heaviest programs of krs's kore.k flow, a run in flight grew at most 0.95 of the charge then in force, sampled every 2 s), as a run heavier than every run measured so far is held by the margin and the reserve, and raises the reading when it ends.
A mutation's resolution is charged `resolve_memory_mb` (else `memory_mb`), never a measurement.
The charge decides only when a run starts, never what it gives.
Each worker thread has the calling thread's stack (kink-corpus `DEFINITION_STACK_BYTES`, 256 MiB) and its own runner and backend.
k-rust promises that an execute result is the same on any thread and on a fresh or a used backend, except for a run that reports stack stops, a request refused for a stack segment, and a definition whose load met stack stops (k-rust `docs/compatibility.md`, "Determinism and concurrency"); a stack stop depends on the thread's stack and on the stack the other threads hold.
So the calling thread reads every worker's answer in corpus order and uses it only inside that promise: an answer whose result is not a function of its key for a reason other than the clock (a stack stop of the run, its load or its diagnostic run, an allowance refusal, a failure, which can be a refused stack segment, an undecided stop condition), or whose run a judgement left unjudged, is discarded, and that program runs again on the calling thread after every job has ended, alone, as one run after another makes it.
Each answer used is taken into the command's baseline session in corpus order, so the kill search reuses it as it reuses a serial run's, and `baseline_runs` counts it.
Every row is judged on the calling thread in corpus order. The result record of a live run is written by its job as the job ends, so a run stopped before its rows are judged keeps every baseline that ended and the next run reads them as stored; a job writes only the record its row would write (the first pass read no stored record for the program, the store is on, the result is a function of its key and no judgement of it was left unjudged), and only the first program in corpus order of a record path writes it, so two jobs never write one record. The row of such a program reads no stored record, as the serial run read none before it ran, and writes nothing again where it takes the job's answer; where it does not take it, it runs the program and writes its record over the job's, as the serial run does. So the document (but its wall-clock members and `admitted_on_reserve`), every record and the lock are those of `--jobs 1`; progress lines of the jobs come in the order they end.
The mutants' runs follow the same rule. Before a campaign call over more than one program of a rule mutant, with tier 1 on, the mutant's run of each program is made on a worker thread, on a runner whose session is a fork of the command's (its stored baseline runs of the job's programs, so no baseline runs again), and the call, made on the calling thread as without `--jobs` (its load and consistency check, but where it takes a lead's (below), its judgements, drift check, records, memos, ends and rows), takes the worker's run in place of making it where the run is a function of its key there: the worker's load and the call's met no stack stop and no definition-level exclusion, and the run is inside the promise as above; otherwise the call makes that run itself, at its turn.
The jobs of a call are a lead and the rest: the lead runs the first program of the call's own order alone (the witness order under first-kill, corpus order under `--full`), and the other programs are queued, one job each, only once the lead did not kill (under `--full`, once the mutant was not refused). Under first-kill a queued job whose program comes after one a worker found killing is not started, so what runs past the call's first kill is at most what was in flight when that kill was found, and the call, which stops at its first kill, never takes it: a run past a kill leaves no record, row or count. A killed mutant whose recorded killer runs alone first (a call over one program) is not spread; a surviving mutant's call over every program is.
Leads are also made across mutations: while the calling thread runs one mutation, the first programs of the first call of each of the next N mutations (as many as the ceiling) are run on a worker, one after another, on a fork of the command's session, for each that would make a live call given the stores at that time (a rule mutation with tier 1 on that tier 1 does not decide, every program of the call with its test already built): the recorded killer alone where the lock names one with no valid record (first-kill), else the first programs of the call's own order over every program of O with no valid record (under first-kill the lead stops at its first kill). A lead runs at most four programs, and the leads together hold at most as many mutant runs as one slice of a full row ("The full matrix", above): a lead starts only once that budget has a run left, runs at most the four or what is left, and gives back at once the runs it did not keep, the rest once the call that took them ends or the lead is dropped. At the mutation's turn a lead still waiting is dropped and one in flight is waited for; the call whose programs are the lead's takes its runs under the rule above, and uses them as its own lead, queueing the rest of its order past them as above; a lead of a guess the search does not follow, or of a mutation the run does not reach (a corpus error stopped it), is dropped unread. The leads and the calls' own jobs share one admission, so at most N jobs of the command are in flight at once, and a lead is not started while a job of a call waits for admission.
A lead (made ahead, or a call's own) also keeps the mutant's load and consistency check, and the call takes it in place of loading and checking the mutant again where the load is a function of the definition by the same promise: its critical-pair check, its value claims and its definedness discharge met no stop for lack of stack (no definition-level exclusion), and every run kept from it is inside the promise; otherwise the call loads and checks the mutant itself at its turn. A lead's load held before its turn counts against admission at `[budget] memory_mb` until it is taken or dropped, and a lead starts only where the memory holds it beside every job in flight and every load held, with the reserve kept free twice over: the second reserve is room for the jobs of the call running now, which are admitted down to the reserve alone, so loads held for later turns cannot leave the current turn's programs to run one at a time.
The command's session keeps a mutant's preparation (its claim-free compile, its load, its data facts, its consistency check and its exclusions, each a function of the mutant's patch, module, budget and solver alone) across that mutant's calls, so that a later call of it (a later slice, the waived phase, the search under its projections) and every fork of that call build their runtime from it instead of compiling, loading and checking the mutant again; the turn to the next mutation drops it, so it holds one mutant's at a time. A preparation is kept only where its load met no stack stop and no definition-level exclusion, the forks' rule above; a runtime built from it is a fresh backend on the same definition, which k-rust's promise makes answer as the first did.
Known limits of the kept preparation, measured on krs's native kore.k flow and left open (L5PREP4, 2026-12-10, both with other work loading the host, so neither is isolated from host load): first-kill at `--jobs 8` over four mutations peaked at 7.6G where it peaked at 6.3G without it, with more CPU (13m38 against 11m56), and dropping the preparation at each mutation's turn did not lower that peak, so it is not a preparation outliving its mutation; and the first call of `open-wherever-a-parameter-forks` there took 291 s to 309 s against 240 s to 242 s without it, while its later calls and every other mutant's calls fell (a second call from 31 s to 34 s to about 4 s under `--full`). That mutant's first call is the run's longest wall either way (a call that compiles and loads the mutant and runs its programs of O, about four minutes at `--jobs 8`), and nothing here shortens it.

**Memos (re-pin L1-4).** A run does once, or not at all, what is a function of inputs that did not change (kink-flow `memo`):
- The specification's baseline compiles once per command: program inputs are assembled with the admission's compile (kink-corpus `assemble_input_with`), where each program bound a fresh validator and compiled the baseline again (49 of the 81 baseline compiles of the flow lists cold).
- The specification's input grammar (kink-corpus `InputGrammar`: the program grammar with its macro-expansion definition, the declared variables, the start sort, whether the definition has stream cells) and one configuration assembler are built once per command, on the first program it assembles, and serve every later program (`InputSession`, R5-INPUT-COST); before, each program rebuilt them, about three whole-definition resolutions and two parser constructions per program, and its derived views once per configuration value. Each is a function of the specification alone and the assembler is cleared before each program, so every initial configuration and refusal is the one a fresh assembly gives (`tests/all/check.rs` `programs_share_one_input_grammar`, kink-corpus `tests/input.rs` `one_assembler_assembles_what_assemble_input_does`). A session is opened with its specification (`ProgramInputs::session(&spec)`), and the inputs accept only the specification admitted beside them, so no program is assembled with another specification's grammar.
- The resolution memo, `memo/resolutions/<spec digest>/<entry digest>.json`, holds per mutation the facts of its resolution a row decided by tier 1 reads: the patch digest, the edited rules (texts, lines, label), the tier-1 mutation identity, the typing diagnostics and the claims the edit leaves unbacked. A mutation whose record has exactly the current key and that tier 1 decides with no call (run step 4, given the lock; or no comparable program) is not resolved: its row is built from the facts by the code that builds it from a live resolution. Every other mutation is resolved live and its facts are written, so every mutation that compiles or runs anything was resolved in this command; the record holds no patch (the patch's canonical JSON does not carry k-rust's term metadata, so a decoded patch would not be the one resolution builds). The key names every input resolution reads: the specification digest (the k-rust revision, the profile, how the specification is loaded and every source file's name and SHA-256: resolution reads the admitted load, each touched file's bytes checked against that SHA-256, and an edited load of the same files under the same options), the mutation's edits in order with every field (`file`, `rule`, `production` where an edit has one, `line`, `find`/`replace` or `delete`; the id only names the row and the misunderstanding is never read), `evaluation` and `kink`. Records are read only while every source file still has the SHA-256 the admission recorded. A typing diagnostic that says a rule was not typed (a refused stack segment) depends on the host, so facts that carry one are never written.
- The census memo, `memo/census/<spec digest>.json`, holds the declaration census of the admission (the VI-T13 gate), a function of the compiled baseline and of kink's code (its reference: the builtin files, the pinned `krypto.md`, and the hooks k-rust implements), keyed on the specification digest, `evaluation` and `kink`.

The premises are those the result cache and tier 1 already rest on: k-rust's load and compile are deterministic (the same files under the same options give the same definition, C-12), and the key names every input (`tests/all/memo.rs` pins each field of a mutation's edits: a key differs when any one field differs, it decodes back to the edits, and two mutations that differ in one field never share a record; it builds both keys member by member, the version, kink's build and semantics identity, the specification digest and the edits, and requires them equal to `memo`'s, and `tests/all/coverage.rs` requires the specification digest to change with each `[spec]` field, so a key that drops an input fails a test; re-pin L1-4-tail). Before any resolution record is read, every source file must still have the SHA-256 the admission recorded, so a file changed between the admission and resolution reads no record (`tests/all/memo.rs` changes one there). One premise is new, the host premise: a record exists only because resolution succeeded on the host that wrote it, and success can depend on the host (the native stack segment of the patch's encoding, which live gives `host-stack-refused`; the heap and address space of the edited load, which live aborts the process when exhausted; and the native stack segment each edited rule is typed on, which a host can refuse while it grants the encoding's, and which live gives a typing diagnostic saying the rule was not typed, with the row's status unchanged). The key does not name the host's capacity: a memo hit returns the tier-1-decided row that a host which could resolve the mutation computed for the same mutant identity, where live resolution on a smaller host would end `host-stack-refused`, abort, or give the same row with a typing diagnostic saying the rule was not typed where the memo gives the writer's typing diagnostics (re-pin L1-4-tail). That cannot make a false kill or hide a survivor (the mutant is judged where the host grants the stack, as this README recommends for `host-stack-refused`, and typing diagnostics decide nothing), but before L1-4 every resolution was recomputed in every command. So run documents with and without memos are equal on hosts that grant the stack and heap resolution needs. The memos are off where tier 1 is (under the Z3 profile a solver the clock bounds or a Z3 build that cannot be named; an unreadable executable) and with `--no-memo`. `run --verify` decides nothing from a memo: it resolves every mutation and runs the census live, compares each record that has the current key, reports one that differs (the row's status `error`, reason `resolution-mismatch`, and an entry `{mutation, program: null, cached: {resolution}, live: {resolution}}` in `mismatches`, also for a mutation `--only` does not select or that a corpus error left unsearched, which has no row; a census, `{mutation: null, program: null, cached: {census}, live: {census}}`, also when the live census refuses the specification, so a stored census that admits a specification the live census refuses is reported in the refused document) and writes no memo. A memo never enters the run document, an outcome record or the killer record: on such a host a run with and without memos writes the same ones (`tests/all/memo.rs`, cold and warm, with every status and a Markdown source; each key input changed, a forged record under the current key used and reported by `--verify`, in both directions for the census). A memo that cannot be written only means a later recomputation, so it is not reported.

### Agreement pruning: `--prune on|off` and `[run] prune`

A program whose baseline run never touched what a mutant edits runs the same steps on the mutant and must agree, so the search does not run it: its executed entry is `agree`, marked `"pruned": true`.
The mutant decides it (kink-campaign `PrunePlan`, computed with the mutant's load). It is eligible only when the edit withdraws no claim of the specification (a `total`, `functional` or definedness fact the baseline's runs rely on), and then its dirty sentences are the sentences the edit changed. A program is pruned only when its baseline run was complete, had no ticket and no open observation horizon, recorded complete `tie_matched` and `definedness_trusted` coverage with no unmapped tie, and matched none of the dirty sentences, directly or through a tie.
The plan also requires the edit to be a requires, right-hand side or ensures edit whose backend rules pair one to one with the baseline's, with the same load-time analysis, freezers and data facts, and no edited rule newly flagged short-circuit; each of these refusals is conservative, and some plain right-hand side edits are refused by them today (the sparse fixture's `dbl-as-sum` and `sq-as-dbl`).
Known limit, not yet explained: `sq-as-dbl`, an edit of one rule's right-hand side, is refused as "the edit is not a requires, right-hand side or ensures edit of a rule", so one of the three text-level comparisons that give that reason (compile options and syntax, parsed definitions, the KORE-level edit analysis) sees more than the edit.
Any other mutant is ineligible and every program it is asked on runs; so is every edit of a `total` function's equation, which withdraws `total`.
Coverage that cannot be read is no proof of absence: the result record carries `prune_seal`, the SHA-256 of the coverage members pruning reads, and a program whose seal is missing or differs is never pruned (C6).

A pruned cell writes an outcome record, `"pruned": "kink-flow/pruned-record/v1"` (agree, complete, no mutant run digest, the baseline's polls), so a warm run decides it from the cache with no call. It is written when its row ends, and only where the row ends in no `error`: a drift a later call of the row finds (step 6) discredits the stored coverage the proof read, so a row with a corpus error writes no pruned record, as it writes none of that call's. A live record of the same program and baseline replaces it, never the reverse, and no record is written under `[observe]` (whose observation slot a pruned cell has no run for).
`--prune off`, or `prune = false` in `FLOW.toml`'s `[run]` section, runs every program a mutant is asked on, as before pruning, and reads no pruned record. The switch decides which cells run and never what a run gives, so it is in no key, digest or lock; the flag overrides the section, and pruning is on by default.
The coverage pruning reads (`tie_matched`, `tie_matched_unmapped`, `definedness_trusted`, `has_short_circuit_readings` and `prune_seal`) is collected only by a command that prunes: its baseline runs ask k-rust for it (`collectPruneTelemetry`), and k-rust's `pruneTelemetry` says it is complete. A command that does not prune runs and records its baselines as without it, its records holding none of these members, so its runs are those of a k-rust that has no such telemetry. So a stored record with coverage but no `prune_seal` does not answer a command that prunes: that program's baseline runs again, collecting the telemetry, and its record is replaced, as a record collected at a smaller window depth is; a cache filled with `--prune off` costs its programs' baseline runs once on the first command that prunes.
`--verify` prunes nothing: every record is re-proved live, a pruned one against the run's outcome, and the document's `outcome_cache.verified` counts the records checked (`records`), the pruned ones among them (`pruned_pairs`) and those the live run did not reach (`not_run`, never a mismatch).

### Cost model

Where a run's wall time goes (release build, 4 compile workers; re-pin L1-3 and L1-4 measurements, shared 32-core host at load 15-35):

| Stage | Cost | Cold | Warm (tier 1 decides) |
| --- | --- | --- | --- |
| Admission: load | one load of the specification and the prelude, about 0.12 s on `examples/imp` | once | once |
| Admission: baseline compile | about 0.22 s on `examples/imp` | once per command (before L1-4: once more per program run live) | once |
| Admission: declaration census | 0.52 s, of which its reference prelude's compile 0.22 s (measured before kink27 GK-3 added `krypto.md` to the reference) | once | read from the census memo |
| Resolution | one full load per mutation (0.11-0.15 s on `examples/imp`: the definition's every rule bubble is parsed again) | every mutation | only mutations tier 1 does not decide; the rest read the resolution memo |
| Result update | each new or changed program's baseline run | new programs | nothing |
| Kill search | per live call: the mutant's compile (compiled ahead on the workers), its backend, the consistency check and every program run | every mutation | nothing, or the mutations tier 1 does not decide |

On `examples/imp` (21 mutations, 7 programs) a warm run took 3.8-7.2 s before L1-4 (median 5.1 s over 7 interleaved rounds), 70-75 % of it resolution and 20-25 % admission, and takes 0.4-1.9 s since (median 0.5 s), nearly all of it the admission's load and compile. A cold run saves about 1.5 s, the 7 baseline compiles of its program inputs, which is within run-to-run noise on a shared host (medians 18.0 s before and 16.3 s since over the same 7 rounds). The 16 flow lists warm take 30-40 s before L1-4 and 10-14 s since; cold, the 49 program-input compiles they no longer make cost about 12 s of 47.3-93.3 s (the sum of the 16 lists' walls, over every cold run of main and of L1-4 with memos; single runs on a loaded host), again of the order of the host's noise (L1-4 and L1-4-fix-1 handoffs and both L1-4 reviews). A mutation the LLM adds, or one whose programs changed, costs its own resolution and calls only: a cold mutation still pays one full load.
A comment or layout edit of the specification (a rustdoc comment KRS emits as a K comment included) keeps the execution digest, so every stored result record and every cached outcome stays in use, and resolution is paid again, since the resolution memo is keyed by the bytes.
What was never cached is computed again, as by every command: a program whose result is never stored (a timeout, an error, an `unknown` the host caused), and a mutation tier 1 does not decide (one with an outcome that is not cacheable on some program: a `timeout`, an `error`, a failed run, run step 8), whose call runs the baselines of its programs live.
A mutation addressed by `line` follows its line, not its rule: when a layout edit shifts that line, the mutation resolves to another sentence or to none, and its cached outcome is not the one used; addressed by `rule`, it keeps it.
A program whose baseline times out costs up to `time_ms` in every command, since a timeout is never cached; `budget.baseline_max_work` turns it into a cached `unknown`, and `budget.baseline_max_polls` does so for a baseline whose work is inside its steps.

**The full matrix.** Per mutation, cold, `--full` pays the one compile (with the mutant's backend and consistency check) the first-kill search pays, and runs every comparable program instead of the programs up to the first kill: it adds at most one run per (mutation, program) cell and never a compile.
On `examples/imp` (21 mutations, 7 programs, 147 cells; debug build, 4 compile workers, shared host) a cold first-kill run in corpus order took 31.5 s and 0.33 GiB peak and ran 48 cells, a cold full run 33.4 s and 0.87 GiB peak: the compiles dominate, and the cells first-kill skipped are cheap runs.
A full call holds every program's mutant evidence for one mutant at once, where first-kill holds those up to the kill, so peak memory grows with the corpus per mutant: on a definition with large ends, run it under a memory scope.
Every distinguishing cell computes its `difference` and every `killed` outcome stores one, so the document and `outcomes/` grow with the killed cells (imp: 47 differences instead of 20).
Warm, every cacheable cell is cached, so a later first-kill run is decided by tier 1 for every killed mutation, and a full run calls only for a mutation with a cell that is not cacheable, compiling it again. Before CF-33d a work-bound `unknown` was not cacheable: imp had 136 of 147 cells cached (against 40 after a first-kill run), and a warm full run called the 6 mutations with a work-bound `unknown` cell again, 10.4 s; it now answers them from the cache.
After a first-kill run, a full run calls once per killed mutation, over the programs with no cached outcome.

**The killer record.** With a lock ("The corpus record"), a killed mutation with no valid cached outcome costs one cell, its recorded killer's run, and a survivor costs every program with no cached outcome, as without one.
So a case added to a corpus of M mutations, S of them survivors, costs S runs warm (each survivor runs the new case) and none for a killed mutation, whose cached kill or recorded killer decides; and a fresh checkout with a lock and no cache costs one cell per killed mutation and every program per survivor.

**Trust.** With identical inputs, a cached proved difference stands without being re-run in this command.
This rests on k-rust's compile and execution determinism, on the key naming every input the outcome depends on,
and on the integrity of the cache directory: whoever can write `.kink-flow/` can forge a kill, as whoever can write the kink build can.
Identical inputs are an identical loaded definition up to positions (the execution digest), not identical bytes, which rests on three premises (`digest::execution_digest`).
P1, k-rust's compile: for one build compiling is deterministic, and positions and source names reach `definition.kore` only through its `Source` and `Location` attributes, so two loaded definitions equal up to positions compile, for the baseline and for every mutant, to KORE definitions equal up to those attributes.
P2, k-rust's execution digest: KORE definitions equal up to `Source` and `Location` give equal results outside the Execute exclusions, except in texts that cite a position.
P3, kink: kink's judgement reads a sentence's origin only as whether it is located and whether its source is builtin (kink-patch's authored sentences, its conjunction and cell-frame readings, the definition-level census of kink-native, kink-campaign and kink-flow), both in the digest; every other read of a position (the rule rows and coverage a document renders, the census memo's findings, mutation resolution, a refused string spelling's file in a cause) is presentation, a memo value or resolution, none of which the execution digest keys.
A new read of a position in a judgement would break P3, and a layout edit could then be a wrong hit.
Tier 1 also needs a congruence: a mutation's identity addresses a sentence by fingerprint and occurrence and requires a replacement to keep its position attributes, so two baselines with one execution digest give, after one such replacement or deletion, mutants equal up to positions, and P1-P3 apply to them; k-rust's own KORE execution digest is not such a congruence (compiling maps several definitions to one KORE definition), and it does not see the `unobservable` attribute, which decides which cells are compared.
A failed premise shows as a `--verify` mismatch, never silently: `coverage --verify` and `run --verify` re-derive every stored value from the current bytes.
A stored `comparable` is the result of the uncancelled request, which every host that completes it computes; a host that cannot complete it would compute a `timeout` live, so the stored record answers what the specification computes, written where the host allowed it, in the direction of the memos' host premise (**Memos**), and is never a false kill.
Each record carries a digest that detects corruption and a record moved under another key, not forgery.
`run --verify` re-proves: it updates the results with `--verify`, decides nothing from tier 1 or the memos,
runs the recorded killer alone when it is a program of O (under first-kill), then, unless it killed, every program of O on each mutation, then each program that has a cached outcome and that run skipped, alone,
and compares every cached outcome (and the status the cache would have given) with the live ones.
A difference gives the mutation status `error`, reason `outcome-mismatch:<program id>`, and an entry `{mutation, program, cached, live}`
in the top-level `mismatches` (`program` null for a status difference); the run goes on and exits 1, a finding. It writes no outcome and no lock.
The outcome file's compiled edit (`witness`) is compared with the cold call's too: a difference is an entry `{mutation, program: null, cached: {witness}, live: {witness}}` in `mismatches`, and the run exits 1, but the row keeps its status, which the compiled edit does not decide.
The Execute promise of k-rust (`docs/compatibility.md`, "Execute") is what makes an outcome a function of its key, and it
excludes some runs; each is excluded for the whole program (both sides, both slots) before a record could be written: a
cancelled run is a timeout; kink sets no step timeout; a run with a nonzero `stackStops`, a run on a definition whose load
counted a stack stop (`discharge_counts().stack_stops`, `value_claims().counts().condition_stack_stops`) and a run with a Bytes
hook refused for the memory allowance, on a leaf or on k-rust's `allowanceRefusals` list of the run or its load (re-pin adoption
A-1: a refusal in a passed-over equation or an undone attempt leaves no diagnostic), are `unknown` (failure `stack-stop`,
`load-stack-stop`, `allowance-refusal`; on the baseline the program is not comparable); and in a build with the Z3 profile
every query of kink's backends is bounded by Z3 resource units (`budget.smt_resource_limit`), so none times out: the promise
covers such a run whether or not an answer was undecided, and tier 1 is on (it is off, `outcome_cache.enabled` false with the
reason, only for a solver the clock bounds or a Z3 build that cannot be named). k-rust counts a run's undecided solver answers
(`smtUnknowns`) and kink those of its own queries about the run (leaf feasibility, the observation decider); kink reports both
(`smt_unknowns` and `decider_smt_unknowns` in a program's row and, when nonzero, in an executed entry) and never reads either
as an exclusion (decision D-7 (a1)). So an `unknown` outcome of a compared run is a function of the key too, and is written since
CF-33d (run step 8), unless the backend refused kink's judgement of the run (kink-campaign `RunNotes::unjudged`), which can be
the host's doing. Each record carries
`allowance_bytes`, the writing process's memory allowance, for diagnosis only: it is in neither the key nor the record digest.
This closes the stack dependence of k-rust KINK-06/4 and KINK-06/5 for every comparison through `execute`, live and cached.
What remains is kink's verdict-path calls outside `execute` (`definition_facts`, `BackendRelations` unification, the bridge's
internalization; re-pin finding B-13(a)), which decide nothing for ground programs; under the Z3 profile their solver
questions are bounded by the same Z3 resource units as a run's, which tier 1's context names.
A mutation whose specification uses a hook for which k-rust chooses a value the definition leaves open with no run-level record
of it (any evaluated hook that neither a builtin file nor k-rust's crypto contract documents, of which there is none since
rtb2 RTB2-1; `String2Bytes` and `Bytes2String` were on the list until kink-native `definition-exclusion/v11`: KCore's
text settles their map (kk:t461-bytes-string-char-map, latin1; a registry row `bytes-string-char-map` at `latin1` until
T461ROWS), each byte the character of its value and each
character of code point at most 255 the byte of its value, and k-rust evaluates exactly that map, leaving `String2Bytes`
above 255 unevaluated on the run's `unsupportedHooks`, so a run is judged by its own lists; the `KRYPTO`, `HASH` and `SECP256K1` hooks
k-rust evaluates are determined by that contract but their `outside-domain` values, which a run lists on
`implementationChosenValues` below; k-rust's own classes, such as `choice`, the order of `keys_list`, `values` or
`Set2List`, mixed-format Float, a `Float2Int` tie, `Float2String`'s spelling, the term `String2JSON` and the string `JSON2String` give and substitution's renamed variables (`Base2String`'s letter case and a NaN's sign are decided registry readings a run records), are judged per run
through `implementationChosenValues` below since kink27 R3-CENSUS-RUNLEVEL; an open hook k-rust cannot
evaluate in an execute request, a console operation such as `#getc` or `#write` or one without an evaluator such as
`randInt`, is judged per run through `unsupportedHooks` below instead, so stock SIMPLE's stream cells exclude nothing), or
that has a rule or equation condition equating two terms (`{ A #Equals B }`, a gap of k-rust's answers), is `unknown` with reason
`implementation-chosen-hook` or `equals-condition` when the exclusion is the mutant's. A rule whose condition or result depends on
whether `andBool`, `orBool`, `impliesBool`, `#if`, `andThenBool` or `orElseBool` skip an operand that may be undefined excludes no
definition: on such a definition a program whose run reads such an operand that counts (k-rust's `shortCircuitReadings` list; root
README, the short-circuit bullet) is `unknown` for that mutation (failure `short-circuit-reading`, the executed entry's
`short_circuit_readings` naming the step), and every other program is compared. One of the
baseline excludes every baseline run instead: each program's result is `unknown` with the exclusion as its cause, no program
is comparable, and every mutation gets the status `error`, reason `no-comparable-program`. Since re-pin adoption A-1 a program whose run reads
such a value of one of k-rust's own classes (k-rust's `implementationChosenValues` list, wherever the run reads it: a rule, an
equation, a condition, the initial state) is `unknown` for that mutation (failure `implementation-chosen-value`), and so is one whose run or definition's load left an application unevaluated as an
unsupported hook (k-rust's `unsupportedHooks` list; failure `unsupported-hook`); on the baseline the program is not comparable. A program whose run takes an undefined step that falsifies a
`total` or `preserves-definedness` claim the mutant still carries (a baseline claim its edit does not reach: the claims the
edit leaves unbacked are removed from the mutant, above), or an undefined step through such an operator, is `unknown` for
that mutation (failure `contradicted-claim` or `short-circuit-reading`), and a kill by another program, whose runs are clean,
stands (kink's `trust.md`, "What a kill trusts"; decision 2 is per program). Since re-pin adoption A-1 so is a program whose run
lists any record on k-rust's `contradictedClaims` list, observed by the run (a candidate a defined sibling covered, an arrival
a state set absorbed, a condition decided through the contradiction) or by the load of the definition (`observedIn: load`, on
every run's list, so no program of that definition is comparable). On the baseline a contradicted program is not
comparable. Every record is reported as a specification diagnostic, `specification_diagnostics`: in a program's row (from its
result record, the baseline run's records) and in a mutant's executed entry, each `{claim, symbol, k_label, rule_id,
rule_label, application, undefined, observing_rule_id, observing_rule_label, ground, observed_in, says}`, where `says` states,
for a ground record, that the claim is false at the application ("the `total` claim of `td` is false at ..."; a
`ceil-equation` record has no `symbol` and names the ceil equation by its label or id), which the author can act on.

| Status | Meaning | What to do |
| --- | --- | --- |
| `killed` | A program's result differs on the mutant; `killer` names the first such program. | Nothing. |
| `survived` | Every program ran to a comparable result and agreed. | Write a program that matches the edited rule and whose result the edit changes (`witnesses` lists the programs whose coverage witnesses the mutant's compiled edit: they applied the edited rule, k-rust `applied`: a step built a candidate of it, defined or not, for an edit confined to its right-hand side or `ensures`, or matched it for any other edit of a rewrite rule and for an edit of an equation's `requires`; every program witnesses an edit that is not site-local, and a program whose cached coverage is not complete witnesses every edit, `run` step 3. `applied` is wider than `coverage`' `fired_by`, which lists only steps a path takes: a candidate rolled back because its result was undefined is a site an edit can make defined). |
| `equivalent` | kink shows the mutant to be the specification: it compiles to the baseline's executable definition, or every edited equation only adds to its `requires` conjuncts that hold of every value of their variables' sorts, the sort predicate of a variable of that sort, written or inferred (reason `valid-condition`; `weakening` names each such equation, kind `valid-condition`, decided at resolution as `unkillable` is). | Nothing can kill it; drop or change the mutation. |
| `unkillable` | The edit only deletes equations of functions or lemmas, or replaces one by an instance of itself, a narrower pattern or `requires` (reason `weakening`; `weakening` names each edited equation or lemma): every model of the specification is a model of the mutant, so no program can kill it. Decided at resolution, after the `baseline-findings` check (run step 2); no program runs. | Write what the misunderstanding gives on the inputs the narrowed equation no longer covers, or change a right-hand side or a rewrite rule, or drop the mutation. |
| `not-admitted` | kink did not admit the mutant for judging (`reason` is the runner's failure): it does not compile (`rejected`), its lowering does not terminate, or k-rust's critical-pair check does not show its equations to have a model (the pairs in `inconsistent_pairs`: `inconsistent-mutant` when the check shows some pair to differ, `consistency-open` when it could decide none, not shown to be a slip nor shown not to be one), or it declares a plain symbol no written sentence states to have one value (`plain-one-value`, "Plain symbols"). Named apart from `invalid-mutation`, a mutation that does not resolve, and from the compile-stage reason `rejected`; before run document version 18 it was `invalid`. | Fix the mutation; for `inconsistent-mutant` or `consistency-open`, rewrite the edit so that the check shows each named pair to join, for example with guards it refutes as disjoint, or for `consistency-open` wait for k-rust. |
| `timeout` | No program killed it, and a program did not finish on the mutant within `budget.time_ms`. | Write a program that terminates under the mutant and shows a different result. |
| `unknown` | No program killed it, and a program's result on the mutant is not comparable; or, with reason `baseline-findings`, the baseline's full critical-pair check has a finding `[spec] assume_joined` does not name (`findings` lists each with its name and verdict; no call is made and no store is read), or, with reason `mutant-findings`, the claim-free mutant's findings outside the heads its edit can change differ from the baseline's. With reason `stack-stop`, a program's mutant run met a stop for lack of native stack (the mutant recursed without end there); with reason `open-application`, every program the mutant left undecided is undecided because each leaf of its run that keeps it so holds an application of a function the mutation edits that no equation of the mutant reduces (each cause names one); with reason `work-budget`, every program the mutant left undecided was cut by the work budget (`[budget] work_factor`: the mutant's run did more than `max(work_factor × P, P_max)` polls; each cause names the polls and the bound), so the program did not stop the comparison, the mutant's work did. | Write a program whose result on the mutant kink can compare; for `baseline-findings`, fix the specification or name the findings you accept as premises; for `stack-stop`, a program on an input the mutant ends on, or, when it recurses without end on every input that reaches the edit, the misunderstanding as a mutant that ends; for `open-application`, a program on which the mutant reduces the application, or, when the edit leaves the function's value open on every input that reaches it, the misunderstanding as a replacement whose result differs; for `work-budget`, raise `[budget] work_factor` if the mutant may end after more work (only the programs the budget cut run again), or, when it recurses without end on every input that reaches the edit, accept it as unknown, since no program can tell it apart by its end, or write the misunderstanding as a mutant that ends; or drop the mutation. |
| `error` | The runner failed for the mutant, a corpus error (`reason`: `baseline-mismatch:<id>`, `baseline-count-mismatch`, `campaign-refused`, `program-refused:<id>`, `outcome-conflict`, `no-comparable-program`), `run --verify` found a cached outcome that differs from a live run (`outcome-mismatch:<id>`) or a memo of the mutation's resolution that differs from its live resolution (`resolution-mismatch`, re-pin L1-4), or the host refused the stack the mutation's patch needs (`host-stack-refused`, see the reason table). | Report it, or fix the corpus; for `outcome-mismatch`, delete `outcomes/`; for `resolution-mismatch`, delete `memo/`; for `host-stack-refused`, rerun where the host grants more address space. |
| `invalid-mutation` | The mutation does not resolve (`reason`, `edit`, `detail`; see the table above). | Fix the mutation. |

A kill folds above every inconclusive outcome: a mutation that one program kills is `killed` even if an earlier program timed out on it.

The document is the report (see "The report: the run document" below).

### The cache directory

Besides `results/` and `report.json` (the last run's document, also written when the specification is refused or no mutation is selected):

**The evaluation identity** (2026-11-30). Every store below, and the result cache, keys its records on `evaluation`, kink-flow's evaluation identity (`src/evaluation.rs`), where it keyed them on `kink_build`, the SHA-256 of the running executable, which every rebuild changed: a progress-line edit discarded hours of records.
A record is a function of its key's inputs (the definition, the program, the budget, the stop, the projection, the solver with its Z3 build, kink's versioned algorithms `kink`) and of the code that evaluates and judges, and `evaluation` names exactly that code.
It is the SHA-256 (domain `kink-flow/evaluation/v1`) of a description the build script (`build.rs`) writes, followed by the feature set the linked crates were compiled with, read at run time (below):
- every workspace crate kink-flow is built from, derived from `cargo metadata` (normal and build dependencies, transitively, for the target: k-rust, k-rust-backend, k-rust-kore, k-rust-domain, k-rust-regex, the hook crates, k-rust-fuzz, krs-unparse, kink-native, kink-campaign, kink-corpus, kink-patch, kink-pattern), each with its resolved features and a digest of every file of its directory but `tests`, `examples`, `benches`, `proptest-regressions` and its README, license and notice files (so its sources, `build.rs`, manifest and embedded data such as k-rust's `builtin` and `cparser`);
- the out-of-tree files k-rust-backend generates its registry table from (`kcore/open-points.toml` and the entry files its rows name) and the table;
- of kink-flow, only the files `src/evaluation/modules.rs` classifies as `Outcome` (a file it does not name counts as one), `build.rs`, `Cargo.toml` and `reference/`;
- every registry package of the same closure with its version, source and `Cargo.lock` checksum;
- `rustc -vV`, `cargo -V`, the target, every `CARGO_CFG_*` value a build script is given (debug assertions, panic strategy, target features), the profile and optimization level, the encoded `RUSTFLAGS`, kink-flow's enabled features and the workspace's `[profile]` table (whose overrides set overflow checks and other crates' levels).

So a record survives a rebuild that changes only a presentation file of kink-flow (`Presentation`: either it gives the rest of the crate nothing back but writes to stderr or the progress sink, as every progress line's text in `src/progress.rs` and `src/search/progress.rs`, and `src/heap.rs`; or its values are only a command's inputs and only the command line and the run session that selects programs name it, as `src/compare/summary.rs`; a unit test checks each file's shape), a test (a crate's `tests`, kink-flow's `#[cfg(test)]` files), documentation outside the hashed files, or a crate kink-flow does not link; and two builds of the same code, such as two worktrees of one commit, share it.
This holds for the `kink-flow` binary, which declares that it runs kink-flow's own front end alone. A front end that embeds the library (krs-cli's `krs kink`) brings code the description cannot name (its kill-evidence renderer, invariant resolver and vocabulary), so in any other process, a test binary included, the identity also digests the executable, and its records are kept exactly as long as before.
Any edit of an outcome file, its comments and inline tests included, misses every record once: the classification is per file, and it is conservative (`src/cli.rs`, `src/report.rs` and `src/verdicts.rs` are outcome files; `src/evaluation/modules.rs` says why). Editing a progress line's text, then, keeps every record; adding a line or a fact to one edits the outcome file that builds it.
A unit test fails when a file under `src` is not classified.
The features: one `cargo` invocation unifies features across the packages it builds (`cargo test -p kink-flow` turns on `kink-corpus/measure` through a dev-dependency; building kink-flow beside krs-cli turns on what krs-cli asks of k-rust), which a build script cannot see, and `cargo metadata`'s per-crate `features` in the description are only the workspace's resolution.
So the identity also holds, read at run time, the enabled features of kink-flow, kink-corpus, kink-campaign and kink-native (each crate's `FEATURES`, one `cfg!(feature = ...)` per feature its manifest declares; a unit test checks each list against the manifest) and a witness of the whole linked graph's features, registry crates included: the `TypeId` of a kink-flow type, which rustc derives from the crate's `-C metadata`, which cargo derives from the features and the metadata of every linked crate, recursively.
That second reading is a property of the toolchain, pinned by `tests/all/graph_witness.rs` (a feature unified into a transitive dependency by a sibling package or a dev-dependency moves it; a source edit, a rebuild or another checkout does not), and `cargo -V` is in the description.
A `pub const FEATURES` of the same form in the k-rust and krs crates kink-flow links would let the identity read theirs by the language as well; registry crates stay read by the witness.
A build the script cannot describe (no `cargo metadata`) has no identity, so every store recomputes and writes nothing.
`kink_build` stays in the documents (`run`, `compare`, `query`, `fuzz`) as the executable's provenance, and `report` still prints only a run document of this executable.
The change bumped the resolution memo to v6, the census memo to v3, the connection memo to v2, the evidence memo to v3, the definition traces to v2 and the outcome context's domain to v2; the result and pattern-answer keys miss once by the renamed member.

- `outcomes/<context digest>/<mutation identity>.json`, tier 1:
  `{schema: "kink-flow-outcomes", context, context_sha256, mutation_identity, mutation_id, removed_claims, witness, records: {<record key>: {program_id, baseline_run_sha256, outcome, slots, mutant_run_sha256, difference, cause, open_application, smt_unknowns, decider_smt_unknowns, allowance_bytes, observation?, polls, extent, request?, stops?, pruned?, record_sha256}}}`, a record key the program digest or, for a cut record made under a narrower stop set, `<program digest>@<set digest>` (since version 9).
  `extent` (version 8, Foldiboy round 2) is how far the mutant's request went, `cut` or `complete`, and `request`, on a complete record under `[observe]`, the request past the run's first difference (`{slots, diverged, channels: [{name, outcome, index?, at_end?, of_sets?, mark?, differs?, horizon?, cause?, count?, closure?, passed?}], past?}`): which requests a record serves, and what a narrower projection reads ("Kills under each projection", "How far a mutant's request goes"); both inside `record_sha256` (domain `kink-flow/outcome-record/v9`, over the record's key), as members of the record's report; so is a narrower set's `stops` (version 9). Version 10 drops the withdrawals version 9 kept and gives a request's channel `differs` where the probe found a difference on it. Version 11 (Foldiboy round 3) gives a request's channel `passed` (`{baseline, decided}`) where the mutant's one path passed the baseline's closed count at a point, and the request `past` where the work bound (`{by: "work-bound", polls, bound}`) or an exclusion (`{excluded: <failure>}`) ended it past its first difference.
  `outcome` is `killed`, `agree` or (version 5, CF-33d) `unknown` (run step 8).
  `difference` is a `killed` record's kill evidence (below, "Kill evidence"), null on any other record: outside the key, which names every input it is a function of, and inside `record_sha256` (domain `kink-flow/outcome-record/v4`), so a record whose evidence was altered is ignored; no status is read from it.
  `cause` (version 5) is an `unknown` record's cause, the live executed entry's, null on any other record, and `smt_unknowns` and `decider_smt_unknowns` are the mutant run's undecided solver answers, k-rust's and kink's, as the live entry counted them: outside the key, of which they are functions, and inside `record_sha256`; the report prints them on the cached entry and decides nothing from them.
  `open_application` (version 6) is whether an `unknown` record's program is undecided because every leaf of the mutant's run whose path is incomplete holds an application of a function the mutation edits that no equation of the mutant reduces (an executed entry's `cause`, below); `false` on any other record, and a record with `true` on another outcome is ignored. It is a function of the run, so of the key, and inside `record_sha256`; a row's `reason` `open-application` is folded from it for a cached unknown as from the census for a live one.
  The evidence names its format (`format`, below).
  `witness` (version 3; a version 2 file is not current) is the mutant's compiled edit as `run` step 3 reads it, `{reading, global, matched: [{module, index}], applied: [{module, index}]}`: the baseline sentences a program witnesses the edit through by matching them (k-rust `matched`) and by applying them (`applied`), or every program when `global`; null when no call that wrote the file compiled the mutant.
  `reading` is `ground-programs`: the edit as a ground program witnesses it, the mutant as written's when only definedness claims were withdrawn (step 3).
  A `witness` without `reading` was written from the claim-free side alone: it is read when the row's `removed_claims` names no withdrawn claim or one that is not a definedness claim, since that side's edit is then the one step 3 reads, and is otherwise not read (with only definedness claims withdrawn the claim-free side's edit can be wider than the author's, step 3), so the row has no `witnesses` until a live call writes the file again; while tier 1 decides the row with no call, none does, and removing the file (or the cache's `outcomes` directory) makes the next `run` compile the mutant and record it.
  It is a function of the key (the claim-free mutant compiles from the mutation's patch under the context's kink identity, and the rule authors are the compiled baseline's), resting on the compile determinism every record rests on.
  A row tier 1 decides with no compile reads it for `witnesses` and for which cached killer it names (step 4); it decides no status and orders no call, so it is in no digest, and one that does not decode gives no `witnesses`.
  `removed_claims` is the row's (below), for the reader only: it is read back by nothing and is in no digest.
  The context is `{outcome_schema: "kink-flow/outcome/v6", evaluation, kink, profile, execution_digest: {kind, digest}, budget, oracles, classifier}` (`budget` does not name the work budget, which each record's `polls` does; `oracles` names the slots, and where the second is `cells` the context also holds `not_compared`, the cells left out, so that the context says on its face which projection an outcome was decided for; with `[stop]` it also holds `stop`, the run document's, so that an outcome answers only for the stop it was decided under; where a front end renders kill evidence, it also holds `evidence`, `{format, identity}`: the format of that evidence and every further input it depends on beyond the ends, the definition the execution digest names and the build (`krs kink`'s: the SHA-256 of the Definition IR without its provenance, since the evidence names cells, constructors and fields by Rust names a constructor's fields do not carry into the emitted K), so that a store never serves evidence another renderer, or the same renderer over other names, would not write):
  `kink` is kink's semantics identity (kink-campaign `identity`, packet CACHE-ID), `{k_rust_revision, fingerprint, canonical_patch, compiled_kore, patch_admission, claim_removal, mutant_consistency, mutant_effect, weakening, data_facts, terminal_value, definition_exclusion, execution_request, result_schema, coverage, one_sided, stop}`, the version of every kink algorithm an outcome can depend on. Among them:
  `claim_removal` is kink-patch's `CLAIM_REMOVAL_VERSION`, since the mutant every record ran on depends on the claim-removal algorithm (v2 since re-pin R0c-fix-3: the reach follows the overload and unit axioms; v3 since R0c-fix-4: a rule with configuration context is an equation of its head);
  `mutant_consistency` is kink-native's `MUTANT_CONSISTENCY_VERSION`, since a mutant runs (and a record exists) only when its equations are shown consistent (v2 since R0c-fix-4: the check's guard reads the equation and skipped-pair counts; v3 since k-rust FZ-CONFLUENCE: k-rust pairs the equations at evaluated hooks with the hooks' written meanings and refutes more overlaps; v4 since fz26 phase 8: k-rust refutes still more overlaps and splits residuals, joins pairs over sorts with no normal form through the witness equations it adopts, whose adoption can flip between a baseline and its mutant, and the gate reads the mutant's full check from its per-definition facts, `data_facts` below, with their completeness guard);
  `mutant_effect` is kink-native's `MUTANT_EFFECT_VERSION`, since the symbols the check reads, and the cross-check of kink-patch's source reading, come from the compiled definitions (re-pin R0c-fix-4; v2 since fz26 KINK-WITNESS: a head whose adopted witness equations differ from the baseline's counts as changed, a witness reaches the symbols it applies as an equation of its head does, and a flip of the adopted witness pass checks every head);
  `weakening` is kink-patch's `WEAKENING_VERSION`, since whether a mutation is `unkillable`, and so runs nothing, is that test's verdict (v1 since kink27 R5-WEAKENING; v2 since its fix round 1: a label is a conjunction only when it denotes conjunction in every model, so a macro production hooked `BOOL.and` no longer makes an edit a narrowing; v3: a replacement by an instance of the sentence, a narrower pattern or `requires`, is a narrowing, and a lemma may be narrowed; v4: the instance test reads each variable's sort from the loaded sentence, written or inferred, so a narrowing written without sorts is one, and two mutations that load to one sentence get one verdict; and a `requires` that adds only the sort predicate of a variable of that sort keeps the axiom, kind `valid-condition`, and a mutation of only such edits is `equivalent`);
  `data_facts` is kink-native's `DATA_FACTS_VERSION`, since what kink refuses on each definition's full critical-pair check decides whether a mutation can be killed at all (v1 since fz26 KINK-BASELINE-FINDINGS: a mutation is `unknown` with reason `baseline-findings` while the baseline has a finding no `[spec] assume_joined` name assumes, and with reason `mutant-findings` when the claim-free mutant's findings outside the heads its edit can change differ from the baseline's);
  `terminal_value` is kink-native's `TERMINAL_VALUE_VERSION`, since which ends a slot compares depends on it (v1 since fz26 KINK-OVERLOAD-VALUE: an instance-normal overload application is admitted where k-rust's `is_data` holds, and every compared end is judged under both definitions; v2 since fz26 KRUST-ANYWHERE-HEAD: k-rust's data heads also take an `anywhere` head with plain equations declared total or `value-production`, such as SIMPLE's `_[_]`, and drop an overload head declared neither; v3 since kink27 R5-BYTES-ENDS: a `Bytes` domain value, its payload in its sort's stored form, has a trusted injective codec, so an end holding one is compared; v4 since PJ-35 U35b: canonical freezers of one side are compared; v5: valid UTF-8 `STRING.String` domain values have a trusted injective codec; v6: valid UTF-8 nullary unhooked non-`SortBytes` token domain values have a trusted injective codec, keeping unhooked `SortBytes` ASCII-only);
  `definition_exclusion`, `patch_admission` and `execution_request` name the definition exclusions (re-pin R0-tail; v2 since re-pin adoption A-1, which reads k-rust's run-level lists; v3 since fz26 KS-PIN-SCDEF and KINK-CENSUS-RUNLIST: a short-circuit operator is flagged only when a term its skipped operand may leave undefined is not one another operand must evaluate, and the definition-level census reads only the open hooks k-rust evaluates without a record, the others being judged per run through `unsupportedHooks`; v4 since kink27 R3-CENSUS-RUNLEVEL: k-rust's classes leave the census and the initial-state check, a run that reads one being excluded by its `implementationChosenValues` list; each only narrows what is excluded), the rule that no typing error refuses a patch (L2-2-fix-1) and the execution request with its state-set modality and work budget (L1-1);
  `evaluation` is the evaluation identity (above), so a rebuild that changes code an outcome is computed by starts a new context, and one that changes only presentation code does not;
  `execution_digest` is the result cache's (kind `kink-flow/execution/v1`, the loaded definition without positions, "Results" above; kind `kink-flow/spec/v1`, the specification digest, on its fallback), so a comment or layout edit keeps the context and editing the meaning of the specification starts a new one;
  `budget` is the result key's, the bounds a stored class depends on (no `time_ms`: a cached outcome is decided from complete evidence, which no clock stopped).
  The context names no schedule: an outcome is one executed test's, which the schedule does not change, so the first-kill search and `run --full` share the store ("The full matrix" above).
  The mutation identity hashes each edit's kind, module, the addressed rule's fingerprint, its occurrence among equal fingerprints of the module,
  and the replacement's fingerprint: positions excluded, so it is the same after an edit that only moves the rule.
  `baseline_run_sha256` is the program's result `run_sha256` when the outcome was proved, and `mutant_run_sha256` the same digest of the mutant's evidence. A pruned record ("Agreement pruning") has a null `mutant_run_sha256`, since no mutant ran, and `pruned` (its version) in its digest.
  A record is used only when the file's schema, context and identity are the current ones, its `record_sha256` recomputes,
  its outcome agrees with its slots (`killed` exactly when a slot is `distinguish`, `agree` exactly when both are `agree`, `unknown` exactly when each is `agree` or `unknown` and one is `unknown`), it has a `cause` exactly when it is `unknown`,
  and its program is comparable with that baseline run digest; anything else is ignored.
  If the build has no evaluation identity, tier 1 is disabled for the command (`outcome_cache.reason` says why) and every mutation runs.
- `mutant-ends/<context digest>/<mutation identity>/<program digest>.json`, the mutant ends store (PJ-11): the ends of each mutant run a live call made, under the mutant's own key and with no projection in the key or the value, so that a judgement of the same mutant under another projection can read them instead of running the mutant again.
  `run` reads them only to judge the projections it lists ("Kills under each projection"): no row's own status, killer or exit status, no outcome record and no lock row depends on the store; `run --verify` re-derives the records a run of a flow that declares `[[projection]]` reads.
  `{schema: "kink-flow-mutant-ends", version: "kink-flow/mutant-ends/v2", context_sha256, mutation_identity, program_digest, mutation_id, program_id, ends, stop_ends, one_sided_ends, undefined_steps, complete, across, polls, record_sha256}`.
  `ends` are the run's ends as KORE text: the terminals of its complete paths that are not undefined steps, each in the mutant's canonical form, before any slot projects it (the generated counter and every cell's content are as the run left them). They are the ends of the mutant's request, which goes on past its first difference where its program's stop set needs it (version 2, "How far a mutant's request goes"); a request proven never to end has none, `complete`.
  `stop_ends` are the indices of the ends a path reached at its last stop, `one_sided_ends` the one-sided terminals the pair kept of a run cut by its bound of polls or stopped at open points, and `undefined_steps` whether a complete path is an undefined step.
  `complete` is whether `ends` are every end of the run, each ground: the run gave the mutant a state value, or the pair refused one because its ends are not data under the baseline's definition.
  `across` is `{baseline, mutant}`: for each side, null when its ends are data under the other side's definition (or, on the mutant side, when `complete` is false and they were not judged), otherwise why not (`no-ends`, `no-data`, `not-data`).
  `polls` is the outcome record's, and the record serves exactly the bounds of polls an outcome record with it serves.
  A record is written beside the tier-1 records of the same call, for a test whose run the call compared with no `timeout`, `error` or `incomparable` slot, no `timeout` or `error` side, a judged run (as a cached `unknown` requires) and counted polls.
  So a run the watchdog stopped, a failed run and a run whose judgement the backend refused store nothing, and a run whose ends are not its whole ground set (a path a deterministic bound cut, the poll bound among them, which also sets `polls.cut`; a leaf left undecided; an end with a variable) is stored with `complete` false; a reader branches on `complete`, never on `polls.cut`.
  An ends record is written only for a program whose outcome record the same call writes, and after it; nothing is written where tier 1 writes nothing (a mutant-scope failure, a corpus error, `--verify`, tier 1 off); a failed write is the row's `cache_error`, as for an outcome record.
  Every command whose kill search writes outcome records writes them: `run`, the kill search of a list `coverage` derives, and the searches `prune` runs.
  The context is the tier-1 context with every member that names a projection removed (`oracles`, `not_compared`, `evidence`), `outcome_schema` replaced by `ends_schema` and the execution digest computed without `[result] cells`: it names the build and kink's identity, the profile, the definition up to positions, the budget, the classifier and, where declared, the stop and the observation declaration, each an input of every run's request.
  The baseline's run digest is not in the key, since it digests the baseline's projected sides; what the mutant's run and the pair's judgement take from the baseline is a function of the context and the program, except the bound of polls, which `polls` names.
  A record is used only when its schema, context digest, mutation identity and program digest are the current ones and its `record_sha256` (domain `kink-flow/mutant-ends-record/v1`, over every member but the two ids) recomputes; deleting `mutant-ends/` is always safe.
  Each record is about the size of the program's baseline row, one per program a call ran (every program under `--full`).
- `memo/resolutions/<spec digest>/<sha256 of the mutation's edits>.json` and `memo/census/<spec digest>.json`, the warm path's memos (re-pin L1-4, **Memos** above), keyed by the exact specification digest, not the execution digest, since their values cite file names, lines, rule texts and census sources and locations:
  `{schema: "kink-flow-memo", key, value, record_sha256}`, where `key` is `{version: "kink-flow/resolution-memo/v6", evaluation, kink, spec, mutation}` (`mutation`: the edits, each `{file, rule, line, find, replace, delete}`) or `{version: "kink-flow/census-memo/v3", evaluation, kink, spec}`, each with `smt` under the Z3 profile, the result key's solver member (k-rust's load infers the sorts of a term the portable inference does not support by asking Z3, with no bound, so what a load gives can depend on the Z3 build; no memo value depends on the units, which only make a record miss when they change),
  `value` the facts `{digest, rules, identity, typing_diagnostics, removed_claims, weakening}` (v2 since kink27 R5-WEAKENING added `weakening`) or the census (kink-native `DeclarationCensus::value`), and `record_sha256` the digest of `{key, value}` under the version.
  A record is used only when its key is exactly the current one and its digest recomputes under that key; the path only finds it.

- `patterns/<execution digest>/<pattern digest>/<program digest>.json`, the cached answers of `query` (flow F-18, "Checking a pattern" below). `run` neither reads nor writes them.

Every file is written atomically; deleting any of them, or the whole directory, is always safe.
The `killers/` directory of F-05 and the `hints.json` of F-14 are no longer read or written and can be deleted: the killer record (`--lock`, "The corpus record"), a file of the corpus outside the cache, replaces them.

Exit status ("Exit status"): 0 when every selected mutation got its verdict and is killed or accounted for ("Every survivor is accounted for");
1 when a survivor is unaccounted, an expectation does not hold or a mutation waiver lapsed (on a kill or a proof, or because an expectation waiver its `while_waived` names is gone), when `--verify` found a mismatch, or `--locked` found that the run would change its lock;
3 when a selected mutation is `timeout` or `unknown`, or `not-admitted` with reason `consistency-open` (k-rust's consistency check could not decide a pair of its equations, which is not shown to be the author's error);
2 when the manifest, the mutation list, the lock, the specification or a program is refused, the lock cannot be written, a selected mutation is `invalid-mutation` or `not-admitted` for another reason (its author must fix it before it is judged: it does not resolve, or its mutant does not compile or is shown to have two equations that differ), a mutation waiver names a `not-admitted` mutation (it has no verdict to waive), a run failed, a cache file could not be written,
no program is comparable, a corpus error stopped the run, or on a usage error (including an `--only` id that names no mutation, or `--verify` given twice).
The document is the same whatever the status: the exit status is how a script or an agent's loop notices an invalid mutation or a mutation with no verdict, and `check --mutations` finds the unresolved ones without running anything.

## The report: the run document

`run` prints one document and writes the same document to `.kink-flow/report.json` (after every mutation, and once more at the end):

`{schema: "kink-flow-run", k_rust_revision, profile, result_schema_version, kink_build, kink, spec, programs, unusable_programs, mutations, counts, survivors, result, stopped, outcome_cache, mismatches, baseline_runs, schedule, matrix, untargeted_rules, data, lock}`; `data` (fz26 KINK-BASELINE-FINDINGS, also in the `coverage` and `query` documents; null in the run and `coverage` documents when the specification is refused, absent from a refused `query` document) is `{assume_joined, has_data, findings: [{name, verdict, assumed, description}]}`, the baseline's full critical-pair check under the premises.
`report` prints the stored statuses without re-deriving them, so it refuses (`unreadable`) a document of another schema, one written by another build (or naming none), and one whose `kink` is not this build's.

| Field | Meaning |
| --- | --- |
| `spec` | `{outcome, stage, reason, detail, digest, execution_digest, files, exclusion}`: the specification's admission and its digest, the execution digest that keyed the result cache and tier 1 (`{kind, digest}`, null when the specification is refused; added to version 14 without a new version, since it is additive), and its definition exclusion with its causes (`exclusion`, since version 13; as in the check document, null when there is none). |
| `programs` | The `coverage` rows `{id, digest, class, cause, cached, verify, wall_ms, specification_diagnostics, smt_unknowns, ends, short_circuit_readings}` (`ends`, each end's computation head and class, since version 12; `short_circuit_readings`, the readings that excluded the baseline run, since version 15), plus `not_cached` for a result that depends on the host and was not written (no `rerun` any more: no stored record is a timeout). `specification_diagnostics` (the baseline run's contradicted-claim records, above) and `smt_unknowns` (its undecided solver answers, reported only) come from the result record (absent on a `refused` row, which has none). |
| `unusable_programs` | Every program whose class is neither `comparable` nor `comparable-prefix`, once: `{id, class, cause}`, a program rejected before it runs (`rejected`, `accepted`) included. These programs are never run on a mutant. |
| `mutations` | One row per selected mutation, in the list's order (below). |
| `counts` | The number of mutations per status (all nine statuses). |
| `survivors` | The ids of the mutations whose status is `survived`, `timeout` or `unknown`: no program killed them, and a new program could. Each survives relative to the cells compared (`result`). A control (`expect = "survive"`) is listed too: the list is of statuses. |
| `expectations` | `{holds, does-not-hold, inconclusive, unaccounted, waived, lapsed, unchecked}`: in the first three, the ids of the rows whose stated `expectation` (`expect`) has each verdict, in row order; in `unaccounted`, the survivors no expectation and no waiver accounts for, in `waived` the survivors a mutation waiver accepts, and in `lapsed` the rows whose waiver accepts nothing, a survivor whose waiver lapsed for `expectation-restored` being in `unaccounted` too ("Every survivor is accounted for"); in `unchecked` the ids of the mutations of the list that state `expect` and have no row, in list order (the run stopped at a corpus error before them, which already exits 2, or `--only` left them out), so that no expectation the run did not check reads as met. Since version 37; the implied expectation's keys since landing 7. |
| `pending` | Present only where a mutation's `pending` marker names a row of the run ("A mutation pending on a ticket"): `{count, rows, lapsed}`, `rows` each row whose marker holds (`not-admitted`, `consistency-open`) and `lapsed` each row whose marker has lapsed (it has a verdict), in row order, each as `{id, ticket}`, and `count` the number of `rows`. A pending row is counted under `not-admitted` in `counts` and is in none of `expectations`' lists. |
| `result` | `{slots, compared, not_compared, unobservable}`: the slots and the cells the programs' second slot compares (above, "Which cells are compared"); null when the specification is refused. |
| `stop` | `{before, after, count, counts}` of `[stop]` ("Where a run ends"); absent without it. Each survivor survives relative to the stop. |
| `observe` | `{points, logs}` of `[observe]` ("What a run observes"); absent without it. Each survivor survives relative to the declared observation, and one that rests on a horizon has `horizon`. Since version 33. |
| `cycle_cells` | `{cycle_states, cells}` under `[observe]` (version 51, "What a run compares where it looks for a return"): each candidate cell `blanked`, `read` (with its `reader`) or `kept` (with `kept_by`); absent without `[observe]` or an admitted specification. |
| `stopped` | `null`, or `{mutation, reason}` of the corpus error that stopped the run. |
| `outcome_cache` | `{context_sha256, enabled, verify, reason, mutations_from_cache, programs_from_cache, records_written}`: tier 1's context (null when disabled), whether it decided statuses, whether this is `run --verify`, why not, the mutations decided with no call, the cached program outcomes used, and the records written (one per program, also when the recorded killer ran in two calls). |
| `z3` | Under the Z3 profile, `{version, library_sha256}`: the Z3 build the document's verdicts were decided on (k-rust's `z3_build`; `library_sha256` null when the build cannot name its library); absent under the no-Z3 profile. The verdicts rendering names it ("Verdicts"). Since version 32. |
| `lock` | Null without `--lock`; else `{path, status, reason, header, header_changes, changes, difference, clock_stopped, kept}` ("The corpus record"; `clock_stopped` and `kept` since version 39, "What decides a verdict"), with `rendering_only` where `--locked` finds the whole section `stale` (since version 48, "The corpus record"), or `{path, outcome: "refused", detail}` for a lock that does not decode. A run refused before the lock is read (its manifest or its mutation list does not decode) has `{path, status: "not-written", reason: "refused", ...}`, as a run whose specification is refused. |
| `mismatches` | `run --verify`'s differences `{mutation, program, cached, live}`; empty otherwise. A program's entry gives each side's `outcome`, `mutant_run_sha256`, `cause`, `smt_unknowns` and `decider_smt_unknowns` (the last three since version 24) and `open_application` (version 27), all compared. |
| `baseline_runs` | `{live, reused, diagnostic}`: the baseline runs this command made live (the result update's and the calls'), at most one per program, the baseline requests of its calls answered by one of them, and the diagnostic runs of refused baselines that did not stop on time; null when the specification is refused. Outside every digest and key. |
| `schedule` | `first-kill`, or `full` for `run --full`; present on every run document, a refused one included (a manifest or a mutation list that does not decode). |
| `matrix` | Null unless `schedule` is `full` and the specification was admitted; then `{programs: [{id, kills, sole_killer_of, undecided}]}`, one entry per `comparable` program in `FLOW.toml`'s order (a list, since a JSON object would order the ids by name): `kills` the mutations, in row order, whose `killed_by` holds the program; `sole_killer_of` those whose `killed_by` is exactly that program (the only proven killer: where another program's cell is undecided, that program might kill too); `undecided` those whose `executed` has an entry of the program with an outcome other than `agree` and `distinguish` (a timeout, unknown, incomparable, error or failed run), or, for a grammar mutation, whose `grammar` case of the program is `unknown` (version 47), where the program might kill and the run could not tell. A waived program that kills outside O ("A waived program's kill": its waiver holds at its `reaches`) has its entry too, marked `waived: true` (absent on every other entry), so every program a row's `killed_by` names has one and `sole_killer_of` reads the same `killed_by` for every program: a kill a waived program shares is no counting program's alone, and a waived program's `undecided` also holds the rows whose `waiver_undecided` names it. A row with no cell (`invalid-mutation`, `unkillable`, a corpus error, a mutant that failed as a whole) is in no list. It is computed from the rows, so the document written after each mutation holds the rows finished so far. It gives the facts a corpus minimization needs; choosing a subset also needs coverage and the survivors, and is the user's. |
| `definition_whole_text`, `definition_whole_text_counts` | k-rust's whole-text answer about the admitted definition and its counts, a report only ("The definition's whole text"); absent when the specification is refused. A program row has `definition_nomodel: true` where a sentence is decided false. |
| `untargeted_rules` | The rules no resolving mutation of the whole list targets (a mutation a front end refused counts by kink-flow's resolution); null under `--only` outside `--verify`, which resolves only its selection, with `not_checked.untargeted_rules` saying so. |
| `selection` | Present only in a run of `--only`: `{only, list_sha256, list}`, the ids `--only` named as given, the written list's identity (`MutationList::identity_sha256`: each written mutation's id and edits, each generated grammar set's id and forms) and every id the run judged, generated rows included, in list order. `run --from` composes the lock of the whole list from such documents and refuses one without it ("The killer record"). |
| `owed` | Present only where the flow declares `[owed]` (a8's ruling Q30): `{programs, source, sha256, listed, owing, not_owing, kills}`, the list, the programs that owe a value in this run, each listed one that does not with why, and the rows whose kill rests on a mutant's ticket on such a program (`{count, by_killer, rows: [{id, killer, programs}]}`), counted apart from kills by value ("Owed values"). |
| `ruled` | Present only where the flow declares `[ruled]`: `{programs, source, sha256, listed, ruled, not_ruled, beside}`, the list, how many of its programs are judged by their ruling in this run, each listed one that is not with why (`[{program, why}]`), and each `(mutation, program)` whose difference met the ruling and killed nothing (`[{mutation, program}]`, from the rows' `ruled_beside`) ("Programs judged by their ruling"). |
| `kills_contradicted_later` | Present only where some kill's premise a later claim denies (version 50; version 49's `withdrawn_kills`): `[{mutation, program, search}]`, each program whose kill at a mark, decided on the facts known at its point, a contradicted claim the completed request found past the point denies, `search` `row` for an entry of the row's `executed`, `projections` for one of its `projection_search` ("How far a mutant's request goes"). A warning: the kill stands. |
| `grammar_targets` | Present only where some row is a grammar mutation the search judged (it has `grammar`): one `{mutation, declarations, rejected, action}` per `survived` grammar row, in row order ("Grammar edits"): `declarations` the row's grammar `rules` entries (`{file, label, start_line, end_line, before, after}`), `rejected` the programs stating `rejected = "parse"` the mutant rejects too, `action` the case to write. Read from the rows, so a warm run repeats it. Since version 46. |

A mutation row is `{id, note, expect, expectation, digest, identity, removed_claims, inconsistent_pairs, typing_diagnostics, status, reason, killed_by, killer, killer_source, killer_from_cache, recorded_killer, killer_change, unusable_killer, witnesses, executed, calls, call_wall_ms, rules, action}` (version 4 added `removed_claims`, version 5 `inconsistent_pairs`, version 6 `typing_diagnostics`; version 18 named `reaching` `witnesses`), and a grammar mutation's row `grammar` and `direction` besides (version 46, "Grammar edits"; version 47 judges one under `--full`, with `killed_by` every case whose cell kills, and under projections, each `projections` entry with its `direction`), and a row a generated grammar set expands into `generated` (`{set, grammar, version, form, effect, site, variant}`, "A generated grammar set"):

| Field | Meaning |
| --- | --- |
| `digest` | The patch digest; null for an `invalid-mutation`, which also has `edit` (the offending edit's index or null) and `detail`. |
| `identity` | The mutation's position-free identity (tier 1's file name); null when it has none (the mutation then always runs). |
| `removed_claims` | `{removed, unsupported}`: the trusted claims the edit leaves unbacked. `removed` are absent from the mutant every program ran on (a `simplification` claim is a deleted lemma); `unsupported` are those no removal takes away, which make the mutation `unknown` (`unsupported-claims`), and each compiled equation the source reading does not explain (key `unread-equation`). Each is `{module, index, label, key, value}` (`label` null for a production) or `{inserted, key, value}` for a sentence the edit inserts. The row reads them from the deciding call's plan when it records claims (since re-pin R0-tail; the cross-check's `unread-equation` claims are known only there), and otherwise from kink-patch's withdrawal of the mutation's patch, which gives the same claims. Absent on an `invalid-mutation`; both empty on an `equivalent` row, whose mutant is the specification's theory (with reason `valid-condition` every edited equation keeps its axiom, with reason `equivalent-compilation` it compiles to the baseline's definition), so every claim of the specification holds of it and it withdraws none. |
| `inconsistent_pairs` | `[{first, second, position, reason, differs}]`: the pairs of equations (each named by its rule label, written position or id; `position` the overlap's argument path, empty for the root) that k-rust's critical-pair check does not show to join, which make the mutation `not-admitted` (`inconsistent-mutant` when some pair has `differs`, the check showing its two equations to reach different terms or state different `ensures` where both apply; `consistency-open` when none has, the check having decided no pair); empty otherwise. Absent on an `invalid-mutation`. |
| `weakening` | Null, or for an `unkillable` mutation, or an `equivalent` one with reason `valid-condition`, `[{module, index, label, head, kind}]`, `kind` `deleted`, `narrowed` for a sentence replaced by an instance of itself (a narrower pattern or `requires`, with the same value on every instance it still covers), or `valid-condition` for a sentence whose `requires` adds only conjuncts that hold under every valuation of their variables (the same axiom; version 28); `head` null for a lemma. |
| `typing_diagnostics` | `[{module, index, label, message}]` (or `{inserted, message}`): the edited rules' errors in compilation's typing view (kink-patch `Mutant::typing_diagnostics`), empty when each types. A diagnostic only: compilation decides whether the mutant is valid, and a mutant with a typing error that compiles is run like any other. Absent on an `invalid-mutation`. |
| `status`, `reason` | The status (see the run section) and the runner's or the flow's reason. |
| `expect`, `expectation` | The mutation's `expect` (`survive`, `kill` or null), and null without it, else its check against `status` ("`MUTATIONS.toml`"): `{verdict, detail}`, `verdict` `holds`, `does-not-hold` or `inconclusive`, `detail` what the row shows against the claim (`expected to survive, killed by add`, every program of `killed_by` under `--full`; `expected to be killed, survived`; the undecided programs and their causes of a `timeout` or `unknown` row) or that a met control is vacuous, or met only within what the runs observed (a survival resting on a `horizon` or on `stop_hides_edit`, whose row keeps its action), null otherwise; both front ends print `mutation ID: DETAIL` on stderr for each unmet or inconclusive one. Since version 37. A mutation that states `pending` has `expectation.pending`, `{ticket, reason, outcome, detail}`, `outcome` `pending`, `lapsed` or `not-pending`, and `verdict` `pending` where it holds ("A mutation pending on a ticket"); a lapsed one prints its own stderr line. |
| `killed_by` | Under `--full`, on every row a fold decided, every killing program in `FLOW.toml`'s order, cached or live (`[]` unless the status is `killed`; version 15). Null under first-kill, which establishes one killer ("The full matrix"), and on every row no fold decided (`invalid-mutation`, `unkillable`, a corpus error, `outcome-mismatch`, `resolution-mismatch`). |
| `killer`, `killer_source`, `killer_from_cache` | The killer of a `killed` mutation under both schedules: the recorded killer while it kills, else the first killing program in C ("The corpus record"); where the kill came from: `outcome-cache` (tier 1; under `--full`, the killer's cell was cached), `record` (the recorded killer's one-program call; never under `--full`), `search` (the canonical call), `reparse` (a grammar mutation the reparse of its cases kills with no run, "Grammar edits") or `alone` (a grammar mutation killed by its run alone of a program the specification rejects at parse, "Grammar edits"); `killer_from_cache` is true for `outcome-cache` only. Null, null and false otherwise. |
| `recorded_killer`, `killer_change` | The lock's killer of the mutation, or null (always null without `--lock`), and why `killer` is not it: null when they are equal, else `no-record` (no recorded killer, and the mutation is killed), `not-in-corpus` (the recorded id is no `[[program]]`), `not-comparable` (its class is not comparable; `unusable_killer` says why), `clock-stopped` (its run was stopped by the clock, so whether it still kills is not decided on this host, and the lock keeps it), `no-longer-kills` (it ran, live or cached, and did not distinguish; its `executed` entry gives the outcome) or `not-run` (no program ran it: the status was decided before any run, as for `invalid-mutation`, `unkillable`, `baseline-findings` or a mutant that failed as a whole). |
| `unusable_killer` | `{program, class, cause, source}` when a cached kill (`source` `outcome-cache`) or the lock's record (`record`) names a program of the corpus that is not comparable now; else null. |
| `witnesses_global` | Whether the mutant's compiled edit is not site-local (step 3: an equation's left-hand side or attribute, a removed or inserted equation, a declaration, ...), so that `witnesses` is every program whatever its coverage reaches: a changed pattern can match terms no baseline run tried (version 26). Null when `witnesses` is null and on a `no-comparable-program` row, whose O is empty; `false` on a row whose site-local edit no program witnesses (`witnesses: []`). |
| `witnesses` | The comparable programs whose cached coverage witnesses the mutant's compiled edit (step 3: applied, k-rust `applied`, for an axiom whose edit is confined to its right-hand side or `ensures`; matched, k-rust `matched`, for any other axiom of a site-local edit; every program for an edit that is not site-local; and, for any edit, every program whose cached coverage is not complete; a definedness claim kink withdraws, which `removed_claims` names, adds none through coverage, step 3), in O's order: the compiled edit of this run's call, or, on a row tier 1 decided with no call, the one the mutation's outcome file keeps (`witness`, "The cache directory"). `[]` on a `no-comparable-program` row: O is empty, and no program of an empty set witnesses an edit, whatever the edit. Otherwise `null` when there is no compiled edit: the row is `unkillable`, `invalid-mutation` or a `baseline-findings` row, its mutant was refused before its claim-free side compiled, or tier 1 decided the row with no call from an outcome file whose `witness` is not read (one written without `reading` for a mutation kink withdrew only definedness claims from, "The cache directory"), which stays so while tier 1 decides it. `applied` holds every candidate a step built of the rule, defined or rolled back, so `witnesses` can list a program that `coverage`' `fired_by` (k-rust `committed`, the steps a path takes) does not: an edit can make a rolled-back candidate defined, and that program can then kill. |
| `executed` | `{program, outcome, slots, difference | failure, cause, cached, wall_ms, baseline_ms, baseline_reused}` (`difference` since version 12: the kill evidence of a distinguishing program, live or cached, null on every other compared program; below), plus `specification_diagnostics` when the mutant's run lists a contradicted-claim record and `smt_unknowns` when its count of undecided solver answers is nonzero (version 9), and `short_circuit_readings` when its list of short-circuit readings holds entries that count against it (version 15, as a `coverage` row prints them; the `cause` of a `short-circuit-reading` failure names the step), for every program whose outcome decided the status: first the cached ones (`cached: true`, in the order of step 3), then each program the mutant ran on in this command, in the runner's order, each listed once (a recorded killer that did not kill and ran again in the canonical call is listed with that later run; `calls` lists every call); under `--full` every program of O, cached and live merged in `FLOW.toml`'s order, so the row is the matrix row. `outcome` is `distinguish`, `agree`, `timeout`, `unknown`, `incomparable` or `error`; `failure` names a run that produced no value (`time-limit`, `resource-limit`, `indeterminate`, `infrastructure`) or one that is excluded (`stack-stop`, `load-stack-stop`, `contradicted-claim`, `implementation-chosen-hook`, `short-circuit-reading`, `allowance-refusal`, `equals-condition`, `implementation-chosen-value`, `unsupported-hook`). `slots` is below. `cause` is null when the outcome is `agree` or `distinguish`, else what the runner's evidence says stopped the comparison, per slot (`exit-stop, whole-term: ...`), with the budget values, followed by the mutant run's leaf census for a time limit (`; when the bound fired k-rust returned ...`) or an unknown or timed-out slot (`; the mutant's run: k-rust returned 1 leaf (depth-bound 1), the deepest at depth 200`), which tells a depth bound from an undecided end. `wall_ms` is the mutant's run of the program, `baseline_ms` the program's live baseline run in this command and `baseline_reused` whether this call reused it; all three are null on a cached entry, whose `cause` (an `unknown`'s), `smt_unknowns` and `decider_smt_unknowns` are the record's, as the live entry that wrote it gave them (version 24, CF-33d). A grammar row also lists each run alone of a stated program (version 46, "Grammar edits"): `{program, alone: true, outcome, acceptance, failure, cause, cached: false}`, `outcome` `distinguish` (the mutant accepts it: a kill), `agree` (it rejects it), `unknown`, `timeout` or a failed run's status, `acceptance` `accepted`, `rejected` or null, `failure` the failed run's kind or null. A live entry has `contradicted_later` (the claims, as `specification_diagnostics` lists them) where a contradicted claim the completed request found past a kill's point denies its premise (version 50; the kill stands), and `stopped_past: true` where the clock stopped the request past its first difference (version 49); a live or cached entry has `cut_past` where the work bound, the clock or a failure cut it there (version 50, "How far a mutant's request goes"). |
| `calls` | `{programs, status}` of each runner call: `[]` when tier 1 decided, `[[k]]` when the recorded killer k killed alone, `[[k], [rest]]` when it did not, `[[rest]]` without a recorded killer to run; under `--full`, `[]` or `[[the programs with no cached outcome]]`. A grammar row's call of its stated programs run alone follows them, `{programs, status, alone: true}` (version 46). |
| `call_wall_ms` | The wall time of each call of `calls`, in the same order (the mutant's compile and every run of the call). |
| `rules` | Null for a `killed` mutation and for an `invalid-mutation`; otherwise each edited rule, in sentence order: `{module, index, file, label, start_line, end_line, edits, before, after}`. `before` and `after` are the rule's K text before and after the mutation's edits, sliced from the file's K view by the sentence's span (`after` is null for a deleted rule); `edits` are the indices of the mutation's edits addressed to the rule. |
| `action` | Null for `killed`; otherwise one sentence saying what the status asks (write a program, fix the mutation, fix the corpus, report it); `nothing: it survived, as its expectation states` for the `survived` row of a met control whose survival rests on no `horizon` and no `stop_hides_edit`. |

`slots` is an object keyed by oracle slot, `exit-stop` and `whole-term` (or `cells`, which has the shape of `whole-term`), each `{outcome}` (`agree`, `distinguish`, `timeout`, `unknown`, `incomparable`, `error`).
A distinguishing slot also has `subjects`: for `exit-stop`, each subject's exit-stop kinds, for example `{"baseline": ["normal"], "mutant": []}`
(the flow's classifier makes every ended run `normal`; an undefined step, a rule whose result is undefined such as a division by zero, ends at its pre-step configuration, which is classified as any end is, so it is `normal` too; a mutant whose start is decided to have no value has `[]` (`check`, above));
for `whole-term`, each side's number of final configurations, `{"baseline": {"final_configurations": 1}, "mutant": {"final_configurations": 1, "kore": [{"text", "truncated"}]}}`
(an undefined step's outcome is no configuration, so the configuration it is taken from is no final configuration, and a side whose every path takes one has `final_configurations: 0`; kink's `trust.md`, "What a kill trusts"),
where `kore`, on the killing program's entry only, holds the mutant's final configurations as KORE text, each cut to 4000 characters (`truncated: true` when cut).
A cached entry has no run at hand, and a one-sided kill (the mutant's run reached its work budget, `budget.work_factor`) has a mutant side that is `unknown`, not a value: since version 12 their distinguishing slot's `sides` are read from the entry's `difference`, in the same shape (each side's count and classes of the ends the difference compared; from a front end's evidence, each side's count of ends, and no `exit-stop` sides, which such evidence never accompanies), with `complete: false` on the `whole-term` mutant side (`mutant_complete: false` on `exit-stop`) for a one-sided kill, whose mutant ends are its run's one-sided ends (below).
No timing, census or side value enters an evidence row, a digest, a key or the killer record; the difference enters only its `killed` outcome record.

#### Kill evidence

A distinguishing program's `difference` (CF-16) says where the two sides' ends differ.
Its `format` names its shape: kink's own evidence, below, is `kink-k/1`, with cells by K label and values as K text;
a front end that reads the definition's ends at its own level renders the evidence in its format instead (next paragraph).
kink's own evidence is `{format, outside, path, baseline, mutant}`, each side `{final_configurations, complete, classes, end, value}`.
It compares the second slot's sets of ends: each side's final configurations with the `<generatedCounter>` content erased, and under `cells` each cell left out replaced by `\top` of its sort, so no difference it shows lies in a cell left out.
For a one-sided kill (`complete: false`) the mutant's set is its run's one-sided ends: the clean, ground, stuck ends of explored complete paths that the one-sided rule reads (kink-campaign `TestEvidence::one_sided_ends`).
The slot distinguishes one-sidedly exactly when one of them, erased, is outside the baseline's set, so the mutant end the difference shows is one that killed; every completion of that run has it among its ends.
The run's other explored ends are not compared.
The pair of ends is chosen deterministically:
when some mutant end is not in the baseline's set, the first such end (in the sets' term order) and its nearest baseline end (`outside: "mutant"`);
otherwise, for a complete mutant side, the first baseline end the mutant's set lacks and its nearest mutant end (`outside: "baseline"`).
The nearest end is the one with the least cell distance (the number of leaf cells and concrete-map entries in which two configurations differ), the first in term order among equals.
`path` is the first differing cell path from the top: the labels of the cells both ends hold, entering at each cell the first child in which they differ while it is the same cell on both sides,
then, while both values are concrete maps or both are concrete lists, `[key]` for the first key (in term order) whose entry differs, or `[i]` for the first index (from 0) whose element differs.
Each side's `value` is its content at the path (null for a map key that side lacks, or a list index past its end), `end` its end's `{head, class}` (as in a program's `ends`), `final_configurations` the size of its set and `classes` the classes of its ends.
When a side has no end (a mutant with no start, or one an observation probe proved never to end), its `end` and `value` are null, and the `path` is null too.
A value is one line of K text printed by krs-unparse as `krs run` prints a configuration, aliases not reversed and maps sorted (`rendering: "k"`), or KORE text when the printer warns or the term has more than 100,000 nodes (`rendering: "kore"`, the reason in `note`); each is cut to 2000 characters (a head or map key to 200), and `truncated` says whether it was.
The two values are cut around their first differing character, so the two texts shown differ: when they first differ at least 1000 characters in and one is longer than 2000, both show the 2000 characters from 1000 before that difference, and each value's `offset` is the number of characters cut before its `text` (0 otherwise).

A front end sets a renderer of kill evidence on the manifest (the library's `FlowManifest::with_end_renderer`), and the evidence of each kill is then the renderer's document in the renderer's format.
`krs kink` renders it with krs-exec's comparison of ends, `krs-difference/3`, the format in which KRS shows every difference of two ends: the differing cell by Rust field path (`cell`, `path`, `segments`), the other differing cells (`also_differ`), the compared cells, and each side (`left`, the baseline, and `right`, the mutant: `{name, ends, complete, value}`) with its value as its canonical document, or as K text where the value has none.
The renderer is given what kink's own evidence compares: both sets of projected ends, whether the mutant's is complete, and the cells left out, which hold `\top` there and so state nothing.
It chooses its pair of ends by its own order under the rule above: an end outside the other set, the mutant's first, and its nearest end in that set.
The slot compares ends by their configuration alone, whichever way a path reached them, so `krs kink`'s evidence compares no class and its sides state none (krs-exec's comparison is given each end with one class, `stuck`, which the document leaves out); under `[stop]`, each end of a program row says how the baseline's paths reached it (`halt`).
The renderer judges no kill.
Where it shows no difference, kink gives its own evidence with `note` saying why (`no krs-difference/3 evidence: ...`): a difference only in a cell the front end does not declare, an end it cannot read, or a definition it cannot compile; so a kill never loses its evidence.
A side with no end has no end a front end could show, so its evidence is kink's own, without a note.
The renderer writes kill evidence only: a program row's `ends` stay kink's K text heads under a front end too, a bounded listing for orientation, where a front end's document of an end is the whole end.
`FLOW.toml` names no renderer: under `kink-flow` the evidence is always kink's own.

A row may also carry `cache_error`.
The cause of an `unknown` slot names the possible reasons together (a path stopped at `max_depth`, an undecided end,
or a final configuration holding a collection kink cannot compare (for example one holding a `Float`), an unevaluated function or a symbolic term),
because the runner's evidence records that the mutant's value is unknown but not which of these stopped it; the leaf census that follows
(leaves per halt class: `depth-bound`, `stuck`, `indeterminate`, ...) usually says which.
A mutant's run whose end holds an application of a function whose equations the mutation edits (deletes, replaces, or edits a term or attribute of), which no equation of the mutant reduces, names the leaf's halt and depth and that application with its arguments, as K text (`its stuck leaf at depth 0 holds plus ( s(zero) , zero ), an application of the function plus, ...`): the mutant leaves its value open there (kink27 R5-WEAKENING). A cause that names such an application leads with it, and a slot the mutant's run left undecided then says only that it did not end in a value kink can compare, before the census of the run's leaves, rather than listing every way a run can end short of a value. The leaves read are the final ones whose states k-rust normalised: stuck, indeterminate, a stop's, and an undefined step's (`trivial`, its pre-step state); k-rust's states are normal forms, so an application left in any of them is one no equation reduces, and a stuck leaf holds it as surely as an indeterminate one. A stuck, indeterminate or stop leaf's state is then no value, and an undefined step's pre-step configuration is not shown to exist, which its path needs to be complete. A depth-bound, breadth-bound or work-bound leaf is not read: it is no end, or its state was never normalised. A program is undecided by such applications when every leaf of the mutant's run whose path the bridge left incomplete (kink-campaign `RunNotes::incomplete_leaves`) holds one in its state or in its path condition (kink-native `open_symbols`): in the state it makes the end no value, or keeps an undefined step's configuration from being shown to exist, and in the path condition it leaves open whether the leaf has an instance (an undefined step whose rule's result is undefined where the function's value is), so that leaf's path is incomplete by it, and an incomplete path makes every state slot undecided before any end is read; a leaf incomplete for another reason that holds none (a depth bound beside a stuck leaf, for example) keeps the program undecided by itself, so its cause can name the application while the program is not undecided by it. When every program the mutant left undecided is undecided by such applications, live or from the outcome cache (an `unknown` record keeps the fact as `open_application`), the row's reason is `open-application`. The clause names only an application of an edited function found in the state: an application of any other function is unreduced for a reason the edit does not name (it may be irreducible in the baseline as well), and the clause is absent when the open value is only read by a rule's condition (`requires p(I)`), since no state holds it.
One case has its own cause (fz26 KINK-CAUSE-SUBTERM): a slot the runner made unknown for the pair because one side's end, which is a value of
its own definition, is not data under the other side's definition (kink-campaign `judge_across`, recorded in the mutant's evidence as
`RunNotes::across`). The cause names that side (`the baseline's run ended in a value of its own definition, but that end is not data under
the mutant's definition ...`; for a pattern slot, a binding not definition-independent under the mutant's definition, or a term its relation
decisions read not definition-independent under the other side's; a state value without ends to judge is said so), and the first node of
the end, in pre-order, that fails its own test there, as a refused baseline's cause names it (see `coverage`); no leaf census follows it.

## The corpus record: `--lock FILE`

`run --lock FILE`, `coverage --lock FILE`, `compare --lock FILE` and `query --lock FILE` name the corpus record, conventionally `kink.lock`: one file, one section per command.
`[run]` is the killer record, one recorded killer per killed mutation, kept while it still kills, with each program's expectation verdict (below, "Each program's expectation"); `[coverage]` is the coverage lock, one recorded killer per distinguished flip by the same rule, with each family's open and waived obligations; `[compare]` holds the verdicts of the corpus's other implementations, one per implementation, program and view ("Comparing implementations"); `[query]` holds each pattern's obligation, with one recorded witness per hit, kept while it still hits ("Checking a pattern").
kink-flow has no default path, since one corpus is routinely run with several mutation lists, whose rows would overwrite each other in one section; the krs front end gives `<corpus>/kink.lock` to a run of the corpus's own mutation list, to a query of its own pattern list, to `coverage` and to `compare`, unless the command names a lock.
The name is the tool's, as `Cargo.lock` is Cargo's: the file holds every command's section, so it is named for none of them.
A library run (`RunOptions::default()`, `fuzz`'s confirmation) has no lock and writes nothing outside the cache.

```toml
# kink's verdicts of a corpus, one section per command: [run] (`run` on a mutation list),
# [coverage] (`coverage`), [compare] (`compare`) and [query] (`query` on a pattern list). As a
# lock (`--lock FILE`; krs keeps <corpus>/kink.lock), each command reads, checks (--locked) and
# rewrites only its own section, and keeps the others as they are.
schema = "kink-flow-verdicts"
definition = "story-plus:main"   # a KRS flow's record; a K flow's has no such line

[run]
# The verdicts of kink's `run` command (`krs kink run`, `kink-flow run`): the next run tries
# each `killer` first, a run without --locked rewrites this section, and `run --locked` checks
# that it is current.
profile = "z3"
z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"
z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"
work_factor = 5

[run.spec]
outcome = "admitted"

# Each [[run.mutation]] is a mutation of the list, by its id, and its verdict: killed (a
# ...
[[run.mutation]]
id = "add-becomes-sub"
status = "killed"
killer = "add"

[[run.mutation]]
id = "add-swaps-operands"
status = "survived"

[coverage]
# The verdicts of kink's `coverage` command (`krs kink coverage`, `kink-flow coverage`): the
# ...
profile = "z3"
z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"
z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"
krs_annotation = 10

[coverage.spec]
outcome = "admitted"

[coverage.settings]
depth = 1
mcdc = [
]
work_factor = 5

# Each family lists its obligations by id: `open`, those no program covers; `waived`, those a
# ...
[coverage.rules]
open = [
]
waived = [
  { id = "rule:crate::wake", standing = "checked-on-runs" },
]

# Each [[coverage.flip]] is a condition flip: a mutant kink generates from the definition by
# ...
[coverage.flips]
run = true

[[coverage.flip]]
id = "flip--latch_1+latch_2--IntEqual"
negates = "self.a == self.b"     # the condition, as the source writes it; `toggles` for a bit of an encoding
rules = [                        # the rules the mutant edits, by their ids in the rules family
  "rule:crate::latch_1",
  "rule:crate::latch_2",
]
status = "distinguished"
killer = "irq"

[compare]
# The verdicts of kink's `compare` command (`krs kink compare`, `kink-flow compare`): a run
# ...
profile = "z3"
z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"
z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"

[compare.spec]
outcome = "admitted"

# Each [[compare.verdict]] is one view of one implementation on one program, and its verdict:
# ...
[[compare.verdict]]
implementation = "rust-cpu"
program = "cases/irq/case.toml"
view = "writes"
required = true
verdict = "equal"
outcome = "final"
request_sha256 = "039fbda42c342c04bea68bb18bca5a85541bbac54f92c7310939a7c9d4430314"
identity_sha256 = "5d1e…"

[[compare.verdict]]
implementation = "rust-cpu"
program = "cases/irq/case.toml"
view = "accesses"
required = false
verdict = "different"
difference = '{"at":"cell","cell":"bus","format":"krs-difference/3",…}'
outcome = "final"
request_sha256 = "039fbda42c342c04bea68bb18bca5a85541bbac54f92c7310939a7c9d4430314"
identity_sha256 = "5d1e…"

[[compare.verdict]]
implementation = "rust-cpu-traced"
program = "cases/loop/case.toml"
view = "boundary"
required = true
verdict = "agree-up-to"
horizon = '{"boundary":{"definition":"bound","elements":4096,"implementation":"the requested positions","limited_by":"definition"}}'
outcome = "horizon"
request_sha256 = "77c1…"
identity_sha256 = "5d1e…"

# Each [[compare.view]] counts one view of one implementation over the programs above:
# ...
[[compare.view]]
implementation = "rust-cpu"
view = "writes"
required = true
compared = 1
agreeing = 1

[[compare.view]]
implementation = "rust-cpu"
view = "accesses"
required = false
compared = 1
agreeing = 0

[[compare.view]]
implementation = "rust-cpu-traced"
view = "boundary"
required = true
compared = 1
agreeing = 1

[query]
# The obligations of kink's `query` command (`krs kink query`, `kink-flow query`): the next
# ...
profile = "z3"
z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"
z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"

[query.spec]
outcome = "admitted"

# Each [[query.pattern]] is a pattern of the list, by its id, and its obligation, that some
# ...
[[query.pattern]]
id = "result-above-five"
status = "hit"
witness = "nested"

[[query.pattern]]
id = "result-hundred"
status = "open"
```

The comments say what the file is to a reader who has not read this README: the first what the record is and who writes each section, the one after each section's line which command keeps it and what it does with it, and the one before a section's rows and families what each entry, list and status word is.
Each is a constant of the rendering's version, so it moves no line between runs.

**What a section is.** A section is the lines from its `[run]`, `[coverage]`, `[compare]` or `[query]` line to the next such line or the end of the file, trailing blank lines aside: the command's verdicts rendering after the record's header ("Verdicts"; `kink_flow::verdicts::lock_section`), its tables under the command's (`[run.spec]`, `[[run.mutation]]`, `[[run.program]]`, `[coverage.rules]`, `[[coverage.flip]]`, `[[compare.verdict]]`, `[[query.pattern]]`).
The record writes them in that order.
So a record only one command has written is that command's `--output verdicts` (for a first-kill `run`; a full run's section states each attested `killed_by` sorted, under its legend, where the rendering lists it in `FLOW.toml`'s order), and the record is the format of recorded outputs too.

**Ownership.** Each command reads only its own section, compares only its own under `--locked`, and rewrites only its own, keeping the other sections' text byte for byte, a hand comment in them included.
So `coverage --locked` is unaffected by a stale `[run]`, and the reverse.
A file with no section for a command records nothing for it: a first `coverage` after only `run`s is no error, and its section is `created`.

**The header.** The header, before the first section, holds only what is the same for every section by construction: the comment that says what the file is, and `schema`.
Every value a verdict depends on is in each section: the solver `profile`, the Z3 build (`z3_version`, `z3_library_sha256`), `krs_annotation` and the specification's admission (`[run.spec]`, `[coverage.spec]`).
They could be said once only if both sections were always written together, on one build; they are not.
Each command writes its section at its own time, on the build it runs on, and keeps the other as it is, so a value said once would be wrong for the section the last command did not write.
And under `--locked` a `run` on another Z3 build would move the shared line, so `coverage --locked` would be stale for a change no `coverage` made, which ownership rules out.
Each command checks the values its own section states, against its own run: two sections that agree state them twice, which is the price of each staying true of the command that wrote it.

A front end may name the definition's reachable functions that are total on its author's word, without a check (krs: `#[k::function(total, assumed = "..")]`, `FlowManifest::with_assumed_totals`), and its reachable functions explicitly marked underspecified (krs: `#[k::function(total, underspecified = "..")]`, `FlowManifest::with_underspecified_functions`).
A backend takes an application of a total function to have a value, so every verdict of a section may rest on each reachable assumed totality, and an underspecified function documents a domain intentionally left unreduced: each lock section states reachable assumed totalities in `[<command>.assumed_totals]` and reachable underspecified functions in `[<command>.underspecified]` right after its header tables and before its rows, one `"<symbol>" = "<reason>"` line per function, sorted by symbol.
A change of either list is then a change of the section, as a change of the definition's verdicts is: `--locked` finds the section stale (its header differs) and a command without it rewrites it.
A definition with none writes no such table, so its section is the one it was.
The verdicts rendering (`--output verdicts`) never holds either list, a header change does not name them, and the lock's `difference` names a change by its line only (`{kind: "assumed_totals", line}` or `{kind: "underspecified", line}`). For auditability, `coverage` reports reachable assumed totalities and reachable underspecified functions separately in its JSON (`assumptions`) and `--output text` summary (non-blocking by default; `--deny-assumed` fails with exit 1 when any reachable assumed totality is present while ignoring underspecified functions).

A definition run with hook modules (`[spec] hook_modules`, or the modules the krs front end builds) has its hooks' values computed by them, so each section states their identities, sorted, as the last key of its `[<command>.spec]` table (`hook_modules = [..]`, never the paths; `Lock::with_hook_modules`).
A module whose bytes changed changes no K and may move no verdict on today's corpus, so without them `--locked` would confirm a section computed with other modules: with them the section's header differs, `--locked` finds it stale and names `spec.hook_modules` among its `header_changes`, and a command without it rewrites it.
A definition without modules writes no such key, so its section is the one it was; the key was added at version 29 for that reason, as the projection rows were (`verdicts.rs`, `VERDICTS_VERSION`).

**Writing.** A command writes its section by a read-modify-write under an exclusive lock of the file's directory (`flock` on the directory, `std::fs::File::lock`): it reads the file again, keeps the other sections' text as the file now holds it, writes the record's header and every section to a temporary name in the directory, flushes it and renames it over the file, then releases the lock.
Two commands that write at once each find the other's section in the file they rewrite, so neither loses it, and a reader never sees a part-written file (`lock.rs`, `concurrent_writes_of_the_two_sections_lose_neither`).
A file that no longer decodes as a record the command may write is not overwritten (`lock.status` `not-written`, `reason` `write-failed`).
The record is created when absent, as `Cargo.lock` is: it holds the killers the next run starts from, and a run that discarded them would repeat the search.

**What it is.** The record is an input: a command reads one fact from its section, for each mutation (or flip) id the program id it names as killer, which the search tries first ("`kink-flow run`", step 5; a flip's mutant is run by `run`'s kill search under the flip's id).
Every status still comes from runs or cached outcomes; no status, cell or key is read from the record, so a hand-edited or stale record can change which program is tried first, and so the cost and the reported killer, but never a status (kink's `trust.md`).
It is also an output: after a complete run the command's section is rewritten, so it states the verdicts of the current inputs.

**The killer rule.** Let k be the section's killer of a mutation and C the search order (step 3: the witnessing programs first, then the rest, each in `FLOW.toml`'s order).
1. If k names a program of O and k kills the mutant (a cached kill, or its live run distinguishes), the killer is k.
2. Otherwise, if the status is `killed`, the killer is the first program in C that kills.
3. Otherwise there is no killer.

The row says which held: `recorded_killer` and `killer_change` ("The report"); a flip decided with no run, `unreached` or `refused`, keeps no killer, and a killer recorded for it is `not-run`.
C is the search's order, not bare `FLOW.toml` order: the search already runs the witnesses first, and bare corpus order would make the canonical search run programs that never reached an edited rule before the first one that did.
Both are functions of the inputs: the witness set is computed from the compiled edit and the result records' coverage, keyed facts, by the one predicate the live call and tier 1 share; when an edit is not site-local, C is exactly `FLOW.toml`'s order.
So each killer is a function of the section before the run, the corpus, the definition, the mutation list, the budget, the solver profile and kink's build, never of the cache, the host's clock (a killer a stopped run could change is kept as recorded: "What decides a verdict") or the order work was done in: a cold run, a warm run, any `--compile-workers` and `--no-memo` give the same killer and the same section bytes.
Rule 1 reads k's outcome, which is the same live or cached under a key that names every input; rule 2 reads the outcomes of the programs of C up to the first kill, each independent of the other programs of its call (step 3).
A recorded killer that times out is not replaced: its kill is not proved, and neither is its absence, so the row's `killer_change` is `clock-stopped` while the section keeps the recorded entry, unverified ("What decides a verdict"); so does a recorded killer whose baseline the clock stopped.
First-kill and `--full` write the same statuses and killers: their statuses are equal ("The full matrix"), and both choose k when k's cell is a kill, else the first kill in C, from the same per-program outcomes; their sections differ only in `killed_by` (below).

**The `[run]` section.** There is one `killer` per `killed` mutation and none on any other status, in the list's order.
It has no program digest (a renamed case is a corpus edit the diff should show) and no `schedule` (its content does not depend on it).

**Every killer: `killed_by`.** A killed row may also state `killed_by`, the set of every program whose comparison distinguished the mutant (an executed entry `distinguish`, never `timeout` or `unknown`) in a run that compared every program of O on it, sorted by id and without a repeat: a `--full` row, whose `killed_by` is a complete row of the kill matrix ("The full matrix").
The `killer` stays as the rule above gives it, the next run's first try, and is one of the set; a lock where it is not, or whose `killed_by` is not an array of strings, does not decode.
A row without `killed_by` is not attested: the run that wrote it did not complete the row (the first-kill schedule establishes one killer), and the row says nothing of the other programs.
A write never carries a set over from the file, so a first-kill run without `--locked` writes none: the sets stay only while `--full` runs write the section.
A section some row of which states a set has a comment saying so before its first row (`KILLED_BY_LEGEND`); one with none has no such line, so a section first-kill runs wrote, and every lock written before the field, is the bytes it was.
A lock without the field reads, each row not attested, so `schema` and the rendering's version are unchanged.
Under `--locked` a `--full` run compares each row's set like every other value: a set that differs is a change named on its row (`kink.lock: m: killed_by [a, b] -> [a, c]`, `killed_by none -> [a, b]` over a lock a first-kill run wrote).
A first-kill run cannot know a row's set, so `--locked` does not compare it; but where the lock states one, the run's killer must be one of it, and where it is not the lock is stale on that row (`killed_by [a, b] -> none (the killer c is not one of the recorded set: ...)`).
So `run --full --locked` checks every set, and `run --locked` checks each killer against its set.
The set depends on every run the clock stopped: a program whose run on the mutant, or whose baseline, timed out could have distinguished on a faster host.
Where a full row has such a run, the clock rule of `killer` applies to the set ("What decides a verdict"): the recorded set is kept when it holds every program that distinguished here and each of its others is one the clock stopped here, named in `lock.kept` where it differs, and the stopped runs are named in `lock.clock_stopped`, so `--locked` is `undecided`; where no set is recorded, or a run that ended contradicts it, the row states none.
A program whose run is `unknown` for a reason of the host (a native stack stop, a memory allowance refusal) is an `unknown` for the set as it is for the status and the killer.
Entries under a projection keep only their `killer`: no run computes a set per projection.
`Lock::killed_by` gives the recorded sets.
`run` writes it when a lock is in use, the run is in search mode, it judged every mutation of the list (no `--only`, no corpus error stopped it, the specification was admitted) and `--locked` is not given; the run document's `lock.status` is `created`, `written` or `unchanged`.
Otherwise it is left as it was (`not-written`, with `reason` `only`, `verify`, `stopped`, `refused` or `write-failed`): a partial write under `--only` would mix rows judged against the current inputs with rows that were not.
`--only` and `--verify` still read it, so the recorded killers are tried first.
A run whose manifest or mutation list does not decode reads no lock and leaves it unwritten (`lock.reason` `refused`).
An interrupted run loses no work: the outcomes cached after each mutation make the next run's canonical decisions cheap and reproducible.

**Each program's expectation: `[[run.program]]`.** After its mutation rows (and the projection counts), `[run]` states one row per program that states an expectation its flow checks ("Expectations": `expect`, the flow's `expect_for`, or "Programs rejected before they run"), sorted by id:

```toml
# Each [[run.program]] is a program of the corpus that states an expectation (`expect`, its
# ...
[[run.program]]
id = "c1"
expectation = "holds"

[[run.program]]
id = "c2"
expectation = "waived"
waiver = "waived"
```

`expectation` is the verdict word of the run document's program row (`programs[].expectation.verdict`: `holds`, `does-not-hold`, `inconclusive` or `waived`), and `waiver` the outcome of the flow's `[[waiver]] check = "expectation"` of it where there is one (`waived`, `lapsed` or `not-waived`; "Waived expectations").
The verdict is a function of the definition and the case, the baseline's ends checked against the case's statement, so it is a verdict like a mutation's status, and a ledger that reads only the record can say whether the definition meets each program's expectation.
It belongs in `[run]`, not in a section of its own: the record has one section per command, and `run` is the command that computes and writes it (`coverage` computes the same verdict, and its section records its own verdicts; a section no command owned would be written by none).
The rows are sorted by id, so a reordered corpus moves no line; the expectation's `detail` and `difference` are not stated, since they explain the verdict in a front end's and the admission's prose (a parse error, a baseline's cause), which can change while no verdict moves, as a refusal's text is not rendered.
A program that states no expectation has no row, and a section none of whose programs states one has no rows and no legend, so its bytes are the ones it had before the rows; the rendering (`--output verdicts`) holds them too, so a record only `run` has written is still its `--output verdicts`.
No run reads the rows: an expectation is an output of the run, in no key and no digest.
They are written exactly when the rest of `[run]` is (a run of the whole list, no `--only`, no selection of programs, no `--verify`, an admitted specification, no corpus error), and kept as they are otherwise.
Under `--locked` a row that moved, was added or was removed is a change, exit 1, named on its program in `lock.program_changes` (`{program, recorded, now}`, each side `{expectation, waiver}` or null) and on stderr (`kink.lock: program c2: expectation waived (waiver waived) -> holds (waiver lapsed)`); `--only` selects mutations, and every program's baseline is judged whatever it selects, so the rows are compared under `--only` too.
A lock written before the rows reads, with no recorded verdict (`Lock::expectations` empty; `schema` unchanged).
Under `--locked` it is `unchanged` where the corpus states no expectation, and stale where it states one, each such program named (`kink.lock: program c1: expectation holds is not recorded (...)`): a record that does not state a verdict cannot confirm it, and a run without `--locked` records it.
A program whose baseline the clock stopped is `inconclusive` for a reason of the host, so its recorded verdict is kept by the clock's rule ("What decides a verdict"): named in `lock.kept` (`{program, recorded, now}`) where it differs, its baseline in `lock.clock_stopped`, and `--locked` is `undecided`, exit 3, where nothing else differs; with no recorded verdict the run's own is written.

**Projections in the `[run]` section.** In a flow that declares `[[projection]]` each row also records the mutation under each projection `run` lists ("Kills under each projection"), one inline table per line in the listed order, and the section counts them after its rows:

```toml
[[run.mutation]]
id = "call-no-idle"
status = "killed"
killer = "idle-loop"
projections = [
  { name = "full", status = "killed", killer = "idle-loop" },
  { name = "writes", status = "survived" },
]

# Each [[run.projection]] counts the mutations above under one projection: `killed`, those
# ...
[[run.projection]]
name = "full"
killed = 1
survivors = 0

[[run.projection]]
name = "writes"
killed = 0
survivors = 1
```

An entry's `killer` is the killer under that projection by the killer rule above, k being the entry's recorded killer: the next run tries it first under that projection and keeps it while it kills there.
An entry has no reason, by the rule of the row's: a mutation its author must fix has the row's status under every projection.
`killed` counts the rows killed under the projection and `survivors` those that survived, timed out or are unknown under it; the counts are those of the rows the section holds, so a kept entry moves no count, and they are no header key (a moved count is a moved row).
An entry the run left `undecided` (it judged nothing there) keeps the verdict the section records for it where that is a verdict a run decides (`killed`, `survived`, `timeout` or `unknown`), which the run neither confirms nor contradicts: `lock.failed` names it (`{mutation, projection, reason}`), and under `--locked` a section that differs in nothing else is `undecided`, exit 3; where the section records none, or records `undecided`, the entry is written `undecided`, in neither count, and compared as any line.
An entry is `undecided` only where a call of the search under the projections failed ("Kills under each projection"), so a run whose calls do not fail decides every entry, and a lock it writes is confirmed by the next such run.
An entry is kept by the clock's rule applied to it ("What decides a verdict"): its killer, its recorded killer, the programs judged under it (one whose request the clock stopped past its first difference, `stopped_past`, and that does not kill under it, counts as stopped there, "How far a mutant's request goes"), and each program whose baseline the clock stopped that its domain holds (the run document's `projection_domains`; every program where it has no `domain`), and each program whose membership of its domain the clock left undecided (`projection_domains_undecided` with `clock_stopped`, "Projections"), which it may hold: its stopped run counts as a stopped baseline of the projection, and the lock lists it as `{program, run: "domain", projection}` where its baseline was not stopped.
`--verify` judges no projection, so it confirms no entry: a row its programs decide is given the recorded entries, each decided one named in `lock.failed` (reason `verify-judges-no-projection`), so under `--locked` a section that differs in nothing else is `undecided`, exit 3; a row no program decides (an `error` of `--verify`'s own) has its status under every projection.
A reordered `[run] projections` moves every row's entries and no verdict: the section is `stale`, and `--locked` says so in one line.
`--locked` prints one line per moved entry: `kink.lock: call-no-idle: under writes: survived -> killed (killer idle-loop)`.
A flow that declares no projection has neither, so its section is the one it was; `VERDICTS_VERSION` did not move for them, as for `[[compare.view]]`.

**The `[coverage]` section.** It gives each family's open and waived obligations, each waived one with the standing its waiver rests on (`{ id, standing }`), and each flip with what it changes, its status, a refused flip's reason, a distinguished flip's killer and a waived flip's standing.
A flip is a mutant kink generates, not one a mutation list states: its id is the front end's (`flip--<rules>--<atom>`, `bitflip--<rules>--bit<k>`, more than three rules written as the first and the number of the others), which keys its recorded killer and the obligation waiver that waives it, so it stays as it is; `negates` (or `toggles`) and `rules` resolve it without the coverage document, and are functions of the definition, as the id is.
It moves only when an obligation opens or closes, a waiver is added or removed or its standing moves, a flip's status moves or its killer stops killing, or the definition's text of a flipped condition changes; a case that covers nothing new leaves it as it is.
Each family's `open`, `waived` and `undecided` list one entry per line ("Verdicts"), so a case that closes obligations removes exactly their lines from the diff, and a waiver added moves one line from `open` to `waived`.
The waived ids belong in it: a waived obligation leaves the open ones with no program covering it, and a section that listed only the open ones would record that change as a gap a program closed.
The standings belong in it too, each beside its id, so that a waived item is named in one place: a section that did not record them would show a waiver resting on its text alone the same as one a check decided, and a lost check would move no line.
A family of depth above 1 (`[rule_windows]`, `[syntax_paths]`) counts a universe it does not list, so its `open` lists the listed open items alone (the frontier and the items a waiver names), and the family adds `covered`, its covered ids, and, where `max_obligations` left open frontier items out of the listing, `unlisted_frontier`, their number: the covered ids decide the frontier with the definition, so a gap that opens or closes moves the section whatever the listing leaves out, and the section stays bounded by the corpus, not by the universe.
`[coverage.settings]` names each deep family the document computed with its depth, its listing bound and its scope (`rule_windows = { depth = 2, max_obligations = 100000, scope = ["label:a*"] }`, the scope empty without one): the depth and scope decide its universe and the bound which open items its `open` lists, so the lock states the bound its `open` was written under. A depth-1 section has no such line, so it is the section it was.
It has no `[coverage.settings] tiers`: the section is written only after a run of both tiers, and `[coverage.flips] run` says whether the flips ran.
`coverage` writes it (atomically, as above) after a run with the manifest's own settings that judged every flip: both tiers, the manifest's depths (a `--depth` that differs from `[coverage] depth` or from any deep family's own depth is another setting), an admitted specification, and no corpus error that stopped the search.
Otherwise it is left as it was (`not-written`, with `reason` `tier-1`, `depth`, `verify`, `stopped`, `refused` or `write-failed`): a run of other settings computes another document, which the section does not describe; those runs still read it, so the recorded killers are tried first.
A front end that derives no flips (kink-flow's own) has a complete run without them: its section lists the families' open obligations and `[coverage.flips] run = false`.
`--locked` asks whether a run with the manifest's own settings writes the committed section, so it is a usage error beside `--tier 1` or `--depth`, which run other settings.

**The `[compare]` section.** Its header names, besides the version, the profile and the Z3 build (the definition's ends are a function of the solver as every baseline is); a row's request digest names the protocol, since the request carries it.
It has one `[[compare.verdict]]` per (implementation, program, view) that has a verdict, keyed by its `implementation`, `program` and `view` (no `id`, since none of the three alone names the row), implementation by implementation in the manifest's order, each implementation's programs in the corpus's order and each program's views in the declaration's, so that a diff of one implementation's change is contiguous.
Each row holds `required`, the `verdict`, its `reason` (a `not-compared` verdict's reason; never an implementation's words, a `could-not-apply` reason or a rejection's `message`, which may change with no change of verdict), an acceptance-judged `equal` verdict's `refused` (the refusal both sides agree on, as canonical JSON), a `different` verdict's first `difference` (the document's, as canonical JSON in a literal string: a text that is a function of the difference), `outcome`, `class` where a `could-not-apply` answer states one, `assumes` where the answer states hypotheses, `request_sha256` and, where the implementation declares `identity`, `identity_sha256`: the request and the build the verdict was measured on, so a request or a build that moves shows in the diff beside any verdict that moved with it.
`outcome` is the implementation's own end on the program, from the row of the run the verdict was judged on: the end its answer states, in the protocol's word (`stopped`, `final`, `horizon`, `could-not-apply`, `rejected`); `failed` where its run gave no answer, with `failure`, the failure's kind (`spawn`, `exit`, `malformed`, `unavailable`, `exhausted`, `timeout`; an `exhausted` answer is a failure, not an end); or `not-asked` where nothing asked it (the definition has no end to compare with and no check asks, a program rejected before it runs under `given = "start"`, a run of the definition the clock stopped before the request).
It is evidence of the answer, in no key and in no verdict: a verdict cannot stand in for it, since a `not-compared` or `incomplete` row does not say whether the implementation answered at all, nor what.
A section written before rows stated an outcome reads, its rows recording none; under `--locked` it is stale on each row a run decides (`kink.lock: rust-cpu cases/irq/case.toml writes: equal: its outcome moved: recorded none, now final`), since it does not record that row's outcome and so cannot confirm it, as a `[run]` section without its `[[run.program]]` rows is ("Each program's expectation"); a run without `--locked` records them.
A failed run of an implementation has no verdict and so no row ("Comparing implementations"), but for the rows a failed run is judged beside: a crash's acceptance views ("Acceptance"), whose `outcome` is `failed` with `failure = "exit"`, and the rows of a program the definition gives no end, which a check asked the implementation about.
`compare` writes it after a run of every implementation of the manifest whose specification was admitted and that no refusal stopped; under `--only`, which judges some of them, it is left as it was (`not-written`, reason `only`; `refused` and `write-failed` as for the other sections), so a section never mixes rows judged against the current inputs with rows that were not.
A row whose verdict rests on a run that gave no answer keeps its recorded value, in the section compared and in the section written: the implementation's run when it failed or the clock (`time_ms`) cancelled it, and the definition's baseline or depth-0 run when the clock (`budget.time_ms`) stopped it, which a faster host could have ended with any end ("What decides a verdict").
Every row of that (implementation, program) is kept, as recorded; where the lock records none, a failed run writes none and a stopped definition run writes the run's own `not-compared` rows.
`lock.clock_stopped` names each stopped run (`{program, run: "baseline"}`, `{implementation, program, run: "start" | "implementation"}`), `lock.failed` each failed run of an implementation (`{implementation, program, failure}`), and `lock.kept` each kept row the host gave another verdict (`{implementation, program, view, recorded, now}`, each side `{verdict, reason, difference, outcome}`, with `horizon`, `refused`, `failure` and `class` where the row has them and `assumes` where it is nonempty).
A run that gave no answer decides no outcome either: where a row of its pair is written all the same (but for a crash its acceptance views judged, which is the run's end), the row keeps the `outcome` and `failure` its recorded row states, so a host that cannot run the implementation leaves the section `undecided`, not stale; where the lock records none, the row states the run's own (`failed`, with its kind).
`assumes` is the names of the hypotheses the answer states ("The protocol"), sorted, written inline after `outcome` and `failure` (`assumes = ["free-constructors"]`), and only where there is one: a row without the line states none, as `[]` would, so a section written before the member reads and, unlike one written before outcomes, is not stale on its account.
It is evidence of the answer, as `outcome` is, in no key and no verdict; a run that gave no answer states no hypothesis and decides none, so where a row of its pair is written all the same it keeps the `assumes` its recorded row states, and a crash its acceptance views judged, an end with no answer, states none.
`class` is the word a `could-not-apply` answer states for what kind of could-not-apply it is ("The protocol"), written right after `outcome` (`class = "backend-refused"`; it and `failure` never share a row, since one is an answer's and the other a run's that gave none), and only where the answer states one: a row without the line states none, so a section written before the member reads and is not stale on its account.
Unlike the answer's `reason`, which the record never holds because its text may change with no change of meaning, `class` is a stable word, so the record holds it; it is evidence, as `outcome` is, in no key and no verdict, and a run that gave no answer states none, so where a row of its pair is written all the same it keeps the `class` its recorded row states.
Under `--locked` a section that differs in nothing else is `undecided`, exit 3, and never a difference.

**The `[query]` section.** It has one `[[query.pattern]]` per pattern of the list, in the list's order: its `id`, its `status` (`hit`, `open` or `undecided`) and, for a hit, its `witness`, the program the next query asks first ("The obligation and its witness").
It states a fact of the corpus and carries no pattern digest and no claim: a pattern's `programs` and `expect` are checked on every query and enter no lock, and the witness is asked again on every query, as a recorded killer is run again.
`query` writes it after a query of the whole list whose specification was admitted, without `--locked`; under `--only` or `--verify`, or when the pattern list or the specification is refused, it is left as it was (`not-written`, with `reason` `only`, `verify` or `refused`; `write-failed` as for the other sections).
An obligation whose value rests on a search or a baseline run the clock stopped keeps its recorded value, by the clock's rule for kills: a hit by the recorded witness rests on nothing else; another hit rests on each search the clock stopped of the recorded witness or of a program before the witness in corpus order (it could have hit); `undecided` rests on each run the clock stopped (a search could have hit, a baseline could have licensed a `no`); `open` rests on none.
The recorded value is not kept where the query decided a fact it contradicts: a hit where the lock records none, a recorded witness that is no program of the corpus, a status no query gives.
`lock.clock_stopped` names each such run (`{pattern, program, run: "search" | "baseline"}`) and `lock.kept` each kept entry this host gave another value (`{pattern, recorded, now}`, each side `{status, witness}`); under `--locked` a section that differs in nothing else is `undecided`, exit 3.
`--locked` prints one line per change: `kink.lock: above-five: witness B -> C (B: not-in-corpus)`, `kink.lock: result-hundred: open -> hit`, `kink.lock: p: added, open`.

**The definition.** The header of the record of a flow that names its definition (`[spec] krs`) states it: `definition = "PACKAGE:FACET"`.
Every section is a function of that definition, so the name is the same for every section by construction, and it is in the header, not in a section.
A command whose flow is for another definition than the one the file names is refused before anything runs, with or without `--locked` (`lock.outcome` `refused`, exit 2): its rows would replace that definition's, and the file's killers are those of another specification.
So is a command of a K flow on a record that names a definition.
A record that names none is read for any flow (a K flow's names none), and a command without `--locked` writes the name into its header.
`prune`, which writes no record, refuses the record of another definition as well.

**Reading.** `schema` must be `kink-flow-verdicts`; the command's section, where there is one, must be a table and begin with its own `[run]`, `[coverage]`, `[compare]` or `[query]` line; each row (`[[run.mutation]]`, `[[coverage.flip]]`) must have a string `id` and may have a string `killer`, and each `[[query.pattern]]` a string `id` and may have a string `witness`; each `[[run.program]]` must have a string `id` (no id twice) and a string `expectation`, and may have a string `waiver`; a run row's `projections`, where it has one, must be an array of tables each with a string `name` (no name twice) and a string `status` and `killer` where it has them, else the record is refused as a row without a string `id` is; and nothing else decides anything (a row's `status` and `reason`, an entry's `status`, a family's `open` and `waived` and the standings are read only to report what changed).
A section whose rows have no `killer` lines records no killer.
A coverage section's family that lists its waived obligations as `argued` rather than `waived` (entries `{ id, standing }`) is read as `waived`, so `--locked` names what a rewrite changes.

**`--locked`.** With `--locked` the command leaves the file unwritten (the cache is written as in any run) and compares the section it would write with the file's (under `run --only`, the selected rows and the section's header), and the record's header with the one a write gives; a file with no section for the command counts as different, as Cargo's `--locked` counts an absent file.
A difference is a finding, exit 1 (`lock.status` `stale`), as a `--verify` mismatch is: a lock is a stored record, and the command had to be asked to know the live value, so this is not the refusal (2) that comes before anything is asked.
An entry of the section (a row, an obligation, a standing) whose recorded value a run the clock stopped could have given is no difference: it is kept, in the section compared and in the section written, and `lock.status` is `undecided`, exit 3, where nothing else differs (`lock.kept`, `lock.clock_stopped`; "What decides a verdict").
Only the command's own section is kept so; the other section is neither compared nor written.
No separate check command exists: answering it is a run, and `--locked` is that run.
`kink-flow` prints one line per change on stderr: `kink.lock: add-becomes-sub: killer nested -> add (nested: not-in-corpus)`, `kink.lock: add-swaps-operands: killed -> survived`, `kink.lock: flip--b: unreached -> distinguished`, `kink.lock: rules: rule:x is open`, `kink.lock: requirements: requirement:x:held is no longer open`, `kink.lock: rules: rule:y is waived (was open)`, `kink.lock: rule:z: standing text -> unchecked` (a standing that moved, where no other line names its item), `kink.lock: program c1: expectation holds -> does-not-hold`, and one line per section header key that differs, `` kink.lock: [run] z3_library_sha256 differs: recorded "7ca2…", now "1f0e…" (another Z3 build) ``, or one line when the header differs in no value (the file has no section of the command, or the record's header, or a comment or spacing before the first row or family, differs).
`lock.changes` lists each row whose `(status, killer, reason)` differs, `{mutation, recorded, now}` (`{flip, ...}` for a flip; for a compare row `{implementation, program, view, recorded, now}`, each side `{verdict, reason, difference, outcome}` with `horizon`, `refused`, `failure` and `class` where the row has them and `assumes` where it is nonempty, so a reported view whose first difference, outcome, class or assumptions moved is a change; either side null for a row only the other has); `lock.open_changes` each obligation whose state differs, `{family, obligation, recorded, now}` (`"open"`, `"waived"`, or null where that side lists it neither way); `lock.waiver_changes` each waived item whose standing differs, `{obligation, recorded, now}` (null where that side has none); `lock.program_changes`, absent where none moved, each program whose expectation verdict differs ("Each program's expectation").
`lock.header` says whether the record's header or the section's lines before its first row or family differ; `lock.header_changes` names each section header key whose value differs, `{key, recorded, now}` (a sub-table's key as `spec.outcome`; either side null where that side has no such key), in the section's line order and then the keys only the file has; it is empty when the file records nothing for the command or only a comment or spacing differs.
`lock.difference` names where the file's section first differs from the one the command would write, `{kind, line, recorded, now}` (`line` counted from 1 in the file), null when they are equal, when the file has no section of the command, or under `--only`.
`kind` is `order` when the section holds the same rows in another order: `line` is then the file's line of the `id` of its first row out of the rendering's order, `recorded` that line and `now` the `id` line of the row the rendering puts there, whatever comment or spacing differs before it, since the order is what a run changes.
`kind` is `text` otherwise: `line` is the first line in which the two differ, and `recorded` and `now` each side's text of that line, null past its end.
A section that differs neither in its header nor in a row's verdict (rows in another order, a comment, spacing, a key the rendering does not write) is still stale, and `kink-flow` prints that first difference on stderr: `` kink.lock: its rows are in another order than the mutation list's (first at line 9: recorded `id = "b"`, now `id = "a"`); a run writes them in the list's order ``.
Where `--locked` finds the whole section stale (not under `--only`), `lock.rendering_only` says whether the file holds every value the run would write and differs only in how they are written: the two sections compared as TOML values are equal once their count rows are left out (a run section's `[[run.projection]]`, a compare section's `[[compare.view]]`, `[[compare.snapshot]]` and `[[compare.metric]]`, each a function of the rows), and so are the record's headers.
A count row is left out because with equal rows the file's counts are either the rendering's or missing, as in a section written by a build of kink before them; rows in another order are a difference of values, which a run changes.
The section is still `stale`, exit 1, since the file is not what this build writes; `kink-flow` adds one line on stderr, `kink.lock: no verdict moved: the [compare] section holds the values this run writes and differs only in how they are written (comments, spacing, or the counts derived from its rows, as another build of kink renders them); a run without --locked rewrites it`, so that a check that fails after an upgrade of kink is told apart from one whose verdicts moved.

**A record that does not decode.** The record is read after the manifest (and a run's list) decode, before admission.
One that is not TOML (merge-conflict markers included), has another schema, names `version` at its top or in the command's section, names a `document` at its top, has a section of the command that is no table or does not begin with its own line, repeats an id or has a `killer` that is not a string refuses the command, with or without `--locked`: exit 2, no row or family, `lock: {path, outcome: "refused", detail}`, and in the rendering a `[run.lock]` or `[coverage.lock]` table with `outcome = "refused"`.
The next step is to resolve the file, or delete it to start from the search's killers; a run then regenerates it.

**A lock states no `version`.** A file that names `version`, at its top or in the command's section, is a record in a layout kink no longer reads, and so is one whose top level names a `document` (one command's rendering as the whole file, rows `[[mutation]]` or `[[flip]]`): `` kink.lock: it names `version`, which a lock no longer states (delete the line); resolve the file, or delete it to start from the search's killers ``.
The file is left as it is. Without its `version` line a section in the current layout reads with its killers; a file of the old layout is deleted, and a run without `--locked` records the command's section anew.
A lock needs no version: its rendering changes only with a build, and its diff shows what changed beside any moved verdict.

**Profiles and Z3 builds.** Each section names the `profile`; a section written under one profile is read under the other only as killers to try.
A killer that kills under Z3 and is undecided without it is `no-longer-kills`: the search finds another killer or the status moves to `unknown`, and the rewritten section shows `profile` and the moved rows (under `--locked`, a finding).
Under Z3 an outcome is also a function of the Z3 build, since whether a resource-bounded query is decided depends on the machine code that counts its units, so under the Z3 profile each section also names the build (`z3_version`, `z3_library_sha256`; "Verdicts").
A section recorded on another Z3 build is read like one of another profile: its killers are tried first, and a killer the build no longer proves is `no-longer-kills`, which the row's `killer_change` and the rewritten section header both show.
Under `--locked` such a section is stale even when every row agrees (exit 1, its `header_changes` naming the build lines).
The solver build is part of the instrument a section was measured with, as the profile is, and `--locked` asks whether this run, on this instrument, writes the committed section.
A run on another build cannot confirm that, since rows that agree on the current corpus do not make two builds interchangeable for the next edit.
Passing it would leave the repository's record naming a build no check ran on, and a row that later moves would be blamed on the corpus while the header misnamed the solver.
When every row agrees the fix is a header-only rewrite, a run without `--locked`, which review sees as exactly that; a project whose CI links another Z3 build than its developers do records the sections on the CI's build.

A corpus commits `kink.lock`, and a CI runs `run --locked` and `coverage --locked` (`krs kink run --locked`, `krs kink coverage --locked`), `compare --locked` where it declares an `[[implementation]]` (`krs kink compare --locked`), and `query --locked` where it has a pattern list (`krs kink query --locked`).

## Verdicts: `--output verdicts`

`coverage`, `run` and `compare` print, with `--output verdicts`, a TOML rendering of their document instead of the JSON, with the same exit status; `report --output verdicts` renders the stored run document.
It holds what the specification, the corpus and the budget decide and nothing that depends on the host, kink's own build identity, the cache or the order the work was done in (it names the solver: the build's solver profile and, under Z3, the Z3 build, below),
so an unchanged corpus renders the same bytes on a cold and on a warm cache.
It is the record's header and the command's section ("The corpus record"): the format of recorded outputs and of the section `run --lock` writes (which states an attested `killed_by` sorted, under its legend), and of the one `coverage --lock` writes, so that a moved verdict shows in review; a record only one command has written is that command's rendering.

```toml
# kink's verdicts of a corpus, one section per command: [run] (`run` on a mutation list),
# ...                         (the record's comment)
schema = "kink-flow-verdicts"
definition = "story-plus:main"   # the definition a KRS flow names; no line for a K flow

[coverage]                    # or [run]: the command's section
# The verdicts of kink's `coverage` command (`krs kink coverage`, `kink-flow coverage`): the
# ...                         (the comment naming the command, and what it does with its section as a lock)
profile = "z3"                # or "no-z3", which has no z3_ lines
z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"   # Z3's own version string
z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"   # its library file
                              # run: work_factor = 5, [budget] work_factor, the mutants' work budget
krs_annotation = 10           # coverage: a document the KRS front end annotated, its krs.version

[coverage.spec]
outcome = "admitted" # a refused specification adds its stage and reason, and nothing below

[coverage.settings]           # coverage: [coverage]'s values (no tiers: [coverage.flips] run says whether tier 2 ran)
depth = 1
mcdc = [                      # or the names, one per line, or true
]
work_factor = 5               # coverage: [budget] work_factor, the flips' work budget

# Each family lists its obligations by id: `open`, those no program covers; `waived`, those a
# ...                         (the comment saying what each list and standing is)
[coverage.rules]              # coverage: each family's open and waived obligations, by id, in item order
open = [
  "rule:calc.k:23",
]
waived = [                    # an empty array too opens and closes on lines of its own
]

[coverage.requirements]
open = [
]
waived = [                    # obligation waivers' items, each with the standing its waiver rests on; its reason and cites are not rendered
  { id = "requirement:CALC.div:refuted", standing = "text" },
]
undecided = [                 # only where a family has undecided items, which open leaves out
  "requirement:CALC.div:B:mcdc",
]

[coverage.syntax]
open = [
]
waived = [
]

[coverage.rule_windows]       # coverage at a depth above 1 only: the listed open windows (the frontier and the named ones)
open = [
  "window:CALC.seq,CALC.div",
]
waived = [
]
covered = [                   # a deep family's covered items, whatever its listing leaves out
  "window:CALC.seq,CALC.add",
]
unlisted_frontier = 3         # only where max_obligations left open frontier items out of the listing

[coverage.syntax_paths]       # coverage at a depth above 1 only: the listed open paths and joint field values
open = [
]
waived = [
]
covered = [
]

# Each [[coverage.flip]] is a condition flip: a mutant kink generates from the definition by
# ...                         (the comment saying what a flip and each status is; where none ran, that none did)
[coverage.flips]              # coverage: whether the flips family ran
run = true

[[coverage.flip]]             # coverage: each flip, where they ran, in item order
id = "flip--dispatch+run+wake+halted--H"
negates = "H"                 # the condition as the source writes it; a bit flip's is `toggles = "bit 6 of argument 1"`
rules = [                     # the rules the mutant edits, by their ids in the rules family
  "rule:CALC.dispatch",
  "rule:CALC.run",
  "rule:CALC.wake",
  "rule:CALC.halted",
]
status = "distinguished"
killer = "irq"                # the recorded killer while it kills, else the first in the search's order

[[coverage.flip]]
id = "flip--refused"
negates = "matches!(x)"
rules = [
]
status = "refused"
reason = "not-judged"         # a refused flip's reason

[[coverage.flip]]
id = "flip--halted+wake--I"
negates = "I"
rules = [
  "rule:CALC.wake",
  "rule:CALC.halted",
]
status = "waived"             # a waived flip
standing = "text"             # its waiver's standing

# Each [[run.mutation]] is a mutation of the list, by its id, and its verdict: killed (a
# ...                         (run: the comment saying what a row and each status is)
[[run.mutation]]              # run: each mutation it judged, in list order
id = "add-becomes-sub"
status = "killed"
killer = "add"                # the recorded killer while it kills, else the first in the search's order
killed_by = [                 # run --full only: every killer, in FLOW.toml's order
  "add",
  "nested",
  "inline",
]

[[run.mutation]]
id = "renamed-anchor"
status = "invalid-mutation"   # or "not-admitted": a mutation its author must fix
reason = "unknown-label"      # its reason, a function of the specification and the mutation

[[run.mutation]]
id = "stall-longer"
status = "survived"
horizon = [                   # [observe]: agreed only up to it, one program and channel per line
  { program = "run", channel = "clock", elements = 16, opening = "bound" },
]
```

The comments say what the rendering is to a reader who has not read this README: the record's says what the file is and who writes each section, the section's names the command whose verdicts it holds and what that command does with it as a lock (`run --lock`, `coverage --lock`), and one before a run's first `[[run.mutation]]`, a coverage section's first family and its `[coverage.flips]` says what each entry, list and status word is.
Each is a constant of the rendering's version, so it moves no line of a lock between runs.

Every array of strings or inline tables the rendering writes (`open`, `waived`, `undecided`, `mcdc`, a flip's `rules`, `horizon`, `killed_by`) has one value per line, with a trailing comma, from its key's line to a `]` on its own line, an empty array included.
A lock is reviewed as a diff, and in this layout the diff of a set that changed is exactly the lines of the values that joined or left it: closing one open obligation of many removes its line, closing the last one too, and no other line moves.
The values keep their order (item order, list order, `FLOW.toml`'s order), so a case that closes a gap removes lines and moves none.
An `waived` entry is an inline table, `{ id, standing }`, so that each waived item is written once, with what its waiver rests on: a standing that moves changes that item's line alone.

A run document of a mutation list that does not decode has no `[run.spec]` but `[run.mutation_list]` with `outcome = "refused"`, and one of a lock that does not decode has `[run.lock]` (`[coverage.lock]`) with `outcome = "refused"`;
a run that a corpus error stopped ends with `[run.stopped]`, the mutation and the reason (the mutations after it have no status).
An `invalid-mutation` or `not-admitted` mutation, which its author must fix before it is judged, has its `reason`, as a refused specification has: the reason is a function of the specification and the mutation alone (the resolution, the mutant's compile, its consistency, its stop), so it is the refusal's verdict, and a lock shows which refusal moved.
A refusal's or a stop's text is not part of the rendering, since it explains a refusal rather than records a verdict: `kink-flow` prints it on stderr (`kink_flow::verdicts::refusal_details`), one line per refused specification or list, per mutation its author must fix (`mutation <id>: <status> <reason>: <detail>`), and for a stop.

A coverage rendering lists ids, which name a rule by its KRS item when a front end annotated it (`krs.item`), else by its label, else by `file:line` ("The document" under `coverage`); it lists no program and no count, so it moves only when a gap opens or closes or a flip's status or killer moves, and a case that covers nothing new renders the same bytes.
Where the flips ran, each is listed (`[[coverage.flip]]`) with the condition it negates as the source writes it (`negates`, the flip item's `text`; `toggles` for a bit of an encoding), the rules it edits by their ids in the rules family (`rules`), its status, a refused flip's reason, a distinguished flip's killer, which follows the killer rule over the coverage lock ("The corpus record"), and a waived flip's `standing`.
A family with undecided obligations lists them as `undecided`, which `open` leaves out ("Unique-cause MC/DC"): a pair the records cannot decide is another verdict than one no program shows, so a lock moves when one becomes the other.
The KRS front end's annotation has a version of its own (the document's `krs.version`), which the header renders as `krs_annotation`, because the spelling of an item follows it: from version 2 an item is spelled as a stop reads it (`crate::plus_zero`, `lang::step`), and a document with no version named it as the `// KRS` line does (`plus_zero`); version 3 adds `stop.krs.when`, the stop condition as the corpus wrote it, and spells items as version 2 does; version 4 named a `results` document's guard nodes by KRS construct, and version 5 annotates the `coverage` document that replaced it, whose item ids spell items as version 2 does.
Two renderings of the same verdicts under different annotation versions differ in that line and in the rule names only.
A run rendering names no rule, so it has no `krs_annotation` line, which could only move a lock without any verdict moving.
The reason of every status but a refusal is left out: the reason of `unknown` is the first exclusion in run order.
A status does not depend on the order or the cache while no `budget.time_ms` bound fires ("Cost model"); a `timeout` depends on the host by its nature.
A killed mutation's `killer` follows the killer rule under both schedules ("The corpus record"): a function of the lock and the inputs, so a warm run renders the bytes a cold one does.
A full run's `killed_by` is such a function too ("The full matrix"), so a first-kill and a full rendering state the same facts apart from the `killed_by` lines, and a full rendering of a run with no kill is byte-equal to the first-kill rendering.
For a first-kill run, `run --output verdicts`, `report --output verdicts` and the lock are the same bytes.
The `profile` line is there because the two profiles decide solver questions differently (without Z3 none is decided, and under Z3 within `budget.smt_resource_limit` on the Z3 build), so a class, a status and a cell can differ between them, and a diff of two renderings across profiles shows why.
The same argument applies to the Z3 build: under Z3 whether a query is decided within its units is a function of the query, the units and the machine code that counts them, so a kink build linking another Z3 can move a class, a status or a killer with the same inputs and the same profile.
Under the Z3 profile the header therefore names the build the document's verdicts were decided on (the document's `z3`, k-rust's `z3_build`), and the portable profile renders neither line.
`z3_library_sha256` is the identity: the SHA-256 of the library file Z3's code comes from, the archive (`libz3.a`) of a static link or the shared library of a dynamic one, so that it names Z3 whatever kink is built around it, and it is the digest every cache key already holds (the result key's `smt.z3`, see `coverage`).
`z3_version`, Z3's own version string (`Z3_get_full_version`), names a release, not a build (two builds of one release, from another compiler, with other flags or for another architecture, can count units differently and report the same string); it is there so that a reader of a moved header sees which release moved.
A build that cannot name its library (a shared library replaced since it was mapped, a static link whose archive the build could not name) renders `z3_version` alone, and its caches are off for the same reason.
The section lists every open window, not only the frontier's: a lock moves when any window opens or closes.

## `kink-flow report FLOW.toml [--cache DIR] [--output json|verdicts]`

Prints the stored run document again, byte for byte as `run` printed it.
It reads only the cache's `report.json`, whose place depends on the manifest's directory and `--cache` alone, so it loads no specification and runs nothing.
When there is none, or it is not a run document this build wrote, it prints
`{schema: "kink-flow-report", k_rust_revision, profile, z3?, outcome: "missing" | "unreadable", path, detail}`.

A run document is printed only when this build could have written it: when it names this kink build and semantics identity (`kink_build`, `kink`) and, under the Z3 profile, this Z3 build (`z3`).
Under Z3 a status is a function of the Z3 build that counted its solver queries' units, and a dynamically linked Z3 is outside the executable `kink_build` digests, so after its shared library is replaced the stored document is `unreadable`, with a `detail` that names both builds, until `run` decides it again.

With `--output verdicts` it prints the rendering of the stored run document ("Verdicts: `--output verdicts`"), which is what `run --output verdicts` printed, since the rendering is a function of the document alone.
When there is no stored run document to render, it prints nothing on stdout and the reason on stderr (`missing run report PATH: DETAIL`, `unreadable run report PATH: DETAIL`).
Under `--output json` that reason is the `kink-flow-report` document on stdout, as every refusal of a kink-flow command is a document.

Exit status: the status the printed run document gives, as `run` exits on it ("Exit status"); 2 when there is none, it is unreadable, the manifest does not decode, or on a usage error.

## Checking a pattern: `kink-flow query FLOW.toml [PATTERNS.toml] [--only ID]... [--verify] [--full] [--lock FILE [--locked]] [--no-explain] [--cache DIR]`

A pattern check asks, for one program of the corpus: does some run of this program, from its input, reach a configuration that matches this pattern?
The initial configuration, every configuration a run reaches and the final ones all count.
Use it to check a claim before relying on it: when you write a program meant to exercise a situation (a division by zero, a thread that writes before another reads, a loop that runs twice), write the situation as a pattern and claim the program hits it.
kink-flow runs the program and confirms or refutes the claim, so a test whose purpose was imagined rather than reached is caught.
"Every run hits" is not asked: when a program has several runs (thread interleavings, the evaluation order of `strict` operators), the answer is about some run.

The patterns asked are the corpus's: those `FLOW.toml` declares (`[[patterns]]`, "Declared patterns", above).
A pattern list named on the command line (`PATTERNS.toml`, the operand after `FLOW.toml`) replaces them, and `[[patterns]]` is then not read, as a verb's own flag replaces a front end's list; `fuzz --patterns` does the same for a pattern job.
A corpus that declares no patterns, asked without a list, is refused (`patterns: the corpus declares no patterns: ...`, exit 2).
The krs front end names its corpus's `PATTERNS.toml` as the list where `FLOW.toml` declares no `[[patterns]]`, so a corpus written before `[[patterns]]` keeps its patterns.
`--only` names a pattern of the patterns asked; an id that is none is refused (`--only: no pattern of the corpus has the id ...`).

### `PATTERNS.toml`

```toml
[[pattern]]
id = "result-three"                  # unique, non-empty
pattern = "<k> 3 </k>"               # K text, as the left-hand side of a rule is written
programs = ["add", "sub"]            # optional: the programs you claim hit it
note = "the result 3 is reached"     # optional, free text

[[pattern]]
id = "result-above-five"
pattern = "<k> I:Int </k> requires I >Int 5"
# expect = "no"                      # optional, not beside `programs`: no program hits it
# imports = ["BOOL"]                 # optional: K modules the text names beside the main module
```

- `pattern` is parsed by the specification's own grammar, as the content of a rule in the main module: write a configuration fragment, with `...` and omitted cells completed as in a rule (`<k> 1 / 0 ~> _ </k>`, `<state> ... X:Id |-> 3 ... </state>`), variables (`I:Int`, `_`) and an optional `requires` condition over them. A rewrite (`=>`) in a pattern denotes its left side. An `ensures` is refused, and so is a variable that occurs only on a rewrite's right side.
- Tokens and variables: K text reads a capitalised name as a variable, even where the name is also a token of a sort it stands at (`syntax Name ::= r"[A-Z][a-zA-Z]*" [token]`, or `Id`), and such a variable matches every term there. A pattern that writes one is refused (`invalid-pattern`), naming the variable and both readings: write `#token("Other", "Name")` for the token, or `Other:Name`, a variable with its sort cast, for the variable. At `K` or `KItem` the name of a token of any sort counts, so in a definition with such a token sort a variable there is written `Rest:K` (or `_`).
- A `requires` that is undefined at a state (`10 /Int (I -Int 3) >Int 0` where `I` is 3) does not hold there, as for a rule's condition: that state does not match. So a pattern whose only matches make its condition undefined gets a `no`, and a claim of it is refuted, although the program does reach the configuration you meant; write the condition so that it is defined at every state it is matched against. A condition whose definedness k-rust cannot decide (a partial function with no equation for its argument) gives `unknown`.
- `programs` lists the corpus programs you claim hit the pattern (the per-input claims): each is asked, and its row says whether the claim is confirmed. Whether or not it has claims, every pattern is an obligation of the corpus (below).
- `expect = "no"` claims that no program of the corpus hits the pattern, as a mutation's `expect = "survive"` claims no program kills it: the obligation's `expectation` is `holds` when every program answers a final `no`, `does-not-hold` on a hit (exit 1) and `inconclusive` otherwise (exit 3), and the query prints `pattern ID: ...` on stderr for each that is not met. It changes no answer and enters no key, digest or lock: the lock records the fact (`open` or `hit`). A pattern with both `expect` and `programs` claims two contradicting things, and is an error of the pattern list.
- `steps` in place of `pattern` writes a chain of patterns a run passes in order ("Chains", below).
- `imports = ["BOOL"]` (optional) lists K modules the pattern's text names beside the main module. A pattern is a question about the specification's runs and no sentence of it, so which operations it may name is its own: the main module imports what its own sentences need, and a specification none of whose rules has a condition does not import `BOOL`, where `requires A andBool B` then does not parse. A pattern with `imports` is parsed as the content of a rule of a module that holds no sentence and imports the main module, the modules the main module imports and those listed; the module exists for the parse alone, and the specification, its digests and every other pattern's answers are as without it. The key enters a pattern's digest only through the target the text compiles to. An import that is no module of the definition is refused (`invalid-pattern`), and so is a pattern that names an operation of a module the main module does not import, directly or through a module it imports: the compiled definition the runs are of holds no such operation. A KRS patterns package's clauses carry their imports themselves.
- An unknown key, a value of the wrong type, a duplicate or empty id, an empty or duplicated `programs` or `imports` entry, `expect` beside `programs`, and a claimed program the manifest does not have are errors that name the key; the command then runs nothing and exits 2.

A pattern list is such a file, whatever its name: the one the command line names, or each list `[[patterns]] files` matches.

`testdata/flow/calc/PATTERNS.toml`, `testdata/flow/loop/PATTERNS.toml`, `testdata/flow/witness/PATTERNS.toml`, `testdata/flow/chain/PATTERNS.toml` and `testdata/flow/explain/PATTERNS.toml` are complete examples.

### The obligation and its witness

A pattern states "some program's run reaches a state that matches P": an existential over the corpus, of the shape of a mutant's "some program tells it apart".
A witness discharges it as a killer discharges a mutant: one program that hits it.
- **The witness rule.** Let w be the pattern's recorded witness (`[query]`, `--lock`). If w names a program of the corpus and w hits, the witness is w; otherwise it is the first program in `FLOW.toml`'s order that hits; otherwise there is none. So the witness is a function of the record and the corpus: adding a program moves no witness while w still hits, and deleting w re-opens the obligation, whose next witness is the first hitter in corpus order.
- **The status.** `hit` with a witness; `open` when every program of the corpus answered a final `no` (no program's run reaches such a state); `undecided` otherwise (no hit, and some program's answer is `unknown`, an `error` or `invalid-pattern`). An open or undecided obligation is no finding: the query states it, and you decide whether to write the program that hits it, or to state `expect = "no"`.
- **What is asked.** The pattern's claims first, then the obligation's walk: w first, then the other programs in corpus order, until the first hit, reusing every answer a claim gave rather than asking a pair twice. An obligation with no hit asks every program. `--full` asks every pair and lists each obligation's `hitters`, every program that hit in corpus order; the witness, the status and the lock are the same as without it.
- **`witness_change`** says why the witness is not the recorded one, as `killer_change` does for a killer: null when it is, `no-record`, `not-in-corpus`, `clock-stopped` (the clock stopped w's search, so whether it still hits is not decided on this host; the lock keeps it, "The `[query]` section"), `no-longer-hits` (w was asked, live or cached, and did not hit) or `not-run` (the pattern is invalid, so w's search never ran).

### Answers

The command prints one document, `{schema: "kink-flow-query", k_rust_revision, profile, z3?, kink_build, kink, spec, stop?, observe?, programs, patterns, rows, obligations, full, counts, refuted_claims, mismatches, pattern_cache, explanations, baseline_runs, data, lock?}`.
`programs` are the `coverage` rows (the result cache is brought up to date first),
`data` is the baseline's full critical-pair check under the premises, as in the run document (fz26 KINK-BASELINE-FINDINGS). Version 6 (KINK-FINDING-NAMES) names its findings by kind, sentences and digest, where version 5 named them by generated-K positions. `data` was added to version 1 without a new version, since it is additive and no command reads a `query` document back. Version 2 adds the refusal of a corpus with `[stop]` (stage `stop`, reason `unsupported-verb`, "Where a run ends"). Version 3 answers `no` under the Z3 profile where the search received no undecided solver answer, with a `cause` naming that count, and names the count in the `cause` of an `unknown` it withholds a `no` for (below). Version 4 adds `z3` under the Z3 profile, the Z3 build the answers were decided on, as the run document names it: whether the search's solver queries are decided within their units is a function of the build that counts them, so a `hit`, a `no` and an `unknown` are too; the portable document has no such member. Version 5 answers a corpus with `[stop]` through each program's stopped run ("A corpus with `[stop]`", below) and admits one with `[observe]`, which it ignores ("What a run observes"): the refusals at stages `stop` and `observe` are gone, the document carries `stop` as `check`, `coverage` and `run` do and `observe` (`{declaration, ignored}`, the declaration and why the query ignores it) when the manifest has them, a refused one's too, and each row names its route (`route`: `search` or `stopped-run`). A refused specification prints the document without `data` (the member is absent, not null; `spec.outcome` is `refused` and `programs`, `patterns` and `rows` are empty), and a pattern list that does not decode prints only `{schema, version, k_rust_revision, profile, z3?, pattern_list}`.
`patterns` one entry per selected pattern `{id, note, pattern, outcome: valid | invalid-pattern, detail, digest, kore, asked: claimed | corpus, expect, source}` (`kore` is the compiled target; `asked` says whether the pattern has `programs`; `source` says where it is written, `{file}` or `{krs, item, file, line}`, and is in no key); a chain's entry also carries `steps`, `[{pattern, unless, kore, unless_kore}]`, each step's text and its `unless`'s with their compiled targets, and has `pattern` and `kore` null and `digest` the chain's,
`rows` one row per (pattern, program asked) `{pattern, program, claimed, route, answer, cause, witness, cached, wall_ms, claim, clock_stopped, explain}` (`clock_stopped`: `search` where the clock stopped the search the answer rests on, `baseline` where a completed exploration's `no` failed only for the baseline run the clock stopped, or where a chain's `unknown` rests on its work budget and the clock stopped a baseline run of the command, whose polls would give another bound, else null),
`obligations` one per selected pattern `{id, status, witness, recorded_witness, witness_change, hitters, unanswered, expect, expectation, clock_stopped, explain}` ("The obligation and its witness"; `hitters` null without `--full`; `unanswered` the programs whose answer is neither a hit nor a final `no`; `clock_stopped` the stopped runs the obligation's value rests on, `{program, run}`),
and, with `--lock`, `lock` as for the other sections ("The corpus record").

| `answer` | Meaning | What to do |
| --- | --- | --- |
| `hit` | A run reaches a configuration that matches the pattern; `witness` shows it. | Nothing: the claim holds. |
| `no` | No run reaches one: the whole state space of the program was explored, within the budget, on a definition where nothing is left to the implementation, and the solver left no query of the search undecided. Under Z3 `cause` names that count (`0 undecided solver answers`); without Z3 it is null. | The program does not do what you meant: change the program, or the pattern. |
| `unknown` | No definitive answer; `cause` says why (below). | Read the cause; usually make the program terminate within the budget, or accept that the definition leaves the question open. |
| `invalid-pattern` | The pattern does not parse, sort or compile; `cause` is k-rust's message. A position in it, `pattern:LINE:COLUMN`, is a line and column of the pattern's own text with its surrounding whitespace removed, not of the pattern list's file. A pattern that does not parse and writes a cell tag (`<IF>`, `</IF>`) that is no cell of the configuration also names it: `the pattern names <IF>, which is no cell of the configuration; the configuration declares: <k>, ...` (k-rust scans a cell's tags as one terminal, so its own message names an unexpected character sequence). It never runs. | Fix the pattern. |
| `error` | The program is not admitted, or k-rust refused the search; `cause` says which. | Fix the program, or report it. |

`claim` is null for a program the corpus form asked; for a claimed program it is the claim's determination: `holds` (`hit`), `does-not-hold` (`no`) or `inconclusive` (anything else).
**A refuted claim** (also listed in `refuted_claims`) means the program, run exactly as kink runs it, never reaches the situation you said it tests: the purpose you gave the test is not what it does.
An `inconclusive` claim neither holds nor fails.

The witness of a hit is `{depth, state, bindings, rules, rendering, note, readings?}`, printed for you to check:
the number of rewrite steps to the matching configuration, the configuration itself, the values of the variables you wrote, and `rules`, the rewrite steps of one run from the initial configuration to it, each named by its label, else by the file and line of the rule written for it, else by its compiled id.
`state` is `{cells: [{path, named, value}]}`, the configuration's cells in pre-order, `path` the labels from the top cell to the cell (`["<generatedTop>", "<T>", "<mem>"]`).
A cell your pattern names (one it gives a content of its own: `<k> done </k>`, `<mem> 7 |-> V </mem>`, `<regs> R </regs>`; not a cell left out, nor one written as `<c> _ </c>`) is printed in full as K text, the printer kill evidence uses ("Printing"), so the part of the state the pattern is about is never cut away.
Every other cell is shortened by its structure: a list of more than 8 elements is `{collection: "list", length, last}`, its last 8 elements; a map or a set of more than 8 is `{collection, length, first}`, its first 8 entries in printed order (a map's entry `{key, value}`); each element, and any other content, is cut at 200 characters.
A printed value is `{text, rendering, truncated}`, `rendering` `kore` with a `note` where the K printer refused the term.
`bindings` is `[{variable, value}]`, each variable by the name you wrote (`N` for `N:Int`), its value printed in full, or shortened as above when it is a long collection; the variables k-rust generates to complete cells are left out, and so is every variable spelled as k-rust spells a generated one, `_Gen<n>` or `_DotVar<n>`, so a variable of your own with such a name is not shown: the witness is for display only, and no answer reads it.
`readings`, where the hit took some, lists the decided readings of KCore's registry it rests on, by id (`kk:t439-kompiled-start#initializer-value`, as kill evidence cites them), sorted, each once: those the program's start took and those the matching configuration's path and match took (on the stopped route the reached configuration's, on a chain the completion's path's). The hit is a claim that the run reaches such a configuration, and it holds under those readings; it is absent where the hit took none. Not listed: the readings of the check that a searched configuration is defined, which answers only under decided readings but names none.
`rendering` is `k`. The printing is a function of the state and the pattern: the cache record keeps the witness's facts (the whole state and bindings as KORE text), and the document prints them when it is written, so a cached hit is printed as a live one is.
Under `krs kink`, values are printed by the same printer `krs run` prints configurations with, and each cell entry also names its cell by Rust path, `krs_cell`.

**Why a no can be unknown.** A `no` is a claim about every run, so it needs more than a `hit`:
- the exploration completed: no path stopped at `budget.max_depth` (`a path reached max_depth = N`), the search finished within `budget.time_ms`, k-rust decided every step and every match (an undecided step, an undecided match, a state stopped for lack of native stack each make it incomplete), and the search left no hook application unevaluated (`unsupported-hook`: its `unsupportedHooks` and `allowanceRefusals` lists are empty; KINK-R4, below, since where such a hook is undefined the step to its state has no successor, and where it is defined its value can let a rule apply, neither of which k-rust computed; this does not rely on the baseline run below meeting the same hook);
- the program's baseline run (its `coverage` row) is `comparable`: complete, with no stack stop and nothing else that makes a run no evidence (a contradicted claim, an allowance refusal, ...);
- the definition leaves nothing to the implementation: no rule depends on a hook whose value the definition leaves open and k-rust chooses (`implementation-chosen-hook`, decision 1's census: an evaluated hook no text documents, none today; `String2Bytes` and `Bytes2String` until kink-native `definition-exclusion/v11`, whose map KCore's registry now decides; since rtb2 RTB2-1 a crypto hook such as `KRYPTO.keccak256` is judged by the search's `implementationChosenValues` below; an open hook k-rust cannot evaluate, such as `#getc` or `randInt`, is judged by the baseline run's `unsupportedHooks` instead, which the comparable baseline below requires empty), and neither does the program's initial configuration; with such a value another implementation could reach the pattern, so the exploration of k-rust's choice says nothing about it;
- on a definition whose short-circuit analysis flags a rule, and wherever the program's initial configuration applies a function or operator whose value depends on whether a short-circuit operator skips an undefined operand, the search read no operand a short-circuiting backend may skip that counts (`short-circuit-reading`: its `shortCircuitReadings` list holds no such entry, judged as a run's list is; CF-03, answer schema v6, before which no `no` was given on such a definition): an empty list means every evaluation the search used, the normalization of the initial configuration included, has the same value under the skipping reading, so it explores that reading's configurations too, while an entry that counts is a place where a skipping backend may reach another one; the cause names the step;
- the search read no value the definition leaves open (`implementation-chosen-value`: its `implementationChosenValues` list is empty; kink27 R3-CENSUS-RUNLEVEL): k-rust's own classes, such as the order of `keys_list` or a `choice`, are judged per run rather than by the census, and a search lists every class value it took, the matching of the pattern included, so with one on the list another model of that value may reach the pattern;
- the search received no undecided solver answer (below, "Undecided solver answers"): the cause of an `unknown` withheld for this names the count, and under Z3 the cause of a `no` names the count that licensed it;
- the definition has data under `[spec] assume_joined` (the `data` member's `has_data`, as `run` and `coverage` require of an end): its full critical-pair check has no finding the names leave unnamed (`baseline-findings`, fz26 KINK-BASELINE-FINDINGS), and the check read the whole definition (no stop for lack of native stack, no skipped candidate pair, every executable equation read and every root pair classified; KINK-R4, before which only a finding refused a `no`): matching is syntactic, while a pair that does not join, or one the check did not read, can identify a reached configuration with an instance of the pattern in every model.

**Undecided solver answers.**
Under the Z3 profile the search asks the solver about rule conditions and their remainders, equation side conditions, definedness obligations, a state's feasibility and the match of the pattern against each state.
Every one of those queries goes through the counting solver k-rust's facade gives the operation, and kink reads the operation's count of undecided answers (k-rust's `stop::with_operation_record`, `unknown_answers`) around the search itself, not the baseline run's `smt_unknowns`.
An undecided answer is a query Z3 did not decide within `budget.smt_resource_limit` and its retries, or by its incompleteness; a decided answer (`sat`, `unsat`, a validity verdict, a model) and a failure (a query that does not translate, a script Z3 rejects, an internal error of Z3) are facts about the query, and a stop (a cancellation, a failed prelude) ends the search or leaves a state incomplete, so none of them is counted.
With the count zero, every decision of a completed search rests on decided answers or on failures.
A failure carries no information about the query, and every place a search takes a solver answer reads it so: only a decided `unsat` or refutation refutes a condition, a match or a state, and a failure leaves it undecided or open.
Without Z3 every query that needs a solver fails, always with one kind of failure (no solver), while under Z3 a query can also fail as untranslatable, as a rejected script or as an internal error of Z3; the `no` rests on k-rust reading each of those as no refutation too, which `kink/trust.md` checks site by site.
Such a `no` rests on nothing the portable profile's does not, besides Z3's decided answers and that reading of the failures only Z3 gives.
With a nonzero count the answer is `unknown`, with the count in its `cause`: the `no` would also rest on every place k-rust takes an undecided answer reading it as no information about what is reachable, which no run of the portable profile exercises, since its solver never answers `unknown`.
The count is the search's own: the program's baseline run is a separate operation.
The solver's caches hold decided answers only, so a cached answer is never undecided, and k-rust's memos of condition verdicts are cleared when the work that opened them ends, inside the search, so a verdict served that rested on an undecided answer was counted when the same search first decided it.
`kink/trust.md` ("Stack dependence", the solver paragraph) states the argument with the k-rust sites it reads.

A `hit` needs none of these. It is a run k-rust found to a configuration that exists, and k-rust's choice of an open value is one model of the definition. A hit is found even in a program that never ends, or that the budget stops: the search stops at the first match.
That choice includes the short-circuit reading. K leaves it open: `domains.md` says `andBool` and `orBool` "may be short-circuited in concrete backends", and that `#if` "does not short-circuit on symbolic backends". k-rust reads them strictly: a condition with an undefined operand is undefined, so its rule does not apply. That is one reading K allows, so a reading on the search's list that counts (`short-circuit-reading`) makes a `no` unknown but leaves a `hit` standing.
The consequence: a hit may be on a configuration that only the strict reading reaches. For example, an `owise` rule fires because another rule's condition was undefined, and a short-circuiting backend might not reach that configuration. The census (`implementation-chosen-hook`) is treated the same way: a hit stands, a `no` does not.
Two conditions make every answer unknown: the definition's load counted a stop for lack of native stack (`load-stack-stop`), or a rule or equation has a condition equating two terms (`equals-condition`, a gap of k-rust's own answers).
A match is a hit only when it is decided, and the search stops at its first match, so otherwise the answer is unknown. A match is not decided when any of these holds:
- it holds only under a condition k-rust did not decide;
- its path emitted a backend diagnostic;
- its configuration's term is not shown defined (`undefined-state`);
- the search left a hook application unevaluated (`unsupported-hook`, KINK-R4): the search response's `unsupportedHooks` (a hook k-rust does not evaluate) or `allowanceRefusals` (a `Bytes` result its memory allowance refused) list is not empty. Such an application stays in the configuration as written, and `ground_defined` counts an irreducible application of a `value-production` symbol as a value from its declaration alone, hooked or not; where the hook is undefined at its arguments, the configuration denotes nothing and the step to it has no successor, which k-rust did not compute. The lists are the search's as a whole, so an entry on another branch also makes the answer unknown.

The `undefined-state` case is a configuration holding an application of a function the definition does not declare `total` that no equation reduced, such as `f(3)` for a function with an equation for `f(0)` only. Wherever that application is undefined, such a configuration denotes nothing: there is no run to it, although k-rust's search lists it; its match states the undecided `\ceil(f(3))` as a condition (k-rust `docs/compatibility.md`, "Search results"), so it is not a decided match, and kink also checks the configuration itself. kink therefore requires the matched configuration, and with it every binding, to be shown defined by k-rust's one existence predicate, `BackendDefinition::ground_defined` (since fz26 KRUST-ANYWHERE-HEAD; it was the stored `ceil_free` attribute, every configuration of which it still accepts): the configuration is ground and k-rust's definedness walk owes nothing. Every application must be of a constructor, of a function declared total, of a `value-production` symbol (a production with `anywhere` rules, such as SIMPLE's `_[_]`) that no equation of its head can reach, which that declaration makes a value of its sort (a ceil lemma decides its application first), or of a partial function whose `\ceil` k-rust shows `\top`. k-rust shows it in two ways: by an unconditional ceil equation of the definition whose condition simplifies to `\top`; or, since k-rust 68e362935 and fdb3ac1a5 (re-read at kink27 R1-TRUST), from its source-checked observation catalog, for a compiler sort projection `project:S(E[v])` of a term on its exact image and for a field `f(p)` of a sort with one constructor `c` whose one equation `f(c(X1, ..., Xn)) = Xi` covers every element (kink-native `tests/data.rs` pins both and records why each holds). A hooked map lookup or list access k-rust leaves unevaluated owes its key membership or length bound, which `ground_defined` never discharges. Every map or set must have keys k-rust shows apart. The configuration must also hold no term-level `\and`, at its root or below: `\and(a, b)` denotes a configuration only where `a` and `b` are equal, and nothing where they differ, which kink does not decide (k-rust's `ceil_free` counts a conjunction defined only when its two sides are one defined term) (no K rule writes one on a right-hand side, so this refuses no configuration known to be reached). A configuration whose definedness kink cannot read (it does not verify or internalize on the searched definition, k-rust provides no stack for it, or k-rust panics) is not a hit either: the answer is `unknown`.
A hooked partial operation that k-rust evaluates is not such a case. k-rust evaluates `7 /Int 0`, or a lookup of a key a map does not hold, to bottom, so the step to it is undefined and has no successor: the configuration is never reached, and the answer is a correct `no`.
Constructors, functions declared total (a `total` helper with no equation for its argument included), lists, and maps or sets over domain values such as IMP's `<state>` and IMP++'s `<store>` pass. So does SIMPLE's stored `a[4]`, which neither `anywhere` rule of `_[_]` matches. A configuration holding a partial function's unevaluated call does not, unless k-rust shows that call defined in one of the two ways above, nor does an application an `anywhere` rule of its head still matches, nor a map whose keys k-rust cannot show apart. Then the claim is `unconfirmed`, never confirmed; usually the program calls a function outside the cases its equations cover.

### Explanations

A refuted claim says that the program never reaches a configuration matching the pattern, not which part of the pattern it never reaches together with the rest.
A pattern written for a program is usually off by a step or a term, not by a situation, so the query explains each failed answer by the parts of its pattern.
It asks the patterns that leave one part out, one at a time, and lists each part whose removal gives a match, with the value the part left out has where it matches.

**The parts** are read on the compiled pattern, the constraints the matcher applies, not on its text:
- each cell the pattern names, as a witness lists cells: one written with a content of its own, `<requests> ListItem(request(C, _)) _ </requests>` or `<bus> L </bus>`, but not one left out or written `...`, and not one written only around other cells, whose inner cells are the parts. A cell of multiplicity `*` is held in a collection, so the cell holding the collection is the part;
- each conjunct of the `requires`: each operand of its top-level `andBool`s, left to right, numbered from 1. The sort test the compiler adds for a cast `X:Int` holds for every value of `X`, so it is no part and is not numbered.

**Leaving a part out.**
A cell is replaced by a fresh variable, as if the pattern did not write it, and every conjunct that names a variable only that cell binds goes with it (`dropped_conjuncts`): kept, such a variable would occur in the condition alone, which the matcher cannot decide.
A conjunct is dropped, and the others stay conjoined.
Either way the result matches every configuration the pattern matches, so where it hits and the pattern does not, the configuration it hits satisfies everything but the part left out.
A result that constrains nothing (every cell's content a variable, no condition) matches every configuration: its part is `vacuous`, not asked, and never a lead.

**A chain** is explained step by step.
Its longest reached prefix comes first: steps 1 to k asked as a chain (one step as a single pattern), for k = 1, 2, ... until one is refuted, reported as `prefix`.
Then each part of step k + 1 is left out, and so is its `unless`, each asked as the prefix followed by that step without the part.
A variable an earlier step binds is carried into the step, so no conjunct naming it goes with a cell, and the steps after k + 1 are not asked, so no variable they share is broken.

**When.**
- A refuted claim (a claimed program's final `no`) is explained on its program, in its row's `explain`.
- An open obligation (every program a final `no`) is explained over the corpus, in the obligation's `explain`: each part's pattern is asked in corpus order up to its first hit, the obligation's own existential and order. An obligation whose pattern states `expect = "no"` meets its expectation and is not explained.
- An `unknown` already has its cause, and a hit, an undecided obligation and an invalid pattern are not failures of a pattern: their `explain` is null.

Explanations are on by default, since they run only where an answer failed and their answers are cached; `--no-explain` turns them off.
They change no answer, row, count, obligation, exit status, `[query]` row, key or record of the pattern: they are computed after its answers and enter only `explain`, `explanations` and the derived patterns' own records.

**The answer.**
`explain` is `{form, parts, leads}`, `form` `pattern` or `chain`; a chain's also has `prefix`, `{steps, of, program, depth, cached, undecided}` (the longest reached prefix, the program that reaches it first and the depth of its last step; `undecided` is `{step, answer, program, cause}` where a prefix's answer is neither a hit nor a final `no`, which leaves the next step unknown and no part asked), and `step`, the number of the step whose parts are listed.
Each part is `{part, kind, cell, conjunct, dropped_conjuncts, digest, outcome, cause, program, cached, witness}`:
`part` its label (`cell <requests>`, `requires conjunct 1: C:Int <=Int size ( L:List )`, `step 3's unless`, a chain's parts prefixed with their step), `kind` `cell`, `conjunct` or `unless`, `cell` the cell's label, `conjunct` the conjunct printed, `dropped_conjuncts` the labels of the conjuncts that go with a cell, and `digest` the derived pattern's digest.
`outcome` is `hit` (the first program that hits, in `program`), `no` (every program a final `no`), `unknown`, `error` or `invalid-pattern` (with the first such program and its `cause`), or `vacuous`.
A part that is `unknown` is no lead: its `cause` says why.
`witness`, on a hit, is the part's value where the derived pattern matches, `{depth, state, bindings, rendering}`: for a cell, `state.cells` holds that cell's entry, printed in full as a witness prints a cell its pattern names; for a conjunct, `bindings` holds the values of its variables.
Under `krs kink`, a cell's part also names its cell by Rust path, `krs_cell`, as a witness's cell entry does.
`leads` lists the parts that hit.
`explanations` is `{enabled, asked, from_cache, records_written}`: the (derived pattern, program) pairs this command asked, how many the cache answered and the records written.

For example, a claim of

```toml
pattern = "<k> writeByte(_:Int, _:Int) ~> pushLow(_:Int, _:Int) ... </k> <requests> ListItem(request(C:Int, _:Int)) _:List </requests> <bus> L:List </bus> requires C <=Int size(L)"
```

on a program that files its request only after the byte is written leads with `cell <requests>`, whose witness shows `<requests>` holding `.List` where the rest matches, and `cell <k>`, `cell <bus>` and `requires conjunct 1` answer `no`.
A claim of `<bus> L:List ListItem(read(7, V:Int)) </bus> requires write(7, V) in L` on a program that reads 9 where it wrote 8 leads with `requires conjunct 1`, with V = 9 and L holding `write(7, 8)`; its `cell <bus>` takes the conjunct with it and is vacuous.
`testdata/flow/explain` holds both.

**How it is asked.**
Each derived pattern is a pattern: it is asked on the command's route, by the same matcher and judge, keyed by its own digest and the key every answer has, and its `hit` or `no` is cached as every answer is, so a second query reads it from the cache.
Within a command each (derived pattern, program) is asked once, so a part shared by a claim's explanation and its obligation's is asked once.
`--verify` asks every derived pattern live too, and a record that differs is a mismatch naming the part (`explain`), exit 1, as for every record a query without `--verify` would use.

**What it costs.**
A refuted claim's explanation of a pattern of C cells and R conjuncts asks at most C + R answers, one per part (a vacuous part none).
An open obligation's asks each part over the corpus up to its first hit: at most (C + R) × N answers for N programs.
A chain of n steps adds at most n − 1 answers for its prefix on one program (n − 1 per program over the corpus), and its step's parts at most C + R + 1, its `unless` included, per program.
Each answer is a search or a run of the program, as the pattern's own is, and a cached one costs none.

### A corpus with `[stop]`

A stop is part of a case's meaning ("Where a run ends"): each path of the case ends at its last stop event, or where the definition's own run ends, whichever comes first.
A state past a path's last stop event is no state of the case, so a match there is no answer, and an exploration that reached every end of the truncated system is complete, also for a program whose untruncated run never ends.
So on a corpus with `[stop]` (route `stopped-run`) each (pattern, program) is the program's run as `run` and `coverage` make it, one execute request of every path under the state set with the stop's rules, the program's count and the stop's condition, the manifest's `max_depth`, `baseline_max_work`, `baseline_max_polls` and `time_ms` (the bounds of the program's baseline result run, which it is), which also matches every state it reaches against the pattern (k-rust `match_states`, with proof agreement: a state is refuted only where both evaluation modes refute it, since a refutation in execution mode alone may rest on a value the definition leaves open that nothing records; for a pattern that evaluates nothing this costs a second match and changes no verdict): the initial configuration, every state a path stepped or a bound stopped, a terminal rule's successor, and a cut-point leaf's state, but not the successor a cut-point rule proposes.
A corpus without `[stop]` keeps the search (route `search`), its keys and its answers; a chain is answered by a run on either corpus ("Chains").

- `hit`: the run reached a state that matches, decided, shown to exist, holding no term-level `\and`, on a path whose diagnostics up to it carry nothing but values the definition leaves open (k-rust's choice is one model, and the claim is existential), and the run left no hook application unevaluated.
- `no`: the matcher refuted every state the run reached, and the run explored the truncated system to its ends: every leaf is stuck, undefined or a stop leaf (no bound, no clock, no `stop-undecided` leaf) and carries no diagnostic of its path (a rule whose condition was left unsimplified, failed to simplify or exhausted the simplification budget may have been left unapplied there), no stop was passed, nothing excludes the run (the exclusions a baseline run is judged by, the initial configuration's included), neither the run nor the matcher stopped for lack of native stack, and the run, its leaves' feasibility questions and its matcher received no undecided solver answer (under Z3 the `cause` says so). The premises the search route also needs still hold: data, and a `comparable` baseline run, which is the same request without the matching.
- `unknown` otherwise, with the first missing premise in `cause`, its name in parentheses: `passed-stop` (a step of a stop rule that had another successor, where the run goes on through every successor, so on that branch its states need not be states of the truncated system: neither a match there nor its lack is an answer), `stop-condition` (a condition that refused makes the stop undefined on the run, and one left undecided ends its path at no end of the truncated system, which loses a `no` but not a hit reached on any path), `clock`, `incomplete` (a `poll-bound` leaf names `[budget] baseline_max_polls` and its value), `diagnosed-leaf`, `undecided-match`, `undecided-answers` with the three counts, `execution-mode-refutation` (a refutation in execution mode alone, which proof agreement rules out), an exclusion's name, and the hit's own causes (`dirty-reach`, `term-conjunction`, `undecided-reading` (the reach would be a hit, but it rests on a reading of its path or match that no choice of KCore's registry takes), `unsupported-hook`).

A `hit` and a `no` also rest on the readings the program's start rests on, as a search's answers do: the run starts where the search starts, at the start the definition admits (kink-native `admitted_start`, which takes kk:t439-kompiled-start's `initializer-value` where the start writes `<generatedCounter>`), and where one of those readings is one no choice of KCore's registry takes, either answer is `unknown`, its cause naming the reading; a start admission refuses is `error`, as on the search route. A chain's run ("Chains") rests its answers on them alike.

A hit's witness has the reached state's `depth` and `state` (printed as above), the `bindings` of a match of the pattern against that state without a condition (the kind of match the run reached it by), found by a search of depth 0 from it, which is bounded work and runs under no clock, so the bindings are a function of the state and the pattern; `{absent: reason}` where that search fails or gives no such match, which no array of bindings is (an empty array means you wrote no variable); and `rules` null: the run reports where it reached the state, not the steps of the path to it, and a search for a path could find another one, past a stop.
The run does not stop at its first match: a hit costs one truncated run, about the program's baseline run, which its stop and the budget bound.
The answer's key also holds the program's stop (`stop`, as its result key holds it) and the route's modality (`{route: "stopped-run", search_type: "all", result_modality: "state-set"}`), so an answer of one count is never read for another, and a key without a stop keeps its bytes.

### Chains

A chain asks whether some run of a program passes configurations that match several patterns, in order.

```toml
[[pattern]]
id = "doubled-unless-alarm"
steps = [
  { pattern = "<k> pick(P:Int) ... </k>" },
  { pattern = "<log> _:List ListItem(V:Int) </log> requires V ==Int P *Int 2", unless = "<alarm> true </alarm>" },
]
```

`steps` stands in place of `pattern`: a non-empty array of tables `{ pattern, unless? }`, one per step.
Each `pattern` and each `unless` is written as a single pattern is, `requires` included, and is compiled alone.
The first step has no `unless`, since no step comes before it.
A `steps` of one step without `unless` is that step's `pattern`: the same entry, digest, route, key and witness.
`id`, `programs`, `expect` and `note` mean what they mean for a single pattern.

**Meaning.**
A chain P1, [U2] P2, ..., [Un] Pn holds on a program when some path of the program's run has configurations s1, ..., sn, each at or after the one before it, and one assignment of the variables the steps share, such that:
- each si matches Pi, with Pi's `requires` true;
- for each i ≥ 2 that has an `unless` Ui, no configuration strictly between s(i-1) and si matches Ui, for any value of the variables only Ui names.

Steps are reflexive: one configuration may match consecutive steps, as `=>*` allows.
A cell a step does not name is unconstrained, not "unchanged" as on a claim's right side: steps share values only through the variables they name.
The configurations of a path are those the stopped route matches ("A corpus with `[stop]`"): the initial configuration, every configuration a path stepped or a bound stopped, and a terminal rule's successor.
A `=>` inside a step keeps its meaning in a pattern: the step denotes its left side.

**Variables.**
A variable named in one part only (a step, its body and `requires` together, or an `unless`) is local to it: bound and reported in a step's body, existential in a step's `requires` alone and in an `unless`.
A variable named in two or more parts is shared, and one value of it is carried from the part that binds it to every later part: it is bound by the body of the first step that names it, and every other part that names it comes after that body (that step's `requires`, a later step, or the `unless` of a later step).
Each occurrence of a shared variable has one sort, and a shared variable is neither a set variable nor a variable written for several cells.
A violation is `invalid-pattern`, naming each variable and the parts.

**How it runs.**
A chain is answered by the program's run on either corpus (route `chain-run`): with the corpus's stop where it has `[stop]`, and with none otherwise, so every path ends where the definition's run ends.
The run is the stopped route's request, under the manifest's `max_depth`, `baseline_max_work` and `time_ms` and the chain run's work budget (below), with proof agreement on every part.
It matches the first step at every configuration it reaches, and each later step with the values earlier steps bound substituted for the variables it shares, so a step's `requires` may name them.
Per path it keeps the partial occurrences later steps can still complete, each by the step it awaits and the values later parts need.
A single pattern keeps the search on a corpus without `[stop]`.

**Answers.**
- `hit`: some path completes the chain, each step's configuration decided, shown to exist and holding no term-level `\and`, the path's diagnostics up to the last step's configuration carrying nothing but values the definition leaves open, and the run left no hook application unevaluated. An `unless` needs no configuration shown to exist: a configuration that denotes none lies on no path.
- `no`: the stopped route's premises of a `no`, with the chain's matcher in the pattern's place (no step's or `unless`'s match left undecided, no path beyond the cap below, no stop for lack of native stack and no undecided solver answer of the matcher), and the premises every route shares: data and a `comparable` baseline run.
- `unknown` otherwise, with the first missing premise in `cause`. Beside the stopped route's causes a chain has `undecided-match` with `undecided-step at step N` (a step's match at some configuration was undecided, so the partial occurrence was not extended by it) or `undecided-unless at step N` (an `unless`'s match at a configuration between two steps was undecided, so the partial occurrence was dropped, and it never makes a hit), each with k-rust's reason and count; and `chain-partial-cap` (some path kept more partial occurrences than the cap). The cause of an undecided part whose `requires` names a variable that neither its cell patterns nor an earlier step binds says how to bind it.

A chain is one obligation of the corpus, with one `[query]` row whose witness is a program that hits it: the witness rule, `programs`, `expect = "no"`, `--full` and `--locked` treat it as they treat a single pattern ("The obligation and its witness").

**The witness** of a hit is `{depth, state, bindings, rules, rendering, note, steps, readings?}`, `readings` as for a single pattern: the start's and those the completion's path took (a chain's match takes none).
`depth` and `state` are the last step's, printed with the cells that step names in full.
`bindings` holds every variable of the steps you wrote, once each.
`rules` is null: the run reports the configurations of the completion, not the rewrite steps between them.
`steps` holds each step's `{step, depth, state, bindings, rendering}`, its state printed with the cells that step names in full, and its bindings those of its own variables (a variable an earlier step bound is that step's).
The witness is the first completion the run finds in its depth-first order, and on its path the one whose last configuration comes first: a function of the definition, the program and the budget.

**What it costs.**
At each configuration the run makes one match of the first step, one per partial occurrence its path keeps, and one per `unless` such an occurrence awaits, each twice under proof agreement.
A path keeps at most 256 partial occurrences, a constant of kink that the answer's key names; beyond it the largest are evicted, an evicted occurrence never makes a hit, and a `no` becomes `unknown` (`chain-partial-cap`).
A chain whose steps share no variable keeps at most one partial occurrence per step.
The run merges two configurations only where their paths' partial occurrences agree, so it can explore more configurations than the program's run without the chain, and so more than the program's baseline run, which completed.
A chain run is therefore a run of the program other than its baseline, as a mutant's run is, and it has a mutant's work budget: at most `max(work_factor × P, P_max)` polls, `P` the polls of the program's baseline run and `P_max` the largest of the corpus's comparable programs (`budget.work_factor`), on every corpus. The query's document states that floor and over what it was taken (`poll_floor`, `poll_floor_over`: `corpus` for `query` itself; a `run` on a selection resolves its behavioral domains with its own floor, "A selection of programs").
A stop ends each path at its last stop event, but bounds neither a path that meets no stop event before `max_depth` nor the number of paths, so with `[stop]` too the budget is the run's counted bound of its total work when `baseline_max_work` is absent.
`baseline_max_work` still bounds the run where it is set, and the run ends at whichever bound it reaches first; both are counted.
A run a bound cut is `unknown` for the work bound (`incomplete`: a `poll-bound` leaf, whose cause names the bound and `[budget] work_factor`, as `the chain run used more than 5 × the program's baseline's 1234 polls (6170), its work budget ([budget] work_factor)`; or a `work-bound` one, naming `baseline_max_work`), not for the chain; a hit found before the cut stands.
The bound of polls stops the run at the same poll on every host, so such an `unknown` is a function of the answer's key, which names the bound, and is cached; raising `work_factor` asks it again.
A program whose baseline is not comparable has no `P`, and its bound is `P_max`: a hit within it stands, and a `no` is withheld anyway for its baseline.
A corpus none of whose programs has a comparable baseline gives no bound, and its chains are `unknown` (`no-work-bound`) without a run: a run bounded by `time_ms` alone would answer what the host allows.
Where the clock stopped a baseline run of the command, a faster host could count its polls and give another bound, so an `unknown` the budget decided has `clock_stopped` `baseline` and the lock keeps the obligation's recorded value.
The run does not stop at its first completion: a check costs about one run of the program, with its matches.

**The key** of a chain's answer is a single pattern's with `lowering` `kink-flow/chain-lowering/v1`, `pattern` the chain's digest (each part's compiled target and generated variables; not the text's layout, the id or the note), `modality` `{route: "chain-run", search_type: "all", result_modality: "state-set", partial_cap}`, `stop` the program's stop, null on a corpus without `[stop]`, and the budget's `max_polls`, the run's bound of polls.
A chain's key never equals a single pattern's, and its records are kept beside the single patterns', under the chain's digest.

### How it runs, and what it costs

Each pattern is compiled once, by k-rust's own compiler of search patterns (`kompile::compile_search_pattern`, the one `krun --pattern` uses), against the compiled definition the programs run on.
Each asked (pattern, program) is one k-rust `search_pattern_kore` from the program's initial configuration: search type all (every reachable configuration, the initial one included), state set (each distinct configuration of a depth once), at most one result, the manifest's `max_depth`, under a watchdog of `time_ms`.
k-rust's search has no work budget yet (a k-rust request, KINK-24, would make a bounded answer reproducible), so `time_ms` is what stops a program that does not end.
A check costs about one plain run of the program (release build, shared host at load 9-24; flow F-18 handoff): where the search explores every configuration it took 1.0-2.3 times the program's baseline run (`examples/imp` sum 6 ms against 3, primes 12 against 8, collatz 20 against 10; IMP++ primes 98 against 43, collatz 93 against 48, spawn 2.5-2.9 s against 2.5 s), and much less when the hit comes early (an interleaving of IMP++ spawn found at depth 39 in 0.32 s, against 2.5 s for the run).
The search keeps every configuration it reached with the trace of one run to it, which added at most 45 MiB to the process's peak (IMP++ primes 153 MiB against 109 MiB).
The admission of the specification (about 1 s per command on IMP) costs more than most checks, and a cached answer costs no search.

### The cache, `--verify` and trust

Only a `hit`, a `no` and a chain's `unknown` its work budget decided ("Chains") are cached, one record per (pattern, program), `patterns/<execution digest>/<pattern digest>/<program digest>.json` in the cache directory:
`{schema: "kink-flow-pattern", key, pattern_id, program_id, answer, witness, baseline_run_sha256, cause, record_sha256}`, a hit's `witness` its facts `{depth, state, bindings, rules, readings?}`, the state and each binding's variable and value as whole KORE text, `readings` the ids of the readings the hit rests on where it took some (`--verify` compares them as it compares the depth and the state), and `cause` an `unknown`'s, null otherwise.
The key is `{schema_version: "kink-flow/pattern-answer/v10", lowering: "kink-flow/pattern-lowering/v1", k_rust_revision, evaluation, kink, execution, program, pattern, budget, modality, stop?}`, `stop` on the stopped route only ("A corpus with `[stop]`"; a chain's key, "Chains"):
the execution digest (`{kind, digest}`, the result cache's: the loaded definition without positions, so a comment or layout edit keeps every answer), the program digest (its text, start sort and variables), the pattern digest (its compiled KORE target, not its id or its text's layout), the budget as the result key holds it, the search's modality, kink's build (any rebuild misses) and its semantics identity.
A record is used only when its key is exactly the current one and its `record_sha256` recomputes; a cached `no` also only while the program's current result is `comparable` with the baseline run digest the `no` was given against.
A used record is judged again with the current command's facts (the definition's exclusions on this command's load, the initial configuration's, the baseline class, the profile), so it never answers more than a live search would.
Editing the meaning of the specification, the program, a bound of the budget (not `time_ms`: a stored answer is a hit, the `no` of a complete exploration or a chain run its bound of polls cut, none of which the clock decided) or the pattern, or rebuilding kink, recomputes the answer; any other `unknown` is recomputed every time.

A cached answer stands without a search. It rests on the integrity of the cache directory (whoever can write it can forge an answer, as for every kink cache) and on the key naming every input; not on k-rust's determinism: a `hit` and a `no` are facts about the definition and the program, which a later search can fail to re-derive (an unknown) but cannot contradict.
A cached chain `unknown` claims nothing about the chain: it withholds an answer, and that a run under the same key withholds it too rests on k-rust's count of polls being a function of the request (k-rust `docs/compatibility.md`, "Poll budget"), which `--verify` re-derives.
`--verify` searches every selected (pattern, program) live, compares each with the stored record a command without `--verify` would use (the answer, and for a hit the witness's facts: its `depth` and whole `state`, and its `bindings`, `rules` and a chain's `steps` where both sides carry them: absent bindings and the null `rules` of the stopped and chain routes are not compared, and the printing never is), lists every difference in `mismatches` (`{pattern, program, record, cached, live}`, each witness as its facts, whole KORE text, since two witnesses can differ in a cell the printing shortens; the row's `verify` is `match` or `mismatch`), writes no pattern record, and exits 1 on a difference; it also updates the results with `--verify` (which writes a result record for a program that has none).
Each live answer is judged with the program's live baseline run, not with a stored result record that `--verify` found different, so the printed answers are those of this command's own runs; a stale result record shows as a mismatch of the results, and the command exits 1.
The cache is on in both profiles: under Z3 the search's solver queries are resource-bounded, and the key's budget names the units and the Z3 build.
It is off where tier 1 is (a solver the clock bounds, a Z3 build that cannot be named) and when the executable cannot be read (`pattern_cache.enabled` false, with the reason).

What every answer trusts, besides the cache:
- k-rust's search is sound and exact for "some reachable configuration matches" under the state set (re-pin M-2 found the same distinct states and hits by stepping on IMP and IMP++; `tests/all/query.rs` walks every fixture program's states one step at a time and requires the same answers);
- k-rust's parser and pattern compiler decide what a pattern denotes;
- the baseline's own claims (`total`, `preserves-definedness`, lemmas) are trusted, as for every baseline run. A contradiction k-rust detects does not end its path: since k-rust KINK-18/2 a path whose decisions rest on one goes on, and carries a `contradicted-claim` record on its states and matches (k-rust `docs/compatibility.md`, "A contradicted `total` attribute is named, not repaired"); a hit needs no diagnostic on the match or its path, so a witness whose path rests on a detected contradiction is `unknown`, and a record on the baseline run, on a leaf or (since re-pin adoption A-1) only on its `contradictedClaims` list (work that ended on no leaf, the load), makes the program not comparable, so no `no` is given there. A record only on a search's `contradictedClaims` list is not read yet (re-pin adoption A-2 reads it): it rests on the baseline's claims, which are trusted;
- k-rust's `unsupportedHooks` and `allowanceRefusals` lists of a search name every hook application it left unevaluated (a hit and a no each need both empty);
- the operation record of a search counts every undecided answer the solver gave it ("Undecided solver answers", above; a no needs the count zero), and Z3's decided answers are true of the definition's translation, whose `smt-hook` and `smt-lemma` claims are trusted as the baseline's other claims are;
- k-rust's `ground_defined` decides that a matched configuration's term is defined: its definedness walk, which skips a subterm whose stored `ceil_free` attribute holds (k-rust checks that shortcut against the walk without it on generated terms, and in debug builds at every subterm it skips) and discharges an irreducible `value-production` application through k-rust's instance-normality scan, a partial application through an unconditional ceil equation, and a sort projection on its exact image or a one-constructor field through its observation catalog; the definition's `total` and `value-production` declarations and its ceil lemmas are among the trusted claims above, and so is a lemma that states a product field's equation;
- a search does not count the stops for lack of native stack it dismisses while it only refines a result (k-rust `docs/compatibility.md`, "Execute"). k-rust states at every such site a search reaches that the kept result is sound (a definedness condition left unsimplified, a fold forgone), so such a stop can leave a step or a match undecided (an unknown) but cannot make a decided match or a completed exploration false: whether an answer is definitive can depend on the host's stack, its truth cannot. A `no` also requires the baseline run's own count to be zero.

**Answers never decide a mutation.** No answer enters a result record, an outcome record, the `[run]` or `[coverage]` section of a lock or a run document (the `[query]` section records each obligation, which no other command reads), and `run` does not read the pattern cache: a kill needs the final configurations to differ, and a pattern-only difference stays unknown by design.

Exit status ("Exit status"): 0 when every asked (pattern, program) got its answer, `hit` or `no`, and every `expect` is met (an `open` or `undecided` obligation is no finding);
1 when a claim is refuted, an `expect = "no"` is unmet, `--verify` found a difference, or `--locked` found that the query would change the `[query]` section (a witness whose program is gone, a status that moved);
3 when an answer is `unknown`, an `expect` is inconclusive, or under `--locked` the only differences rest on runs the clock stopped;
2 when an answer is `invalid-pattern` or `error`, the manifest, the pattern list, the lock, the specification or a program is refused, a record or the lock could not be written, or on a usage error (an `--only` id that names no pattern, an option given twice, `--locked` without `--lock`).

## Redundant programs: `kink-flow prune FLOW.toml (MUTATIONS [PATTERNS.toml] | [FLOW.toml]...) [--full] [--lock FILE] [--compile-workers N] [--progress] [--cache DIR] [--output json|text]`

`prune` reports which programs of the corpus are redundant.
It writes no lock and edits no file; it reads and fills the caches as `coverage`, `run` and `query` do, and stores no run report, so `report` and `fuzz --kill` keep reading the last `run`'s.
`--output text` prints a summary for a reader.

The report is of one flow.
A flow that names its corpus root (`[corpus] root`, "The corpus root") reads cases that other flows may read, each against the obligations of its own definition, and a case is removable from the root only when the cases kept discharge every flow's obligations.
The document of such a flow says so: `scope`, `{flow_only: true, corpus_root, detail}`, with the root as the manifest writes it, and `--output text` prints the detail as a `note:` line after its first line: the report holds for this flow alone, and a case redundant here may be the only discharger of another flow's obligation.
The document of a flow whose cases are in its own directory has no `scope`.
A report of several flows on one root is the prune of the flows a command line names ("Several flows").

### The obligations

A corpus discharges existential obligations, each of the shape "some program does X":

| Family | An obligation | Its dischargers | Its unknown cells |
| --- | --- | --- | --- |
| `mutations` | each mutation a program can kill (`killed`, `survived`, `timeout`, `unknown`) | every program whose cell of the kill matrix is a proved difference (`killed_by` of `run --full`) | the programs whose executed entry is neither `agree` nor `distinguish` (the kill matrix's `undecided`) |
| `patterns` | each pattern, with or without `programs` ("The obligation and its witness") | every program whose answer is a hit (`hitters` of `query --full`) | `unanswered`: neither a hit nor a final `no` |
| `rules`, `requirements`, `syntax`, `rule_windows`, `syntax_paths` | each item the family counts, but a unique-cause requirement | when covered, the programs its covering list names (`fired_by`, `covered_by`, `reached_by`) | a requirement's `undecided_by`; a field value's binder's `truncated_by` |
| `requirements`, unique-cause level (`[coverage] mcdc`) | each unique-cause requirement | a pair of programs together ("Pair obligations" below) | the programs whose record left a combination out (`truncated_by`) or holds a combination with an undecided outcome or truth |
| `flips` | each flip kink's verdict makes one (`distinguished`, `undistinguished`, `unreached`, `unknown`) | its `killer` | its `causes` and `timed_out` programs |
| `waiver_arguments` | each waived item whose invariant evidence `holds` | the programs whose run read a step of the item's rules (`stepped_by`) | none |

Each item of the coverage families but a unique-cause requirement is covered by one program's own run or record: a rule's firing, an outcome class of a condition or of an operand, a production or field value a fired instance touched, a window one path took as consecutive steps, a syntax path one fired instance touched, a flip's killer, a waived item's stepped rule.
An unknown cell never discharges.
An obligation no program of any corpus can discharge (an `equivalent`, `unkillable`, `not-admitted` or `invalid-mutation` mutation, a refused or equivalent flip, an out-of-scope rule) is none.
A flip's kill search stops at its first killer, so its killer is its only decided discharger.

### Kill obligations under each projection

In a flow that declares `[[projection]]` ("Projections"), a kill obligation is a pair of a mutation and a projection `[run] projections` lists: "some program of the projection's domain kills the mutation under it" ("Kills under each projection").
Every entry and reason that names such an obligation has `projection` beside `family` and `id` (the mutation's id), and `--output text` names it `mutations ID under NAME`.
The row's own status, the search over the union of the projections' observations, is no obligation there: a kill under a projection is a difference of what the run's slots compare, so a kill only the union gives is one no listed projection observes.

Under a projection, a program's cell is a decided discharge where `run`'s verdict of it under that projection is `killed` (the projection's `killer` included), unknown where it is `unknown`, and a decided non-discharge where it is `agree`.
A program outside the projection's domain has no cell under it: it is neither a discharger nor unknown, and an undecided baseline of it keeps it for no obligation under that projection.
A comparable program whose membership of the projection's domain is undecided ("Projections") has an unknown cell under it, which no ask decides.
A projection judged as the run's own with no `domain` takes the row's status, so its cells are the row's own; a projection `run` does not judge (`undecided`, `kind-not-judged`) leaves every comparable program of its domain unknown, so it keeps every program for which it has no decided discharger.
The rules below then read each pair as one obligation: a program is removable only when every kill it gives under every listed projection is given by another kept program of that projection's domain, so the only killer of a mutation under one projection is kept whoever kills it under another.

A mutation's `expect = "survive"` is a claim on the row's own status: a killed row is then no obligation under any projection, and every killer of the row's search refutes it, since survival under the union is survival under every projection.
A table `expect = { NAME = "survive" }` of a mutation killed under NAME makes that pair no obligation, and each program that kills it there refutes it (`refutes` naming the projection).
In a flow that declares no projection, `expect = { default = "survive" }` is read as `expect = "survive"`: its `default` is the row.

### Grammar mutations

`run` judges a grammar mutation in its search, first-kill or `--full`, in a flow with or without projections ("Grammar edits").
The search parses every case again under the mutant's grammar before it runs anything, so its row states each case's verdict (`grammar`), and `prune` reads that row whole and asks none of its cells: a case whose reparse kills discharges, as does the row's killer, and a case whose reparse is undecided, or which is left to a campaign call that did not run every case (any status but `survived`), is unknown.
A full row (`prune --full`) holds every case's cell: each case of its `killed_by` discharges, and a case left to a run is decided by its executed entry (`agree` or `distinguish`), unknown where none decides it.
Under a projection, the cases of its domain are read so, a case left to a run by the verdict `run` gave its run under the projection (the executed entries of the row and of its `projection_search`), and the projection's killer discharges; a case of its domain with no verdict under it is unknown unless the projection survived, and a projection judged as the run's own with no `domain` reads the row's own cells.

The report is computed, never read from a stored document, since a stored document can be stale: `prune` runs `coverage` (tier 2, the flips where the front end derives them, each flip's killer read from `--lock`'s `[coverage]` section), then `run`'s first-kill search of the mutation list and `query`'s walk of each pattern to its first hit, and asks each further cell of their rows only where a decision needs it ("Lazy cells" below); with `--full` it runs `run --full` and `query --full` instead.
Each runs in process, through its own command's code and caches, so the report is a function of the definition, the corpus and the counted budgets, as their verdicts are; the document's `mode` is `lazy` or `full`.
A family whose input is absent is skipped, and `families` says so (`run: false`, `reason`): `no-mutation-list` where a front end's layout has none, `no-patterns` where no pattern list is named and the manifest declares none, `not-computed` for a coverage family the document does not compute (a depth-dependent family at depth 1, the flips without a front end that derives them).

Each `families` entry of `mutations` and `patterns` names the list it read (`list`: `{path, corpus_own}`, `path` null for the patterns the manifest declares or a family with no list).
The report holds for the lists it read: with a mutation list other than the corpus's own, a program removable here may be the only killer of a mutation the corpus's own list has.
Only a front end with a corpus layout knows its corpus's own lists, so `corpus_own` is `true` or `false` under `krs kink prune` (a list `--mutations` or `--patterns` names is the corpus's own only when it is the layout's file), and null under kink-flow's own command line, which takes the mutation list as an operand; `--output text` prints a `note:` line for each list that is not the corpus's own.

### What is never prunable

- A program a claim names: a pattern's `programs`, since removing it makes the pattern list refuse (`no program of the manifest has the id`). Nothing else of the manifest, the mutation lists or the pattern lists names a program: a mutation's `expect` states a verdict, not a program.
- A program whose decided cell refutes a universal claim, since removing it would hide a finding: a killer of a mutation that expects to survive, a hitter of a pattern that expects `no`, the program whose run gave a waived item's evidence its failing state, a program whose own expectation is unmet.
- A program that is the only decided discharger of an obligation; of a pair obligation, a program without which no decided pair discharges it.
- A program whose cell on an obligation is unknown while no other program discharges that obligation: removing it could lose the only potential discharger.
- A program whose decided combination is a side of a pair obligation that no decided pair discharges without it, while another program's cell on it is unknown or its baseline undecided (`unknown-partner`): what that program holds may be the other side of a pair with it.
- A program whose baseline is `timeout` or `unknown` while some obligation has no decided discharger: kink asked it of no mutant and no pattern, so each of its cells is unknown.
- A program whose entry states that it must be rejected before it runs (class `rejected` or `accepted`, `rejected-before-run`; "Programs rejected before they run"): no command runs it or asks it of a mutant or a pattern, so it discharges nothing prune reads, and it is in the corpus for what prune does not read (the implementation's acceptance, the kill of a grammar mutation).

So the report only ever under-states what is prunable.
`unanswered` counts the unknown cells (`cells`) and lists the programs with an undecided baseline (`undecided_cases`).

### Pair obligations

A unique-cause requirement ("Unique-cause MC/DC") is covered by two valuation combinations, one where the condition held and one where it was refuted, in which its atom has the two truths and every other atom the same decided truth.
Two programs' records may give the two, so its `covered_by` (both sides of the one `pair` the item shows) is not a list of programs each of which discharges it alone: where only `x` holds one side and only `y` the other, both are kept.
The obligation holds over a set of programs when some pair of the rule's combination rows (`guard.combinations`, every pair they give, not only the item's `pair`) has a program of its held side and a program of its refuted side in the set; one program may be on both sides.
The pairs are of decided combinations (a decided outcome, the atom two-valued, every other atom decided).
A program's cell is unknown where its record may hold a combination the rows do not show: it left one out (`truncated_by`), or one of its combinations has an undecided outcome (`undecided`, `stopped`) or an undecided truth, the atom not undefined.

The rules above read "a decided pair holds" where a single-program obligation reads "a decided discharger is kept":

- `sole-discharger`: a decided pair holds over the programs considered and none holds without the program;
- `unknown`: no decided pair holds without the program, and its cell is unknown;
- `unknown-partner` (`with`): no decided pair holds without the program, its combination is a decided side, and the programs `with`, considered, have an unknown cell or an undecided baseline: a combination one of them holds may pair with it;
- `baseline-undecided`: no decided pair holds without the program.

No unique-cause outcome refutes a universal claim: the requirement states no expectation, and `open` or `undecided` states only that no recorded pair discharges it.
Removing a program no rule keeps loses no pair that may hold: either a decided pair holds without it, or no decided pair holds and none that may hold uses it, since its cell is decided and none of its combinations can meet an unknown one.
The walk below keeps every decided pair that holds over the corpus, since a program whose removal would break the last one is its sole discharger; where none holds, it keeps every program with an unknown cell or an undecided baseline, and, where there is one, every program with a decided side.
The coverage rows are complete in both modes, so the lazy report and `--full` read the same pairs.

### Redundant alone, removable together

A program is redundant alone when no rule above keeps it against the whole corpus: every obligation it discharges has another decided discharger, and every obligation on which its cell is unknown has a decided discharger.
Two programs can each be the other's only alternative, so being redundant alone is not being removable together.
The report gives both:

- `redundant`: each program redundant alone (`{case, class, obligations, unknown, unasked, removable, kept_for, lock}`), with each obligation it is known to discharge and the other known dischargers (`obligations`, `{family, id, others, complete}`), each obligation on which its cell is known to be unknown with its known dischargers (`unknown`, `{family, id, dischargers, complete}`), a pair obligation's entry in either naming instead the pairs that hold without the program (`{family, id, pairs, complete}`, each pair `{held, refuted}` with its sides' other programs), how many obligations its own cell was not asked on (`unasked`), whether the removable set removes it, and, where it does not, what kept it when the walk reached it (`kept_for`); `complete` is whether every cell of the obligation's row was asked, so that `others` (`dischargers`) is every one;
- `removable`: one set removable together (`{order, cases, lock}`), built by walking the programs in reverse manifest order (`order` `reverse-manifest`) and removing each program the rules above, read against the programs still kept, keep nowhere;
- `kept`: each program that is not redundant alone (`{case, class, reasons}`), each reason `{reason, family, id}` with `reason` one of `claimed` (the family `patterns`), `refutes` (the claim's family, `expectations` with the program's own id for its own expectation), `sole-discharger` and `unknown`, or `{reason: "unknown-partner", family, id, with}` (a pair obligation), or `{reason: "baseline-undecided", class, obligations}`, or `{reason: "rejected-before-run", class}`.

Every list is in manifest order.
After the walk each obligation keeps a decided discharger among the kept programs (a pair obligation, a decided pair), or every unknown cell it had.
The order is reverse manifest order because a command that names one discharger names an early program: a mutation's killer is the first killing program of the search order, whose groups are each in manifest order, and a pattern's witness the first hitter in manifest order, while no record names another.
Removing the latest programs first keeps those, so the corpus record's rows move least.
The set is a function of the corpus and of this order, maximal under the order (no kept program can then be removed), not minimum: a smallest removable set is a set cover problem, which `prune` does not attempt.

### Lazy cells

The rules above read three things of an obligation's row: whether a decided discharger other than the program judged is among the programs considered (the whole corpus for redundant alone, the programs still kept during the walk), the program's own cell, and, for a claim a cell refutes, every refuting program.
None needs every cell, so without `--full` the `mutations` and `patterns` rows are asked lazily, with every decision (`redundant`, `removable`, `kept` with its reasons) the one `--full` gives:

- The ordinary searches run first: a killed mutation's first-kill search gives one decided killer and the cells it asked before it, and a hit pattern's walk one hitter and the pairs it asked.
  Every other row (survived, unknown, open, undecided, or no obligation) is one the search asked of every program it can ask, so it is complete, as under `--full`.
- While some known discharger other than the judged program is among those considered, no other cell of the row can change the decision: the judged program is then not the only discharger, and the unknown and baseline-undecided rules apply only to an obligation with no other decided discharger there.
- When none is, the row's cells over the programs considered that were not asked are asked one at a time (a mutation's in its search order, the programs that witness its edit first; a pattern's in manifest order) until one is a decided discharger or none is left, then the judged program's own.
  So judging a killer alone asks for a second killer, and the walk asks again only where it removed the known one.
  Each cell is asked through the code its full command asks it with: a mutation's full row over the one program, under the corpus's floor of polls, served by the outcome cache when its record is current; a pattern's one row, served by the pattern cache likewise.
  A program outside O whose kill `run` judges (a waived program at its `reaches`, or one judged by its ruling, `[ruled]`) is a column of the matrix as under `--full`, and its cell is the waived phase's over it alone (`Search::waived_alone`, the search's floor of polls): a kill where the phase kills, unknown where the ruling cannot judge the difference (`waiver_undecided`, `ruled_undecided`), else no discharge; under a grammar mutation, whose row runs no waived phase, it has no cell, as under `--full`.
  `--lock`'s records only order the searches (each recorded killer and witness first); none is read as a cell.
- A mutation that expects to survive and is killed, and a pattern that expects `no` and is hit, keep every refuting program: their rows are asked whole.
- Under projections, a (mutation, projection) pair with a known killer under its projection is read as a killed row is, over the comparable programs of the projection's domain, and every other pair whole from the run's verdicts under it.
  One ask runs the mutation's full row over the one program and judges it under every listed projection, each cell under a projection being its status there, so a cell is asked once whatever the number of projections; `accounting.cells` counts (mutation, program) cells.
- A program that is not redundant alone is kept by the walk with nothing asked: a rule of a single-program obligation only weakens as the programs considered shrink, and a pair obligation's rules keep, at each step of the walk, every program they keep against the whole corpus ("Pair obligations").

The evidence then holds the cells asked: `others` and `unknown` are the known ones, `unasked` counts the obligations a program's own cell was not asked on, and each family's and `unanswered`'s `complete` say whether every cell was asked; `limits` adds `lazy`.
A distinguished flip's row is never complete in either mode, since its kill search stops at its first killer.
`accounting.cells` gives each family's matrix size (`matrix`: the list's mutations by the comparable programs, the patterns by the programs a pattern can be asked of, every program but those rejected before they run), the cells the ordinary search held (`searched`), and those asked one at a time after it (`asked`, of which `from_cache` a cache served).

### The corpus record

`--lock FILE` names the corpus record, which `prune` reads and never writes; its `[run]` killers (each mutation's and, under projections, each pair's) and `[query]` witnesses also order the lazy searches.
A removable program that the record names as a killer (`[run]`, a row's own or under a projection; a `[coverage]` flip), a witness (`[query]`) or the program of a compare row (`[compare]`) moves those rows when it is removed: `--locked` fails once, until a command without it records them again.
Each `redundant` entry's `lock` and each `removable.lock` entry name those rows by section (`{run, coverage, query, compare}`, null where none); the document's `lock` names the file and the sections it holds.

### Several flows

`kink-flow prune FLOW.toml FLOW.toml...` names flows by their manifests alone, so a shell glob names them (`kink-flow prune layers/*/FLOW.toml`), and the report holds for the flows given.
The second operand decides the form: `prune FLOW.toml MUTATIONS [PATTERNS.toml]` is the prune of one flow and that list, as before, and a manifest there (a file whose TOML has a top-level `spec`, which no mutation or pattern list has), or no operand, names flows.
Each flow named reads the mutation lists its manifest names (`[mutations] lists`, "Mutation lists a flow names") and the patterns it declares ("Declared patterns"); a K flow has no default list, so a flow that names none refuses the command, naming it.
A flow named twice, by paths that resolve to one file, is one flow.
One flow gives that flow's document, its `mutations` family's `list` naming the lists (`{path: null, corpus_own: true, declared}`).

Several flows give one report over every case of their corpus root.
Every flow named has `[corpus] root`, and the roots are one directory (compared with links resolved); a flow that names none, or another, refuses the command (`refused.family` `flows`).
A case is one case in every flow: its id is its path relative to the root ("The corpus root"), and two flows' programs of one id must be read from one file of the root, and one file under the same ids, or the command is refused; a `[[program]]` of inline text is no file of the root, so its id is one flow's alone.
Each flow is bound and run as its prune alone is, through its own cache (`.kink-flow` beside its manifest): its coverage, kill search and pattern walk give its own obligations, each over the cases it reads, by the rules above.
A case a flow does not read has no cell in that flow's obligations, as a program outside a projection's domain has none under it.
The facts of every flow are merged before any decision:

- a case is redundant alone when no rule of any flow that reads it keeps it against the whole root;
- the set removable together is one walk over every case of the root, in reverse of the joint order (`removable.order` `reverse-flow-manifest`: the cases of the flows in the order given, each flow's in manifest order after the cases of the flows before it), and a case is removed only when no flow's rules, read against the cases still kept, keep it.

Each flow's rules read only its own obligations over its own cases, so removing a case no flow keeps loses no discharge of any flow, by the argument of one flow applied to each, and a case only one flow reads is kept whenever that flow keeps it.
A case whose entry in some flow states that it must be rejected before it runs is kept for that flow (`rejected-before-run`); a flow that cannot ask its question (its manifest, a list or a case refused, a family's command refused) refuses the command, naming it (`refused.flow`), and is never read as a flow that reads no case.

The document names a flow by its manifest's path as given (`flow`) in every entry and reason that names an obligation or keeps a case, and `--output text` names an obligation `FLOW: mutations ID under NAME` and a reason that names none `(in FLOW)`.
A case's baseline class is per flow (`classes`, `[{flow, class}]`, in place of `class`), each flow's `spec`, `families`, `accounting`, `unanswered` and `projections` are in `flows`, and `scope` is `{flow_only: false, flows: [{flow, corpus_root}], detail}`.
A corpus record is one definition's, and `--cache` would name one directory for flows whose default caches differ, so `--lock` and `--cache` are a usage error with several flows; two manifests in one directory share its cache, as they do in separate commands.
Lazily, every flow's searches stay open together while the walk decides, since it may ask any flow's cell, so their compiled mutants are resident at once; `--full` runs each flow's `run --full` and `query --full` in turn.
`limits` adds `flows`: a flow not given may read a case, and the removal order keeps each flow's early cases (the killers and witnesses its record names) only where the flows' manifest orders agree.
`krs kink prune` prunes one flow; several flows under `krs` are a later change.

### Exit status

0 when the report is computed, also when unknowns made it conservative: every set it states holds, and the unknowns only keep programs, so the report is an answer, not the absence of one (3).
2 when the question could not be asked: a usage error, a list or lock that does not decode, or a family whose own command would exit 2 (a refused specification, program, mutation or pattern, a corpus or infrastructure error), named in `refused` (`{family, detail}`) with that document's `spec`.
Never 1: the report refutes nothing.

### Cost

`prune` costs a `coverage`, a first-kill `run` and a `query` (no explanation), plus the cells its decisions ask after them.
Each killed mutation asks at least one more cell, its second killer, and a mutation with one killer asks its whole row to show it; a cell a later decision needs (the walk removed the known second killer) is asked then.
Each cell asked live is one call over one program, which compiles the mutant unless more than one compile worker keeps it compiled ahead for the mutation's next cell; a cell whose outcome record is current is read with no call.
`--full` costs `run --full`'s cost model ("Cost model") and a `query --full` (every pattern of every program).
Either mode reuses every cell an earlier command cached, whatever its schedule, since an outcome record does not name the schedule, and a later lazy `prune` asks the same cells in the same order, so it runs no mutant once they are cached.
On the six-program, four-mutation corpus of `tests/all/prune.rs` with a fresh cache, the lazy `prune` holds the first-kill search's 9 cells and asks 6 more (the second killer of each of the three killers, and the 3 kept programs' cells that show the one killer left once the walk removed the other), 15 of the 24, and of the 12 pattern cells 9; a `prune --full` after it reads those 15 and writes the other 9.
`accounting` gives what each family read and wrote (`mutations.outcome_cache`, `patterns`, the baseline runs, `cells`); it is how the facts were obtained, not part of the report.
### Limits

`limits` lists what the report does not read: `[[implementation]]` compare evidence and a case's own expectation, which are universal per program, not existential (an unmet expectation still keeps its program, and removing a program drops its `[compare]` rows); a fuzz template list, whose templates may name a program (`program`); and that a flip's killer is its only decided discharger and the removable set is maximal, not minimum; a lazy report adds `lazy`, that its evidence holds the cells asked.

## Killing a survivor with `fuzz`

```text
kink-flow fuzz FLOW.toml TEMPLATES.toml --template ID (--kill MUTATION --mutations MUTATIONS.toml | --matched RULE | --fired RULE | --refuted RULE | --cover ITEM | --pattern ID [--patterns PATTERNS.toml]) [--cases N | --work W] [--seed S] [--max-work N] [--time-limit-ms T] [--stack-stops N] [--open-stops N] [--assume-joined NAME]... [--one-path] [--cache DIR] [--no-confirm] [--no-filter]
```

When a mutation survives or is unknown because no corpus program tells the two definitions apart, write (or pick) a program that matches the edited rule (a mutation's `witnesses` are such programs), mark its literals as holes, and let `fuzz` look for hole values that kill the mutation.
It runs a k-rust-fuzz campaign in process on kink's own two sides, confirms the candidate with kink's own code, and prints the program as a `[[program]]` fragment for `FLOW.toml`.
The same command can also look for a program that matches or fires a rule, or hits a pattern ("Covering a rule and hitting a pattern" below).
A mutation expected to survive (`expect = "survive"`, a control) is not refused: a search for its kill is the most direct attempt to refute the control's claim, so the document warns `expected-to-survive` before the search, and a witness kink's own run confirms, on the flow as it stands, is a finding (exit status 1), a program on which what the edit changes is observable.
A witness `--no-confirm` left unconfirmed, or one whose kill rests on a premise `FLOW.toml`'s `[spec] assume_joined` lacks, is only a candidate: the corpus as it stands has not been shown to distinguish the mutant, so the claim is neither refuted nor confirmed (exit status 3), and the `action` says what is left to decide.
k-rust's [docs/fuzzing.md](../../../docs/fuzzing.md) is the user guide: it walks through the three jobs on `testdata/flow/fuzz/imp` and `impu`, how to choose a template, and how to read the document; this section is the reference.
A search of an implementation's code, rather than of the specification, is an implementation fuzzer's job, and its finds enter the corpus through `admit` (below); the site's guide [Fuzzing an implementation](../../../docs-site/src/pages/verification/implementation-fuzzing.mdx) walks through both.

### `TEMPLATES.toml`

```toml
[[template]]
id = "primes-holes"        # unique, non-empty
program = "primes"         # a [[program]] of FLOW.toml (its text, start_sort, variables and stop_count), or:
# file = "templates/straight.imp"   # relative to this file's directory, inside it
# text = "int x; x = 5;"
# start_sort = "Pgm"       # with file or text; default: kink's (the program position of $PGM's sort)
# variables = { IN = "3" } # with file or text, as in [[program]]
# stop_count = 2           # with file or text, as in [[program]]: the stop event its runs end at

  [[template.hole]]        # krust fuzz's [[hole]] keys (crates/k-rust-fuzz/README.md, "Hole declarations")
  name = "T"
  sort = "Int"
  find = "t = 1;"
  literal = "1"
  range = { min = 0, max = 3 }
```

- Decoding is strict, as for `FLOW.toml`: an unknown key, a value of the wrong type, a duplicate id, a template with not exactly one of `program`, `file` and `text`, or a path leaving the directory is an error naming the key.
- Each `[[template.hole]]` is decoded by k-rust-fuzz's own decoder, so a hole means what it means for `krust fuzz`; its messages are prefixed with `template "ID".hole[INDEX]`. A span hole addresses the template's text (leave `program` out); a `config-var` hole makes a whole configuration variable the hole. `program = "$NAME"` puts a span hole inside the text of the template's variable `NAME` (k-rust-fuzz's witness carries each binding as instantiated, `config-vars`, and the fragment writes it). A TOML date is refused.
- Mark every data literal: in TRIAL2 the killing value was usually one nobody would have guessed (`t = 0` in `primes`). A template is not a corpus program: it gets no record, and nothing is cached for it.
- `testdata/flow/fuzz/imp` (TRIAL2's IMP thin corpus, its survivors, their templates and a pattern) and `testdata/flow/fuzz/impu` (three unmatched rules and templates that match them) are complete examples; the user guide runs every command it shows on them (`tests/all/guide.rs`).

### Killing a flip

`--kill FLIP` names a condition flip of `coverage`'s flips family where no list holds the id: `--mutations` names a list, whose mutation the id then is, and without it the front end's own list names the mutation only where it holds the id.
The front end derives its flips (`FrontEnd::derived`; "Flips" under `coverage` above), and the job fuzzes an admitted flip's edits as a kill job of a one-mutation list (`job.flip` true): its confirmation is kink's own `run` of the flip on the flow with the candidate alone, its template's class is read from the last run document, which has no row for a flip, and each next step that would run `run` runs `coverage`, whose flips family runs the flip's kill search.
A flip the front end's judge refused has no mutant: the job is refused at stage `mutation`, with `job.status` `refused`, the judge's reason and detail, and its next step in `action`.
An id that is neither a mutation of the list nor a derived flip is refused (`unknown-mutation`), the detail saying what the list and the derived flips hold, and why the flip is not generated where the flips' `not_generated` names the id; kink-flow's own front end derives no flip, so with no list the detail says why.
A flip that changes only sentences outside the coverage scope (claim helpers) is not generated, as `coverage` lists it, so its kill job is refused the same way once the specification is admitted.

### Covering a rule and hitting a pattern

`--matched RULE`, `--fired RULE`, `--refuted RULE`, `--cover ITEM` and `--pattern ID [--patterns PATTERNS.toml]` replace `--kill`; every other option applies, and the job runs on the baseline alone (its exclusions, its assembly, its findings).

- **A rule job** looks for hole values whose program `coverage` would list in the rule's `matched_by` (`--matched`) or `fired_by` (`--fired`), each flag named by the predicate it targets ("Coverage predicates"); before document version 6 they were `--reach RULE` and `--reach RULE --fired`. `RULE` is `FILE:LINE` (any line of an authored rule of `FILE`, a source of the specification, or a suffix of its path after a `/`), the rule's label (bare, or `MODULE.x` when the bare label names several rules), or a 64-hex compiled id. The rule's ids that k-rust's run coverage can name (the coverage domain `coverage` reads) must hold exactly one rewrite axiom, the target; equation ids of the same sentence are listed as `untargeted_ids`. Refusals before any case: `no-rule-at-line` (its detail lists the five rules of the file written nearest the line, or the files that hold rules), `unknown-label` (the labels that contain the reference or that it contains, at most five), `ambiguous-label`, `ambiguous-rule-position` (the rules named), each listed rule with its position, label and the ids a rule job can target, `unknown-rule-id`, `no-authored-rule` (a compiled id that no authored rule of the specification wrote, such as a prelude rule's: `coverage` lists programs under authored rules only), `no-coverage-signal` (a macro, alias, smt-lemma or non-executable rule), `equation-target` (a function rule) and `several-rewrite-ids`. kink counts a program in `matched_by` and `fired_by` only when its all-paths baseline run is comparable, so the hit's run of every path must be comparable too (k-rust-fuzz's `comparable` option: complete, clean, data ends); the program must end naturally. A definition with a finding no name assumes makes the job `not-comparable`, as for a kill.
- **A coverage-gap job** looks for hole values whose program covers one open obligation of `coverage`'s tier-1 families: `--cover ITEM` names it by its id (a target's `item`: `requirement:<rule>:<node>:<truth>`, `requirement:<rule>:held` or `:refuted`, `syntax:<production>`, a front end's field value, `rule:<rule>` or a heating rule's `rule:<production>:heat:<position>`), and `--refuted RULE` names `RULE` as a rule job does and covers its requirement `requirement:<name>:refuted`, the run that refutes its condition on some entry. Every open obligation's target spells its job in `fuzz`, except a unique-cause requirement (a pair of entries covers it, which no one run states) and a field value whose item names no binder. The obligation is looked up among the specification's obligations with no program (each family's universe is a function of the definition), and stated as the facts of a run's records that cover it, any one of which suffices: for a requirement, its node reached with the truth at the node's path in the written `requires`, or the condition's `held` or a refutation as the guard outcome (where a front end groups the guard, the author's condition: its last authored conjunct `true`, or an authored conjunct `false`); for a production, an operand head of a fired instance of a counted sentence, or the firing of an axiom alternative that inspects or builds it; for a field value, a fired instance's binding of the item's `binder` to one of its encodings; for a rule or a heating rule, its firing (a rewrite rule's committed step, an equation's applied instance). The campaign is a k-rust-fuzz coverage target over those facts, judged from the guard outcomes, bindings and committed transitions k-rust records, the records `coverage` reads; as for a rule job, the hit's run of every path must be comparable. Its distance is how near those records come to a fact: the guard's recorded truths against the valuation that reaches the node (the branch distance of the condition records), the bound values against the encodings, and the rule-graph distance to the fact's rule otherwise, which k-rust-fuzz's climb follows beside blind sampling (the other jobs sample blind alone). The confirmation is `coverage` on the fragment, read as the front end names the obligation: the program is comparable and the item lists it as covering (status `covered`, `not-covered` or `not-comparable`). Refusals before any case, at stage `item`: `unknown-item` (with the ids that contain the reference or that it contains), `mcdc-requirement`, `no-requirement` (`--refuted` of a rule whose condition states none), `no-obligation`, `no-binder`, `no-skeleton`, `no-syntax-facts`, `no-fact`; `--refuted`'s rule refusals are the rule job's. The document's `job.item` is `{id, family, kind, file, line, facts}`.
- **Pattern** looks for hole values whose program reaches a configuration matching the pattern named `ID`, of the list `--patterns` names, else of the patterns `FLOW.toml` declares ("Declared patterns"), as a `query` `hit`: matched at every configuration of every path (k-rust-fuzz's `at: any-state`), with every fact on which a complete search could stop refused (`query-confirmable`). The pattern is first lowered exactly as `query` lowers it; an invalid one is refused (`invalid-pattern`, with k-rust's message) before any campaign. A pattern reads no data end, so it takes no assumed name: `--assume-joined` is a usage error, and the flow's own names are not passed.
- The action names kink's confirming command: `kink-flow coverage` for a rule or coverage-gap job, and for a pattern, adding the fragment's id to the pattern's `programs` and running `kink-flow query --only ID`.

### What it runs

- **Sides.** The baseline is the admitted specification's compile, with its claims. The mutant is the claim-free, consistency-checked mutant kink's runner builds for every test of the mutation (kink-campaign `claim_free_mutant`, admitted with the flow's `[spec] assume_joined`). Both run on the backend route kink runs (`Backend::from_definition`). A mutation `run` would refuse (`invalid-mutation`, `equivalent`, `not-admitted` with its reason and `inconsistent_pairs`, unsupported claims) ends the command with that status and reason; nothing is fuzzed. So does a mutation `run` decides from its edit alone, on a baseline whose findings are all assumed (`run` step 2): `unkillable` (reason `weakening`) or `equivalent` (reason `valid-condition`) is a fact of the axioms, which no case can change, so the job is refused at stage `mutation`, reason the status, with `job.status`, `job.reason`, `job.weakening` and the row's action, exit 2.
- **Target.** The differential target on all paths (`--one-path` for one), as kink compares complete state sets: a case is a hit when the mutant reaches an end the baseline cannot or the reverse, on ends that are data.
- **Comparability is strict.** If a definition's full critical-pair check reports a finding no name assumes, the campaign is `not-comparable` and the document lists every finding (`findings`: subject, name, verdict). Such a definition may identify the two ends a kill compares, so a kill there would hold in no model of it, and `run` refuses it too (`baseline-findings`). A finding is read as resolved only when you name it: the flow's `[spec] assume_joined` names are always passed, and `--assume-joined NAME` adds one for this command. A decided finding cannot be named; a genuine one can, but it is a premise known to be false, and the fragment says so.
- **Budgets.** `--cases N` (default 1000) or `--work W`, `--seed S` (default 0), the library's blind proposer. Every case runs with `[budget] max_depth`, a safety limit of `[budget] time_ms` per execution, and a work bound of `--max-work N` (default 100000). `run` bounds the mutant's run at `max(work_factor × P, P_max)` polls ("What decides a verdict"), so a kill whose mutant needs more is `unknown` there. `--time-limit-ms T` cancels the campaign's run after `T` ms (not the admission and compiles before it); a cancelled campaign is outside the determinism contract (`stopped: time-limit`). A case whose run stopped for lack of native stack (the embedded report's unjudged reason `stack-stops`) judges nothing, and no option bounds the stack: after `--stack-stops N` such cases in a row (default 25) the search ends (`stopped: stack-stops`, the embedded campaign `cancelled` by kink-flow). 25 is as many cases as the guide's trials needed to kill every killable mutation on a template whose run reached the edited rule and ended on both definitions (docs/fuzzing.md, "Choosing a template"), and none of the 25 is a case that could kill; the stop is advice, never a verdict. Of a kill job, a case whose mutant run ends holding a term not shown to exist (unjudged reason `not-ceil-free` on the mutant: an application the mutant leaves open, which no budget decides) judges nothing either: after `--open-stops N` such cases in a row (default 25, by the same argument) the search ends (`stopped: open-stops`). Both stops count cases, never time. kink-flow ends either search through the campaign's observer, which k-rust-fuzz reports as its caller's cancellation (the embedded campaign `cancelled`); the `action` says which count ended it instead. Otherwise the same inputs and seed give the same document, but for cases a clock or the stack decided: a case that `time_ms`, a solver `unknown` or a stop for lack of stack decided is outside the determinism contract (the embedded report's `totals.outside-determinism`), and since every later case depends on the cases before it, a re-run may differ from the first such case on (`totals.first-outside-determinism`, which also counts a candidate whose confirmation the clock stopped, and which the statement in `action` names); kink's confirmation runs under `time_ms` too.
- **Definition exclusions.** Before any case, kink's definition exclusions are read on both sides as kink's runner reads them (kink-native `DefinitionExclusions::of_validated`, `definition_exclusion`). One on the mutant (an edit that brings in an implementation-chosen hook, an equals condition, or a load stack stop) makes `run` report the mutation `unknown` with that reason; one on the baseline excludes every baseline run, so `run` finds no comparable program (`error`, `no-comparable-program`, each program's cause naming the exclusion). Either refuses the job with that status and reason (`job.refusal.stage: exclusions`, `job.exclusions`: each side's `{exclusion, detail}`, the detail as the check document's `spec.exclusion` gives it, or null); nothing is fuzzed. A rule the short-circuit analysis flags is none: kink's runner judges each run of such a side by its own list of short-circuit readings, so the job runs, and the witness filter keeps its static reading of the flag (below).
- **Assembly.** kink assembles every test's input from the baseline's grammar, for both sides. The campaign binds kink's stream defaults (`$IO` to `"off"`, `$STDIN` to `""`) after the template's variables, as kink does, for each stream variable the definition declares and the template leaves unbound, since k-rust-fuzz's own default binds `$STDIN` to krun's buffered `"\n"`; the printed fragment leaves these bindings out. A run of no case gives each side's initial configuration at the holes' anchors (the fuzz report identity's `initial-configuration-digest`). When the mutant's differs from the baseline's (an edit of a `[macro]` rule, or of anything the program's parse reads), the job is refused before any case (`mutant-assembly-differs`: the mutant parses the template differently from kink's input); when the baseline's differs from kink's own assembly of the template, it is refused too (`template-assembly-differs`, a defect to report). The campaign reads a configuration variable's text as krun reads `-c`, with the rule kink reads the manifest's `program.variables` with (the syntax module's grammar first wherever it has the variable's sort), so a `Word` token that the main module's scanner alone would read as another token sort is the same `Word` in the campaign and in kink. Then the candidate's program is assembled by kink exactly as a `[[program]]` (start sort, variables, the concrete-state check and the input check), and each side's `initial_configuration` in the witness, parsed as KORE, must equal it; otherwise the candidate is not offered (`stopped: assembly-mismatch`, `candidate.assembly` says which side or kink's refusal).
- **The last run.** The last `run` document (`report.json` in `--cache DIR`, default `.kink-flow`, read as `report` reads it and only when it is of the current specification and of the corpus's programs, each id with its program digest: a row's status and `witnesses` are facts about the programs that run judged, a killer one of them) gives the template's own program class (found by its program digest) and the mutation's status and `witnesses`, each suggested as a template (`template.last_run`; `witnesses` is `null` when the last run's row is: no compiled edit of the mutation was known to it). Nothing in the cache is written.
- **Warnings** (`warnings: [{kind, detail}]`): `unusable-template` (the template's program is not `comparable` in the last run, or kink refuses the template's own input), `template-not-a-witness` (the template's program is not among the mutation's `witnesses`), `global-witnesses` (the survivor's compiled edit is not site-local, `witnesses_global`: every program, the template's among them, is a witness by default, not because its coverage reaches an edited rule, since a changed pattern can match terms no baseline run tried; given only when the template's own program's current baseline record is not `comparable` or matches none of the row's edited rules (the predicate of `coverage`'s `matched_by`, which lists comparable programs only), since its advice, to build on a program that reaches one, is otherwise already followed), `no-witness` (no comparable program witnesses the survivor's compiled edit), `witnesses-not-computed` (the last run's row of the survivor has no `witnesses`: the run neither compiled its mutant nor found its compiled edit in the outcome cache, as for a `baseline-findings` row or a row tier 1 decided from an outcome file whose `witness` it does not read, so it names no witnessing program and suggests no template; the row's reason says why), `already-killed`, `expected-to-survive` (the mutation states `expect = "survive"`: the search is not refused, since it is the most direct attempt to refute the control's claim, and a witness kink confirms, needing no premise the flow lacks, is a finding), `stack-stop` (the last run left the mutation `unknown` with reason `stack-stop`: a case on which the mutant recurses the same way is no witness, and the search ends after `--stack-stops` of them in a row; `work-budget` likewise, when the last run's reason is `work-budget`, kink's work budget having cut the mutant on every undecided program: the fuzz's own runs are not bounded by it, so a case that recurses without end stops for lack of stack and counts toward `--stack-stops`; the detail is the row's action), `open-application` (the last run left it `unknown` with reason `open-application`: a case whose mutant run ends holding the open application is no witness, and the search ends after `--open-stops` of them in a row; the detail is the row's action), `last-run-without-mutation` (the last run document is current but has no row for the mutation: it judged another list or selection, so no witness is checked and no up-front warning is given; the detail names the run of the job's own list and cache), `stale-run-document` (the last run document is of another specification, or of other programs than the corpus's, which the detail names as added, removed and changed since: `last_run` is then `{found: true, current: false}` and nothing else, so no `already-killed` names a killer the corpus no longer holds), `crash` (one per crash finding of the campaign: a k-rust or k-rust-fuzz panic or internal error during a case, kept in the embedded report's `crashes`; a crash is no kill and moves no verdict), `not-ceil-free` (one per function the embedded report names as held unevaluated in a leaf it could not judge, `not-ceil-free`, such as `plus` on a mutant whose narrowed equation leaves it open and from which kink withdrew its `total` claim; the report's statement says a warning names the function when it is known), `client-refused` (kink's rules, as the filter reads them, refused candidate hits inside the campaign, counted per cause), `witness-not-terminating` (the offered witness's run of every path was cut by a bound or a clock, so as a corpus program it may not terminate; only a pattern witness can be one), `stop-hides-edit` (a kill job's edit of a rule the stop stops before, on a template whose count is 1, "A corpus with `[stop]` or `[observe]`"), and `time-limit-scope` with `--time-limit-ms` (it bounds the campaign's run, not kink's admission, the mutant's preparation, the exclusions or k-rust-fuzz's `Campaign::new`, which builds both grammars and backends and runs both definitions' full critical-pair checks).
- **Witness filter** (fz26 FZ-COMPARABLE-B; `src/fuzz_filter.rs`). kink refuses some fuzz witnesses for reasons that depend on the input: its end check (TV-01) accepts valid non-wide UTF-8 for `STRING.String` (since `TERMINAL_VALUE_VERSION` v5) and for nullary unhooked non-`SortBytes` token sorts (since `TERMINAL_VALUE_VERSION` v6), while keeping unhooked `SortBytes` ASCII-only (`domain-value-not-ascii` since witness filter v7) and refusing unsupported domain sorts (`Float`, `MInt`), invalid UTF-8 bytes, and wide payloads. Unless `--no-filter` is given, the campaign runs with kink's own rules as a k-rust-fuzz witness filter (crates/k-rust-fuzz/README.md, "Witness filters"), built from the loads the definition exclusions were read from and the data facts of the names kink's confirmation judges under (the flow's `[spec] assume_joined`, recomputed only when `--assume-joined` adds names). Each candidate hit and shrink candidate is judged before its confirmation and after it, in the order kink's runner judges a run: the state exclusion of the baseline side's initial configuration under each side's facts (`initial-state:<exclusion>`), each side's undefined steps under its own facts (`preserves-definedness`, `short-circuit-step`), TV-01 on every `stuck` leaf under its own definition (a `trivial` leaf needs only existence, which the fuzz's clean-leaf rule already requires, kink27 R3-UNDEF-BRIDGE, witness filter v3; `domain-value-not-ascii` for an unhooked `SortBytes` domain value that is not ASCII since witness filter v7, `domain-value` for any other, `injection`, `not-constructor`, `overload-not-data`, `collection-untrusted`, `collection-shape`, `term-kind`, `undeclared-symbol`, `arity`), for a kill each `stuck` leaf's value under the other definition too (`cross-<test>`; an undefined step's pre-step configuration is no end and is not judged across, kink27 R1-UNDEF, witness filter v2), and nothing of the mutant run's work: kink's work budget is a bound of polls, which a case does not record, so kink's own run decides whether a kill's mutant run ends within it (witness filter v4; v3 refused a removed-end kill past a bound of states, `work-factor`). A rule job judges the baseline alone; a pattern only the state exclusion, since a query's run stops at its first match and kink's own query decides the rest. Every walk over a case's terms runs on a stack sized for them (k-rust's `with_solver_over`), and terms deeper than the largest stack the backend provides are refused `too-deep`, never an overflow of the campaign's thread. Each side's definition and solver are reached once, when the filter is built: a side that cannot be reached then, or later for any reason but stack, accepts every case for the rest of the campaign, so the judgement before a confirmation and the one after it never differ for a reason outside the case. A refused hit is no witness, and the search goes on; a hit refused only for non-ASCII unhooked `SortBytes` ends (every refusal of the case `domain-value-not-ascii`, so none that holds whatever the strings are) is repaired: up to two candidates replace only the non-ASCII characters of the String holes (nested ones too) by ASCII letters or digits, keeping lengths, ASCII characters and distinct strings distinct, and the first that kills the same way and passes the filter and the fuzz's confirmation becomes the witness (`repaired-from` in the embedded report). A value refused whatever it holds (a `Float` or `MInt` end, or an invalid UTF-8 `String` or token) gets no candidate; a hooked `Bytes` end, a valid UTF-8 `String` end, and a valid UTF-8 unhooked non-`SortBytes` token end are values (kink's [`trust.md`](../../trust.md#what-a-kill-trusts), R5-BYTES-ENDS, `TERMINAL_VALUE_VERSION` v5 and v6). The filter is stricter than kink where its initial-state check (on every definition) and its undefined-step check (on a definition whose short-circuit analysis flags a rule) read the analysis while kink judges each run by its own list of readings, where its work-factor check reads the fuzz's work for kink's and kink's execution request differs (both read the state set of the same request whatever its leaves since KINK-PATHSET-FALLBACK) and where it refuses a term past the backend's depth that kink's runner, judging it on no stack sized for it, may overflow on; it is laxer on a leaf that is not one decided term, on leaf diagnostics (kink makes a diagnosed leaf incomplete), on a side it cannot reach, on the mutant's single path of a `--one-path` campaign, on an added end under `work_factor`, on a `trivial` leaf kink does not show to exist, on everything after a pattern's first match, and on the run's lists of open values and of short-circuit readings, which it never sees (a flagged rule whose condition reads an undefined skipped operand does not apply, so its run ends in no `trivial` leaf of that rule), all of which kink's confirmation decides; it never makes the document claim a kill kink did not make. Its identity names its composition, the kink components it composes or assumes (`terminal_value`, `data_facts`, `definition_exclusion`, `execution_request`, `k_rust_revision`) and the flow's work budget, never `kink_build`. It keeps each side's kink load (a backend and its parsed KORE) for the whole campaign: about +90 MB of peak resident memory on TRIAL3's SIMPLE job (478 MB against 385-390 MB), not measurable on IMP. A template whose own input the filter excludes, reading it without a run's lists, is refused before any case (`initial-state-excluded`), since the filter would refuse every candidate that keeps the template's text outside its holes; with `--no-filter` kink's confirmation judges such a witness by its runs' lists.
- Nothing is written: no cache, no lock, no file under the flow's directory.

### A corpus with `[stop]` or `[observe]`

A stop is part of a case's meaning ("Where a run ends"): a state past a path's last stop event is no state of the case, and a step past it is taken by no run kink judges.
So every request of the campaign carries the corpus stop (k-rust-fuzz `CaseOptions::stop`, crates/k-rust-fuzz/README.md, "A campaign's stop"): the stop's rules, as `FLOW.toml` names them, and the template's count, its program's `stop_count`, else the template's own `stop_count` (a `file` or `text` template only), else `[stop] count`.
Each case's run, both sides of a kill, the comparability run of a rule or coverage-gap job, the replays and the shrinking all end their paths there, and a leaf at the stop is an end of the truncated system as a stuck leaf is; a case that passed a stop (a step of a named rule that had another successor) is unjudged (`passed-stop`), as `run` excludes such a run.
A rule's own early stop is not used under a stop, so `--fired` reads the firing from the truncated run's trace: a rule whose step only a path past the stop takes is fired by no case.
The confirmation runs the overlay with the same stop, and the fragment writes the template's own `stop_count` when it has one, so the corpus program judges the input the campaign judged; `template.stop_count` is the count the template's runs end at.
A kill job's mutant must have a rewrite rule of each label the stop names, or the job is refused at stage `mutant` (`job.status` `not-admitted`, reason `stop-unresolved`), as `run` does not admit such a mutant; an edit of a rule the stop stops before, on a template whose count is 1, is warned (`stop-hides-edit`), as `check --mutations` warns it.
A stop condition (`[stop] when`) is refused (stage `stop`, reason `unsupported-verb`).

The single-definition jobs admit `[observe]` and run their cases as without it (`job.observe`, `{ignored}`, the reason): no channel changes which states one definition's run reaches, which rules it fires, or where it ends.
What a channel changes is which programs the corpus counts: `coverage` counts a program a deterministic bound cuts as `comparable-prefix`, beside a `comparable` one.
A fuzz goal is a program the corpus's own judgement counts, so the confirmation of a rule or coverage-gap job accepts exactly the classes `coverage` counts, by its own predicate.
The campaign still searches for `comparable` witnesses only: k-rust-fuzz reads a rule or coverage goal at a leaf, and a path a bound cut is no hit there (`reached-cut-path`), so a program `coverage` counts only by its channels is confirmed when given, not searched for.
A kill job is refused (stage `observe`, reason `unsupported-verb`), since its campaign judges ends and a kill of such a corpus is judged by its channels.

A flow with hook modules (`[spec] hook_modules`) is refused before anything is admitted (stage `hook-modules`, reason `unsupported`, with `stopped` `refused` and its `action`): k-rust-fuzz builds each side's backend itself, with k-rust's default hook table, so its cases would not evaluate the hooks the modules serve; the other commands load the modules.

### The document

`{schema: "kink-flow-fuzz", k_rust_revision, profile, z3?, kink_build, kink, stop?, observe?, spec, template, job, sides, assembly, findings, assumed, attempts: [{seed, fuzz, candidate, confirmation}], program, stopped, action, warnings}`.
`k_rust_revision` is k-rust's build identity (`k_rust::build_identity`: its version and a digest of its sources), as in every kink-flow document, and the value the embedded report's `identity.k-rust-revision` records (GUIDE-USABILITY 5, within version 4); `kink.k_rust_revision`, the semantics identity's component, is the version alone, and `kink_build` pins the whole executable.
`z3`, under the Z3 profile only (version 12), is the Z3 build, `{version, library_sha256}`, as the run document names it: a confirmation is a kink run of the candidate, whose classes and kill are a function of the build that counts its solver queries' units, and a dynamically linked Z3 is outside the executable `kink_build` pins:
- `spec`: admitted, with the flow's `assume_joined`, whether the baseline has data under them (`has_data`) and its unnamed findings, as `run` reads them; or the refusal.
- `template`: its id, source, the start sort used and where it came from (`template`, `program` or `default`), its variables, its hole declarations and `last_run` (`{found, current, template: {program, class, cause}, mutation: {status, reason, witnesses}, suggested_templates}`, or `{found: false, detail}`).
- `job`: `{kind: "kill", mutation, flip, expect, outcome: fuzzed | refused, path_mode, filter: {on, id}}` (`expect`: the mutation's `expect`, or null) (`id`: the witness filter's identity, `null` with `--no-filter`), with kink's `status`, `reason`, `claims` and `inconsistent_pairs` when kink refuses the mutation, `status`, `reason` and `weakening` (the run row's) when kink decides it from its edit, and the claims the mutant withdrew otherwise. A rule job has `kind: "matched"` or `kind: "fired"` and `rule: {module, index, file, start_line, label, id, untargeted_ids}` (a refused rule has refusal stage `rule`); a coverage-gap job `kind: "cover"` or `kind: "refuted"` (with `rule`) and `item: {id, family, kind, file, line, facts}`; a pattern job `kind: "pattern"` and `pattern: {id, text, kore}`. Both have `sides.baseline` only and no `mutant_anchor`.
- `subjects`: each subject's compiled KORE digest and the two provenance digests of its k-rust-fuzz definition.
- `assembly`: `{kink_template: {sha256} | {refused}, baseline_anchor, mutant_anchor}`, the digests the up-front check compares.
- `findings`, `assumed`: every finding of the campaign's check, and every assumed name with where it came from (`in_flow`, `from_command_line`), whether it assumed a genuine finding, and the findings it matched.
- `attempts`: one attempt, `{seed, fuzz, candidate, confirmation}`: the k-rust-fuzz report as JSON, the candidate (the shrunk witness case, else the first, with `case`), with `assembly: {status: match | mismatch | refused, ...}`), and `confirmation`: `null` with `--no-confirm`, else kink's verdict `{case, confirmed, status, reason, cause}` with the job's `killer`, `class` or `answer`. When kink refuses the shrunk case and the first is another program, the first is confirmed too; the refused verdict is then listed in `refused_confirmations` and `candidate` is the first case.
- `program`: for a witness, `{id, fragment, file, premises, confirmed}` (`confirmed`: kink confirmed it; false with `--no-confirm`); absent when kink refused every candidate. `id` is `<template>-fz-<8 hex of kink's program digest>`. `fragment` is the `[[program]]` table as TOML: the instantiated text as `text`, the template's start sort and variables (each binding as instantiated: a `config-var` hole's value, or a span hole's value inside the binding's text). `file` suggests where to write the text instead. `premises` lists every assumed name, genuine ones flagged, and whether `FLOW.toml` names it already.
- `stopped`: `null` for a witness; `budget` (no witness, and the budget was spent: kink-flow runs the blind proposer alone, which never runs out, so k-rust-fuzz's ending with every proposer exhausted does not occur; `action` advises raising `--cases` or `--work` exactly when the statement says neither that coverage stopped growing, the embedded report's `totals.coverage-last-grew` long before its last case, nor that the mutant may not terminate on some case, `totals.diverging`, which one such case among many is enough for; otherwise it points at the template and its holes, since the statement then says more cases are unlikely to reach a new rule, or that a case may never end and no bound is suggested, although more cases with other hole values may still find a witness), `domain-exhausted` (no witness, and every assignment of the holes ran, each hole having finitely many values: more cases cannot help; the embedded report's `totals.domain`), `client-refused` (no witness in the budget, kink's rules refused candidate hits inside the campaign, and no hit the filter accepted was lost to the fuzz's confirmation: none was a witness kink's rules accept, which is no sign of survival; otherwise the job stops `budget` with the warning; the warning `client-refused` counts them per cause, and the embedded report's `client-refusals` give each cause's first case), `rejected-out`, `time-limit`, `stack-stops` (no witness: the last `--stack-stops` cases in a row each stopped for lack of native stack; `action` gives the advice of the run's `stack-stop` reason when each of them recursed on the mutant of a kill, a mutant that ends, a replacement or dropping the mutation, and never a larger budget), `open-stops` (no witness: the last `--open-stops` cases of a kill job each ended, on the mutant, holding a term not shown to exist; `action` gives the advice of the run's `open-application` reason, a program or hole range whose runs do not reach the application, a replacement or dropping the mutation, and never a larger budget; a `budget` stop every case of which was so says the same instead of advising more cases), `equivalent` (the two definitions denote one theory: equal execution digests and equal program assembly), `assembly-mismatch` (a witness kink's assembly does not reproduce: nothing offered), `unconfirmed` (kink's own code refused every candidate: nothing offered), `not-comparable`, `aborted` (`action` names the fuzz outcome's `kind`: a failed solver prelude, a solver that did not start, or backends that did not rebuild after a crash) or `refused`.
- `action`: the next step.

**Confirmation** (fz26 KF-T4). Unless `--no-confirm` is given, each candidate whose assembly matches is confirmed by kink's own code on an overlay of the flow held in memory: its `[spec]`, with the flow's `assume_joined` and the command line's `--assume-joined` names, its `[budget]`, `[coverage]` at its defaults (a rule job reads the rule's `matched_by` and `fired_by`, which no `[coverage]` value changes, so a section `coverage` would refuse does not stop it), and the fragment as the only `[[program]]`, with a fresh scratch cache under the system's temporary directory, removed on every path. A kill is confirmed when `run` kills the mutation with the fragment as killer; a rule job when `coverage` gives the fragment class `comparable` and lists it in the targeted rule's own `matched_by` (`fired_by`), the entry of the authored rule the job resolved (a listing under any other rule is `not-listed`), with status `matched` or `not-matched` (`fired` or `not-fired`); a fragment that is not comparable has status and reason `not-comparable`, since `coverage` counts it under no rule, whatever its run matched or fired. The confirmation is at the authored rule's granularity, as `coverage` lists programs: a rule given as a 64-hex id is confirmed when the program matches (fires) the authored rule that wrote the id, whichever of that rule's compiled axioms it matched; a rule that compiles to several rewrite axioms is refused when named by its position or label (`several-rewrite-ids`), and given one of its ids, `confirmed: true` says that the authored rule is listed, not that this axiom was; a pattern when `query`, asked with `programs = [fragment]`, confirms the claim. Things the fuzz does not judge decide here: kink's end check (TV-01, which refuses some domain values the fuzz's data judgement accepts), `work_factor`, the exclusions kink reads on a run. There is no seed retry (`--attempts` is a usage error). Confirmation costs one kink run of the one program (a few seconds), outside `--time-limit-ms`; a kink time-out in it depends on the host.

To use a witness, add every premise `FLOW.toml` lacks to `[spec] assume_joined` and append the fragment; then `kink-flow run` (or `coverage`, or `query` with the program claimed) decides it again on the whole corpus, and a `run --lock` of the whole list records it as the killer.
In either profile, while no `time_ms` bound fires, that command gives the verdict the confirmation gave: each program's outcome is independent of the programs run before it (under Z3 every solver query is resource-bounded, so a backend whose solver caches are warm answers it as a fresh one does), and under FirstKill a kill by the fragment is a kill of the corpus (another killing program may be named the killer).
A `time_ms` bound depends on the host in every profile, so a program near it can time out in one command and finish in the other.

Exit status ("Exit status"): 0 when the job has its answer (`stopped` is `null`, a witness, or `equivalent`, a proof that no input kills the mutation);
1 for a witness of a kill job whose mutation expects to survive (`job.expect` `survive`) that kink confirmed (`program.confirmed`) and whose kill needs no premise `FLOW.toml` lacks (every `program.premises` entry `in_flow`): it refutes the expectation, and the `action` says that the program is one on which what the edit changes is observable;
3 when the search ended without a witness kink accepts (`budget`, `domain-exhausted`, `client-refused`, `unconfirmed`, `assembly-mismatch`, `stack-stops`, `open-stops`, `time-limit` or `cancelled`): the job asks whether some input witnesses it, and the caller retries with more cases or time, other holes or another template (`domain-exhausted` says only that this template's holes hold no witness); and for any other witness of a mutation expected to survive (unconfirmed under `--no-confirm`, or resting on a premise the flow lacks), which neither refutes nor confirms the expectation;
2 when an input, the template or the mutation is refused (`refused`: the exclusions and the up-front assembly check included), the generated hole values are mostly rejected (`rejected-out`: they do not read back or violate their sort, so the holes must be fixed, and more cases cannot help), the campaign is `not-comparable` or it `aborted`, or on a usage error (a template, mutation or pattern id that names nothing, an option given twice, two jobs, `--attempts`, or `--assume-joined` with `--pattern`).
`krust fuzz` agrees on a witness (0), a refused campaign and a usage error (2); it exits 1 for every campaign that ends without a witness, where this command exits 3 for a search that has no answer, 0 for `equivalent` and 2 for `not-comparable` and an aborted campaign (docs/fuzzing.md, "`krust fuzz` on its own").


## Admitting a case found elsewhere: `kink-flow admit FLOW.toml FILE... [--found-by TEXT] [--reason TEXT] [--cache DIR] [--mutations MUTATIONS [--lock FILE] [--only ID]...] [--compare] [--progress]`

Asks what the flow says of each candidate case, a case another tool found (an implementation-side fuzzer: cargo-fuzz, LibAFL, bolero, proptest) or a person wrote, and what adding it to the corpus would discharge.
Such a case matters to the corpus only once the specification has said what it is, and the command is where kink says it.
It writes nothing but, with `--compare`, the implementations' answers in the cache.
The site's guide [Fuzzing an implementation](../../../docs-site/src/pages/verification/implementation-fuzzing.mdx) walks through the round trip from an implementation fuzzer's find to a case.

Each FILE is a case document, of one case or of named cases ("Programs from a pattern"), and each of its cases is one candidate.
A FILE is read by the flow's own case reader inside the case root ("The corpus root"): the files a case document's inputs name are relative to it and stay inside the root, so a FILE outside the root is no case of the flow.
It need not match a `cases` pattern.
A candidate's id is the id a `cases` pattern matching its document would give it (`cand/found.toml#two`).
A FILE the reader refuses (unreadable, no TOML, a malformed key, outside the root) has one row, `refused` at stage `case-document` with the reader's message, and the command exits 2: the question cannot be asked of a file that is no case.
A document given twice is read once.
A `[[program]]` of `FLOW.toml` has no `provenance`, so a program text is no candidate; at the K level a candidate binds K texts ("Programs from a pattern"), and one with a typed value is refused (`inputs`/`typed-inputs`).

Each candidate is admitted and run on the baseline as `coverage` admits and runs a program, and its row (`candidates[]`: `{file, id, class, cause, outcome, stage, reason, detail, ends, expectation, provenance, newly_discharged, fragment}`) says one of:

| `outcome` | Meaning |
| --- | --- |
| `refused` | Today's admission refuses it (`inputs`/`parse`, `inputs`/`input-value`, `inputs`/`expectation-value`, ...), with that `stage`, `reason` and `detail`. A refusal is an answer about the candidate and decides no exit status. |
| `accepted` | Its baseline is `comparable` and every end is accepted: reached at the corpus's stop, or of a declared `finished` class (compare's acceptance rule, "Acceptance"), and no path of the baseline's run takes an undefined step (beside one the outcome is `unknown`, reason `undecided`: the undefined step may reject). |
| `rejected` | Its baseline is `comparable` and every end is rejected by compare's acceptance rule ("Acceptance"): of a declared `refused` class, whatever else the definition declares, or a gap (`none`) where the definition declares a `finished` end (the front end says so, or some run of the corpus or a candidate ends at one); without one, a gap is not told from an end the run completed at, and the candidate is `unknown` (`no-finished-end`). `stage` is `end`, the stage at which the run rejected it, and `ends` gives each end's declared class, item and reason. A candidate that states it is rejected before it runs (a K case document, "Programs rejected before they run") is `rejected` at the stage it states where admission rejects it there (`reason` and `detail` the refusal's), and `accepted` where admission admits it, with its unmet `expectation`; a parse or input refusal of any other candidate is `refused`. |
| `unknown` | Neither is known, with the `reason`: a gap without a declared `finished` end (`no-finished-end`), an end with no declared class where the definition declares one, or one `undecided` or `overlap`; ends of both kinds; a baseline that is not `comparable` (`no-end` for `comparable-prefix`, else its class). A K flow reads the declared ends its `[[end]]` names ("Declared ends"); without a `finished` one and without `[stop]` every comparable candidate whose end has no declared `refused` class is `unknown` (`no-finished-end`). |

A candidate's `expectation`, where it has one its flow checks, is its row's in `coverage` ("Expectations").
The document is `schema: kink-flow-admit`.

`newly_discharged` lists the obligations the candidate's baseline run would newly discharge, each `{family, item}` (with `corpus_unknown`, the corpus cases whose cell on it is unknown, a case whose baseline is `timeout` or `unknown` among them, and which may discharge it too).
An obligation is one of the corpus's existential obligations as `prune` reads them ("Redundant programs"), among those a baseline run decides: the tier-1 coverage families (`rules`, `requirements` with the unique-cause level, `syntax`, `rule_windows`, `syntax_paths`), waived items' evidence (`waiver_arguments`) and the declared patterns (`patterns`).
A candidate newly discharges an obligation when its decided cell discharges it and no case of the corpus does; a pair obligation, when a pair over the corpus and the candidate discharges it and no pair over the corpus does.
The corpus is the flow's programs as it reads them now, without the cases of the candidates' own documents (a candidate already placed where a `cases` pattern matches it is judged as if absent), and each candidate is judged against the corpus alone, so the answer does not depend on the other candidates or their order.
The corpus record is not the reference: a lock does not list a covered obligation ("What decides a verdict"), so it cannot tell a newly covered obligation from one covered already.
Condition flips need mutant runs, which `admit` does not make, and so do the kills of a mutation list, which it makes only where `--mutations` names one (below): the document's `families` says of each family whether it was computed, and why not (`mutations` without `--mutations`, `flips`; `patterns` where the manifest declares none).
It is computed by one tier-1 `coverage` of the corpus followed by every candidate, and, for the patterns, by a `query` of the corpus alone and a `--full` `query` of the admitted candidates alone of the patterns the corpus does not discharge, each pattern asked without its claims (they name corpus cases).

With `--mutations MUTATIONS`, each admitted candidate is also judged on the mutation list, as `run` judges a case added to the corpus: each mutation's cell on the candidate alone (the mutation's row over an O that holds only the candidate, the cell `run --full` gives), under every projection `[run] projections` lists ("Kills under each projection").
The list is read and checked as `run` reads it, and one that does not decode, or names a projection the flow does not have, refuses the command (stage `mutations`).
Each candidate is judged by one `run` session of its own over the corpus and the candidate: a mutant's bound of polls has the corpus's largest baseline polls as its floor (`budget.work_factor`), so the candidate is judged under the floor `run` judges it under once added, and no other candidate moves it.
A candidate whose baseline is `comparable` is judged on every mutation; one whose met statement says the specification rejects it at parse (a K case document's `expect = { rejected = "parse" }`) is judged by each grammar mutant whose grammar parses it, its run alone deciding (`mutant-accepts`, "Grammar edits"), and no other mutant runs it.
Every other admitted candidate is run by no mutant, so it kills nothing, and its lists are empty.
Its row has:

| Member | Meaning |
| --- | --- |
| `kills` | `[{mutation, projection, direction}]`: each mutation its cell kills under each projection whose domain holds the candidate (a projection whose domain does not hold it gives it no cell, as `prune` reads it), in list order. `projection` is the projection's name, `default` in a flow that declares none (its one projection is the row). `direction` is a grammar kill's (`mutant-rejects`, `parses-differently`, ...) and null for a rule mutant. |
| `newly_killed` | The entries of `kills` whose mutation no case of the corpus kills under that projection today, each with `corpus`, the corpus's status of the mutation there (`survived`, `unknown`, `timeout`, `error`, ...; `not-recorded` where the record has no entry for it). |
| `kills_undecided` | `[{mutation, projection, status, reason}]`: each cell that is neither a kill nor an agreement (`unknown`, `timeout`, `error`, `undecided`). A status no program decides (`invalid-mutation`, `unkillable`, `equivalent`, `not-admitted`) is the mutation's, the same on every case, and is in no list. |

What the corpus kills today is read from `--lock FILE`'s `[run]` section where it is given (each row's status, or its entry's under each projection, as recorded: `admit` checks nothing, which `run --locked` does; a record of another definition, or with no `[run]` section, refuses the command at stage `lock`), and is otherwise computed by `run`'s first-kill search of the corpus alone.
Either way the corpus's killers are the candidates' sessions' recorded killers, so each session's own search starts from them, and those sessions' rows are never read for the corpus's verdicts (a candidate may kill first there).
`families.mutations` is then `{computed: true, reason: null, list, corpus}`, `list` the list's path as given and `corpus` `lock` or `run`.
`--only ID` (with `--mutations` only, repeatable) judges only the mutations it selects, as `run --only` selects them: a mutation's id, a generated grammar set's (every row of the set) or a row's; an id the list does not have is a usage error that lists the list's ids, as `run`'s is.
Each candidate's session and the corpus's kill search then run the selected mutations alone, so each row's lists and the corpus's verdicts are those of the selection, and `families.mutations` has `only`, the ids as given.
`--progress` prints a line on stderr as the tier-1 coverage starts and, with `--mutations`, as the corpus's kill search and each candidate's session start, each session then printing its rows as `run --progress` does (also without the flag when stderr is a terminal); stdout stays the document, which is the same without it.
A session whose specification is refused, or that a corpus error stops, refuses the command (stages `specification`, `mutations`); no kill decides the exit status.
Every session runs in the scratch cache with no lock and stores no report, so the flow's outcome records are read and none is written (the krs front end checks the list without its judge cache); each session admits the specification again, and a corpus program whose baseline timed out runs live again in each, as in any `run`.
A grammar mutation's cell is judged as a cell asked alone is ("Grammar edits"): its `direction` is the cell's under each projection (the row's in a flow that declares none).

With `--compare`, every `[[implementation]]` of the flow is run on each admitted candidate as `compare` runs it on a corpus program ("Comparing implementations: `kink-flow compare`"): the same request (under `kink-implementation/6` it names no `program`, so a candidate's request is the one a corpus case of the same inputs sends), the same views and domains, the same reading of the answer, `exhausted` and the failure kinds included.
It is one run of compare's own over an overlay that holds the candidates alone, so a candidate's verdicts depend on no corpus case and no other candidate.
A candidate is no corpus case: the committed answer records (`[[implementation]] answers`, "Committed answer records") are neither read nor written (but a memoized backend call's record, keyed by the call's bytes and not the program's, serves the candidate's same call, and a call with no record is made and kept nowhere, the row's `answer_source` `live`: "Memoized backend calls"), and no view waiver (`[[waiver]] check = "view"`) applies, since each names a corpus program, so a candidate's verdicts are plain; the flow's `[[check]]`s apply, and each check's row on the candidate is given (no check waiver applies, since each names a corpus program).
The answers are cached in the cache (`--cache DIR`, else `.kink-flow/`) and read from it as `compare` caches them (an implementation that declares `identity`), so a second run of the same candidate reads its answers (`cached: true`, `answer_source: "cache"`).
Each admitted candidate's row then has `compare`:

| Member | Meaning |
| --- | --- |
| `rows` | compare's `rows` of the candidate, one per implementation, each with its `views` verdicts, `answer`, `failure`, `cached` and `answer_source`, as `compare` writes a corpus program's. |
| `checks` | compare's `checks` rows of the candidate (`holds`, `does-not-hold`, `inconclusive`); empty where the flow declares no `[[check]]`. |
| `summary` | compare's `summary` counted over `rows` and `checks` alone. |
| `not_run` | null, but for a candidate that states that the definition rejects it before it runs and that admission admits (its statement unmet): it runs nothing, so no implementation is asked, `rows` and `checks` are empty, and `not_run` is `{reason: "unmet-statement", detail}`. A candidate whose met statement says it is rejected before it runs is asked, as compare asks such a corpus program. |

A refused candidate has no `compare`, as it has no `kills`.
A `different` or `could-not-apply` verdict and a check's `does-not-hold` are the answer asked of the candidate and decide no exit status, where `compare` makes them status 1; a verdict that could not be asked (status 2: a failure such as `spawn`, `unavailable` or `malformed`, a reason the corpus or declaration must change) or was not decided (status 3: `exhausted`, `timeout`, an undecided reason) joins the command's status as `compare` joins it.
A required view's `pending` does not: a snapshot view, or a metric view judged against its baseline ("Snapshot views", "Metric views"), is `pending` where no value or baseline is accepted for the program, and a candidate has no accepted past, so the view asks nothing of it; the row keeps `pending` as compare writes it, and `summary` counts it. A snapshot that cannot be read (`snapshot-unreadable`) or a metric not measured is `not-compared` and keeps its status.
A flow with no `[[implementation]]` refuses the command before any candidate runs (`refusal: {stage: "admit", reason: "no-implementation", detail}`), and so does a flow whose front end cannot compare an implementation or one of whose `identity` files cannot be read (stage `compare`, with compare's reason and detail); whatever else refuses `compare` (a declaration) refuses the command at stage `compare` once the candidates have run.

`fragment` is each admitted candidate (every outcome but `refused`) as a document of one case, the TOML text to save under the root: `provenance` first, as one inline table (`provenance = { found_by = "...", reason = "..." }`), then the case's other plain keys (`start_sort`), then `inputs`, `expect` and `expect_for` as its document states them.
`provenance` is the candidate's own with each member a flag gives replaced by the flag's value (`--found-by` for `found_by`, `--reason` for `reason`, each a nonempty text), and absent where neither gives one ("Provenance").
Paths in the inputs stay as written, relative to the file the case is written in, so the fragment reads the same saved beside that file.
`admit` minimizes nothing: minimizing a candidate is the finder's job (cargo-fuzz `tmin`, LibAFL's minimizers), against an objective of the implementation kink cannot evaluate.

The command writes nothing: no case file, lock, report, committed answer record or cache entry, but with `--compare` the implementations' answers in the cache (`implementation-answers/`).
Every manifest it runs is an overlay held in memory, and every run uses a scratch cache directory, removed on every path, seeded with a symbolic link to each file of the flow's cache (`--cache DIR`, else `.kink-flow/`), so stored records are read and not recomputed (`corpus.cached` counts the corpus cases whose record was read).
A store publishes a record by renaming a file over its path, which replaces the link and never its target, so nothing under the flow's directory or the corpus root changes, nor anything of the cache but those answers, and no later command's verdict does: the first `coverage` of a corpus that holds the saved case runs it, and a cached answer only spares a later `compare` of the same request its run.
A manifest or specification that is refused, a declared `krs` patterns package that cannot be compiled, and a query the command could not ask refuse the command (`refusal: {stage, detail}`, exit 2).
Otherwise it exits 1 where a candidate's expectation is `does-not-hold`, else 3 where an outcome is `unknown` or an expectation `inconclusive`, else 0, each joined with what `--compare` could not ask (2) or did not decide (3).

## Comparing implementations: `kink-flow compare FLOW.toml [--only NAME]... [--lock FILE [--locked]] [--jobs N|auto [--memory-reserve GIB]] [--cache DIR] [--explain [--mutations MUTATIONS]] [--output json|text|verdicts]`

`KINK_FLOW_PROGRESS=1` (any value but empty or `0`), for `run`, `coverage`, `compare` and every other command that runs the definition's baselines, writes one stderr line when each live baseline run starts and one when it ends (`kink-flow progress: baseline <program> start` / `end after <ms> ms`), so a command that never ends names the program it is on. It is diagnostics only: no run, document, key or record changes.

A corpus states what its system does on each of its programs.
Another implementation of the system (an emulator, a hardware model, a port) is compared with the definition over the same programs, inputs and `[stop]` by declaring it in `FLOW.toml`; a program added to the corpus is compared with no other edit.

```toml
[[implementation]]
name = "rust-cpu"                       # unique among the implementations
command = ["bin/cpu", "--kink"]         # argv: a first word with a `/` is relative to FLOW.toml's directory, else looked up on PATH
given = "start"                         # "start": the definition's start besides the inputs; "inputs": the inputs alone
omits = ["k", "ei_pending"]             # optional: the cells the implementation does not state
identity = { file = "bin/cpu" }         # optional: the file whose digest names its build (or `{ files = [..] }`)
answers = "answers"                     # optional, with identity: its answers as committed records beside FLOW.toml
time_ms = 30000                         # optional; default budget.time_ms
memory_mb = 16384                       # optional: the peak memory of one run, in MiB, which --jobs reserves
serve = ["bin/cpu", "--kink", "--serve"] # optional: argv of a server that answers many rows ("Serve mode")
views = [
  { name = "writes", views = { bus = "WritesView" }, observer = "pkg:views", required = true },
  { name = "accesses", views = { bus = "AccessesView" }, observer = "pkg:views" },
  { name = "boundary", channels = ["boundary"], required = true },   # a trace view
  { name = "accepts", kind = "accepts", required = true },            # an acceptance view
]
```

| Key | Meaning |
| --- | --- |
| `name` | The implementation's name, which rows, `--only` and the documents use; nonempty and unique. |
| `command` | A nonempty array of nonempty strings: the executable and its arguments. It runs in the manifest's directory. |
| `given` | `start` or `inputs` (below, "The protocol"). Required. |
| `omits` | The cells the implementation does not state, by the front end's cell names (krs: Rust field paths). Every other observable cell must be in each answer, or the answer is malformed, naming the cell. A view that compares an omitted cell is `not-compared` (`omitted`). Default: none. |
| `identity` | `{ file }` or `{ files = [..] }`, each file relative to the manifest's directory: the document names its SHA-256 (`implementations[].identity.sha256`), the build its answers are cached under and its lock rows name ("The record and the cache" below). For `{ file }` it is the file's digest; for `{ files }`, a nonempty list without repeats, the digest of the canonical JSON array of the files' digests in the order written (an adapter beside a pin file naming the build it runs, for instance), so a change of any file or of their order is another build. Both forms are in the document as written. Either may add `env = [..]`, a nonempty list of environment variables without repeats, each naming by an absolute path a file the answers depend on that the flow does not hold (a native module an adapter loads, rebuilt outside the flow, such as the k-rust binding): the digest is then that of the canonical JSON object `{files, env}`, `files` the digest above and `env` the array of the named files' digests in the order written, so a rebuild of a named file is another build by itself; the declaration in the document and the lock name the variables, never their paths (only a refusal's detail names the path it could not read), so the key is the same on every host holding the same bytes, and an identity without `env` keeps its digest. The files are read once, when the command starts; an adapter inherits kink's environment, so it loads the file kink read. Absent: the implementation runs on every command. A file that cannot be read refuses the command (stage `implementation`, reason `identity`, naming `identity.file` or `identity.files[i]`), and so does a variable that is unset, empty, not valid Unicode or a relative path (`identity.env[i]`: an adapter runs in the manifest's directory, so a relative path could name two files). |
| `answers` | A directory relative to the manifest's: the implementation's committed answer records, read before the cache and written by `compare` for every answer that has none ("Committed answer records" below). It needs `identity`, whose digest keys each record, and refuses a view of a host-dependent metric, whose answers are never recorded (both at decode, key `implementation[i].answers`). It is in the declaration's value only where written. Absent: no record is read or written. |
| `time_ms` | The wall clock that cancels one run of the implementation; positive. It decides no verdict (below). Default `budget.time_ms`. |
| `memory_mb` | The declared peak memory of one run of the implementation, in MiB; a positive integer. `compare --jobs` starts a run only when the host's memory holds it beside the runs in flight (below, "Runs at once"). It decides no verdict, and is in no digest or key: no answer key, request or record names it. It is in the declaration's value only where written. Absent: 0, so a run is admitted on the reserve alone, and with `--jobs` above one the document names the implementation in `admitted_on_reserve`. |
| `serve` | A nonempty array of nonempty strings, as `command`: the argv of the implementation's server, one process that answers many rows, each exactly as a run of `command` answers it ("Serve mode" below). `compare` and `compare --fill` then ask each row of one of a pool of servers instead of starting `command` per row. It decides no answer and is in no key, digest, record, lock or the declaration's value: a record or cached answer a server made answers a run of `command` and the reverse. Absent: every row is a run of `command`. |
| `views` | A nonempty array of views, each `{name, required, compare, views, observer}`: `name` unique among the implementation's views; `required` a boolean, default false (a view that is reported only); `compare` the cells it compares (default: every observable cell the implementation states); `views` a function by cell, applied to both sides' values before they are compared; `observer` the definition the functions are evaluated in (default: the definition). `compare`, `views` and `observer` are the front end's, resolved as an expectation's are ("Expectations"); a view that does not resolve refuses the command (stage `implementation`, reason `declaration`). `views = [{ name = "end", required = true }]` compares every cell the implementation states (where that is no cell the corpus's ends keep, the view is `not-compared`, `compared-nothing`). A view with `channels`, a nonempty array of channel names of the flow's `[observe]` without repeats, is a trace view (below, "Traces"): it has `name`, `required` and `channels` only, and compares no cell. A trace view in a flow with no `[observe]`, with no channel, or naming a channel `[observe]` does not declare refuses the command (stage `implementation`, reason `declaration`), and so does one over a channel some component of which has no value with a document, naming the channel and the component: no implementation can state an element of it. A view with `kind = "accepts"` is an acceptance view (below, "Acceptance"): it has `name`, `required` and `kind` only, and compares whether each side accepts the program; another `kind`, or an acceptance view with another key, does not decode. A view written `{ projection = NAME, required = BOOL }` names a projection of the flow ("Projections"; `default` when the flow declares none): its name is the projection's, it has no other key, and it compares what the projection observes, an `end` projection as an end view (with its `compare`, `views` and `observer`; without `compare`, every observable cell, so an implementation that omits one is `not-compared`, `omitted`, under the view), a `trace` projection as a trace view and an `accepts` projection as an acceptance view; a view naming no projection of the flow, or an `end` projection with `channels` (a view compares an end or a trace, not both), does not decode. Where the projection has a `domain`, the view applies to the programs of that domain only: on another program it is `not-compared` (`outside-domain`), and the implementation is asked only for the views that apply (not at all where none does: its row has no `request_sha256`). A view written inline is an anonymous projection, read as before, and applies to every program. |

No run of the definition reads an implementation, so `[[implementation]]` is in no digest or cache key of the definition's runs, and every other command ignores it but `check`: an implementation promises `compare` verdicts, and `check` asks before anything runs whether every verdict the corpus promises is possible, so its document's `implementations` gives each declared implementation `ok`, or `refused` at the stage and with the reason and detail `compare` refuses it with (kink-flow `compare::front_end_compares`, the one rule both apply), and a refused one is a question that cannot be asked (exit 2). Its `checks` does the same for each declared `[[check]]` (`{check, outcome, stage, reason, detail}`, refused at stage `check` as `compare` refuses it, `compare::checks_compare`; "Checks between subjects").
It concerns `compare` and `accept` alone, so `check` still admits the specification, parses the programs and resolves the mutations as it does without it, as `run` reads them.
kink-flow's own front end reads K terms, so on a K flow `compare` compares an implementation given `inputs` by its acceptance and metric views and by end views of K cells stated as K text ("Comparing implementations on a K flow"), and refuses every other, which `check` reports refused (`implementation`, `unsupported-front-end`); a flow that declares none has nothing to compare (`no-implementation`).

### The protocol

The protocol is `kink-implementation/6`, the one contract between kink and every implementation: every request carries its name, so an adapter can refuse a request of another protocol, and every answer is read by it. FLOW.toml names no protocol: an `[[implementation]]` that writes `protocol` is refused at decode, naming the one protocol.
`/6` replaced `/5` by requiring `readings` in every answer (below): an adapter learns what to answer only from the request's `protocol`, so a required member under the old name would have broken adapters with no signal, and an answer of `/5`, which has no `readings`, is `malformed`.
kink runs the implementation's `command` once per program (in the manifest's directory), writes one JSON request on its stdin and closes it, and reads one JSON answer from its stdout.

The request is an object:

| Key | Meaning |
| --- | --- |
| `protocol` | `"kink-implementation/6"`. |
| `inputs` | The program's inputs as typed values, by input name: under krs, each typed input decoded at its parameter's declared type and written as its canonical document by the parameter's Rust name, and a program file bound to the main parameter as its value (a `Bytes` document, or `{"$text": ..}` for a text program), so the request is a function of the values, never of the files that hold them. |
| `stop` | `{count}`, the program's stop count (its `stop_count`, else `[stop] count`), when the corpus has a `[stop]`: the implementation stops where the corpus's stop is, by its own meaning of it. |
| `start` | Where `given = "start"`: the definition's start for the program, the state of its depth-0 run (its initializer evaluated), every cell stated, in the definition's cell vocabulary (krs: an end document's `cells`, by Rust field path, values as documents of the typed encoding). |

A request names no program: an answer must be a function of what the request states, and a program's id is the corpus's name for it, not an input. So an answer and its cached record survive a rename of the case, and an implementation cannot answer by name.

The answer is an object of `end`, `readings`, optionally `picks` and `assumes` (below), and the members its word takes (a `could-not-apply` answer's optional `class`, below, included), and no other key:

| `end` | Meaning | Also |
| --- | --- | --- |
| `stopped` | the run reached the corpus's `[stop]` | `cells`: its end's cells, in the definition's cell vocabulary, required where the implementation declares an end view; `observations` (below, "Traces"); `metrics` (below, "Acceptance") |
| `final` | the run ended on its own | as for `stopped` |
| `horizon` | it stated the positions asked and has not ended (below, "Traces") | `observations`, and no `cells` |
| `rejected` | the implementation rejects the program (below, "Acceptance") | `message`, `refused`, `observations`, `metrics` |
| `could-not-apply` | the implementation cannot apply the program as given | `reason`, a nonempty string; optionally `class`, one word (below) |
| `unavailable` | the implementation is not set up on this host (below) | `reason`, a nonempty string |
| `exhausted` | the run spent the implementation's own budget (below) | `reason`, a nonempty string |

An implementation never names a rule label or states the computation (the `k` cell): those are the definition's internals, which no other implementation knows.
kink names the definition's own end by the same words: an end some path of the program's baseline run reached at its last stop event is `stopped`, one every path reached on its own is `final`; without `[stop]` every end is `final`.
An answer refuses every other key, so an implementation that writes one is told so rather than silently half-read.

Every answer, whatever its `end`, has `readings`: a JSON array of the ids of the readings its run took, each `kk:<entry dir>#<reading>`: `kk:` and the catalogue entry's directory name, its full id as a waiver cites one under `[citations] form = "kk"`, then `#` and the `name` of one of that entry's `[[reading]]` tables in its `entry.toml` (`kk:t440-hookless-token-dv#distinct-elements`), each id once; `[]` says the run took none. A reading of one point of an entry of several open points (KCore's registry row carries `point`) is `kk:<entry dir>/<point>#<reading>`, the point lower-case words and digits joined by hyphens.
An input-level hypothesis the request's document rests on is listed alike (`kk:t439-kompiled-start#initializer-value`).
It is required for every end word because each says what the answer rests on: the observed run of `stopped`, `final`, `horizon` and `rejected`; the judgement of `could-not-apply`, which a reading can decide; the run up to its budget of `exhausted`, which is cached as the build's answer; and, for `unavailable`, normally `[]`, so that an answer without it is always one of another protocol.
A missing member, one that is not an array, or an element that is not such an id or repeats one makes the answer `malformed`, a failure (status 2), never a verdict.
No comparison reads `readings`, and neither does the row's `answer` or a snapshot: no verdict changes with them.
Where two subjects' answers differ and their lists differ too, the difference carries both, sorted: `readings: {definition, implementation}` for a view's `different` (the definition's side is the readings its baseline's ends state, those of the leaves of k-rust's result that reached them, which a strict-mode run, the one kink runs, never takes), `readings: {first, second}` for the `kink-answers/1` difference of two implementations in a check's `does-not-hold` (`detail.difference`, the sides named as the difference names them).
A lock records no readings: a `[[compare.verdict]]` row's `difference` is the difference without them, and a `[[compare.check]]` row records no difference, so an answer whose readings alone change leaves the `[compare]` section's bytes as they were and `--locked` passes.

Any answer, whatever its `end`, may also have `picks`: a JSON array of `{row, pick}`, each `row` the name of a row of KCore's registry and `pick` the name of the reading the run took there, both nonblank strings, no other key, each entry once.
A registry row whose point the definition decides `rest` names no value there, so an implementation that answers such a program picks a value of its own (krust in default mode does, and records the pick by name); a pick is never a reading of the definition's text, and an entry by itself says the definition names no value at that row.
kink checks the form, never that the registry holds the row or the reading.
The member is optional and `/6` keeps its name: an adapter that never picks leaves it out, which says the same as `[]`, so its answers read as before.
A `picks` that is not an array, an entry that is not such an object or repeats one, makes the answer `malformed`, as a malformed `readings` does.
No comparison reads `picks`, nor the row's `answer` or a snapshot: no verdict, status or explanation changes with them.
A view row judged against the definition carries them as `registry: [{row, pick}, ...]` (sorted) where they bear on it: on a gap the definition leaves (`incomplete`, below, "Incomplete ends"), and as an annotation on a `different` row ("Explaining a difference"); a check row carries each implementation subject's as `registry: {<subject>: [{row, pick}, ...]}` beside its classes ("Checks between subjects").
A lock records no `registry`: a `[[compare.verdict]]` and a `[[compare.check]]` row are made of named members of the row, and `registry` is none of them, so an answer whose picks alone change moves no lock row.

Any answer, whatever its `end`, may also have `assumes`: a JSON array of nonblank strings, each the name of a hypothesis the implementation's adapter adopted to make the run possible, each name once (the one in use is `free-constructors`: every symbol that is not a function is read as a free constructor).
It names hypotheses only, never a rewrite or any other part of the run; kink keeps no vocabulary of the names and checks the form only, since the corpus owns them.
The member is optional and `/6` keeps its name: absent says the same as `[]`, no hypothesis, so an adapter that adopts none, or was written before the member, answers as before. An adapter states it wherever its answer rests on a hypothesis, a `could-not-apply` included.
An `assumes` that is not an array, an element that is not a nonblank string, or a name listed twice makes the answer `malformed`, as a malformed `readings` does; an `unavailable` or `exhausted` answer, a failure and no answer, keeps none of it.
It is evidence, not part of any verdict: no comparison reads it, nor the row's `answer`, a key or a snapshot, so no verdict, status, check split or summary count changes with it.
The document's row states it beside the answer as `assumes: [name, ...]`, sorted, where it is nonempty; a check row carries each implementation subject's as `assumes: {<subject>: [name, ...]}` beside its classes, and never in the lock's check row.
A `[[compare.verdict]]` row records it ("The record and the cache"), since what an answer rests on is evidence the record keeps beside the outcome; the cache keeps it as part of the answer's text.

A `could-not-apply` answer may also have `class`: a nonblank JSON string with no whitespace, the one word its adapter states for what kind of could-not-apply it is (the words in use: `backend-refused`, `aborted` (a signal death or abort on the input, site not claimed), `backend-internal-error` (an abort at a site known to lie in the backend's own logic), `adapter-cannot-hold-constrained-final`, `adapter-refused`).
It is a stable word, not prose: `reason` says in the implementation's own words why, and may change with no change of meaning, while `class` names the kind. kink keeps no vocabulary of the words and checks the form only, since the corpus owns them, and never derives a class from `reason`: the adapter states it, or the answer has none.
The member is optional and `/6` keeps its name: absent, the answer states no class, so an adapter written before the member answers as before.
A `class` that is not a string, is blank or holds whitespace makes the answer `malformed`, and so does a `class` beside any other `end` (`stopped`, `final`, `horizon`, `rejected`, `unavailable`, `exhausted`), where it means nothing.
It is evidence, not part of any verdict: no comparison reads it, nor the row's `answer`, a key or a snapshot, so no verdict, status, check split or summary count changes with it.
The document's row states it beside the answer as `class: word`; a check row carries each implementation subject's as `class: {<subject>: word}` beside its `beside` entry, and never in the lock's check row (it is not the row's `classes`, which are the check's classes of agreeing subjects).
A `[[compare.verdict]]` row records it ("The record and the cache"), as it records `outcome`; the cache keeps it as part of the answer's text. `compare --fill` counts each implementation's `could-not-apply` answers by class ("Filling the answers").

One process runs per program: a failure is then a fact of one program, the protocol needs no framing, and the cost is one process start per program (milliseconds, against the definition's own run of the program).
The programs run one after another, in corpus order, each implementation in manifest order.

A run that does not give an answer is a failure of the implementation, not a verdict: its row has `failure`, `{kind, detail, exit_code, stderr}` (its stderr whole up to 4000 bytes, else its first and last 2000 bytes with the count of those left out between), and no view verdicts.
`kind` is `spawn` (the command cannot be started), `exit` (it exited with a status other than 0, or a signal ended it; an answer it printed is not read), `malformed` (its stdout is not one JSON answer, or `cells` names a cell the definition does not declare, holds a value of another type, or leaves out a cell `omits` does not name, or its `observations` is no record of the channels asked), `unavailable` (its answer says that it is not set up on this host, below; `detail` is its `reason`), `exhausted` (its answer says that its run spent its own budget, below; `detail` is its `reason`) or `timeout`.
The clock only cancels: a run that has not closed its stdout and stderr when `time_ms` has passed is killed, and is `timeout`, no answer on this host (once it has closed them, its answer is complete, and kink waits for it to exit); the clock never decides a verdict, which only an answer does.

### Traces

An end view compares where a run ends.
A trace view compares what a run does on the way: the elements of the flow's `[observe]` channels ("What a run observes"), which the definition's baseline run of each program records, against the elements the implementation states for the same channels.
So a program that never ends, or that the corpus's bounds cut, is compared up to where the definition's run was cut.

What a trace verdict is:

- It is a test of one build of the implementation, on the corpus's programs, up to the horizon the verdict names.
  It says nothing of another program, of a longer run, or of another build.
- kink compares the two sides' elements at equal indices.
  That the implementation's element `k` is its state at the definition's point `k` is the implementation's claim, which kink does not check; every trace row says so (`correspondence: "implementation-claim"`).
- Nothing here relates two K definitions, and no verdict of this command is a proof.
  A wrapper around `krs run` (or another K tool) declared as an `[[implementation]]` is not a supported way to compare two definitions: the correspondence of their points would be the wrapper's claim, and the verdict would still be a test of some programs up to a horizon.
- An implementation leg where krust answers a corpus program's own text directly (krust-direct) must apply k-rust's whole-text answer (`TextAnswer`) as krust's command line does: a text with a sentence decided false answers no model, and one with a refused undecided sentence is refused. That leg is the KRS adapter's (`adapters/krust-direct.mts`, on the napi binding), not kink-flow code; kink-flow's own runs only report the answer ("The definition's whole text").

Where the implementation declares a trace view and the program's baseline has one path, the request also has `observe`:

| Key | Meaning |
| --- | --- |
| `observe.channels` | One object per channel the implementation's trace views name, without repeats, in `[observe]`'s order (the point classes, then the logs). |
| `name` | The channel's name. |
| `kind` | `point` or `log`. |
| `components` | A point class: `[{name, type}]`, the keys of an element's value in the class's order (krs: a cell's Rust field path, or a component's name), each with the type its value is a document at. |
| `element` | A log: `{type}`, the type an element is a document at. |
| `stutter` | A point class: `count` or `collapse`. |
| `filtered` | A point class: whether it has a filter (`when`). Stating only the points where the filter holds is then part of the implementation's claim. |
| `points` | A point class: `{before, after}`, its rule names as the manifest holds them, each list sorted. They say where the definition reads the channel, and are in the request so that a changed declaration is another request; an answer never names a rule. |
| `at` | A log: the point classes it is read at. |
| `positions` | How many indices from 0 the answer is asked to state: the number of elements the definition's channel holds where it is open after them (its run was cut), and one more where it is closed (the closure is a position, so an implementation that goes on can show its element there). Under `collapse` it counts collapsed elements. |

The horizon is the definition's: `[budget] max_depth` and `baseline_max_work` cut its run and `[stop]` ends it, and `positions` tells the implementation the result in elements, never in steps.
The implementation stops once every channel has its positions, or when it ends.

To a request with `observe`, the answer's words read so:

| `end` | Meaning | Also |
| --- | --- | --- |
| `stopped`, `final`, `rejected` | as above | `observations` |
| `horizon` | it stated the positions asked and has not ended; only to a request with `observe` | `observations`, and no `cells`: it has no end |
| `could-not-apply`, `unavailable`, `exhausted` | as above | no `observations` |

`observations` is there exactly when the request has `observe` and the answer ends, rejects or reaches its horizon.
It is a `krs-observations/1` document, the format `krs run --output observations` prints, read exactly: `{schema, channels: [{name, kind, elements, closed, open}]}`, the channels being exactly those asked, once each.

- Each element is `{index, depth, rule, side, value}`: `index` its position, `depth` the implementation's own count (cycles, instructions; it is shown in a difference and never compared), `rule` and `side` present and null (they name points of the definition), and `value` the element's value.
  An element the implementation cannot state has `undecided`, a string saying why, in place of `value`; under `collapse` the channel is known only up to such an element.
- A point's `value` is an object of exactly the class's components by name; a log's is its element.
- A channel ends `closed: "end"` (the run ended; `"undefined"` where its last step is undefined) with `open: null`, or `closed: null` with `open: {index, reason}`, `index` the number of elements stated: nothing is stated from there on.

Under krs, a value is a document of the typed encoding at its component's type, in any of the value's spellings: kink decodes each stated value at that type and writes its canonical document before it compares, so two elements are equal exactly when their values are (a map written as an object or as pairs, an integer as a number or as `{"$int": ..}`).
A value of another type, a component missing or unknown, a non-null `rule` or `side`, or a channel of another kind makes the answer `malformed`, named by its place (`channels[0].elements[3].value.pc`).
A `collapse` channel is collapsed after that, as the definition's is: an element equal to the last one kept is dropped, so an implementation may state such a channel at a finer granularity than the definition's, provided it only repeats contents.

**Choosing the points.**
A trace view tests something only where the two systems have a common notion of "the same moment".
Name point classes whose rules are boundaries in both systems (an instruction boundary, a frame end), not rules of the definition's own bookkeeping: where the definition takes two steps for what the implementation does in one, a `count` class over both rules has an element the implementation has no state for, and the first-difference report shows the offset at once.
Where the two differ only in how often a content repeats, use `stutter = "collapse"`.
Where the interesting behaviour is a sequence of events (bus writes, output), observe it as a log channel: its elements are the appended items, which do not depend on where either system is sampled.

### Acceptance: acceptance views and `rejected`

An acceptance view compares whether each subject accepts the program.
A specification usually rejects in the cheapest way (a generic error, a state where no rule applies) and an implementation with a diagnostic, so the two are compared on acceptance, and on the refusal where both state it; a diagnostic's text is the implementation's alone and is never compared.

- The definition accepts a program where every end of its baseline is accepted: an end reached at the corpus's `[stop]` (the end of the truncated system: a rejection ends the run before it), or one of a declared `finished` class ("Declared ends").
  It rejects it where every end is rejected: one of a declared `refused` class, or, where the definition declares a `finished` end, a gap (class `none`: no declared end holds where no rule applies).
  Where the definition declares no `finished` end, a gap is not told from an end the run completed at, so a program with one is `not-compared` (`no-finished-end`, status 2: the definition must declare its finished ends), unless its other ends are already of both kinds; its ends at the stop and its declared refusals still decide the programs they are every end of.
  Each end is read so on its own, whatever the definition declares about others: nothing about the stop or a declared refusal depends on a `finished` declaration.
  The stage is not observed: an input rejected by a parser and one a later layer rejects are both rejected.
  Ends of both kinds are `not-compared` (`several-ends`); an end whose class is `undecided` or `overlap`, or has none where the definition declares a `finished` end, is `not-compared` (`undecided`); a baseline the bounds cut is `not-compared` (`no-end`), and one that is not `comparable` as for every view.
  An undefined step's pre-step configuration is one of the listed ends (kink R1-UNDEF-REVERT), so a baseline some path of which takes one (its program row's `undefined_steps`) is judged on its listed ends alone, as any other. (Under kink27 R1-UNDEF the step was no listed end, and a baseline whose listed ends were all accepted was `not-compared` (`undecided`).)
- An answer `stopped` or `final` accepts the program, `rejected` rejects it, and `horizon` has not ended (it differs).
- An acceptance view is `equal` where both sides accept, or both reject and agree on the refusal's parts both state (below), and otherwise `different`, `difference` `{format: "kink-accepts/1", definition, implementation}`, each side `accepts` or `rejects`, the implementation's also `horizon` or `crashed`.
  It compares no cell: its `distance` is null.
- An end view of a program every end of which the definition refuses (of a declared `refused` class) is judged the same way: the definition states no end whose cells an answer could match, only that it rejects the program.
  Where the baseline also has an end of another class, the end view compares ends as before: where every end agrees on acceptance, an answer of another word differs (`kink-end/1`); where the ends are of both acceptance kinds (the acceptance view's `several-ends`), an answer that accepts or rejects in another word is among the definition's outcomes, so the end view is `not-compared` (`several-ends`), never `different`: it decides nothing the acceptance view cannot.
  Where the class of an end is not decided (the acceptance view's `undecided`), the definition may refuse the program there, and whether it refuses at every end may be undecided too, so the end view gives only a verdict every class of that end gives: a `rejected` answer is `not-compared` (`undecided`), never a word difference, since a rejection may be among the definition's outcomes; where no end is decided to be no refusal (every other end is of a `refused` class), an agreement of cells is `not-compared` (`undecided`) as well, since an end that may be a refusal states no cells an answer could match; a difference of cells and `horizon` stay `different`, as they differ under both readings.
- A program whose entry states that it must be rejected before it runs and that admission rejected there (class `rejected`, "Programs rejected before they run") is rejected by the definition, whatever the stage; it has no start, no run and no end.
  Its acceptance views and end views are judged by acceptance; a `rejected` answer's `refused` is compared with nothing, since a program with no end states no part of a declared class.
  A view that needs what the program does not have is `not-compared` (`rejected-before-run`): every view of an implementation given `start`, which is not asked; a trace view, since the definition has no run; and, for a program rejected at `input`, every view where the front end writes no document of its inputs for the request.
  A crash is `different` on its acceptance views, as on any program the definition rejects.
  A program whose statement is unmet (class `accepted`) runs nothing, so whether the definition's whole pipeline accepts it is not known: every view is `not-compared` (`definition`) and nothing is asked.

An answer `end: "rejected"` says that the implementation rejects the program, with an optional `message` (a string, the implementation's diagnostic) and an optional `refused`, `{end, reason}`, the definition's declared refused end the rejection is (krs: its item path, as a summary's `declared_by` names it) and, beside `end` only, its reason as a document at that end's reason type.
A `rejected` answer has no `cells` and no `reason`, and `observations` exactly as a `stopped` or `final` answer has them; `message` and `refused` belong to a `rejected` answer alone.
The front end reads `refused` in the definition's vocabulary (krs: as an end document's declared class, `class = "refused"` with its `end` and `reason`), so one that names no declared refused end, or a reason not of its type, makes the answer `malformed`.
Where the definition rejects the program, the answer's refusal is compared with each of its ends on the parts of their declared class both state (krs: `compare_ends` under a comparison of no cell, each end's class read as an expectation's comparison reads it): `equal` where it agrees with every end (the entry then has `refused`, the refusal's canonical document), `different` with the front end's difference where it agrees with none, `not-compared` (`several-ends`) where it agrees with some.
An end of no declared class (a gap) states that it has no declared end and no reason, so an answer that names a refused end differs from it.

An answer other than `could-not-apply`, `unavailable` and `exhausted` may also state `metrics`, an object of metric names (nonempty) to counts of its run, each a non-negative integer no greater than 2^63 - 1 (`1.0`, `-1` or a string make the answer `malformed`); a `could-not-apply` answer with `metrics` is `malformed`.
The request is unchanged: no request asks for a metric, so an implementation states the metrics it counts, and a view naming a `metric` projection measures one of them ("Metric views").
The row's `answer` reports `metrics` where the answer states them.

An implementation's run that fails with kind `exit` (a crash: a failure status, or a signal ended it) on a program whose acceptance the definition states is `different` on each acceptance view, the implementation side `crashed`: a crash is a defect of the implementation on that program, a function of the binary and the request (a signal an external kill sends is the one case it is not, which kink does not tell apart).
Its row keeps `failure`, which has `decided`, true where every required view has a verdict; every other failure (`spawn`, `malformed`, `timeout`) gives no verdict as before.
An undefined step's pre-step configuration is an end in the record ("Programs and the result cache"), so a run that takes one is judged on its ends as any run is.

### Not set up on this host

An answer may be `{"end": "unavailable", "reason": "..."}`, `reason` a nonempty string and no other key (no `cells`, `observations`, `metrics`, `message` or `refused`).
It says that the implementation is not set up on the host it ran on: a toolchain or an input it needs is missing there (a compiler not on `PATH`, a firmware image not built).
That is a fact of the host, not of the program, so it answers nothing about the program, and kink reads it as a failure of the run, kind `unavailable`, `detail` the reason, exactly as it reads a command that cannot be started (`spawn`): the row has no verdict, a required view's row has status 2 (fix the host or the declaration), and it is never `different`, as a crash is on an acceptance view, since nothing ran the program.
It is never cached, as no failure is: the next run on a host that is set up must ask, and does.
Under `--lock` the rows of the (implementation, program) keep their recorded values and `lock.failed` names the run with `failure: "unavailable"`, and `accept` leaves the case's snapshot as it is and gives it `not-accepted`, reason `unavailable`: in both, what `spawn` gives ("The record and the cache", "Accepting snapshots").

### Exhausted

- An answer may be `{"end": "exhausted", "reason": "..."}`, `reason` a nonempty string and no other key: the run spent a deterministic budget of the implementation's own (fuel, steps) before it ended, so it has no answer within that budget.
  That is neither a disagreement with the definition (as `could-not-apply` is) nor a fact of the host (as `unavailable` is): the budget is the implementation's, fixed by its command and build, so the answer is a function of the request and the build like every answer.
  kink reads it as a failure of the run, kind `exhausted`, `detail` the reason: no verdict on any view (never `different`, on an acceptance view either), status 3 for a required view (undecided: another budget may answer), cached under its key as any answer is, so a later run with the same identity, command and request reads it.
  Under `--lock` the rows of the (implementation, program) keep their recorded values, `lock.failed` names the run with `failure: "exhausted"` and `--locked` is `undecided`; `accept` leaves the case's snapshot as it is and gives it `not-accepted`, reason `exhausted`.
  A host-speed limit stays kink's own `time_ms`, a `timeout`, never cached: an adapter should not impose a wall clock of its own.
- On a K flow an answer states cells, and a refusal's reason, as K text ("Comparing implementations on a K flow" below).

`--output text` prints an exhausted run as `IMPLEMENTATION PROGRAM: exhausted: REASON`, the reason on one line and cut as a message is.

### Comparing implementations on a K flow

A K flow's terms are K terms: its cells are named by their K names and their contents are K text, and it has no typed encoding of the definition's values.
So kink-flow's own front end compares on a K flow what can be stated in K text, and refuses before anything runs, stage `implementation`, reason `unsupported-front-end`, the detail naming the implementation and the view, what needs typed values: `given = "start"` (the start as a document), a trace view (channel elements as documents), one of functions of cell values (`views`, `observer`), one of a snapshot projection (a value accepted as a document, where a K text has many spellings), one naming a projection without `compare` (every observable cell), and `omits` (every compared cell is one the view names or the answer states, so a cell left unstated is said by the view).
The one rule `compare` and `check` apply decides it (`compare::front_end_compares`, through `own_vocabulary::refusal`).

- The request's `inputs` are the program's K texts by configuration variable, without `$`, each `{"$text": ..}`, as krs writes a text program: its program text as `PGM` (a `file` read as the program is), each `variables` text, and each text its case document binds.
- An acceptance view compares whether each side accepts the program: the definition's side is read from its ends' declared classes (`[[end]]`, "Declared ends") and the stop, the implementation's from its answer's word. A metric view reads the answer's `metrics` alone. An implementation with no end view states no cells (none, or `{}`); any other `cells` makes the answer `malformed`.
- An end view compares K cells.
  It names its cells by K name (`compare = ["credit"]`), or, written inline without `compare`, compares every cell the answer states; the answer's `cells` maps each such cell to its content as K text, a JSON string (`{"credit": "3"}`).
  Each text is read by the reader `[expect] ends` reads a pattern with ("Expectations of a K flow"): `<cell> text`, a line break, `</cell>`, the other cells completed as in a rule, which must be a ground pattern of that cell (the cell's label applied once, no variable, `_` or `...` in its content).
  A text that does not read so makes the answer `malformed`, naming the cell and the reader's error (a term of another sort does not read, and a capitalised name that is also a token where it stands is refused as `ends` refuses it, so a token is written `#token("Lbla", "Name")`), and so does an answer that leaves out a cell a view names.
  The cell is compared with the definition's end as a ground expectation is ("Expectations of a K flow"): `equal` where the two contents have one canonical form, so equality holds up to the collection laws of the definition's maps, sets and lists and nothing else; `different` where they do not, or where either side applies a function of the definition, `difference` `{format: "kink-k-cell/1", cell, definition, implementation}`, the first cell that differs in the view's order and both contents as K text on one line, cut after 2000 characters, with `unevaluated` (`unevaluated f in the implementation's answer`, or `.. in the definition's end`) where a function made it different, or `no_value` (`no value: `_Set_` shares `SetItem(1)` in the implementation's answer`) where a set or map concatenation of that side, two of whose operands certainly share an element or a key, has no value, and `distance` counting the cells that differ; `not-compared` (`undecided`) where the definition's end holds the cell other than as a ground term and its match is not decided.
  A view written inline whose `compare` names no cell of the configuration refuses the command once the specification is admitted (stage `implementation`, reason `declaration`, naming the cell and the declared cells), as admission refuses a projection's (`result-cell-unknown`): the declaration is at fault, and no answer is asked.
  A view that names a cell the corpus's ends leave out is `not-compared` (`left-out`); without `compare` such a cell is not asked.
  A cell the end holds other than once (multiplicity `*`) has no one content: `not-compared` (`unreadable`).
  The definition's run with several ends is `not-compared` (`several-ends`): one answer against several ends is inclusion.
  An end view of a program the definition refuses at every end is judged by acceptance, as on every flow ("Acceptance").
- A `rejected` answer's `refused` is `{end, reason}`: `end` the K label of a declared refused end's function, as a summary's `declared_by` names it; one that names no declared refused end makes the answer `malformed`.
  Where the definition rejects the program it is compared with each end's declared class: the same refused end agrees, any other class (another refused end, a gap) differs, `{format: "kink-k-refusal/1", definition: {class, end}, implementation: {class, end}}`.
  `reason` may be K text, a JSON string: it is read by the same reader as a ground term of the result sort of the declared end's reason function (`reason = ..` of its `[[end]]`; an end without one states no reason, so an answer that gives one is `malformed`), parsed in a pattern whose condition is the sort's predicate over the text as a strict cast to the sort, and taken from that condition; a text of another sort, or one that states more than one ground term, makes the answer `malformed`.
  The answer's term is not evaluated: it is written in its canonical form, as a compared cell is. The definition's reason at each end of the same refused class, the value its reason function has there, is the definition's own computation and is brought to its normal form under the definition.
  It is compared only where both sides state a reason, as `refused.end` is: the reasons agree where their canonical forms are one term, and differ otherwise, the difference naming both reasons as kink prints them; a side that still applies a function differs too, the difference's `unevaluated` naming it (`"short by " +String "1"` is not `"short by 1"`: an answer states its reason's value), and so does one holding a set or map concatenation that has no value, the difference's `no_value` naming it. Where the definition's reason at the end is not decided (its function reads a cell the corpus's ends leave out) the reason decides nothing (`not-compared`, `undecided`).
  The canonical document of `refused`, which an agreeing entry and the lock hold and an `accepts` snapshot stores, has the answer's reason in its canonical form as kink prints it, so no order of a set or map in one reason changes the record.
  Under the class rule ("Declared ends") a reason that does not evaluate at an end makes that end's class `undecided`, so such a program's acceptance views are `not-compared` (`undecided`), and its end views give only what every class of that end gives ("Acceptance").
- Without a declared `finished` end the definition's acceptance of a program with an end off the stop of no declared class is not known (`not-compared`, `no-finished-end`), as for any definition ("Acceptance").

### Snapshot views

A view naming a snapshot projection ("Snapshots") judges the value the implementation's answer states against the program's snapshot, and nothing of the definition; its entry names the file, `snapshot`, relative to the flow's directory.

- `equal`: the value is the snapshot's.
- `different`: `difference` is `{format: "kink-snapshot/1", snapshot, observed, lines}`, both values and `lines`, a line diff (`-` a line of the snapshot only, `+` one of the observed value only, ` ` one of both) of the two documents as their files render them; `distance` is null.
- `pending`: no snapshot exists: no value is accepted, so there is no answer (status 3), never a failure.
- `not-compared` `snapshot-unreadable` (status 2): the file cannot be read, or holds no JSON document.
- `could-not-apply` is the implementation's answer as for every view, and a view outside its projection's domain is `outside-domain`.
- A crash (a failure of kind `exit`) is a value under a snapshot view of an `accepts` projection, judged as any other, and its row keeps `failure` (with `decided`, as for a crash's acceptance views); under one of an `end` projection it states no end, and gives no verdict, as every other failure (`spawn`, `malformed`, `timeout`) gives none.

A snapshot view is judged where the implementation is asked and answers: on a program whose baseline is not `comparable` (but for one the definition rejects before it runs, which is asked), or is a `comparable-prefix` and no trace view asks for it, nothing is asked and the view's verdict is the one every view has there.
A snapshot view of an `accepts` projection reads no acceptance of the definition, so whether the definition declares a `finished` end does not matter to it.

### Metric views

A view naming a `metric` projection ("Metrics") measures the value the answer's `metrics` states for the projection's metric, and nothing of the definition; the front end never sees it, since it compares no cell, so it makes no answer state `cells`.
Its entry has `metric`, and, for a deterministic metric, `snapshot`, its baseline file.

- `improved`, `regressed`, `stayed`: the value against the baseline in the projection's direction; `metric` is `{name, direction, value, baseline, change, exceeded}`, `change` the value less the baseline and `exceeded` whether a regression is beyond `max_regression` (null without one). A regression beyond it is status 1; every other is 0.
- `pending`: no baseline is accepted (status 3); `metric` has the value, and a null `baseline` and `change`.
- `measured`: a host-dependent metric, reported only; `metric` is `{name, value, host_dependent: true}` (status 0).
- `not-compared` `metric-unstated` (status 2): the answer states no value of the metric; `snapshot-unreadable` (status 2): the baseline file cannot be read, or is not `{metric, value}` of this metric.
- `could-not-apply` is the implementation's answer as for every view, and a view outside its projection's domain is `outside-domain`; a crash states no value and gives the view no verdict.

A metric view is judged where the implementation is asked and answers, as a snapshot view is.

### Waived views

The flow may waive one of an implementation's verdicts ("Waivers"):

```toml
[[waiver]]                              # top level, optional, any number
check = "view"
implementation = "kore-k"               # an implementation of the flow, by its name
program = "cases/c39/case.toml"         # a program of the flow, by its id
view = "kore-text"                      # a view of that implementation
cites = "kk:c39-kore-text-escapes"      # under [citations] form = "kk", a catalogue entry's full id
reason = "the definition's side is wrong here"
```

A case document is shared by every flow that includes it, and an implementation's name is its flow's, so a difference is waived where the implementation is, never in the case.

*A view waiver* (`[[waiver]] check = "view"`) is a claim about one verdict, the implementation's on `program` under `view`; its outcome is one of the waivers' ("Waivers"):

- `different`: the claim holds, `waived`. The verdict and its first difference stay as they are (the lock pins them as it pins any row, so a moved first difference is a lock difference), the entry has `waiver: {cites, reason, outcome: "waived"}` and the determination `waived`, and its status is 0 where a required view's `different` is 1. `--output text` prints `different (waived)` and the reason.
- `equal`: the claim is false: the waiver outlives its difference, `lapsed` (status 1, whether or not the view is required). Remove the waiver.
- any other verdict (`not-compared`, `pending`, `could-not-apply`, `agree-incomplete`, `incomplete`, a metric's), or none (the run failed, the view is outside its domain): `not-waived`, no evidence either way, with the row's own status. It is neither a pass nor a finding by itself.

A waiver naming no implementation, no program of the flow or no view of its implementation, and a second waiver of one (implementation, program, view), refuse the manifest.
The document lists every view waiver of a selected implementation with its outcome and verdict (`waivers`: `{check: "view", implementation, program, view, cites, reason, ticket, outcome, verdict}`), and `summary.waivers` counts the outcomes (`{waived, lapsed, not-waived}`); `--output text` counts them on its `verdicts:` line (`waivers: N waived, N lapsed, N not-waived`) and prints a waiver whose row has no verdict of its view (`waiver not-waived (no verdict)`).

### Checks between subjects

A `[[check]]` claims that some of the flow's subjects, the specification and implementations, give one value of a projection on every case of its domain: for instance a semantics run through a definition of KORE, a native implementation of KORE, and the specification itself.

```toml
[[check]]                               # top level, optional, any number
name = "answer-across-legs"             # unique among the flow's checks
projection = "answer"                   # an `end` or `accepts` projection of the flow
subjects = ["specification", "reference-k-kore-k", "kcore"]   # or "all"
relation = "equal"                      # optional: the one relation today
required = true                         # optional, the default: a split is a finding
# required = false                      # report-only, which then states why:
# reason = "the leg is a draft"
```

- `name` is nonblank and unique among the flow's checks, and none of the checks kink-flow answers itself (`expectation`, `obligation`, `view`, `mutation`, the words a waiver names them by, and every check of `reference/checks.toml`), so a waiver's `check` names exactly one check.
- `projection` names a projection of the flow (`default` where it declares none) of kind `end` or `accepts`; a metric measures one subject, a snapshot is judged against an accepted value, and a trace is no value of an end, so each is refused.
- `subjects` is `"all"` (the specification, then every `[[implementation]]` in declaration order) or an array of `"specification"` and implementations, each once, at least two; the order written is the order of classes and of the subjects within a class. Each implementation subject declares a view naming the projection (`{ projection = "answer" }`, required or not), through which it is compared, and omits no cell the projection's `compare` names. No implementation may be named `specification`, with or without a check.
- `relation` is `"equal"`, the default and the one relation today.
- `required` is true by default, so a split nothing accounts for is a finding (status 1). `required = false` makes the check report-only and must state why in `reason` (nonblank), which the document lists; a `reason` beside a required check explains nothing and is refused.

A check is in no digest, key, memo or answer record: like an implementation it is no input of any run of the definition. `agrees_with`, the pair claim it replaces, is refused with the `[renamed]` text that names the `[[check]]` form.

**What a determination is.** `equal` asks whether two readings are one value, so it is reflexive, symmetric and transitive: on each (check, program) the subjects that give a value of the projection fall into classes, and every pairwise fact is read off them (two subjects agree exactly when they share a class). One row per (check, program) therefore says everything N(N-1)/2 pair rows would, without inviting a reader to count one fact many times.

**Standings.** A subject that gives no value of the projection says nothing about which value is right, so it splits nothing: it is listed `beside` the classes with its reason, never in one.

| Subject | Standing | `beside[].reason` |
| --- | --- | --- |
| specification | one end, or ends the projection does not tell apart (as its implementations' views of the projection find them), or rejected before it runs | in a class |
| specification | ends at an end the flow declares `incomplete` ("Declared ends") | `incomplete` |
| specification | ends the projection tells apart | `several-ends` |
| specification | no end (cut by its bounds, `unknown`, a prefix only) | `no-end` |
| specification | baseline stopped by the clock | `no-answer` |
| implementation | `stopped`, `final`; `rejected` naming no incomplete end | in a class |
| implementation | `rejected` naming an incomplete end | `incomplete` |
| implementation | `could-not-apply` | `could-not-apply` (its reason in `detail`) |
| implementation | `horizon`, a failed run (`exhausted` and the clock included), or not asked | `no-answer` |

Counting one of them as a class would turn incompleteness into disagreement in meaning.

**The common part.** Every comparison of a row is made on one fixed part of the value: the refused end and its reason among the subjects that reject, the compared cells among those that accept. A refusal one rejecting subject states without a reason (or without an end), or a cell one accepting implementation omits under a projection without `compare`, is compared by no comparison of the row, and the row names it (`unstated`). Comparing "the parts both state" instead would be a tolerance, under which a reasonless refusal agrees with refusals of any reason, A~B and B~C do not give A~C, and classes are not defined. Acceptance is stated by every answer, and splits the subjects first. A row whose common part compares nothing is `inconclusive` (`compared-nothing`): a comparison of nothing is no agreement.

**Comparisons.** The specification against an implementation is that implementation's view of the projection (its verdict, or the view's comparison made again on the answer cut to the common part). Two implementations are compared by the comparisons a view makes of an answer and the definition's side, a second answer in the definition's place: whether each accepts; for two rejections the refused ends by name and their reasons (on a K flow as ground terms by their canonical form, neither evaluated, a reason that applies a function different from any other, the difference's `unevaluated` naming the answer; under krs each read as a value of the end's reason type, two data reasons one value exactly when equal, a reason that applies a function undecided where the terms differ; under a front end that reads neither, equal documents agree and others are undecided); for two answers that accept under an `end` projection, the end's word, then each compared cell (on a K flow each answer's text read as an end view reads it, and the two contents compared by their canonical forms, neither evaluated: equal up to the collection laws of maps, sets and lists, and different where either applies a function, the difference's `unevaluated` naming the answer, `unevaluated f in the first answer` or `.. in the second answer`, or holds a set or map concatenation with no value, the difference's `no_value` naming it, so two answers stating one such term are different). Every pair of answering subjects is compared (comparisons run nothing); the classes are the transitive closure of the agreements, and a difference between two classes separates every member of one from every member of the other. A pair a comparison left undecided that the closure does not decide makes the row `inconclusive` (`undecided`). Where the decided comparisons contradict transitivity (a=b, b=c, a≠c), the front end's comparison is no equality and no determination can stand on it: `compare` is refused (stage `compare`, reason `front-end`).

**Who is asked.** A check reads the specification only through its implementations' views, so where the definition gives no end each implementation subject of a check with two or more implementation subjects is asked (for no channel): its views' rows stay the `not-compared` the definition's side gives them, and its answer is the check's. One beside the specification alone is not asked there, where the row could only be `too-few-answers`. Under `--only` a check is evaluated only where every implementation subject is selected: a check over part of its subjects would be another check, and its waivers are then neither waived nor lapsed. A program outside the projection's domain has no row: outside its domain a check is not run, which is no failure.

**Front ends.** A front end that compares no two answers' cells refuses, before anything runs, a check with two or more implementation subjects under an `end` projection (stage `check`, reason `unsupported-front-end`, naming the check, two of its implementations and the projection; `check` reports it so too, in its `checks` member), so no two answers are reported as compared where nothing was. Under an `accepts` projection every front end compares them. kink-flow's own front end and krs both compare two answers' cells.

Each (check, program) has one row in the document's `checks`, `{check, program, projection, required, verdict, specification_apart, classes: [{subjects, value}], beside: [{subject, reason, detail}], unstated, reason, detail, status}`, with `waiver: {cites, reason, ticket, outcome}` where a waiver names it, and `registry: {<subject>: [{row, pick}, ...]}` where some implementation subject's answer states `picks` ("The protocol"), each such subject's picks, sorted: reported, deciding no class, verdict or status, and never in the lock's row; likewise `assumes: {<subject>: [name, ...]}` where some implementation subject's answer states `assumes`, each such subject's hypotheses, sorted, and `class: {<subject>: word}` where some implementation subject's `could-not-apply` answer states a `class`. `classes` are ordered by their first subject in `subjects` order, as the subjects within each; `value` is the class's first subject's value, informative and never locked (`{"accepts": {end, cells}}`, the specification's without its cells, or `{"rejects": {end, reason}}`). `reason` and a words `detail` are an inconclusive row's; a split's `detail` is `{subjects, difference}`, the first difference between the first two classes (between two implementations `{format: "kink-answers/1", at, first, second}`, `at` being `accepts`, `end`, `refused` or `cell`, with `cell` and under krs `path`; between the specification and an implementation, that implementation's view's difference).

| Verdict | Meaning | Status (`required`) |
| --- | --- | --- |
| `holds` | The subjects that answered form one class. | 0 |
| `does-not-hold` | They form two or more. `specification_apart` is true where the specification answered alone against one class of two or more implementations: legs that agree with each other stand against the specification (with one leg the difference is that leg's view's). | 1 |
| `waived` | A split a waiver of the check accepts (below). | 0 |
| `inconclusive` | `domain-undecided`: the projection's domain does not decide the program; `too-few-answers`: fewer than two subjects gave a value; `compared-nothing`; `undecided`. | `too-few-answers` 0 (each silent subject carries its own status, and an incomplete end is open, not a run to retry); `undecided` and `domain-undecided` 3; `compared-nothing` 2 |

A check that is reported only (`required = false`) gives every row status 0 but a lapsed waiver's.

*A check waiver* (`[[waiver]] check = "<check name>", program, apart, cites, reason, ticket`, "Waivers") states one expected partition of the check on one program: the subjects in `apart` against the check's other subjects. `apart` is a nonempty array of the check's subjects, each once, never `specification`, and never all of the check's implementations (in a check that has the specification as a subject that would stand the specification alone against every leg, `specification_apart`, which no waiver accepts; a difference between the specification and one implementation is that implementation's view's, waived by `check = "view"`) nor all of its subjects. So every two-class partition has one spelling, the side without the specification, and two waivers cannot state one partition in two forms. One (check, program) is waived at most once. The outcome reads the waiver against the subjects that answered, since a subject that gave no value splits nothing:

- `waived` (status 0): the row does not hold, has exactly two classes, they are `apart` and the rest restricted to the subjects that answered (both nonempty), and the row is not `specification_apart`. The row's verdict becomes `waived`.
- `lapsed` (status 1, whether or not the check is required): the row holds with both sides answering, so the partition does not occur. Remove the waiver.
- `not-waived`: anything else (another partition, three classes, `specification_apart`, an inconclusive row, a row that holds with one side silent, no row outside the domain), with the row's own status.

A flow with a required check over a projection usually makes that projection's views not required, so that the check carries the status and the views report each leg against the specification; otherwise one known difference needs a view waiver (the leg's difference from the specification) and a check waiver (the partition), two determinations each waived once.

The document states each check as written (`check_declarations`: `{name, projection, subjects, relation, required}`, `subjects` resolved, with `reason` where the check is reported only) and lists every waiver of an evaluated check with its outcome in `waivers` (`{check: "<name>", program, apart, cites, reason, ticket, outcome, verdict, classes}`); `summary.checks` counts the verdicts (`{holds, does-not-hold, inconclusive, waived, specification_apart}`). A flow without a `[[check]]` has none of these members. `--output text` prints one line per row (`answer-across-legs texts/t202/kore-k.toml (required): does-not-hold {specification, reference-k-kore-k} | {reference-k-direct}; beside: kcore (incomplete)`, `(reported)` for a check reported only, with `(waived: CITES)` or `(waiver lapsed)`, an inconclusive row's detail or a split's first difference) and counts them on its `verdicts:` line (`checks: N holds, N does-not-hold, N inconclusive, N waived`).

**Since 7b (eafcab37a0).** Checks replace pairs, and a reader of the compare document or of a lock's `[compare]` section (krs's `kink.lock`) meets these renames: the document's `pairs[]` is `checks[]` and `summary.pairs` is `summary.checks`, and `check_declarations` is new; the lock's `[[compare.pair]]` rows are `[[compare.check]]`; a difference between two implementations, `kink-pair/1` with sides `implementation` and `agrees_with`, is `kink-answers/1` with sides `first` and `second`. An `[[implementation]]` that still states `agrees_with` is refused with its `[renamed]` text. A lock whose `[compare]` section still holds `[[compare.pair]]` rows is reported: its state carries `holds_pairs`, `--locked` finds it `stale`, and a run without `--locked` rewrites the section. A reader outside kink that must tell the two layouts apart keys on the document's `kink_build`, never on whether a field is present: kink versions neither its locks nor its JSON documents ("A lock states no `version`").

### Verdicts

Each (implementation, program, view) has one verdict:

| Verdict | Meaning |
| --- | --- |
| `equal` | Every end of the definition agrees with the answer: the same word, and the same values of the compared cells (through the view's functions); `omitted` lists the cells left out because the implementation omits them. A trace view: on every channel of the view both sides close after the same elements, by the same closure. A channel both sides close with no element is compared at that closure, and agrees. |
| `agree-up-to` | A trace view only: nothing differs, and on some channel a side states nothing past the elements that agree. `horizon` names each such channel, `{elements, limited_by, definition, implementation}`: the number of elements that agree; `limited_by` `definition` where the definition's channel is open there (`definition`: why, `bound`, `cycle` or another opening of its record) or `implementation` where the definition states a further position and the answer does not; `implementation`: the answer's own `open.reason`, or null. It is never spelled `equal`. |
| `different` | They differ, first at `difference`: the word (`{format: "kink-end/1", at: "end", definition, implementation}`; an end view answered `horizon` on a program the definition ends differs so), else the front end's first difference of the compared cells (krs: `krs-difference/3`, its sides `definition` and `implementation`). A trace view: `{format: "kink-trace/1", channel, kind, index, path, definition, implementation, correspondence}`, the first index at which both sides hold a decided element or a closure and the two differ, where several channels differ the one the definition's run reached first. `kind` is `value` (two elements; `path` the place inside the value, `acc`, `regs.a`) or `closure` (one side ends where the other goes on). `definition` is `{element, rule, side, steps}`, the point the definition read it at (krs: the rule as a `krs run` report names it; `rule` and `side` null for a log item read at no point) and the steps its run took to it, or `{closed, rule: null, side: null, steps: null}` where its channel closes there; `implementation` is `{element, count}`, `count` its own `depth`, or `{closed, count: null}`. |
| `pending` | A snapshot view ("Snapshot views") or a metric view ("Metric views"): no snapshot or baseline is accepted for the program. |
| `improved`, `regressed`, `stayed` | A metric view only ("Metric views"): its value against its baseline. |
| `measured` | A metric view of a host-dependent metric only ("Metric views"): its value, reported. |
| `could-not-apply` | The implementation's own answer: it does not apply the program (not yet implemented, out of its scope), so it agrees on nothing for it, a disagreement with a reason. `detail` is its reason, reported and never written to the lock. |
| `agree-incomplete` | An acceptance or end view on which both sides end at an end the flow declares incomplete ("Incomplete ends"): neither gives the program a value yet, so they agree, whatever their tickets. `incomplete` is `{definition, implementation}`, each side's ticket (its reason; null where it states none), reported and never compared or written to the lock: a ticket names a work item, not a meaning. |
| `incomplete` | An acceptance or end view on which one side ends at an incomplete end and the other answers (a final, a refusal at another end, or `horizon`): a gap in what is covered, not a difference. `incomplete` names the silent side with its ticket (`{definition}` or `{implementation}`); where it is the definition and the answer states `picks`, the row also has `registry` and its `detail` names each pick ("Incomplete ends"). An implementation silent beside a definition whose acceptance is not decided is `incomplete` too, its `detail` saying why that acceptance is not decided; an answer that is not silent there keeps its `not-compared`, and `could-not-apply` and a crash keep theirs. |
| `not-compared` | The view is not compared; `reason` says why: `definition` (the program's baseline is not `comparable`, and the definition does not reject it before it runs: it has no end: a baseline that is `timeout`, `unknown` or an error), `no-end` (an end view on a program whose baseline the bounds cut, `comparable-prefix`), `several-paths` (a trace view of a program whose baseline has several paths: its record holds no one sequence of elements), `observed-nothing` (a trace view no channel of which was compared at any index: a comparison of nothing is no agreement), `compared-nothing` (an end view that compares no cell: an inline view without `compare` whose implementation states no cell the corpus's ends keep, as in a flow whose projections keep none, or omits every one; an agreement on no cell would hold of any answer, so the view is not compared, status 2, until its declaration or the corpus names a cell), `omitted` (the view compares a cell the implementation omits), `left-out` (a cell the corpus's ends leave out: one no projection compares, or an unobservable cell), `several-ends` (the definition's run has several ends that the view tells apart, or ends both at the stop and on its own: one answer against several ends is inclusion, which this command does not decide), `undecided` (a view's evaluation stopped before it ended, or the clock stopped the depth-0 run that gives the start: no answer on this host; for a trace view, an element before any difference is not decided on one side, an `undecided` element of the answer or an element of the definition that is undecided or has a part with no document), `unreadable` (the definition's start, an end or an input has no document), `outside-domain` (the view names a projection whose `domain` does not hold the program: it asks and decides nothing there, is counted in no summary count, and its row rests on no run), `domain-undecided` (the view names a projection whose domain names patterns and leaves the program's membership undecided, "Projections": it asks and decides nothing there, status 3; where the clock left the membership undecided, the row's `clock_stopped` is `baseline` or `domain`, and the lock keeps the pair's recorded rows), `snapshot-unreadable` (a snapshot or a metric view: "Snapshot views", "Metric views"), `metric-unstated` (a metric view: "Metric views"), `rejected-before-run` (the definition rejects the program before it runs, and the view needs what such a program does not have: a start, a run, inputs with a document; "Acceptance: acceptance views and `rejected`"). |

Each entry also has `distance`, how far apart the two sides are, which moves before the verdict does and decides no verdict and no status:

- An end view entry whose verdict is `equal` or `different` and that compared cells has `{differing_cells, compared_cells}` (an end view judged by acceptance, below, compares none and has null).
  `differing_cells` counts the compared cells at which the ends differ: the first difference's cell and every other cell the front end names as differing (krs: `cell` and `also_differ`, from one walk of every compared cell); it is 0 for `equal`.
  krs names a cell of a `List` or `Map` collection at each index or key at which it differs, an instance one side lacks as one cell, and a `Set` collection as one cell however many of its instances differ.
  `compared_cells` counts the view's compared leaf cells by declared path, a function of the view and the corpus, not of the program.
  The two are not on one scale where a collection differs at several instances (`differing_cells` may exceed `compared_cells`), so the pair is no fraction.
  Where the words differ (`kink-end/1`), the cells the answer states are compared for the distance alone; where it states none (`horizon`), that comparison does not conclude, or it compares no cell, both counts are null: nothing was counted.
- A trace view entry whose verdict is `different` has `{first_difference: {channel, index}}`: on that channel the elements before `index` agree.
  One whose verdict is `equal` or `agree-up-to` has `{agreeing_elements: {CHANNEL: N}}`, the elements that agree on each channel of the view.
- Every other entry's `distance` is null.

### Exit status

Only a required view decides the status; every other verdict is reported.
Each (implementation, program) row joins its required views' statuses: `equal` 0, `different` and `could-not-apply` 1 (the implementation states that it does not apply the program: a disagreement with a reason), `not-compared` 3 for `several-ends`, `several-paths`, `observed-nothing`, `undecided` and a `definition` that is `timeout`, `unknown` or `comparable-prefix`, else 2; and, for an implementation with a required view that has no verdict, its failure: 3 for `timeout`, else 2 (a crash its acceptance views judge, `failure.decided` true, is their `different` alone).
`agree-up-to` is 0 where every horizon is the definition's (`limited_by: "definition"`): the answer agrees with everything the definition states.
It is 3 where some horizon is the implementation's: the definition states a position the answer does not, so an answer of fewer positions than asked never passes a required view.
A `no-end` end view is 0 where the same implementation declares a required trace view, which then carries the program, and 3 otherwise.
A snapshot view is 3 where it is `pending` and 2 where it is `snapshot-unreadable`.
A metric view is 1 for a regression beyond its projection's `max_regression`, 3 where it is `pending`, 2 where it is `metric-unstated` or `snapshot-unreadable`, and 0 otherwise; only a view of a projection with `max_regression` may be required, so without one no metric decides the status.
An `outside-domain` view is 0: the projection does not apply to the program, and a row's `required` (whether its failure decides the status) says whether some required view applies to it.
A `rejected-before-run` view is 0: neither the declaration nor the corpus is at fault, and no run can answer it.
`agree-incomplete` and `incomplete` are 0: the side that ends at an incomplete end gives no value yet, which a run again cannot give and no input fixes; neither counts as compared in `summary.views`, and the summary counts them only in a flow that declares an incomplete end.
An answer whose `refused` names an incomplete end with no `reason`, or a blank one (a JSON string of white space, or, on a K flow, a reason that reads as a blank domain value), is `malformed`, status 2: a rejection there names its ticket.
A `different` a view waiver covers is 0, and a waiver whose verdict is `equal` (`lapsed`) is 1 whether or not its view is required ("Waived views").
A check row's status is its own ("Checks between subjects"): a required check's `does-not-hold` is 1, its `inconclusive` has its reason's status (`too-few-answers` 0, `undecided` and `domain-undecided` 3, `compared-nothing` 2), a check reported only gives 0, `holds` and `waived` are 0, and a lapsed check waiver is 1 whether or not the check is required.
The command exits with the join of its rows, of its check rows, of its lock ("Exit status"; `stale` 1, `undecided` 3, a lock that does not decode or cannot be written 2) and of its answer records (a record `--locked` finds missing 1, one that cannot be written or an unreadable file 2), 2 for a refusal: an implementation the front end cannot compare (`unsupported-front-end`: under kink-flow's own, which reads K terms, one that needs typed values ("Comparing implementations on a K flow"); run `krs kink compare`), a check whose implementations the front end cannot compare with each other (stage `check`, `unsupported-front-end`), a manifest with no `[[implementation]]` (`no-implementation`), an `--only` name it does not declare (`unknown-implementation`), a declaration the definition refutes (`declaration`), an unreadable `identity` file (`identity`), and a refused specification.

### Runs at once: `--jobs N|auto [--memory-reserve GIB]`

`--jobs N`, a positive integer (default 1), is the most runs of the implementations in flight at once; `--jobs auto` is the host's available parallelism (`std::thread::available_parallelism`, read once when the options are read); anything else is refused, naming the option.
N is a ceiling, not a count the host is promised: above one, a waiting run also starts only when the host's memory admits it.
A run may start when no run of this compare is in flight, whatever the memory, so every run is made; else when fewer than N are in flight and available host memory (`MemAvailable` in `/proc/meminfo` on Linux, or Mach `host_statistics64` `(free - speculative) + external + purgeable` pages on macOS) is at least the run's declared peak, plus the declared peak of every run in flight, plus the reserve.
A run's peak is its implementation's `memory_mb` (0 where undeclared).
Before any implementation runs, the definition's baselines that the result cache does not hold are made as `run --jobs` makes them, with the same N and reserve and `[budget] memory_mb` as each one's peak: on worker threads, each answer used only where it is inside k-rust's promise and otherwise run again alone, every row and record the serial update's (`run`, "Jobs").
A run in flight is counted at its whole peak even when it has just started and allocated nothing yet, so a burst of starts cannot overshoot: admission may start fewer runs than would fit, never more.
The reserve is `--memory-reserve GIB`, a positive decimal number of GiB (`8`, `0.5`; at most nine fractional digits, rounded up to a KiB), which needs `--jobs`; without it, a tenth of the host's total memory.
Where host memory cannot be read (hosts other than Linux and macOS), the ceiling alone admits.
Admission is asked again only when a run is queued or a run ends, never on a timer, and runs start in the order queued, so a run the memory holds back is never passed by a later one; it is a decision of this command alone, with no lock, file or queue shared with another process.
With `--jobs 1`, or none, runs are made one after another as ever and the memory is never read.
A run's answer is a function of its command, its directory, its request and its `time_ms`, so a run made before its row is judged gives the row what a run made at the row would: with N above one, compare first builds every request and queues each run that no committed record and no cached answer answers (such a request starts no process and takes no slot), then judges the rows in manifest order exactly as with N one, taking each queued run's answer in its turn.
Of several requests under one answer key only the first is queued, since one run after another answers the later ones from the cache the first one's answer is written to.
A leg whose backend calls are memoized queues no run but each program's walk, which makes no backend call and writes nothing; its row takes it in turn ("Memoized backend calls").
So the document, its `--output` renderings, the committed answer records, the answer cache and the lock are those N one gives, in the same order, but for each row's `wall_ms`, which is host time, and for `admitted_on_reserve`.
`admitted_on_reserve`, a member of the document's head present with N above one only, names in the manifest's order each selected implementation that declares no `memory_mb`: its runs are admitted on the reserve alone, nothing held for their own peak, which an implementation that runs a reference toolchain (gigabytes per run) should not be.
It is absent where every selected implementation declares its peak, and `--output text` warns of it on one line (``warning: --jobs admits the runs of `b` on the memory reserve alone: declare `memory_mb`, the peak of one run in MiB``); the verdicts rendering, the records and the lock never read it.
Each run's clock (`time_ms`) starts when the run starts, not when it is queued, so no row is charged for the wait, whether for a slot or for memory, and a `timeout`, a failure, `unavailable` and `clock_stopped` are each that row's own.
What N changes is the host: the runs share its processors and memory, and run in the manifest's directory at the same time, so a run near its `time_ms` can time out at a larger N where it ended at a smaller one, as on any loaded host, and an implementation that writes files in that directory must not collide with another run of itself.
The definition's own runs (the baselines, a program's start and a trace view's value run) are made one after another in the command, as with N one; only the implementations' runs are made at once.

### Serve mode: `[[implementation]] serve`

An implementation that declares `serve` has its rows asked of servers (kink-flow `compare/serve.rs`): a run of `command` that loads a native module and opens a compiled definition before it reads its one request pays that per row, a server once.
The protocol is `kink-adapter-serve/1`.
A server is started from `serve` in the manifest's directory with kink's environment, as a run is; its first stdout line is its handshake, `{"serve": "kink-adapter-serve/1", "leg": NAME}`, and kink sends it no row before. A first line that is not one, or none within the leg's `time_ms`, says the leg has no serve mode: the server is killed and every row of the leg is a run of `command` for the rest of the command.
Each row's request is one stdin line, the bytes a run reads on its stdin with a newline (a request holding a newline of its own is asked of `command`). A leg with memoized backend calls converses on the server's stdin and stdout exactly as a run does ("Memoized backend calls"). The row ends with one stdout line, `{"row": {"status": S, "stdout": O, "stderr": E}}`: what a run would exit with, print on stdout after its call lines, and print on stderr. kink reads them where it reads a run's exit status, stdout and stderr, by the same code, so the row, its committed record and its cached answer are a run's. A conversation kink ends (`unrecorded`, `stop`) is answered by a row line too, and the server then reads the next request.
A server answers one row at a time; compare keeps the servers of each leg in a pool, takes an idle one for a row or starts one, and gives it back once the row ended, so a leg has as many servers as it ever had rows in flight, which `--jobs` and the memory admission bound ("Runs at once"). Every server is killed when the command ends.
A row the server marks `"oneshot": true` (a defect, whose failure only a run states in its own words), and a server that ends or writes a line that is no part of the conversation before the row's end (a native crash, a memory bound that kills it), gave that row no answer: the server is killed (by its process, never by a pattern) and the row is asked of a run of `command`; a conversation is made again from its start, its calls served from the records the lost row wrote, so its row and records are a run's. A row marked `"restart": true` is its server's last. The clock is the leg's `time_ms`, started when the request is sent: a row it cancels is `timeout`, as a run it cancels is, its server killed and the next row given another.
Under `--jobs` a row of a server, or a memoized leg's walk on one, is admitted at the leg's `memory_mb` but at most 350 MiB (`SERVE_WORKER_MIB`): a server holds one row at a time, and what a run of `command` loads before its request, which `memory_mb` counts, a server holds once (measured by krs on its krust-direct leg: one-shot runs peaked at 334 MiB, one server at 321 MiB over 50 rows and 320 MiB over 500). An idle server's resident memory is the host's, which `MemAvailable` already reads. A record conversation, which starts backends, is admitted at `calls.memory_mb` as ever.

### Explaining a difference: `--explain`

`--explain [--mutations MUTATIONS]` lists, beside each difference, the mutants of a mutation list (`MUTATIONS`, read as `run` reads its operand; else the flow's `[mutations] lists`; with neither the command is refused, stage `explain`, reason `no-mutations`) whose own end at the program matches the leg's answer.
A mutant is the specification with one alternative reading, so a matching mutant is the hypothesis that the leg reads the text as it does.
"Matches" is compare's own judgement with the mutant's side in the definition's place: the view's verdict against the mutant would be `equal`, through the same cells, acceptance rule and refusal comparison. No other equality is used.

The mutant's ends are those `run` keeps in the cache's `mutant-ends/` store, under the key `run` writes them by (the ends context, the mutation's identity, the program's digest), read only where the record validates, serves the program's bound of polls and holds every end of the mutant's run as data under both definitions; nothing is run.
First-kill `run` records a mutant's ends only up to its first kill, and `run --full` every cacheable cell; a mutation that does not resolve, an unkillable weakening, one without an identity and a generated grammar set have none.

A difference is a view entry whose verdict is `different` (waived or not; snapshot and metric views excepted), and a check row that is `does-not-hold` or `waived`; `incomplete`, `agree-incomplete`, `could-not-apply` and `not-compared` give no value to match.
Each mutant `matches`, `differs`, or is not read (its record is missing or no side, or the view compares nothing against it).
The entry's `explain` is `{outcome, matching, unread: [{mutation, reason}], readings}`, `readings` the answer's own:

| `outcome` | Meaning |
| --- | --- |
| `explained` | Some mutant matches; `matching` names each, in the list's order. |
| `unexplained` | Every mutant of the list was read and differs. |
| `open` | No mutant read matches, and some are not read: run `run --full` to record them, or `run --full --programs-from` on its summary to record only the programs it lacks (below). |
| `not-recorded` | A trace view: the store keeps no channel values. |
| `no-answer` | The difference rests on no answer (a crash). |

A mutant whose cell agreement pruning decided ("Agreement pruning") has no ends record, since no mutant run was made, and needs none: it runs the baseline's own trace on the program, so its ends are the specification's, and an answer whose view entry is `different` differs from them too. It is judged so with no record read (`records_read` does not count it), the explanation a `--prune off` run gives; where the answer's entry is not `different` (a check's class), it is unread with the reason `pruned (agrees by coverage)`, which `run --full` does not change and `run --full --prune off` does, by recording the mutant's ends.
A check row's `explain` holds one such object per class without the specification, with its `subjects`, judged on the class's first subject (equality is transitive on the row's common part).
A waived difference keeps its waiver and is explained beside it: the ruling is the decision, and the matching mutant the reading it accepts.
A `different` row whose answer states `picks` ("The protocol") carries them as `registry: [{row, pick}, ...]`, an annotation only: the answer rests in part on values the definition names none of, which may or may not be why it differs, so the verdict, the status and the `explain` outcome are what they are without it.
The document's `explanations` is `{mutations, mutation_count, store, records_read, summary}` (`store`: why the store is off, else null), and `--output text` prints an entry's explanation on its verdict line.
An explanation is derived evidence, a function of the cache: it changes no verdict, status, waiver outcome, lock row or answer record, and without `--explain` the document is as before.

Where the whole kill matrix is too costly to run, the cells an explanation lacks are recorded for its programs alone:

```sh
kink-flow compare FLOW.toml --explain --output json > compare.json   # some differences are open
kink-flow compare FLOW.toml --summary compare.json > summary.json    # the programs they are of
kink-flow run FLOW.toml MUTATIONS --full --programs-from summary.json # their cells, no others
kink-flow compare FLOW.toml --explain                                 # reads the cells recorded
```

`run --full --programs-from` runs the mutants on the summary's unexplained and open programs only ("A selection of programs", under `run`), and records each of their cells exactly as an unfiltered `run --full` records it, so the second `--explain` reads them as it would read a full run's.

### Summarizing a compare document: `kink-flow compare FLOW.toml --summary DOCUMENT [--output json|text]`

`--summary DOCUMENT` reads a compare document saved with `--output json` and prints its triage summary, for the reader of a corpus's compare stage, where the stage is expensive and the triage is what waits on it.
The summary is a function of the document alone: it runs no implementation, judges nothing again, and reads no cache, lock or domain; it counts and groups what the document states, in the document's own words.
It takes no option of a run (`--only`, `--locked`, `--jobs`, `--memory-reserve`, `--cache`, `--explain`, `--mutations` are usage errors), and a `--lock`, which a front end names by default (`krs kink compare`), is read for nothing; `FLOW.toml` is read as every verb reads it, and nothing of it enters the summary.
`--output` is `json` (default) or `text`. The exit status is 0, or 2 where the file is unreadable or holds no compare document (`refusal`, stage `summary`, reason `unreadable`, `not-json` or `not-compare`); the compare document's own status is not repeated.

The summary is `{schema: "kink-flow-compare-summary", format: "kink-compare-summary/1", explain, legs, checks, explanations, differences}`, with the document's `refusal` as `compare_refusal` and a refused specification as `specification_refused` where it has them:

- `legs`, one per implementation in the manifest's order, each against the specification: `{implementation, agree, different, non_comparable, outside_domain, failures}`. Each group is `{total, required, verdicts: [{verdict, total, required}]}` over the view entries, `total` every one and `required` those of required views, the verdicts in the order the document's summary counts them. `agree` holds `equal` and `agree-up-to`; `different` holds `different`, with `waived` (those a view waiver accepts); `non_comparable` every other verdict (`not-compared` with its `reasons`, `could-not-apply`, `pending`, `agree-incomplete`, `incomplete`, a metric's). A view outside its projection's domain is in no group, as the document's `summary` counts it in no verdict, but in `outside_domain`; `failures` counts the rows of a failed run.
- `checks`, one per `[[check]]` in declaration order (only where the document has `check_declarations`): `{check, projection, subjects, required, agree, different, non_comparable}` over its rows, `agree` holding `holds`, `different` `does-not-hold` and `waived` (with `specification_apart`), and `non_comparable` `inconclusive`, with its `reasons`. A check is not split into pairs of its subjects: its rows' classes state each pairwise fact once, and its explanations are of classes.
- A leg or check some of whose rows carry `registry` (an answer's picks, "The protocol") has `registry`, `{<verdict>: n}`, the rows carrying it by verdict (a leg's are `incomplete` and `different`); they are counted apart, in none of the explained, unexplained or open counts, and stay counted in their verdicts as before. A leg or check none of whose rows carries one has no `registry`, and `--output text` prints a line for it only where it has one.
- Where the document was made with `--explain` (it has `explanations`), `explain` is true; each leg and check also has `explanations`, its differences counted by outcome (`explained`, `unexplained`, `open`, `not-recorded`, `no-answer`, and `without-explain`: a difference the document gives no explanation, a snapshot view's); `explanations` is the document's `{mutations, mutation_count, records_read, store}`; and `differences` lists them: `explained`, each difference with the ids of the mutants that match it (`matching`, in id order), leg by leg and then check by check; `unexplained` and `open` as `[{program, differences}]` in corpus order, since a program every leg disagrees on points at the specification or the case rather than at a leg, an open difference with its `unread` mutants and each open program with `unread_reasons` (`[{reason, count}]`); and the counts of `not-recorded`, `no-answer` and `without-explain`. A leg's difference is `{implementation, program, view, required}`, a check's `{check, program, projection, subjects, required}`, `subjects` those of the class it explains. Without `--explain`, `explain` is false, the text says so once, and the summary gives the verdicts only.

The counts reconcile with the document's own: the legs' verdicts sum to `summary.verdicts` and `summary.required`, their failures to `summary.failures`, the checks' verdicts to `summary.checks`, the outcomes to `explanations.summary`, the differences listed to the outcomes counted, and a leg's `different` to its outcomes (`kink_flow::compare::summary::discrepancies` names any that does not).
`--output text` prints a line per leg and per check with its three counts, a line per nonempty group with its verdicts, the explanations, the explained differences, and the unexplained and open ones by program, each open program with its unread reasons counted.

### The document

`schema` `kink-flow-compare`, `evidence` (`"testing"`: its verdicts are tests of one build on these programs), the builds (`k_rust_revision`, `profile`, `kink_build`, `z3`), `spec` (`{outcome, stage, reason, detail, digest, execution_digest}`: `digest` and `execution_digest` are the specification digest and the execution digest a run document of the same flow states, so together they name the baselines the rows were judged against, and a compare over the cache of a `run --baselines-only` of the same build shares that run's baselines; `execution_digest` is absent where the specification is refused), `refusal` (`{stage, reason, detail}` or null), `implementations` (each declaration as written, its `identity` with `sha256`), `programs` (each program's baseline `{id, class, cause, cached, cache_error}`), `stop` and `result.not_compared` (the cells the ends leave out), `rows` and `summary`, `records` where a selected implementation declares `answers` ("Committed answer records"), and `check_declarations` and `checks` where the flow declares a `[[check]]` ("Checks between subjects"), with `waivers` where a view or check waiver is evaluated, and `explanations` under `--explain` ("Explaining a difference").
Each row is one (implementation, program): `{implementation, program, required, request_sha256, answer: {end, reason}, cached, answer_source, failure, wall_ms, clock_stopped, views}` (a `rejected` answer's also `message` and `refused`, an answer's `metrics` where it states them), `request_sha256` the SHA-256 of the request's canonical JSON, `answer_source` where the answer came from (`record`, its committed record; `cache`, the result cache; `run`, a run of the implementation, failed or not; null where nothing was asked), `cached` whether the answer was stored rather than run (`answer_source` `record` or `cache`; its `wall_ms` is then null), `clock_stopped` the run the clock stopped that the row rests on (`baseline`, `start`, `implementation`, or null), and each entry of `views` `{view, required, verdict, difference, reason, detail, omitted, status, distance}`.
Each program's baseline is `{id, class, cause, cached, not_cached, cache_error}`.
`summary` counts the verdicts (`verdicts`, and `required`, of the required views) and the `failures`, and gives each (implementation, view)'s agreement over the programs (`views`: `{implementation, view, required, compared, agreeing}`, `compared` the programs whose verdict is not `not-compared`, `agreeing` those of them that are `equal`, or `agree-up-to` with every horizon the definition's); a run that gave no answer has no verdict and counts in neither, and an `outside-domain` entry is counted in no member of `summary`.
`lock`, with `--lock`, is the lock's state as `run`'s and `coverage`'s is ("The corpus record"), with `failed`.
`--output text` prints one line per verdict (`IMPLEMENTATION PROGRAM VIEW (required|reported): VERDICT`, with where a difference is or why a view is not compared), per failure (`IMPLEMENTATION PROGRAM: failed (KIND): DETAIL`; an `exhausted` run `IMPLEMENTATION PROGRAM: exhausted: REASON`) and per rejected answer with a `message` (`IMPLEMENTATION PROGRAM: rejected: MESSAGE`), each before the row's verdicts, one line per (implementation, view) (`IMPLEMENTATION VIEW (required|reported): A of C programs compared agree`), then the counts; `--output verdicts` prints the record's header and the `[compare]` section the run would write.
A trace view's entry also has `horizon` (null but for `agree-up-to`) and `correspondence`; an end view's entry has neither key.
An entry judged against the definition also has `registry`, `[{row, pick}, ...]`, where its answer states `picks` and the entry is a gap the definition leaves or `different` ("The protocol"); every other entry has no such key.
An `agree-up-to` entry's `status` is its own, 0 or 3 ("Exit status").
A text line of a trace view ends with `(testing: that element k is the definition's point k is NAME's claim)`.
A value run that does not reproduce the recorded baseline refuses the command (stage `compare`, reason `trace-capture`).

### The record and the cache

With `--lock FILE` the verdicts are the corpus record's `[compare]` section ("The corpus record"): one `[[compare.verdict]]` per (implementation, program, view), with `required`, the verdict, its reason, a different view's first difference, an `agree-up-to` view's `horizon`, the implementation's `outcome` (with a failed run's `failure`, or a `could-not-apply` answer's `class` where it states one), the answer's `assumes` where it states hypotheses, `request_sha256` and the implementation's `identity_sha256`, under a header that names the solver profile (what its verdicts are, `evidence = "testing"`, is the document's: there is one protocol, so the record states nothing that varies by it), then one `[[compare.view]]` per (implementation, view) with its `required`, `compared` and `agreeing` (as `summary.views` counts them), counted from the rows the section holds, so a row a run did not decide (below) moves no count.
A `pending` entry is counted in neither `compared` nor `agreeing`.
A snapshot view's row holds its verdict and never its `difference`, which holds the snapshot's content and the observed value: a snapshot is an input, and the record holds what kink derives.
After the `[[compare.view]]` rows, a section with a snapshot view has one `[[compare.snapshot]]` per snapshot view, `{projection, implementation, equal, different, pending}`, counted from the rows the section holds as the views' counts are.
A `pending` row is decided by the files beside the flow, not by a run, so it is written as it is: accepting a snapshot moves its row.
A deterministic metric view's row holds its verdict alone, never the value measured, its baseline or its change, so `--locked` goes stale only where a verdict moves; the values are in each run's document and the baselines in the files beside the flow ("Metrics").
After the `[[compare.snapshot]]` rows, a section with such a view has one `[[compare.metric]]` per deterministic metric view, `{projection, implementation, metric, measured, improved, regressed, stayed, pending}`, counted from the rows the section holds; a metric view is in no `[[compare.view]]` count.
A host-dependent metric's views have no row and no count: their values are the host's.
The record is read before anything runs, and the command follows the rule of `run` and `coverage`: a run of every implementation without `--locked` rewrites the section (`created`, `written` or `unchanged`), keeping the other sections byte for byte; `--only` and a refusal leave it unwritten.
A verdict is a function of the definition, the corpus, the request and the implementation's answer, so the section states what the current inputs give, and a moved verdict shows in review.

Under `--locked` the command writes nothing and compares the section it would write with the file's: a row whose verdict, reason, first difference, horizon, refusal, outcome, class or assumptions differ (`kink.lock: rust-cpu cases/loop/case.toml boundary: agree-up-to: its horizon moved: recorded ..., now ...`, `kink.lock: rust-cpu cases/irq/case.toml writes: equal: its outcome moved: recorded final, now stopped`, `kink.lock: rust-cpu cases/irq/case.toml writes: equal: its assumptions moved: recorded none, now free-constructors`; a row without `assumes` and one whose answer states `[]` are the same; `kink.lock: rust-cpu cases/irq/case.toml writes: could-not-apply: its class moved: recorded none, now backend-refused`), a reported view's included, is a lock difference (a moved count of a `[[compare.view]]` too, which moves only with a row; `lock.status` `stale`, exit 1, one line per change on stderr: `kink.lock: rust-cpu cases/irq/case.toml accesses: different: its first difference moved: recorded ..., now ...`, `kink.lock: rust-cpu cases/irq/case.toml writes: equal -> different`), and so is a row only one side has (`added, equal`, `removed, was different`), a moved digest, or another order or text, which the first difference names.
A run of an implementation that gave no answer, because it failed (`spawn`, `exit`, `malformed`, `unavailable`) or the clock cancelled it (`timeout`), decides no verdict, and neither does a definition run the clock stopped: the rows of that (implementation, program) keep their recorded values, so the run is never a lock difference and never rewrites a row, and under `--locked` a section that differs in nothing else is `undecided`, exit 3, not decided on this host, as the clock's rule is for `run` ("What decides a verdict").
A crash's acceptance views are the exception ("Acceptance"): their rows are decided, written and compared as any verdict, the implementation's other views keep their recorded rows, and the pair counts as `failed` only where such a view exists.
After the `[[compare.verdict]]` rows, a section of a flow that evaluates a check ("Checks between subjects") has one `[[compare.check]]` per (check, program), in the document's order: `{check, program, required, verdict, classes, incomplete, reason}`, `required` whether the check is blocking (`true`) or report-only (`false`), `verdict` the determination before any waiver applies (a waiver enters no lock), `classes` each class's subjects, `incomplete` the subjects that stand `incomplete` (absent where none does: a subject moving from incomplete to an answer moves the evidence) and `reason` an inconclusive row's. A failure and a `could-not-apply` are never recorded, nor is a difference between classes (each implementation's view of the projection pins its own first difference against the specification). `--locked` compares these rows as it compares the others, under `--only` those of the checks whose implementation subjects are all selected, `lock.check_changes` naming each row that moved (`{check, program, recorded, now}`, each side `{required, verdict, classes, incomplete, reason}`) and stderr a line for each (`kink.lock: answer-across-legs texts/t202/kore-k.toml: check recorded does-not-hold {specification, a} | {b}, now holds {specification, a, b}`).
A row one of whose subjects rests on a run that gave no answer on this host (an implementation whose (implementation, program) rows keep their recorded values, above, or a specification baseline the clock stopped) keeps its recorded row where the recorded classes, restricted to the subjects that answered now, are the live ones: nothing decided on this host contradicts it. A live partition that contradicts the record (two subjects it puts in one class now in two, or the reverse) is decided whatever another host's runs give, and is written, so `--locked` finds it `stale`.
Only a flow that declares a `[[check]]` has these rows, and every other section is the bytes it was. A section written by a build before checks holds `[[compare.pair]]` rows instead, which a run reads as moved (`stale`, under `--only` too, with the line `kink.lock: [[compare.pair]] is replaced by [[compare.check]]; a run without --locked rewrites the section`).
A view waiver adds nothing to the section: its row is the `different` row it was, and the claim is the manifest's.
stderr names each such run (`kink.lock: rust-cpu cases/irq/case.toml: the clock (time_ms) cancelled the implementation's run: its rows are not decided on this host`).

An implementation that declares `identity` has its answers cached in the result cache (`--cache DIR`, `implementation-answers/`): the stdout of a run that exited 0 with an answer the protocol reads is stored under the protocol, the digest of the `identity` file, the `command` and the request's digest, and a later run with the same four reads it instead of starting the implementation (`cached: true`).
A request with `observe` holds the channels asked, with their components and points, and each channel's `positions`, so a changed `[observe]` or a moved horizon is another request, which no cached answer answers.
The definition's side of a trace view is the values of the elements its record holds digests of, which a value run reads: one more run of the program's baseline, whose record must be the recorded one.
A completed value run is cached too (`definition-traces/`), under the program's result key and the names of the channels asked, in the order asked.
The result key names the definition, the program, the budget, `[stop]` and `[observe]` ("Programs and the result cache"), so a change of any of them, or another set of channels, is another key, which no stored entry answers.
An entry names the digest of the observation record its run reproduced and carries a digest of itself.
It is read only for that record, and only where it holds the channels asked, each with the end the record gives it, one element per element of the record, and a value exactly where the record holds a digest.
Any other entry is a miss: the value run is made, and its values replace the entry.
A value run that gave no values (it was refused, the clock stopped it, or its record is not the recorded one) is never stored.
Neither is one of a program whose baseline result is not cached, nor any where the result cache is off.
An entry holds each element as the front end's document of it (under `krs kink`, the JSON value), with its depth and its point.
kink's own contents are KORE terms, which have no text form an entry and its reader agree on: a value run that holds one is not stored, so a corpus without a front end's functions makes that value run on every `compare`.
No document, verdict, lock row or exit status depends on whether the values were read or computed, and no key of the document says which.
A cached answer trusts that the same binary, given the same request, gives the same answer.
The cache holds answers, not verdicts: each run reads the answer again by the protocol and compares it again with the definition's ends under the views as they are then, since a request with `given = "inputs"` does not name the definition, so a definition, a projection or a view that changed is never answered from the cache, and `--locked` checks the verdicts the current definition gives.
A failure or a cancelled run is never cached: it is no answer, and a host on which the implementation answers must not be told otherwise.
Neither is a host-dependent metric ("Metrics"): an implementation one of whose views names one is never answered from the cache and never written to it, on every program; the key and the stored answer of every other implementation are as before.
Without `identity` nothing names the build that answered, so the implementation runs on every command.
The lock is not the cache: a lock row states a verdict, which also depends on the definition's ends, and a cache in the lock would make `--locked` compare a row with itself.

### Filling the answers: `kink-flow compare FLOW.toml --fill [--only NAME]... [--jobs N|auto [--memory-reserve GIB]] [--cache DIR] [--output json|text]`

`--fill` runs each selected implementation's requests and keeps its answers, its committed records ("Committed answer records") and the answer cache, so that a later `compare` reads every answer as if it had made the run itself; it computes none of the definition's baselines and judges nothing.
It is for an implementation whose runs take minutes each (a reference K leg): its runs are made at once under `--jobs` admission ("Runs at once") without first running the definition on every program.

An answer is kept under its key, the request's digest, the implementation's identity and command, and the protocol, and the request of an implementation given `inputs` with no trace view is the program's typed inputs (and the corpus's `[stop]` count): it rests on no run of the definition.
What may rest on one is whether compare asks at all: compare asks an implementation where the definition's baseline gives no end only as a subject of a `[[check]]` with two implementation subjects, whose classes it can still split.
So a fill takes each selected implementation whose every request a compare of the whole flow makes whatever the definition's runs give: given `inputs`, with no trace view, a subject of such a check (of the whole flow, whatever `--only` selects), with an identity and no host-dependent metric, so that its answers are kept.
Any other is refused before anything runs (stage `fill`, exit 2): reason `rests-on-definition` for one given `start` (its start is a run of the definition), one with a trace view (its request asks as many positions as the definition's baseline holds) or one in no such check (whether it is asked rests on the baseline's end), and `unkeyed` for one with no identity or a host-dependent metric; `compare --only NAME` fills those as it compares.

For each program the fill builds the request a compare of the whole flow builds (under the views whose domain holds the program), reads its record and then the cache, and runs the implementation where neither answers; each answer is read by compare's own reading, cached and recorded where compare caches and records it, so every file is the one a compare that made the same run writes, and `--jobs N` keeps what `--jobs 1` keeps.
An implementation whose backend calls are memoized ("Memoized backend calls") has its adapter run on every program, but with N above one a program whose every call has a record is walked on a slot, beside the other programs, and the programs with a call to make converse on the pool at once, admitted by memory at the leg's `calls.memory_mb` (one at a time where it declares none), a call two of them state made once.
The document is `{schema: "kink-flow-compare-fill", format: "kink-compare-fill/1", implementations, records, refusal}` (and `admitted_on_reserve` as compare's), each entry of `implementations` `{implementation, counts: {ran, present, refused, failed}, could_not_apply: {classes, unclassed}, ran, present, refused, failed}`: `ran` the programs a run of this fill answered, `present` those its record or the cache answered (`{program, source}`), `refused` those compare asks nothing of it (`{program, reason, detail}`: its inputs have no document, or no view's domain holds the program), and `failed` those whose answer failed (`{program, source, failure}`); `could_not_apply` is the inventory of its `could-not-apply` answers, whatever gave them (a run, its record or the cache): `classes` maps each `class` an answer states ("The protocol") to how many state it, and `unclassed` counts those that state none (a member of its own, since kink keeps no vocabulary and an adapter's word could be any); `records` is compare's.
It exits 0 where every request was answered or already kept, and otherwise joins each failure's status as compare does (`timeout` 3, any other failure 2) with the records' (an unwritten or unreadable record 2).
`--explain`, `--mutations`, `--summary`, `--locked` and `--output verdicts` are usage errors; a `--lock`, which a front end names by default (`krs kink compare`), is read for nothing; `--output text` prints one line per implementation with its counts, one with its `could-not-apply` answers by class where it has any (`could-not-apply: backend-refused 3, adapter-refused 1; 2 without a class`), one per failed or unasked program, and the records written.

### Committed answer records

An implementation that is expensive to run (a reference K run of minutes per case), or that is not set up on every host, keeps its answers beside the flow, where they are committed, reviewed and read on every host: `answers = "answers"` on its `[[implementation]]`, a directory relative to `FLOW.toml`'s (kink-flow `answer_records`).
A record is the cache's record: the key `{version, protocol, identity_sha256, command, request_sha256}` (`version` `kink-flow/implementation-answer/v1`) and `answer`, the implementation's stdout, in a file named by the SHA-256 of the key's canonical JSON, `answers/<digest>.json`, so several implementations share a directory without two records ever colliding.
Its bytes are a function of the key and the answer alone, the canonical JSON of the record and one newline, so an implementation that answers the same thing writes the same file.
No file is ever written over: a record is expensive evidence, and a committed file kink rewrote by itself would be a surprise, so a commit of records diffs only where a record was added.
A record is read by its key members, whatever its spelling: one an editor reformatted answers its request and is kept as it is.

`compare` reads a request's record first, then the cache, then runs the implementation, and each row names which (`answer_source`: `record`, `cache` or `run`; an implementation whose backend calls are memoized, "Memoized backend calls", names `calls`, `fill`, `live` or `unrecorded`).
Without `--locked`, every answer a run or the cache gave whose key has no file is written to the directory (`records.written`, `{implementation, program, record}` with the record's path relative to the flow's directory), once the row has read the whole answer: one the protocol, the front end (`cells`, `refused`) and the trace comparison read, or an `exhausted` one, which is the build's answer within its own budget.
A failure is never written (`spawn`, `exit`, `malformed`, `timeout`, `unavailable`, and a memoized leg's `unrecorded` and `replay-diverged`, "Memoized backend calls"): it is no answer, or a fact of the host.
A record that cannot be written is `records.unwritten`, with its `detail`, and exits 2.
A file of the directory (`*.json`, not hidden) that does not decode as a record, or whose key's digest is not its name, is `records.unreadable` (`{record, detail}`) and exits 2, as a lock that does not decode refuses the command: it is left as it is, its key is answered as if it had no record (from the cache or a run), and nothing is written in its place, so the user resolves the file (deletes it, or restores the record).

Under `--locked` nothing is written: a request with no record is still answered, from the cache or a run, so its verdict is computed and compared with the lock, and the record it would have written is `records.missing`, a finding (exit 1, one stderr line per record: `answers/<digest>.json: no record of rust-cpu's answer to cases/irq/case.toml ...`), as a stale lock is.
So a CI that passes `--locked` has every record it reads, and a failed run, which writes none, is not missing.

A record in the directory under the implementation's identity digest and command whose request no current program sends is `records.stale` (`{implementation, record}`), listed and never deleted: each is evidence that was expensive to obtain, and a case set aside for a while should not cost a rerun when it returns.
A stale record decides no status; delete it by hand when its case is gone for good.
That no current program sends a request is known only where this run built every program's request: where it did not build some (its baseline the clock stopped or has no end, its inputs have no document, no view of the implementation is in its domain), the record may be that program's answer, so `records.stale` is null and `records.stale_undecided` names those programs (`{implementation, program}`); a record is never offered for deletion on a guess. Under `--only` only the selected implementations' records are listed.
A record of another identity (an earlier build of the implementation, or another flow's, since a directory may be shared across flows) is no record of this implementation and is not listed: the files of an old build are deleted by hand too.

The request names no program, so renaming a case keeps its request and its record answers the new name.
`accept` reads the records as `compare` does and writes none ("Accepting snapshots").

#### Memoized backend calls

An implementation whose answer is derived from a reference backend's replies (an RPC server, a compiler and its interpreter) may declare `calls = { identity = { files = [..] } }` beside `answers` (kink-flow `compare/staged.rs`): the backend's replies are recorded call by call, and the adapter's own work (reading the program, building each call, converting the replies into an answer) runs live on every compare, so a change of that work re-derives the answer from the same records and runs no backend.
`calls.identity` names what shapes each call on the run side and the toolchain's pin.
`calls.memory_mb` (optional, a positive integer) is the declared peak memory, in MiB, of one conversation that makes calls: the adapter's whole process tree with every backend it starts, which `compare --fill --jobs` charges each such conversation in flight instead of `memory_mb`; undeclared, those conversations are made one at a time, each charged `memory_mb`. As `memory_mb`, a declaration, never measured by kink, in no key, digest or record.
The adapter is started once per program, its request one line on stdin plus `calls = {protocol: "kink-implementation-calls/1", misses}`, and its stdin stays open; `misses` says what a call with no record comes to: `"record"` under `compare --fill` (the call is made and its record written), `"live"` for a candidate (made, and nothing written) and `"stop"` under a plain compare (the program is `unrecorded`).
Before each backend call it prints `{"call": {"session": <text>, "request": <text>}}`, the bytes the backend session was started with and the bytes the call sends.
kink answers `{"raw": ..}` from the call's record, `{"run": true}` where it has none and the call may be made (the adapter makes it and prints `{"raw": ..}` or `{"unavailable": <reason>}`), or `{"unrecorded": true}` where it may not; any other line starts the answer document. On its stdin's end, or a `stop`, the adapter closes any backend it started and exits.
The calls of one program with equal `session` bytes are one session, and no call is assumed stateless: a call record's key (`kink-flow/implementation-call/v1`) is `{version, protocol, identity_sha256, session_sha256, earlier_sha256, request_sha256}`, `earlier_sha256` the digests of the requests the session was sent before it, in order, so a changed call makes every later call of its session another call.
A backend's state is a function of what it was started with and the requests it was sent, never of its replies, which reach a later call only through that call's request bytes; so before a call kink has it make, the adapter first sends its backend each of the session's earlier requests that backend was not sent (all of them where it starts the backend lazily, at that call; those served from their records since its last live call otherwise), in order: a *replay*.
The adapter compares no reply: after each replayed request it prints `{"replayed": <reply>}` (or `{"unavailable": <reason>}`), and kink, which holds each earlier call's reply (its record, or its live call's), answers `{"continue": true}` where the two are equal (the digests of their canonical JSON) and otherwise `{"stop": "replay-diverged"}`: the call is not made, and the program fails with `replay-diverged` (exit 2 for a required view; never recorded), its detail naming the call, the session's digest and the replayed request that replied otherwise, the backend having replied otherwise to the same keyed inputs, evidence that it is not a function of them.
kink counts the requests each session's backend was sent, so it expects exactly the missing ones before the call's reply: a reply too early or a `replayed` line too many is `malformed`. An adapter that closes its output where kink awaits a reply (its backend did not start, say) fails the program by its exit (`exit`, with its stderr; never recorded).
A compare of the corpus makes no call: a call with no record is `unrecorded` (exit 3 for a required view) and listed in `records.missing`; `compare --fill` makes it, admitted by memory as a run is (`calls.memory_mb`, `--jobs`, `--memory-reserve`; below), and writes its record (the row's `answer_source` `fill`); a candidate (`admit --compare`) is served from the records and makes a call with no record without writing one (`answer_source` `live`).
Such a leg reads no answer record: a record of its command whose request a program of the run sends, whatever identity it was written under (one written before the leg declared `calls`), is listed in `records.stale` with its call records and notes that no sequence read, so a fill's commit removes it; one of a request no program sends is listed only under the leg's identity, as any answer record, since it may be another flow's in a shared directory.
Where the program's answer is one the protocol reads, `--fill` keeps it as an *answer note* (`kink-flow/implementation-calls-answer/v1`, keyed by the request and the sequence's call records); a compare whose answer from the same calls differs lists it in `records.moved` (`{implementation, program, record, recorded, derived}`, `record` the note's path), a change to judge that decides no status.
A note is written once and never over: a moved answer judged right is accepted by deleting its note, after which the next `--fill` writes a new one.

The adapter runs on every program of every compare, and the answer is derived again each time; what `--jobs N` above one changes is when (kink-flow `compare/staged.rs`, "The schedule").
compare's first pass ("Runs at once") queues each program's *walk*: its conversation under `misses = "stop"`, which starts no backend, made on a slot of the pool beside the other runs and admitted by memory as they are, at the leg's `memory_mb`.
A walk writes and lists nothing: what it read, and a call it found without a record, are done to the records in the row's turn, in the order it did them, and the answer note is read then too, so the records, notes and lists are in manifest order.
Under a plain compare the walk is the row's conversation, made ahead, as a run is (with N one it is made in the row's turn).
Under `--fill` (and for a candidate) a walk in which every call had a record is the row's: a record is only ever added, whole, and never written over, so the conversation in the row's turn would be served the same replies at the same calls and make none, and the adapter's `misses` word decides only what a call with no record comes to (the answer note, written under `record` and compared under `stop`, already rests on that); a walk that failed before any call lacked a record is the row's too, since the conversation would fail there as well, and is not made again under a second clock.
For a candidate, a walk with a call that had no record is dropped with all it did, and the row converses under `live` in its turn, admitted by memory.
Under `--fill` such a walk is followed on the pool by the row's *record conversation*, under `record`, queued behind the runs waiting and admitted at `calls.memory_mb` beside the runs in flight and the reserve (undeclared: one record conversation at a time, at `memory_mb`), so that the programs with calls to make converse at once; a fill whose every call has a record starts no backend at all.
A call one record conversation is making is awaited by any other that states it, which then reads its record (and makes the call itself where the maker wrote none: its call failed or timed out), so a call is made once; the wait does not run the waiter's clock.
In each row's turn, in manifest order, kink takes each call the row's conversation stated whose record this fill wrote, whichever conversation made it, and that no earlier row was given, as the row's own: it is listed under that row in `records.written`, in its call order, and the row's `answer_source` is `fill`, as `--jobs 1`, where that row's turn finds the call without a record and makes it, lists it (kink-flow `compare/staged.rs`, "The schedule").
For a backend whose replies are a function of each call's key, every row's conversation is given the replies `--jobs 1` gives it, so the documents, records and notes are those `--jobs 1` gives, which makes each row's conversation under `record` in its turn, with no walk.
A timeout is the hazard: a conversation's `time_ms` bounds it whole, a loaded host or live calls `--jobs 1` would have left to an earlier row can make it time out where alone it would not, and a timed-out call writes no record (the next fill makes it again) and is the row's `timeout` (exit 3), never recorded.

The native kore.k's committed records (`krs/semantics/kore/native/answers/`) are also the source of the K9 answer-interface fixtures, [`kink/testdata/answers-k9/`](../../testdata/answers-k9/README.md): the kink-tier test `tests/all/answers_k9.rs` reads a chosen set of them with the readers above and checks golden documents of what kink reads in each (the answer cell's Answer term in k-rust's one canonical form, `k_rust::canonical_term::TermCanonicalizer`, as `cell_text`, the comparison key, and `cell_kore`; the refused end and its reason; the answer in SCHEMA 2.3's vocabulary), describing the kore.k of the `kompiled.toml` key their `cut.json` names, and stated stale (checked only where kore.k does not enter) while the committed kore.k is another.
When that key moves, the goldens are cut again by one command, `KINK_K9_RECUT=1 KRUST_GATE_Z3=system with-z3-static-5.3.3 cargo test -p kink-flow --test all -- --ignored answers_k9::`, the test itself writing what it otherwise compares.

## Accepting snapshots: `kink-flow accept FLOW.toml --projection NAME [--only CASE]... [--cache DIR] [--output json|text]`

Writes the value each case's implementation states under the snapshot projection NAME ("Snapshots") as the case's snapshot, the value a user accepts.
It is the only command that writes a snapshot.
The producer is the one implementation whose views name the projection.
`accept` runs `compare` of that implementation on the selected cases (every case of the flow, or those `--only` names) and writes the value each of the projection's snapshot views judged: the run is `compare`'s own, its requests, its answer cache and its result cache, so the value written is the value a `compare` of the same flow, cache and build judges, and a `compare` after `accept` finds the case `equal`.
A file that already holds the value, as a JSON value, is left as it is, re-spaced or re-ordered text included; every other value is written as "Snapshots" renders it, to a temporary file beside its path renamed over it.
So `accept` changes exactly the files a `compare` judges `pending` (`created`), `different` or `snapshot-unreadable` (`replaced`).

A case whose run gives no value is `not-accepted`, with the verdict, reason and detail `compare` gives its snapshot view, and its file is left as it is, absent or the value accepted before.
An answer `could-not-apply` states nothing of the program (D6), so it is no value to accept and no reason to drop the one accepted.
Neither does a failure other than a crash under an `accepts` projection (`spawn`, `malformed`, `unavailable`, `timeout`, or a crash under an `end` projection, which states no end), nor a case `compare` does not ask (its baseline has no end, its inputs cannot be read).
A case outside the projection's `domain` has no snapshot, and is listed only where `--only` names it.
Under a `metric` projection the value is the case's baseline, `{metric, value}`, the count its answer states; a case whose answer states none is `not-accepted` (`metric-unstated`), and a host-dependent metric's projection is refused (`host-dependent`): it has no baseline.
Under a definition-sourced metric ("Metrics") the value is a count of the definition's run, which no implementation states, so the projection has no producer and the document's `implementation` is null: `accept` admits the specification, brings the result cache up to date for the selected cases (as `compare` does before it asks an implementation, writing the result records `coverage` would write), and writes each case's count as `{metric, value}` (`metric` `channel:NAME`), read from its result record as `check` reads it, so a `check` after `accept` finds the case `stayed`.
A case whose record decides no count (no end, several paths, a channel left open) is `not-accepted`, `value-undecided`, with why in `detail`.

A case whose entry states that the definition rejects it before it runs, and that admission rejects there (`expect = { rejected = .. }`, met; "Programs rejected before they run"), has no run, so no count of the definition's and no end: there is no value to accept and none a later command reads.
It is `skipped`, reason `rejected-before-run`, its file left as it is, and it decides no exit status: under a definition metric, where `check` gives it `not-compared` with that reason and status 0, and under an implementation's projection wherever `compare` gives its view that reason (an implementation given `start` is not asked about it), status 0 there too.
A case whose statement is unmet (admission admits it) does not run either, by its statement, and is `not-accepted`, as `check` has no answer for it.
A file under `snapshots/<projection>/` that is the snapshot of no case of the flow in the projection's domain (its case was removed, renamed or left the domain) is listed in `stale` and never removed: no command reads it, so it decides no verdict, and whether its case is gone or will return is the user's to decide, as is deleting a value they accepted.

The document (`schema: kink-flow-accept`) names the `projection`, the producing `implementation` and the `spec` as `compare` admitted it, and lists `cases[]`, each `{case, snapshot, outcome, verdict, reason, detail}`: `outcome` is `created`, `replaced`, `unchanged`, `not-accepted`, `skipped` (rejected before it runs, above; its `snapshot` null), or `unwritten` (the file cannot be written, with why), and `verdict` and `reason` are `compare`'s for the case before the command wrote.
`changed` lists the files created or replaced and `stale` the stale files, each relative to the flow's directory; `summary` counts each outcome and the stale files.
`--output text` prints one line per file changed (`created snapshots/msg/two.json`), per case not accepted or skipped and per stale file, then the counts after the projection and its implementation (`accept msg (diag): ...`; a definition metric has none, `accept emits: ...`).

`accept` writes nothing under the flow but the projection's snapshots, and no lock (it reads an implementation's committed answer records and writes none): a snapshot is an input, the lock holds what kink derives ("The record and the cache").
The cache is `compare`'s (`--cache DIR`, else `.kink-flow/`), written as `compare` writes it: each entry is a function of its key, the entry a `compare` of the same run writes, so no later verdict changes, and a later `compare` reads the answer `accept` accepted where the implementation declares `identity`.
An unknown projection, one whose relation is not a snapshot or that no view names, a `--only` case the flow does not hold, and a refused manifest, specification or comparison (on a K flow, an implementation compared by what needs typed values: `unsupported-front-end`, "Comparing implementations on a K flow") refuse the command (`refusal: {stage, reason, detail}`, exit 2), and nothing is written.
Otherwise it exits 2 where a snapshot or a result record cannot be written, else 3 where a selected case is `not-accepted`, else 0 (a `skipped` case included).

## Front ends

kink-flow's manifest, command layer and documents are a library (`kink_flow`) for two front ends: kink-flow's own command line over a K specification, and the krs front end (`krs kink <verb>`, in krs-cli), which builds a KRS package, keeps the K it emits as `definition.k` in the corpus directory and runs kink-flow's commands over that K.
The krs front end's commands, its corpus layout (`<package>/kink/`) and what it adds to the documents (a `krs` object on every rule, the `definition` object) are stated in KRS's workflow reference (`docs-site/src/pages/reference/workflow.mdx`, "The corpus loop").
Both decode `FLOW.toml` with `ManifestFile::decode` and run the engine unchanged, so a KRS corpus has the K corpus's admission, kill definition, caches, documents and statuses.

- `ManifestFile` is a decoded `FLOW.toml` whose `[spec]` is a `SpecDecl`: `K` (as written) or `Krs`.
  `ManifestFile::bind` gives the `FlowManifest` every command runs on; a front end binds a KRS declaration to the `SpecSection` of the K it emitted (the declaration's `assume_joined` is kept), and a K declaration binds to itself.
  A front end then sets on it what only it knows: how typed inputs are read (`with_input_decoder`) and which sentences are claim helpers (`with_claim_helpers`, by module and label, and `is_claim_helper(module, label)` to ask; every coverage family's scope, `coverage` above).
- `report::stored_report(directory, options, spelling)` is `report` for the corpus whose manifest is in `directory`, so a front end prints the stored run document without building the specification.
- `FlowCommand::parse(verb, files, options)` reads a verb's options exactly as `kink-flow <verb>` does, the corpus's files given by the front end (`CommandFiles`: kink-flow's operands, or the front end's layout), and `dispatch(manifest, command, front)` runs it on the large stack kink's definitions need.
- `FrontEnd` is what a front end adds: `spelling`, how next steps spell its commands, with whatever selects its corpus (the trait `CommandSpelling`; kink-flow's own is `KinkFlowSpelling`); `refused`, the mutations its own checks refused, each with an `InvalidReason::External { name, next }`; `annotate`, applied to every document before it is printed and, for `run`, before each write of the report; and `derived`, the condition flips it derives for `coverage`'s flips family (`flips::Derived::Flips` with a `DerivedList`), or why it derives none (`Derived::None`, kink-flow's own: `flips::DERIVES_NONE`).
  `coverage` reads the rules' items as `annotate` names them before it deduces which flips are unreached, so a front end's match (`krs.matched_by`) decides a match occurrence.
  A refused mutation's `run` row has status `invalid-mutation`, the front end's reason, detail and next step (`action`), and nothing is resolved, compiled or run for it, so no outcome record or memo record is written; `check --mutations` adds the refusal to its row, and a `fuzz` kill job of it is refused.
- `check_corpus_mutations` and `check_mutations_document` let a front end add its findings (`Finding::refused` for a refusal) and its own row keys (`MutationCheckRow::extra`, rendered after kink-flow's keys) between the check and its document.
- `visit_rules` visits every object of a document that names a sentence of the baseline (a `module` and an `index`; in `spec.exclusion`, the `authors` of each compiled sentence), with the sentence and its label, so a front end can add its own names to every rule a document names.
  A rule named only by a compiled id or as text (a specification diagnostic's `rule_id`, a query witness path's `rules`) names no baseline sentence and is not visited.
- `verdicts` is the rendering above.
