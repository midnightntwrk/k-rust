//! The verdicts of a `coverage`, `run` or `compare` document as deterministic TOML (`--output
//! verdicts`): what the corpus and the specification decide, and nothing that depends on the
//! host, the build, the cache or the order the work was done in. A rendering is the corpus
//! record's header and the command's section ([`crate::lock`]): it is the format of recorded
//! outputs and of the section of `kink.lock` its command writes (`run --lock`, `coverage --lock`,
//! `compare --lock`; [`lock_section`], [`lock_text`]; a run section states each attested
//! `killed_by` sorted, under [`KILLED_BY_LEGEND`], where the rendering lists it in corpus order,
//! [`crate::lock`], "Every killer"), so that a
//! change of a verdict shows in review and an unchanged corpus renders the same bytes.
//!
//! ```toml
//! # kink's verdicts of a corpus, one section per command: [run] (`run` on a mutation list),
//! # ...
//! schema = "kink-flow-verdicts"
//!
//! [coverage]
//! # The verdicts of kink's `coverage` command (`krs kink coverage`, `kink-flow coverage`): the
//! # ...
//! profile = "z3"
//! z3_version = "5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e"
//! z3_library_sha256 = "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31"
//! krs_annotation = 10
//!
//! [coverage.spec]
//! outcome = "admitted"
//!
//! [coverage.settings]
//! depth = 1
//! mcdc = [
//! ]
//! work_factor = 5
//!
//! # Each family lists its obligations by id: `open`, those no program covers; `waived`, those a
//! # ...
//! [coverage.rules]
//! open = [
//!   "rule:crate::plus_succ",
//! ]
//! waived = [
//! ]
//!
//! [coverage.requirements]
//! open = [
//! ]
//! waived = [
//!   { id = "requirement:crate::wake:held", standing = "text" },
//! ]
//!
//! [coverage.syntax]
//! open = [
//! ]
//! waived = [
//! ]
//!
//! # Each [[coverage.flip]] is a condition flip: a mutant kink generates from the definition by
//! # ...
//! [coverage.flips]
//! run = true
//!
//! [[coverage.flip]]
//! id = "flip--dispatch+wake--H"
//! negates = "self.halted"
//! rules = [
//!   "rule:crate::dispatch",
//!   "rule:crate::wake",
//! ]
//! status = "distinguished"
//! killer = "irq"
//!
//! [[coverage.flip]]
//! id = "flip--halted+wake--I"
//! negates = "self.irq"
//! rules = [
//!   "rule:crate::halted",
//!   "rule:crate::wake",
//! ]
//! status = "waived"
//! standing = "text"
//! ```
//!
//! A rendering says what it is without the README: the record's header opens with a comment
//! saying what the file is and who writes each section ([`RECORD_PREAMBLE`]), the section with
//! one naming the command whose verdicts it holds and what that command does with it as a lock
//! ([`RUN_PREAMBLE`], [`COVERAGE_PREAMBLE`]), and a comment before its families and before its
//! rows says what an entry and each status word is ([`MUTATIONS_LEGEND`], [`FAMILIES_LEGEND`],
//! [`FLIPS_LEGEND`]). Each comment is a constant of the rendering's version, so it moves no line
//! of a lock. The record's header holds nothing else but `schema` and, where the flow names its
//! definition, `definition` ([`record_header`]); every
//! value below is the section's, under its `[run]` or `[coverage]` table.
//!
//! The section names its `version` and the build's solver `profile` (`no-z3` or `z3`): under Z3 a
//! class, a status and a cell can move between `killed`, `unknown` and `survived` with the solver's
//! answers, so a diff of two renderings across profiles shows why. Under the Z3 profile it also
//! names the Z3 build the answers came from (the document's `z3`): `z3_version`, Z3's own version
//! string, and `z3_library_sha256`, the SHA-256 of the library file Z3's code comes from (k-rust
//! `z3_build`; the archive of a static link, the shared library of a dynamic one). Whether a
//! resource-bounded query is decided is a function of the query, its units and the machine code
//! that counts them, so a kink build linking another Z3 can move a class, a status or a killer
//! with the same inputs and the same profile; the two lines are the profile's argument applied
//! to the build. The digest is the identity: two builds of one release (another compiler, other
//! flags, another architecture) can count units differently and report one version string, which
//! is there so that a reader sees which release moved. A build that cannot name its library (a
//! shared library replaced since it was mapped, a static link whose archive the build could not
//! name) has no `z3_library_sha256` line, the caches being off for it for the same reason
//! (kink-native `UNNAMED_Z3_BUILD`). The portable profile renders neither line. A `coverage`
//! document the KRS
//! front end annotated also has `krs_annotation`, the version of that annotation (the document's
//! `krs.version`), since an item's id spells its rule's KRS item as the annotation spells it: two
//! renderings of the same coverage under different annotation versions differ in that line and in
//! the ids, not in what is open. A run rendering names no rule, so it has no `krs_annotation`
//! line, which could only move a lock without any verdict moving.
//!
//! A `run` section names the work budget (`work_factor`) after the solver lines. A `coverage`
//! document gives its settings (`depth`, `mcdc`, `work_factor`; not the tiers computed, since a
//! lock is written only where both ran and `[flips] run` says whether tier 2 did), then per
//! family the ids of its open obligations and its waived ones, in item order (`[rules]`,
//! `[requirements]`, `[syntax]`, and `[rule_windows]`, `[syntax_paths]` and `[equation_windows]` where the document has
//! the family, at a depth above 1; [`crate::coverage::open_ids`], [`crate::coverage::waived_ids`]),
//! each waived one with the standing of its waiver (`{ id = "<id>", standing = "<standing>" }`,
//! a standing that rests on findings of the critical-pair check that `[spec] assume_joined`
//! assumes followed by `, assuming joined` and their names;
//! [`crate::coverage::waiver_standings`]), and, where it has any, its undecided ones
//! (`undecided`; [`crate::coverage::undecided_ids`]); then for the flips family whether it ran
//! and, when it ran, each flip (`[[flip]]`, in item order) with its id, the condition it negates
//! as the source writes it (`negates`) or the bit it toggles (`toggles`; the item's `text`), the
//! rules it edits by their ids in the rules family (`rules`), its status (`waived` for a waived
//! one, with its `standing`), a refused flip's reason, a distinguished flip's `killer`, and an
//! undistinguished flip's `horizon` where it rests on one, as a run rendering gives a survivor's.
//! A waived item is written once, where its family lists it, so a standing that moves changes
//! that item's line alone. A flip's id is the front end's (`flip--<sentences>--<atom>`,
//! `bitflip--<sentences>--bit<k>`), stable while the definition's guard families are, since it
//! keys the flip's recorded killer and its waiver; `negates` and `rules` resolve it without
//! the coverage document, and are functions of the definition, as the id is.
//! It lists no programs and no counts, so that it moves only when a gap opens or closes, a
//! waiver is added or removed or its standing moves, or a killer changes: a case that covers
//! nothing new renders the same bytes. A waiver's reason and cites are not rendered, since they
//! explain a verdict rather than record one; its id is, since a waived obligation leaves the open ones
//! without any program covering it, and a lock that did not say so would show a gap closing that
//! no program closed. Its standing is, since it is what the waiver rests on, a function of the
//! specification, the corpus and the checks the build runs: a lock that did not say so would
//! show a waiver resting on its text alone the same as one a check decided. A flip's
//! killer is the recorded one (the coverage lock's) while it kills, else the first killing
//! program in the search's order, a function of the inputs and the record, as a run's is. A
//! `run` row of a flow that declares `[[projection]]` also gives `projections`, one inline table
//! per projection `run` lists, `{ name, status }` with `killer` where it is killed there (the
//! recorded one under that projection while it kills there), and the section ends its rows with
//! one `[[run.projection]]` per projection, its `name`, `killed` and `survivors` counted from the
//! rows it holds ([`projection_tallies`]); a flow that declares none has neither. A
//! `run` document
//! gives each mutation it judged (`[[run.mutation]]`, in list order) its status, a killed mutation's
//! `killer` (under both schedules), under `full` its `killed_by` too (every killing program in
//! corpus order), a survivor that rests on a horizon its `horizon` (each program whose
//! observation channels agreed only up to its baseline's horizon, with each channel, the number
//! of elements agreed on and why the channel opened there, `opening`: a function of the result
//! key, not of the host), and, when a corpus error stopped it, the mutation and the reason under
//! `[run.stopped]` (the mutations after it have no status). A refused specification has its
//! `stage` and `reason` under `[run.spec]` (`[coverage.spec]`), a refused mutation list its
//! `outcome` under `[run.mutation_list]` (a run document of a list that does not decode has no
//! `[run.spec]`), each program that states an expectation, after the mutation rows, its
//! `[[run.program]]` row (its `id`, the verdict word `expectation` and, where the flow waives it,
//! the waiver's outcome `waiver`, sorted by id, [`expectation_rows`]; `crate::lock`, "Each
//! program's expectation"), and a refused lock its `outcome` under `[run.lock]` (`[coverage.lock]`), with no case or mutation. A mutation its author must fix before it is
//! judged, `invalid-mutation` or `not-admitted`, has its `reason` too, as a refused specification
//! has: the reason is a function of the specification and the mutation alone (the resolution,
//! the mutant's compile, its consistency, its stop), so it is the refusal's verdict, and a lock
//! shows which refusal moved. The refusals' texts are not rendered, since they explain a refusal
//! rather than record a verdict ([`refusal_details`] gives them, and `kink-flow` prints them on
//! stderr). `report --output verdicts` renders the stored run document,
//! so it prints what `run --output verdicts` printed; when there is no stored run document to
//! render, the reason is the error ([`verdicts`]).
//!
//! Left out, each because it is not a function of the specification, the corpus, the budget, the
//! killer record and the solver (the profile and, under Z3, its build, in the header): timings,
//! digests, kink's own build identity, the cache's state, the schedule, and the reason of any other status, since the reason
//! of `unknown` is the first exclusion in run order. A status does not depend on the order or the
//! cache while no `budget.time_ms` bound fires (README, the program order), and neither does a
//! full run's `killed_by`: it is the set of comparable programs whose cell is a proved difference,
//! each cell an outcome that does not depend on the other programs of the call, live or cached
//! under a key that names every input. A killer is the recorded one while it kills, else the
//! first killing program in the search's order, which is a function of the inputs (README, "The
//! corpus record"): so a first-kill and a full rendering state the same facts apart from the
//! `killed_by` lines, and a full rendering of a run with no kill is the first-kill rendering. A
//! `timeout` class or status depends on the host by its nature.
//!
//! Every array of strings or inline tables the rendering writes (`open`, `waived`, `undecided`,
//! `[settings] mcdc`, a flip's `rules`, `horizon`, `killed_by`) has one value per line, with a
//! trailing comma, from the key's line to a `]` on its own, an empty array included: so a lock's
//! diff of a set that changed is exactly the lines of the values that joined or left it, in the
//! set's order, and no other line moves. A `waived` entry is an inline table, one per line, so that each item's
//! line carries its standing: a standing that moves changes that item's line alone, and an
//! waiver added moves its item's line from `open` to `waived`. A compare row's `assumes` and a
//! check row's `classes` and `incomplete` are written inline instead, on their key's one line:
//! each belongs to its row's block, whose lines a change moves together.

use serde_json::{Value, json};
use std::fmt::Write as _;

/// The `schema` of the rendering.
pub const VERDICTS_SCHEMA: &str = "kink-flow-verdicts";

/// The comment a record opens with, before its `schema`: what the file is, which section each
/// command keeps, and that a command touches only its own, so that a reader of `kink.lock` needs
/// no README to tell what wrote it.
pub const RECORD_PREAMBLE: &[&str] = &[
    "kink's verdicts of a corpus, one section per command: [run] (`run` on a mutation list),",
    "[coverage] (`coverage`), [compare] (`compare`) and [query] (`query` on a pattern list). As a",
    "lock (`--lock FILE`; krs keeps <corpus>/kink.lock), each command reads, checks (--locked) and",
    "rewrites only its own section, and keeps the others as they are.",
];

/// The comment after `[run]`: the command whose verdicts the section holds, and what the command
/// does with it as a lock.
pub const RUN_PREAMBLE: &[&str] = &[
    "The verdicts of kink's `run` command (`krs kink run`, `kink-flow run`): the next run tries",
    "each `killer` first, a run without --locked rewrites this section, and `run --locked` checks",
    "that it is current.",
];

/// The comment after `[coverage]` ([`RUN_PREAMBLE`]'s, for `coverage`).
pub const COVERAGE_PREAMBLE: &[&str] = &[
    "The verdicts of kink's `coverage` command (`krs kink coverage`, `kink-flow coverage`): the",
    "next run tries each flip's `killer` first, a run without --locked rewrites this section, and",
    "`coverage --locked` checks that it is current.",
];

/// The comment after `[compare]` ([`RUN_PREAMBLE`]'s, for `compare`), and what a verdict of the
/// section is: a test.
pub const COMPARE_PREAMBLE: &[&str] = &[
    "The verdicts of kink's `compare` command (`krs kink compare`, `kink-flow compare`): a run",
    "without --locked rewrites this section, and `compare --locked` checks that it is current.",
    "Each verdict is a test of one build of an implementation on this corpus's programs, up to",
    "the horizon it names: it says nothing of other programs or of a longer run, and it relates",
    "no two definitions.",
];

/// The comment after `[query]` ([`RUN_PREAMBLE`]'s, for `query`).
pub const QUERY_PREAMBLE: &[&str] = &[
    "The obligations of kink's `query` command (`krs kink query`, `kink-flow query`): the next",
    "query tries each pattern's `witness` first, a query of the whole pattern list without",
    "--locked rewrites this section, and `query --locked` checks that it is current.",
];

/// The comment before a query section's first `[[query.pattern]]`: what a row is and what each
/// status says.
pub const QUERY_LEGEND: &[&str] = &[
    "Each [[query.pattern]] is a pattern of the list, by its id, and its obligation, that some",
    "program's run reaches a state that matches it: hit (`witness` names one such program, kept",
    "while it still hits), open (every program's run reaches none: each answered a final no) or",
    "undecided (no program hits, and some program's answer is not a final no). Where a pattern",
    "names explicit `programs`, `claims` records each claimed program's verdict (holds,",
    "does-not-hold or inconclusive), sorted by program id.",
];

/// The comment before a compare section's first `[[compare.verdict]]`: what a row is, what each
/// verdict says, what a trace view's verdict rests on, and what the digests name.
pub const COMPARE_LEGEND: &[&str] = &[
    "Each [[compare.verdict]] is one view of one implementation on one program, and its verdict:",
    "equal (its end agrees with the definition's under the view; for a trace view, both subjects",
    "close every channel after the same elements), agree-up-to (a trace view: no difference up",
    "to `horizon`, which names per channel the elements that agree and the subject that states no",
    "more), different (`difference`, the first difference), agree-incomplete (both subjects end at",
    "an end the flow declares incomplete), incomplete (one does and the other answers: a gap of",
    "coverage, never a difference), could-not-apply (it declined the program, a disagreement whose",
    "reason is reported, never recorded) or not-compared (`reason` says why). An acceptance view",
    "compares whether each subject accepts the program (`refused`, the parts of a rejection both",
    "subjects stated). A trace view is a test at equal indices: that the implementation's element",
    "k is its state at the definition's point k is the implementation's claim. `outcome` is the",
    "implementation's own end on the program, the end its answer states, failed (`failure` names",
    "how) or not-asked. `request_sha256` names the request it was given, and `identity_sha256`",
    "its build (its `identity` file); a run that gave no answer keeps its rows.",
];

/// The comment before a compare section's first `[[compare.check]]`: what a check row is.
pub const CHECK_LEGEND: &[&str] = &[
    "Each [[compare.check]] is one [[check]] on one program: whether it is `required` (true for",
    "a blocking check, false for a report-only check) and whether its subjects (the specification",
    "and implementations) give one value of its projection, before any waiver: holds,",
    "does-not-hold or inconclusive (`reason` says why). `classes` are the subjects that gave a",
    "value, grouped by the value they gave; `incomplete` the subjects at an end the flow declares",
    "incomplete. A subject that gave no answer is in neither; a row one of whose subjects gave no",
    "answer keeps its recorded row where nothing this run decided contradicts it.",
];

/// The comment before a compare section's first `[[compare.view]]`: what its counts are.
pub const VIEW_COUNTS_LEGEND: &[&str] = &[
    "Each [[compare.view]] counts one view of one implementation over the programs above:",
    "`compared`, those whose verdict is not not-compared, and `agreeing`, those of them that are",
    "equal (or agree-up-to with every horizon the definition's).",
];

/// The comment before a compare section's first `[[compare.snapshot]]`: what its counts are, and
/// that no snapshot's content is recorded.
pub const SNAPSHOT_COUNTS_LEGEND: &[&str] = &[
    "Each [[compare.snapshot]] counts the programs of one snapshot projection, named by one view",
    "of one implementation: `equal` (its value is the snapshot's), `different` and `pending` (no",
    "snapshot is accepted). Snapshots are files beside the flow (snapshots/<projection>/), never",
    "this record: a row above holds a snapshot view's verdict, not its values.",
];

/// The comment before a compare section's first `[[compare.metric]]`: what its counts are, and
/// that no measured value or baseline is recorded.
pub const METRIC_COUNTS_LEGEND: &[&str] = &[
    "Each [[compare.metric]] counts the programs of one metric projection, named by one view of",
    "one implementation: `measured` (its answer states the metric), and against the baseline a",
    "user accepted, `improved`, `regressed` and `stayed` in the projection's direction, or",
    "`pending` (no baseline is accepted). A row above holds a metric view's verdict, never its",
    "value: baselines are files beside the flow (snapshots/<projection>/), and the values each",
    "run measured are in its compare document. A host-dependent metric has no row.",
];

/// The comment before a run section's first `[[run.mutation]]`: what a row is and what each status
/// says.
pub const MUTATIONS_LEGEND: &[&str] = &[
    "Each [[run.mutation]] is a mutation of the list, by its id, and its verdict: killed (a",
    "program's result differs on the mutant; `killer` names it), survived (every program agreed;",
    "`horizon`, those that agreed only up to an observation horizon), equivalent or unkillable (no",
    "program can tell the mutant apart), timeout, unknown or error (no verdict), invalid-mutation",
    "or not-admitted (no verdict; `reason` says why: at consistency-open the consistency check",
    "decided neither way, and at any other reason the mutation's author must fix it).",
];

/// The comment after [`MUTATIONS_LEGEND`] in a lock section some row of which states
/// `killed_by` (a run that compared every program on it, `run --full`): what the set is, and what
/// a row without one says. A section with no such row has no such line, so a section a
/// first-kill run wrote is the bytes it was.
pub const KILLED_BY_LEGEND: &[&str] = &[
    "A killed row's `killed_by`, where it has one, is every program whose comparison",
    "distinguished the mutant in a run that compared every program on it (`run --full`), sorted;",
    "its `killer` is one of them. A row without `killed_by` is not attested: the run that wrote",
    "it did not compare every program (a first-kill run), so it says nothing of the others.",
];

/// The comment after [`MUTATIONS_LEGEND`] in a section whose rows carry `projections` (a flow
/// that declares `[[projection]]`): what an entry is. A section without them has no such line.
pub const PROJECTIONS_LEGEND: &[&str] = &[
    "Each row's `projections` gives the mutation's status under each projection `run` lists, with",
    "its `killer` where it is killed there (kept while it still kills there), or undecided (`run`",
    "does not judge that projection).",
];

/// The comment after [`PROJECTIONS_LEGEND`] in a section some row of which has an entry
/// `not-judged` (a flow whose `[run] executed_cells_only` is set): what it says. A section with no
/// such entry has no such line, so it is the bytes it was.
pub const NOT_JUDGED_LEGEND: &[&str] = &[
    "An entry `not-judged` is a projection the run judged only on the programs it ran up to the",
    "row's first kill under some projection (`[run] executed_cells_only`): none of them kills",
    "there, and the programs after them were not run for it, so it says neither that the",
    "projection kills the mutation nor that it does not, and is counted in no `[[run.projection]]`.",
];

/// The name of a run section's count rows per projection (`[[run.projection]]`).
pub const PROJECTION_COUNTS_ROW: &str = "projection";

/// The comment before a run section's first `[[run.projection]]`: what its counts are.
pub const PROJECTION_COUNTS_LEGEND: &[&str] = &[
    "Each [[run.projection]] counts the mutations above under one projection: `killed`, those",
    "killed under it, and `survivors`, those that survived, timed out or are unknown under it.",
];

/// The comment before a coverage rendering's first family: what `open`, `waived` and
/// `undecided` list, and what each standing says.
pub const FAMILIES_LEGEND: &[&str] = &[
    "Each family lists its obligations by id: `open`, those no program covers; `waived`, those a",
    "waiver of FLOW.toml ([[waiver]] check = \"obligation\") stands in for, each with the",
    "`standing` it rests on (text: its text alone; connected, checked-on-runs or proved: its",
    "invariant's checks hold; unchecked: a check did not decide); `undecided`, those the records",
    "cannot decide.",
];

/// The comment before a deep family's table (`[coverage.rule_windows]`,
/// `[coverage.syntax_paths]`, `[coverage.equation_windows]`): what its `open`, `covered` and `unlisted_frontier` list. A
/// rendering without a deep family has none, so it is the rendering it was.
pub const DEEP_LEGEND: &[&str] = &[
    "A family of depth above 1 counts its universe without listing it: `open` lists the frontier",
    "(an open item whose shorter prefix is covered) and the open items a waiver names, `covered`",
    "the items some program covers, and `unlisted_frontier` the open frontier items",
    "max_obligations left out of the listing.",
];

/// The comment before `[coverage.flips]` where the flips ran: what a `[[coverage.flip]]` is and what each status
/// says.
pub const FLIPS_LEGEND: &[&str] = &[
    "Each [[coverage.flip]] is a condition flip: a mutant kink generates from the definition by",
    "negating one condition (`negates`, as the source writes it) or toggling one bit of an encoding",
    "(`toggles`) in the `rules` it lists, and runs as `run` runs a mutation. Its status:",
    "distinguished (a program's result differs on it; `killer` names it), undistinguished (every",
    "comparable program agreed), unreached (no program reaches the condition), waived (a waiver",
    "stands in for a program; its `standing`), equivalent (no program can tell it",
    "apart), refused (the flipped definition is not admitted; `reason`), unknown (no verdict).",
];

/// The comment before `[coverage.flips]` where they did not run.
pub const FLIPS_NOT_RUN: &[&str] =
    &["No condition flip ran: the front end derives none, or `--tier 1` runs none."];

/// The rendering of a `coverage` or `run` document (module documentation). The error names what
/// the document is when it is neither: for `report`'s document saying why there is no stored run
/// document (`kink-flow-report`), why there is none, so that `report --output verdicts` states
/// the reason where the rendering would have been.
pub fn verdicts(document: &Value) -> Result<String, String> {
    render(document, false)
}

/// The text of a lock that holds only `document`'s section: the rendering with each killed row's
/// `killed_by` sorted and its legend ([`KILLED_BY_LEGEND`]) where some row has one, so that a
/// first-kill and a full run of the same inputs write the same bytes apart from those lines, and for
/// a first-kill run `run --output verdicts` and `report --output verdicts` are the bytes of a lock
/// only `run` has written; `coverage --output verdicts` those of a lock only `coverage` has. The
/// error names what the document is when it is neither.
pub fn lock_text(document: &Value) -> Result<String, String> {
    lock_section(document)
        .map(|section| format!("{}\n{section}", record_header(definition_of(document))))
}

/// The section of a lock that `document`'s command keeps (`[run]`, `[coverage]` and its
/// sub-tables, [`crate::lock`]): its part of [`lock_text`] after the record's header, from its
/// `[run]` or `[coverage]` line, ending with one newline. The error names what the document is
/// when it is neither a run nor a coverage document.
pub fn lock_section(document: &Value) -> Result<String, String> {
    lock_section_with(document, &[], &[], &[])
}

/// The key of a lock section's `[<command>.spec]` table that states the identities of the hook
/// modules the definition was run with ([`lock_section_with`]).
pub const HOOK_MODULES: &str = "hook_modules";

/// The name of the table of a lock section that states the definition's reachable assumed
/// totalities ([`lock_section_with`]).
pub const ASSUMED_TOTALS: &str = "assumed_totals";

/// The comment of a lock section's [`ASSUMED_TOTALS`] table.
pub const ASSUMED_TOTALS_PREAMBLE: &[&str] = &[
    "The functions the definition declares total on its author's word, without a check, each",
    "by its symbol, with the reason as written: every verdict above may rest on each.",
];

/// The name of the table of a lock section that states the definition's reachable underspecified
/// functions ([`lock_section_with`]).
pub const UNDERSPECIFIED: &str = "underspecified";

/// The comment of a lock section's [`UNDERSPECIFIED`] table.
pub const UNDERSPECIFIED_PREAMBLE: &[&str] = &[
    "The reachable functions the definition explicitly marks underspecified, each by its",
    "symbol, with the reason as written: an application outside their defined domain is",
    "intentionally left unreduced.",
];

/// [`lock_section`] of a definition whose reachable functions `assumed` (each a symbol and its
/// reason) are total on its author's word ([`crate::lock::Lock::with_assumed_totals`]), whose
/// reachable functions `underspecified` are explicitly marked underspecified
/// ([`crate::lock::Lock::with_underspecified`]), run with the hook modules whose identities are
/// `hook_modules` ([`crate::lock::Lock::with_hook_modules`]): the section, with, where `assumed`
/// is not empty, a table `[<command>.assumed_totals]` after the section's header tables and before
/// its rows, one `"<symbol>" = "<reason>"` line per function, in the given order; where
/// `underspecified` is not empty, a table `[<command>.underspecified]` right after it in the same
/// form; and, where `hook_modules` is not empty and the section has a `spec` table, that table's
/// last key [`HOOK_MODULES`], the identities as given (sorted by the caller), one per line. The
/// verdicts rendering (`--output verdicts`) never holds any of these: they are the record's, to
/// tell a section written on another list or other modules.
///
/// # Errors
///
/// As [`lock_section`].
pub fn lock_section_with(
    document: &Value,
    assumed: &[(String, String)],
    underspecified: &[(String, String)],
    hook_modules: &[String],
) -> Result<String, String> {
    let schema = &document["schema"];
    if schema != crate::report::RUN_SCHEMA
        && schema != crate::coverage::COVERAGE_SCHEMA
        && schema != crate::compare::COMPARE_SCHEMA
        && schema != crate::query::QUERY_SCHEMA
    {
        return Err(
            "a lock is the rendering of a run, coverage, compare or query document".to_owned(),
        );
    }
    let kind = section_name(document)?;
    Ok(section(
        document,
        kind,
        true,
        assumed,
        underspecified,
        hook_modules,
    ))
}

/// The header of a record, before its first section: [`RECORD_PREAMBLE`], `schema`, and
/// `definition`, the definition the flow is for (`PACKAGE:FACET`), where the flow names one. It
/// holds only what is the same for every section by construction: each section states its own
/// version, solver profile, Z3 build and specification, since each command writes its section at
/// its own time, on the build it runs on, and keeps the other section as it is; every section is
/// a function of the one definition its flow names.
#[must_use]
pub fn record_header(definition: Option<&str>) -> String {
    let mut text = String::new();
    comment(&mut text, RECORD_PREAMBLE);
    line(&mut text, "schema", &string(VERDICTS_SCHEMA));
    if let Some(definition) = definition {
        line(&mut text, "definition", &string(definition));
    }
    text
}

/// The definition `document`'s flow is for, as a front end whose flow names one states it
/// (`definition.name`, `PACKAGE:FACET`), so that the rendering's header is the record's.
fn definition_of(document: &Value) -> Option<&str> {
    document["definition"]["name"].as_str()
}

fn render(document: &Value, lock: bool) -> Result<String, String> {
    let kind = section_name(document)?;
    Ok(format!(
        "{}\n{}",
        record_header(definition_of(document)),
        section(document, kind, lock, &[], &[], &[])
    ))
}

/// The section a document renders as (`run`, `coverage`), or why it renders as none.
fn section_name(document: &Value) -> Result<&'static str, String> {
    match document["schema"].as_str() {
        Some(crate::coverage::COVERAGE_SCHEMA) => Ok("coverage"),
        Some(crate::report::RUN_SCHEMA) => Ok("run"),
        Some(crate::compare::COMPARE_SCHEMA) => Ok("compare"),
        Some(crate::query::QUERY_SCHEMA) => Ok("query"),
        Some(crate::report::MISSING_SCHEMA) => Err(match document["outcome"].as_str() {
            Some(outcome) => format!(
                "{outcome} run report {}: {}",
                document["path"].as_str().unwrap_or("?"),
                document["detail"].as_str().unwrap_or("no detail")
            ),
            // The manifest, or what a front end needs before it, was refused.
            None => format!(
                "no run report is read: {}",
                refusal_details(document).join("; ")
            ),
        }),
        other => Err(format!(
            "--output verdicts renders a coverage, run or compare document, not {}",
            other.map_or_else(|| "a document with no schema".to_owned(), str::to_owned)
        )),
    }
}

/// The section `kind` (`run`, `coverage`) of `document` (module documentation).
fn section(
    document: &Value,
    kind: &str,
    lock: bool,
    assumed: &[(String, String)],
    underspecified: &[(String, String)],
    hook_modules: &[String],
) -> String {
    let mut text = format!("[{kind}]\n");
    comment(
        &mut text,
        match kind {
            "coverage" => COVERAGE_PREAMBLE,
            "compare" => COMPARE_PREAMBLE,
            "query" => QUERY_PREAMBLE,
            _ => RUN_PREAMBLE,
        },
    );
    if let Some(value) = document["profile"].as_str() {
        line(&mut text, "profile", &string(value));
    }
    // The Z3 build, which a document has under the Z3 profile only (`crate::with_z3_build`); its
    // digest when the build could name its library.
    if let Some(version) = document["z3"]["version"].as_str() {
        line(&mut text, "z3_version", &string(version));
    }
    if let Some(digest) = document["z3"]["library_sha256"].as_str() {
        line(&mut text, "z3_library_sha256", &string(digest));
    }
    // FB45-KINK: the work budget a run's verdicts were decided under (a coverage section names
    // it in its settings).
    if kind == "run"
        && let Some(factor) = document["work_factor"].as_u64()
    {
        line(&mut text, "work_factor", &factor.to_string());
    }
    if kind == "coverage"
        && let Some(annotation) = document["krs"]["version"].as_u64()
    {
        line(&mut text, "krs_annotation", &annotation.to_string());
    }
    // A compare document refused before any run says so under `[compare.refusal]`.
    let tables: &[&str] = match kind {
        "compare" => &["spec", "refusal", "lock"],
        "query" => &["spec", "lock"],
        _ => &["spec", "mutation_list", "lock"],
    };
    for &table in tables {
        let Some(object) = document[table].as_object() else {
            continue;
        };
        // A run's lock is rendered only when it was refused; otherwise it is the run's state,
        // not a verdict.
        if table == "lock" && object.get("outcome").and_then(Value::as_str) != Some("refused") {
            continue;
        }
        let _ = write!(text, "\n[{kind}.{table}]\n");
        for key in ["outcome", "stage", "reason"] {
            if let Some(value) = object.get(key).and_then(Value::as_str) {
                line(&mut text, key, &string(value));
            }
        }
        // The identities of the hook modules the specification was admitted and run with: a
        // module computes the values of the hooks its namespace serves, so every verdict of the
        // section is relative to its bytes, and a changed module, which changes no K, changes
        // the section (`crate::lock`, "Hook modules").
        if table == "spec" && !hook_modules.is_empty() {
            line(&mut text, HOOK_MODULES, &strings(hook_modules));
        }
    }
    if !assumed.is_empty() {
        let _ = write!(text, "\n[{kind}.{ASSUMED_TOTALS}]\n");
        comment(&mut text, ASSUMED_TOTALS_PREAMBLE);
        for (symbol, reason) in assumed {
            line(&mut text, &string(symbol), &string(reason));
        }
    }
    if !underspecified.is_empty() {
        let _ = write!(text, "\n[{kind}.{UNDERSPECIFIED}]\n");
        comment(&mut text, UNDERSPECIFIED_PREAMBLE);
        for (symbol, reason) in underspecified {
            line(&mut text, &string(symbol), &string(reason));
        }
    }
    match kind {
        "coverage" => coverage(&mut text, document),
        "compare" => compare(&mut text, document),
        "query" => obligations(&mut text, document),
        _ => mutations(&mut text, document, lock),
    }
    if let Some(stopped) = document["stopped"].as_object() {
        let _ = write!(text, "\n[{kind}.stopped]\n");
        for key in ["mutation", "reason"] {
            if let Some(value) = stopped.get(key).and_then(Value::as_str) {
                line(&mut text, key, &string(value));
            }
        }
    }
    text
}

/// The texts of a document's refusals and of the stop of its run, which [`verdicts`] leaves out
/// (`spec`, `mutation_list`: `<section>: <stage or outcome> <reason>: <detail>`; a mutation its
/// author must fix: `mutation <id>: <status> <reason>: <detail>`, its `action` when it has no
/// `detail`; a stopped run: `stopped at
/// <mutation>: <reason>: <detail>`), for a front end to print beside the rendering (`kink-flow`
/// prints them on stderr).
#[must_use]
pub fn refusal_details(document: &Value) -> Vec<String> {
    let mut details = Vec::new();
    for section in ["spec", "mutation_list", "lock"] {
        let object = &document[section];
        if object["outcome"] != "refused" {
            continue;
        }
        let what = [&object["stage"], &object["reason"]]
            .into_iter()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(" ");
        let what = if what.is_empty() {
            "refused".to_owned()
        } else {
            what
        };
        details.push(format!(
            "{section}: {what}: {}",
            object["detail"].as_str().unwrap_or("no detail")
        ));
    }
    for row in document["mutations"].as_array().into_iter().flatten() {
        if refused_mutation(row) {
            details.push(format!(
                "mutation {}: {} {}: {}",
                row["id"].as_str().unwrap_or("?"),
                row["status"].as_str().unwrap_or("?"),
                row["reason"].as_str().unwrap_or("?"),
                row["detail"]
                    .as_str()
                    .or_else(|| row["action"].as_str())
                    .unwrap_or("no detail")
            ));
        }
    }
    if let Some(stopped) = document["stopped"].as_object() {
        let mutation = stopped.get("mutation").and_then(Value::as_str);
        let row = document["mutations"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|row| mutation.is_some_and(|id| row["id"] == id));
        details.push(format!(
            "stopped at {}: {}: {}",
            mutation.unwrap_or("?"),
            stopped.get("reason").and_then(Value::as_str).unwrap_or("?"),
            row.and_then(|row| row["detail"].as_str())
                .unwrap_or("no detail")
        ));
    }
    details
}

/// [`coverage`], for the coverage module's tests of a derived document's families.
#[cfg(test)]
pub(crate) fn coverage_section_for_test(text: &mut String, document: &Value) {
    coverage(text, document);
}

/// A coverage document's settings, each family's open, waived and undecided ids, and the flips
/// (module documentation); nothing for a refused specification, which has no families.
fn coverage(text: &mut String, document: &Value) {
    let settings = &document["settings"];
    if settings.is_object() {
        // No `tiers`: a lock is written only where both tiers ran, and `[flips] run` says whether
        // tier 2 did.
        text.push_str("\n[coverage.settings]\n");
        line(text, "depth", &settings["depth"].to_string());
        let mcdc = if settings["mcdc"] == true {
            "true".to_owned()
        } else {
            strings(
                &settings["mcdc"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_str)
                    .map(str::to_owned)
                    .collect::<Vec<_>>(),
            )
        };
        line(text, "mcdc", &mcdc);
        // FB45-KINK: the work budget a flip's verdict was decided under.
        if let Some(factor) = settings["work_factor"].as_u64() {
            line(text, "work_factor", &factor.to_string());
        }
        if settings["parser_productions"] == true {
            line(text, "parser_productions", "true");
        }
        for key in ["delegate_packages", "delegate_modules"] {
            let delegated = settings[key]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect::<Vec<_>>();
            if !delegated.is_empty() {
                line(text, key, &strings(&delegated));
            }
        }
        // Each deep family the document computed: its depth and scope decide its universe, and
        // its bound which open items its `open` lists, so a lock names all three.
        for family in ["rule_windows", "syntax_paths", "equation_windows"] {
            let value = &document["families"][family];
            if !value.is_object() {
                continue;
            }
            let scope = settings["families"][family]["scope"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .map(string)
                .collect::<Vec<_>>()
                .join(", ");
            line(
                text,
                family,
                &match value["listing"]["max"].as_u64() {
                    Some(max) => format!(
                        "{{ depth = {}, max_obligations = {max}, scope = [{scope}] }}",
                        value["depth"]
                    ),
                    // A family whose definition could not be read lists nothing.
                    None => format!("{{ depth = {}, scope = [{scope}] }}", value["depth"]),
                },
            );
        }
    }
    if !document["families"].is_object() {
        return;
    }
    let standings = crate::coverage::waiver_standings(document)
        .into_iter()
        .collect::<std::collections::BTreeMap<_, _>>();
    let standing = |id: &str| {
        standings
            .get(id)
            .map_or(crate::coverage::STANDING_TEXT, String::as_str)
    };
    let waived = crate::coverage::waived_ids(document);
    let undecided = crate::coverage::undecided_ids(document);
    text.push('\n');
    comment(text, FAMILIES_LEGEND);
    let mut first = true;
    for (((family, open), (_, waived)), (_, undecided)) in crate::coverage::open_ids(document)
        .into_iter()
        .zip(waived)
        .zip(undecided)
    {
        if !first {
            text.push('\n');
        }
        first = false;
        if matches!(
            family,
            "rule_windows" | "syntax_paths" | "equation_windows"
        ) {
            comment(text, DEEP_LEGEND);
        }
        let _ = writeln!(text, "[coverage.{family}]");
        line(text, "open", &strings(&open));
        // Each waived item once, with the standing its waiver rests on.
        let waived = waived
            .iter()
            .map(|id| {
                format!(
                    "{{ id = {}, standing = {} }}",
                    string(id),
                    string(standing(id))
                )
            })
            .collect::<Vec<_>>();
        line(text, "waived", &list(&waived));
        if !undecided.is_empty() {
            line(text, "undecided", &strings(&undecided));
        }
        // A deep family lists its frontier as open, not its universe: its covered ids say what
        // the corpus does whatever the listing leaves out, and the open frontier items left out
        // are counted.
        if matches!(
            family,
            "rule_windows" | "syntax_paths" | "equation_windows"
        ) {
            let value = &document["families"][family];
            let covered = value["items"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|item| item["covered"] == true)
                .filter_map(|item| item["id"].as_str().map(str::to_owned))
                .collect::<Vec<_>>();
            line(text, "covered", &strings(&covered));
            if let Some(unlisted) = value["listing"]["unlisted_frontier"]
                .as_u64()
                .filter(|unlisted| *unlisted > 0)
            {
                line(text, "unlisted_frontier", &unlisted.to_string());
            }
        }
    }
    let flips = &document["families"]["flips"];
    if flips.is_object() {
        let ran = flips["run"].as_bool().unwrap_or(false);
        text.push('\n');
        comment(text, if ran { FLIPS_LEGEND } else { FLIPS_NOT_RUN });
        text.push_str("[coverage.flips]\n");
        line(text, "run", &ran.to_string());
    }
    for item in flips["items"].as_array().into_iter().flatten() {
        text.push_str("\n[[coverage.flip]]\n");
        let id = item["id"].as_str().unwrap_or_default();
        line(text, "id", &string(id));
        // What the mutant changes: the condition as the source writes it, and the rules it edits
        // by their ids in the rules family, so that the id needs no other document to resolve.
        if let Some(condition) = item["text"].as_str() {
            let key = if item["operator"] == "bitflip" {
                "toggles"
            } else {
                "negates"
            };
            line(text, key, &string(condition));
        }
        if let Some(sentences) = item["sentences"].as_array() {
            let rules = sentences
                .iter()
                .filter_map(|sentence| sentence["rule"].as_str().map(str::to_owned))
                .collect::<Vec<_>>();
            line(text, "rules", &strings(&rules));
        }
        let rendered = rendered_flip(item);
        for key in ["status", "reason", "killer"] {
            if let Some(value) = rendered[key].as_str() {
                line(text, key, &string(value));
            }
        }
        if rendered["status"] == crate::coverage::WAIVED {
            line(text, "standing", &string(standing(id)));
        }
        if let Some(horizons) = rendered["horizon"].as_array() {
            line(text, "horizon", &rendered_horizons(horizons));
        }
    }
}

/// What a coverage rendering writes of a flip item, beside its id: `{status, killer, reason,
/// horizon}`, a refused flip's `reason`, a distinguished flip's `killer` and an undistinguished
/// flip's `horizon` (its run row's, [`rendered_horizons`]), null where the rendering writes none
/// (module documentation).
#[must_use]
pub fn rendered_flip(item: &Value) -> Value {
    let status = item["status"].as_str().unwrap_or_default();
    let only = |wanted: &str, key: &str| {
        if status == wanted {
            item[key].as_str().map_or(Value::Null, |value| json!(value))
        } else {
            Value::Null
        }
    };
    json!({
        "status": status,
        "killer": only(crate::flips::DISTINGUISHED, "killer"),
        "reason": only(crate::flips::REFUSED, "reason"),
        "horizon": if status == crate::flips::UNDISTINGUISHED {
            item["horizon"].clone()
        } else {
            Value::Null
        },
    })
}

/// A survivor's agreements up to a horizon (a run row's `horizon`, `[{program, horizon:
/// {<channel>: {elements, opening}}}]`) as a rendering writes them: one inline table per program
/// and channel, `{ program, channel, elements, opening }`, one per line ([`list`]).
fn rendered_horizons(horizons: &[Value]) -> String {
    let items = horizons
        .iter()
        .flat_map(|entry| {
            let program = entry["program"].as_str().unwrap_or_default();
            entry["horizon"]
                .as_object()
                .into_iter()
                .flatten()
                .map(move |(channel, at)| {
                    format!(
                        "{{ program = {}, channel = {}, elements = {}, opening = {} }}",
                        string(program),
                        string(channel),
                        at["elements"].as_u64().unwrap_or_default(),
                        string(at["opening"].as_str().unwrap_or_default())
                    )
                })
        })
        .collect::<Vec<_>>();
    list(&items)
}

/// Whether a run document's row is of a mutation its author must fix before it is judged:
/// `invalid-mutation` or `not-admitted` ([`crate::cli::invalid_mutations`]).
fn refused_mutation(row: &Value) -> bool {
    matches!(
        row["status"].as_str(),
        Some(crate::search::INVALID_MUTATION | "not-admitted")
    )
}

/// The reason a rendering writes for a run document's row: the reason of a mutation its author
/// must fix ([`refused_mutation`]), else none (module documentation).
#[must_use]
pub fn rendered_reason(row: &Value) -> Value {
    if refused_mutation(row) {
        row["reason"].clone()
    } else {
        Value::Null
    }
}

/// A run row's `killed_by` as a lock states and compares it: where the row is `killed` and holds a
/// `killed_by` array, its program ids sorted, without a repeat; `None` otherwise (module
/// documentation; [`crate::lock`], "Every killer").
#[must_use]
pub fn rendered_killed_by(row: &Value) -> Option<Vec<String>> {
    if row["status"] != "killed" {
        return None;
    }
    let set = row["killed_by"]
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect::<std::collections::BTreeSet<_>>();
    Some(set.into_iter().collect())
}

/// A run row's `projections` entry as a lock compares and the rendering writes it: `{name,
/// status, killer}`, `killer` null unless the status is `killed` (module documentation).
#[must_use]
pub fn rendered_projection(entry: &Value) -> Value {
    json!({
        "name": entry["name"],
        "status": entry["status"],
        "killer": if entry["status"] == "killed" { entry["killer"].clone() } else { Value::Null },
    })
}

/// Each mutation's id and status, the reason of one its author must fix ([`refused_mutation`]),
/// a killed mutation's `killer`, with `killed_by` a full row's `killed_by`, and its entries
/// under the projections its row carries; then, where rows carry them, the counts per
/// projection (module documentation).
fn mutations(text: &mut String, document: &Value, lock: bool) {
    let rows = document["mutations"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let projected = rows.iter().any(|row| row["projections"].is_array());
    let attested = lock && rows.iter().any(|row| rendered_killed_by(row).is_some());
    if !rows.is_empty() {
        text.push('\n');
        comment(text, MUTATIONS_LEGEND);
        if attested {
            comment(text, KILLED_BY_LEGEND);
        }
        if projected {
            comment(text, PROJECTIONS_LEGEND);
        }
        if rows.iter().any(|row| {
            row["projections"].as_array().is_some_and(|entries| {
                entries
                    .iter()
                    .any(|entry| entry["status"] == crate::projected::NOT_JUDGED)
            })
        }) {
            comment(text, NOT_JUDGED_LEGEND);
        }
    }
    for (index, row) in rows.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[run.mutation]]\n"
        } else {
            "\n[[run.mutation]]\n"
        });
        line(text, "id", &string(row["id"].as_str().unwrap_or_default()));
        line(
            text,
            "status",
            &string(row["status"].as_str().unwrap_or_default()),
        );
        if let Some(reason) = rendered_reason(row).as_str() {
            line(text, "reason", &string(reason));
        }
        // A survivor some program of which agreed only up to its baseline's horizon: each such
        // program's channels, the elements they agreed on and why each opened.
        if let Some(horizons) = row["horizon"].as_array() {
            line(text, "horizon", &rendered_horizons(horizons));
        }
        if row["status"] == "killed" {
            if let Some(killer) = row["killer"].as_str() {
                line(text, "killer", &string(killer));
            }
            // A lock states the set sorted; the verdicts rendering lists it in corpus order.
            let killers = if lock {
                rendered_killed_by(row)
            } else {
                row["killed_by"].as_array().map(|killers| {
                    killers
                        .iter()
                        .filter_map(Value::as_str)
                        .map(str::to_owned)
                        .collect()
                })
            };
            if let Some(killers) = killers {
                line(text, "killed_by", &strings(&killers));
            }
        }
        if let Some(entries) = row["projections"].as_array() {
            let entries = entries
                .iter()
                .map(|entry| {
                    let entry = rendered_projection(entry);
                    let mut table = format!(
                        "{{ name = {}, status = {}",
                        string(entry["name"].as_str().unwrap_or_default()),
                        string(entry["status"].as_str().unwrap_or_default())
                    );
                    if let Some(killer) = entry["killer"].as_str() {
                        let _ = write!(table, ", killer = {}", string(killer));
                    }
                    table.push_str(" }");
                    table
                })
                .collect::<Vec<_>>();
            line(text, "projections", &list(&entries));
        }
    }
    if projected {
        projection_counts(text, rows);
    }
    program_expectations(text, document);
}

/// The name of a run section's rows that state each program's expectation verdict
/// (`[[run.program]]`, [`expectation_rows`]).
pub const PROGRAM_ROW: &str = "program";

/// The comment before a run section's first `[[run.program]]`: what a row is and what each word
/// says. A section with no such row has no such line.
pub const PROGRAMS_LEGEND: &[&str] = &[
    "Each [[run.program]] is a program of the corpus that states an expectation (`expect`, its",
    "flow's `expect_for`, or that it is rejected before it runs), by its id, sorted, and whether",
    "the definition meets it: holds, does-not-hold, inconclusive (no comparable end to check), or",
    "waived (it does not hold, as the flow's [[waiver]] check = \"expectation\" states); `waiver`,",
    "where the flow waives it, is the waiver's outcome (waived, lapsed or not-waived).",
];

/// Each program row of a run `document` with an expectation its flow checks (a non-null
/// `expectation` member, [`crate::expect`]), as the section states it: `(id, {expectation,
/// waiver})`, `expectation` the member's verdict word and `waiver` its waiver's outcome where the
/// flow waives it (null otherwise), sorted by id. The member's `detail` and `difference` explain
/// the verdict and are not stated, as a refusal's text is not: they hold a front end's and the
/// admission's prose (a parse error, a baseline's cause), which can change with no change of
/// verdict. A program without an expectation has no row.
#[must_use]
pub fn expectation_rows(document: &Value) -> Vec<(String, Value)> {
    let mut rows = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|row| {
            let id = row["id"].as_str()?;
            let verdict = row["expectation"]["verdict"].as_str()?;
            Some((
                id.to_owned(),
                json!({
                    "expectation": verdict,
                    "waiver": row["expectation"]["waiver"]["outcome"],
                }),
            ))
        })
        .collect::<Vec<_>>();
    rows.sort_by(|a, b| a.0.cmp(&b.0));
    rows
}

/// The `[[run.program]]` rows of a run `document` ([`expectation_rows`]), after
/// [`PROGRAMS_LEGEND`]; nothing where no program states an expectation, so such a section is the
/// bytes it was.
fn program_expectations(text: &mut String, document: &Value) {
    let rows = expectation_rows(document);
    if rows.is_empty() {
        return;
    }
    text.push('\n');
    comment(text, PROGRAMS_LEGEND);
    for (index, (id, row)) in rows.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[run.program]]\n"
        } else {
            "\n[[run.program]]\n"
        });
        line(text, "id", &string(id));
        line(
            text,
            "expectation",
            &string(row["expectation"].as_str().unwrap_or_default()),
        );
        if let Some(waiver) = row["waiver"].as_str() {
            line(text, "waiver", &string(waiver));
        }
    }
}

/// Each projection's counts over a run section's `rows`: one `{name, killed, survivors}` per
/// projection the rows name, in the order they first name them: the rows whose entry under it is
/// `killed`, and those whose entry is a survivor's status (`survived`, `timeout`, `unknown`;
/// [`crate::report::SURVIVOR_STATUSES`]). The rows are the ones the section holds, so a row a
/// lock keeps moves no count.
#[must_use]
pub fn projection_tallies(rows: &[Value]) -> Vec<Value> {
    let mut names = Vec::<&str>::new();
    for entry in rows
        .iter()
        .filter_map(|row| row["projections"].as_array())
        .flatten()
    {
        if let Some(name) = entry["name"].as_str()
            && !names.contains(&name)
        {
            names.push(name);
        }
    }
    names
        .into_iter()
        .map(|name| {
            let statuses = rows
                .iter()
                .filter_map(|row| row["projections"].as_array())
                .flatten()
                .filter(|entry| entry["name"] == name)
                .filter_map(|entry| entry["status"].as_str())
                .collect::<Vec<_>>();
            json!({
                "name": name,
                "killed": statuses.iter().filter(|status| **status == "killed").count(),
                "survivors": statuses
                    .iter()
                    .filter(|status| crate::report::SURVIVOR_STATUSES.contains(status))
                    .count(),
            })
        })
        .collect()
}

/// The `[[run.projection]]` rows ([`projection_tallies`]), after a comment saying what they
/// count.
fn projection_counts(text: &mut String, rows: &[Value]) {
    let tallies = projection_tallies(rows);
    if tallies.is_empty() {
        return;
    }
    text.push('\n');
    comment(text, PROJECTION_COUNTS_LEGEND);
    for (index, tally) in tallies.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[run.projection]]\n"
        } else {
            "\n[[run.projection]]\n"
        });
        line(
            text,
            "name",
            &string(tally["name"].as_str().unwrap_or_default()),
        );
        for key in ["killed", "survivors"] {
            line(text, key, &tally[key].to_string());
        }
    }
}

/// A compare section's rows (`[[compare.verdict]]`), in the order [`crate::compare::verdict_rows`]
/// gives them: each row's `implementation`, `program`, `view`, `required` and `verdict`, then its
/// `reason`, `difference`, `horizon`, `refused`, `outcome` (with `class`, the word a
/// `could-not-apply` answer states for its kind, right after it and only where the answer states
/// one, so a row without a class is the bytes it was before the member; or with `failure`, a
/// failed run's kind: the two never share a row), `assumes` (written inline, `assumes = ["free-constructors"]`, and only where nonempty, so a row
/// whose answer states no hypothesis is the bytes it was before the member), `request_sha256` and
/// `identity_sha256` where it has them.
/// The rows are `document`'s `verdicts` where a lock set them ([`crate::compare::keep`]), else its
/// live rows.
fn compare(text: &mut String, document: &Value) {
    let rows = match document["verdicts"].as_array() {
        Some(rows) => rows.clone(),
        None => crate::compare::verdict_rows(document),
    };
    if !rows.is_empty() {
        text.push('\n');
        comment(text, COMPARE_LEGEND);
    }
    for (index, row) in rows.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[compare.verdict]]\n"
        } else {
            "\n[[compare.verdict]]\n"
        });
        for key in ["implementation", "program", "view"] {
            line(text, key, &string(row[key].as_str().unwrap_or_default()));
        }
        line(text, "required", &(row["required"] == true).to_string());
        line(
            text,
            "verdict",
            &string(row["verdict"].as_str().unwrap_or_default()),
        );
        if let Some(reason) = row["reason"].as_str() {
            line(text, "reason", &string(reason));
        }
        for key in ["difference", "horizon", "refused"] {
            if let Some(value) = row[key].as_str() {
                line(text, key, &literal(value));
            }
        }
        for key in ["outcome", "class", "failure"] {
            if let Some(value) = row[key].as_str() {
                line(text, key, &string(value));
            }
        }
        if let Some(names) = row["assumes"].as_array().filter(|names| !names.is_empty()) {
            let names = names
                .iter()
                .map(|name| string(name.as_str().unwrap_or_default()))
                .collect::<Vec<_>>()
                .join(", ");
            line(text, "assumes", &format!("[{names}]"));
        }
        for key in ["request_sha256", "identity_sha256"] {
            if let Some(digest) = row[key].as_str() {
                line(text, key, &string(digest));
            }
        }
    }
    // The checks' rows (`[[check]]`), only in the section of a flow that evaluates a check.
    let checks = crate::compare::claims::check_rows(document);
    if !checks.is_empty() {
        text.push('\n');
        comment(text, CHECK_LEGEND);
    }
    // An array of subject names, or of such arrays, as TOML writes it.
    let names = |subjects: &Value| {
        format!(
            "[{}]",
            subjects
                .as_array()
                .into_iter()
                .flatten()
                .map(|subject| string(subject.as_str().unwrap_or_default()))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    for (index, row) in checks.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[compare.check]]\n"
        } else {
            "\n[[compare.check]]\n"
        });
        for key in ["check", "program"] {
            line(text, key, &string(row[key].as_str().unwrap_or_default()));
        }
        line(text, "required", &(row["required"] == true).to_string());
        line(
            text,
            "verdict",
            &string(row["verdict"].as_str().unwrap_or_default()),
        );
        let classes = row["classes"]
            .as_array()
            .into_iter()
            .flatten()
            .map(names)
            .collect::<Vec<_>>()
            .join(", ");
        line(text, "classes", &format!("[{classes}]"));
        if row["incomplete"].is_array() {
            line(text, "incomplete", &names(&row["incomplete"]));
        }
        if let Some(reason) = row["reason"].as_str() {
            line(text, "reason", &string(reason));
        }
    }
    // The agreement of each (implementation, view), counted from the rows the section holds,
    // so a row a run did not decide moves no count; a metric view agrees with no definition.
    let metrics = crate::compare::metric_views(document);
    let measured = |row: &Value| {
        metrics.iter().any(|metric| {
            row["implementation"] == metric.implementation.as_str()
                && row["view"] == metric.view.as_str()
        })
    };
    let counts = crate::compare::view_counts(rows.iter().filter(|row| !measured(row)).map(|row| {
        crate::compare::ViewEntry {
            implementation: row["implementation"].as_str().unwrap_or_default(),
            view: row["view"].as_str().unwrap_or_default(),
            required: row["required"] == true,
            verdict: row["verdict"].as_str().unwrap_or_default(),
            horizon: row["horizon"].clone(),
        }
    }));
    if !counts.is_empty() {
        text.push('\n');
        comment(text, VIEW_COUNTS_LEGEND);
    }
    for (index, count) in counts.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[compare.view]]\n"
        } else {
            "\n[[compare.view]]\n"
        });
        for key in ["implementation", "view"] {
            line(text, key, &string(count[key].as_str().unwrap_or_default()));
        }
        line(text, "required", &(count["required"] == true).to_string());
        for key in ["compared", "agreeing"] {
            line(text, key, &count[key].to_string());
        }
    }
    // The cases of each snapshot view, counted from the rows the section holds; a snapshot's
    // content is in no row.
    let snapshots = crate::compare::snapshot_counts(
        &crate::compare::snapshot_views(document),
        rows.iter().map(|row| {
            (
                row["implementation"].as_str().unwrap_or_default(),
                row["view"].as_str().unwrap_or_default(),
                row["verdict"].as_str().unwrap_or_default(),
            )
        }),
    );
    if !snapshots.is_empty() {
        text.push('\n');
        comment(text, SNAPSHOT_COUNTS_LEGEND);
    }
    for (index, count) in snapshots.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[compare.snapshot]]\n"
        } else {
            "\n[[compare.snapshot]]\n"
        });
        for key in ["projection", "implementation"] {
            line(text, key, &string(count[key].as_str().unwrap_or_default()));
        }
        for key in ["equal", "different", "pending"] {
            line(text, key, &count[key].to_string());
        }
    }
    // The programs of each deterministic metric view, counted from the rows the section holds.
    let deterministic = metrics
        .into_iter()
        .filter(|metric| !metric.host_dependent)
        .collect::<Vec<_>>();
    let metric_counts = crate::compare::metric_counts(
        &deterministic,
        rows.iter().map(|row| {
            (
                row["implementation"].as_str().unwrap_or_default(),
                row["view"].as_str().unwrap_or_default(),
                row["verdict"].as_str().unwrap_or_default(),
                None,
            )
        }),
    );
    if !metric_counts.is_empty() {
        text.push('\n');
        comment(text, METRIC_COUNTS_LEGEND);
    }
    for (index, count) in metric_counts.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[compare.metric]]\n"
        } else {
            "\n[[compare.metric]]\n"
        });
        for key in ["projection", "implementation", "metric"] {
            line(text, key, &string(count[key].as_str().unwrap_or_default()));
        }
        for key in ["measured", "improved", "regressed", "stayed", "pending"] {
            line(text, key, &count[key].to_string());
        }
    }
}

/// A query section's rows (`[[query.pattern]]`), one per obligation of `document`, in the pattern
/// list's order: each row's `id` and `status`, and its `witness` where it has one.
fn obligations(text: &mut String, document: &Value) {
    let rows = document["obligations"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    if !rows.is_empty() {
        text.push('\n');
        comment(text, QUERY_LEGEND);
    }
    for (index, row) in rows.iter().enumerate() {
        text.push_str(if index == 0 {
            "[[query.pattern]]\n"
        } else {
            "\n[[query.pattern]]\n"
        });
        for key in ["id", "status", "witness"] {
            if let Some(value) = row[key].as_str() {
                line(text, key, &string(value));
            }
        }
        if let Some(claims) = row["claims"].as_array().filter(|claims| !claims.is_empty()) {
            let entries = claims
                .iter()
                .map(|entry| {
                    format!(
                        "{{ program = {}, verdict = {} }}",
                        string(entry["program"].as_str().unwrap_or_default()),
                        string(entry["verdict"].as_str().unwrap_or_default()),
                    )
                })
                .collect::<Vec<_>>();
            line(text, "claims", &list(&entries));
        }
    }
}

/// A TOML literal string of `value` where it can be one (no `'` and no control character), so
/// that a JSON text reads as itself; else a basic string.
fn literal(value: &str) -> String {
    if value.contains('\'') || value.chars().any(char::is_control) {
        string(value)
    } else {
        format!("'{value}'")
    }
}

fn line(text: &mut String, key: &str, value: &str) {
    let _ = writeln!(text, "{key} = {value}");
}

/// `lines` as TOML comments, each `# <line>` (`#` alone for an empty one).
fn comment(text: &mut String, lines: &[&str]) {
    for line in lines {
        if line.is_empty() {
            text.push_str("#\n");
        } else {
            let _ = writeln!(text, "# {line}");
        }
    }
}

/// A TOML basic string.
fn string(value: &str) -> String {
    toml::Value::String(value.to_owned()).to_string()
}

/// A TOML array of basic strings, one per line ([`list`]).
fn strings(values: &[String]) -> String {
    let items = values.iter().map(|value| string(value)).collect::<Vec<_>>();
    list(&items)
}

/// A TOML array of rendered values, opening on its key's line, each value on a line of its own
/// with a trailing comma, and `]` on its own line, an empty array included (`key = [` then `]`):
/// adding or removing a value adds or removes its line and moves no other, and the transitions to
/// and from an empty array do too, so a lock's diff is the lines of the values that changed.
pub(crate) fn list(items: &[String]) -> String {
    let mut text = "[\n".to_owned();
    for item in items {
        let _ = writeln!(text, "  {item},");
    }
    text.push(']');
    text
}
