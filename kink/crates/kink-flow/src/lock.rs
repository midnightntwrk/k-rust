//! The corpus record, `kink.lock` (`run --lock FILE`, `coverage --lock FILE`, `compare --lock
//! FILE`, `query --lock FILE`): one file, one section per command. `[run]` holds the killer
//! record, one recorded killer per killed mutation, kept while it still kills, and each program's
//! expectation verdict ("Each program's expectation"); `[coverage]` holds
//! the coverage lock, one recorded killer per distinguished flip by the same rule, with each
//! family's open and waived obligations; `[compare]` holds one verdict per (implementation,
//! program, view) of the corpus's other implementations ([`crate::compare`]); `[query]` holds one
//! obligation per pattern of the pattern list, its status and, for a hit, its one recorded
//! witness, kept while it still hits ([`crate::query`], [`LockKind`]).
//!
//! Each command owns its section. It reads only its own, compares only its own under `--locked`,
//! and rewrites only its own, keeping the other sections' text byte for byte, so that
//! `coverage --locked` is unaffected by a stale `[run]`, and the reverse. A file with no section
//! for a command records nothing for it: a first `coverage` after only `run`s is no error.
//!
//! The header, before the first section, holds only what is the same for every section by
//! construction: the comment that says what the file is, `schema`, and, for a flow that names its
//! definition (a KRS flow, [`crate::manifest::KrsSpec::name`]), `definition = "PACKAGE:FACET"`.
//! Every section of a record is a function of one definition (a mutation is a patch of its K, an
//! obligation is one of its rules, a verdict compares its ends), so the record says which: a
//! record that does not name its subject can be overwritten by another's. A command whose flow
//! is for another definition than the one the file names is refused before anything runs, with
//! or without `--locked` ([`Lock::for_definition`]). A K flow's record names none, its `[spec]`
//! being the specification itself. Every value a verdict
//! depends on, the solver `profile`, the Z3 build and the specification's admission, is in each
//! section: each command writes its section at its own
//! time, on the build it runs on, and keeps the other as it is, so a value said once would be
//! wrong for the section the last command did not write, and a `run` on another Z3 build would
//! make `coverage --locked` stale for a change `coverage` did not make.
//!
//! # Hook modules
//!
//! A definition run with hook modules ([`crate::manifest::FlowManifest::hook_modules`]) has its
//! hooks' values computed by them, so each section states the identities of the modules its
//! verdicts were computed with (`[<command>.spec] hook_modules`, sorted, [`Lock::with_hook_modules`]),
//! as it states the solver build. A module that changed changes no K, and its new values may move
//! no verdict on today's corpus, so without the identities `--locked` would confirm a section
//! computed with other modules; with them, the section's header differs and `--locked` finds it
//! stale. A definition without modules writes no such key: its section is the bytes it was.
//!
//! A section is the lines from its `[run]`, `[coverage]`, `[compare]` or `[query]` line to the next such line
//! (or the end of the file), trailing blank lines aside: it is the command's verdicts rendering
//! after the record's header ([`crate::verdicts::lock_section`]), so a file only one command has
//! written is that command's `--output verdicts` (for a first-kill `run`; a full run's section
//! states `killed_by` sorted, with its legend, where the rendering lists it in corpus order).
//!
//! A command writes its section by a read-modify-write under an exclusive lock of the file's
//! directory: it reads the file again, keeps the other sections' text, writes the whole file to a
//! temporary name in the directory and renames it over the file ([`Store::write_text`]), then
//! releases the lock. Two commands that write at once each find the other's section in the file
//! they rewrite, so neither loses it; a reader never sees a part-written file.
//!
//! The record is an input. A run reads one fact from it: for each mutation id, the program id it
//! names as killer, which the search tries first ([`crate::search`], tier 2), and, in a flow that
//! declares projections, the killer its row names under each projection, which the search under
//! that projection tries first ([`Lock::projection_killers`]). Every status still
//! comes from runs or from tier-1 records; no status, cell or key is read from the record, so a
//! hand-edited or stale record can change which program is tried first, and so the cost and the
//! reported killer, but never a status. A query reads the same kind of fact from its section: for
//! each pattern id, the program id it names as witness, which the query asks first
//! ([`crate::query`]); a status is never read, and the witness is asked again on every query.
//!
//! The record is also an output: after a run that judged every mutation of its list its section
//! is rewritten ([`Lock::settle`]), so it states the verdicts of the current inputs. Its text is
//! the run's verdicts rendering, with each killed row's `killed_by` where the run attests it
//! (below), and each killed mutation's `killer` is a function of the record before the run and
//! of the inputs (the corpus, the definition, the mutation list, the budget, the solver profile
//! and kink's build), never of the cache, the host's clock (while no `budget.time_ms` bound
//! fires) or the order work was done in. A first-kill run and a full run write the same bytes
//! apart from the `killed_by` lines and their legend.
//!
//! # Every killer
//!
//! A killed `[[run.mutation]]` row may state `killed_by`, the set, sorted and without a repeat, of
//! every program whose comparison distinguished the mutant (an executed entry `distinguish`,
//! never `timeout` or `unknown`) in a run that compared every program of O on it: `run --full`,
//! whose row is a complete row of the kill matrix (its `killed_by` an array). The row's `killer`
//! stays the next run's first try, and is one of the set (a lock where it is not does not decode).
//! A row without `killed_by` is not attested: the run that wrote it did not complete the row (the
//! first-kill schedule establishes one killer), which says nothing of the other programs. A write
//! never carries a set over from the file: a first-kill run without `--locked` writes none, so a
//! lock keeps its sets only while full runs write it ([`Lock::attest`]).
//!
//! Each kill is an ended run that distinguished, a function of the inputs; the set also depends
//! on every program whose run on the mutant, or whose baseline, the clock stopped, since each
//! could have distinguished on a faster host. That is the clock rule of `killer` ([`crate::clock`])
//! applied to the set: where such a run exists, the recorded set is kept, and named as kept
//! (`lock.kept`) where it differs from this run's, when it holds every program that distinguished
//! here and each of its others is one the clock stopped here; the stopped runs are named
//! (`lock.clock_stopped`), so `--locked` finds the section `undecided`, not `unchanged`. Where no
//! set is recorded, or a run that ended contradicts it, the row states none. A program whose run
//! is `unknown` for a reason of the host (a native stack stop, a memory allowance refusal) is
//! treated as it is for `killer` and the status: as an `unknown`, not as a stopped run.
//!
//! Under `--locked` a full run compares each row's set like every other value, and a set that
//! differs is a change named on its row (`kink.lock: m: killed_by [a, b] -> [a, c]`). A run that
//! did not complete a row cannot know its set, so the set is not compared there; but where the
//! lock states one, the run's killer must be one of it, and where it is not the lock is stale on
//! that row (`kink.lock: m: killed_by [a, b] -> none (the killer c is not one of the recorded
//! set...)`). Entries under a projection keep only their `killer`: a run computes no set per
//! projection.
//!
//! # Each program's expectation
//!
//! `[run]` also states, after its mutation rows, one `[[run.program]]` row per program of the
//! corpus that states an expectation its flow checks ([`crate::expect`]: `expect`, the flow's
//! `expect_for`, or that the program is rejected before it runs): its `id`, `expectation`, the
//! verdict word of the run document's program row (`holds`, `does-not-hold`, `inconclusive`,
//! `waived`), and `waiver`, the outcome of the flow's waiver of it where it has one (`waived`,
//! `lapsed`, `not-waived`), sorted by id ([`crate::verdicts::expectation_rows`]). The verdict is
//! a function of the definition and the case, the baseline's ends checked against the case's
//! statement, so it is a verdict of the run's inputs like a mutation's status, and a reader of the
//! record alone can say whether the definition meets each program's expectation. The rows are in
//! `[run]`, not in a section of their own, because the record has one section per command and
//! `run` is the command that computes and writes them: a section of its own would have no
//! command to own it, and `coverage`, which computes the same verdict, keeps its own section's
//! verdicts. The expectation's `detail` and `difference` are not stated: they explain the verdict
//! in a front end's and the admission's prose (a parse error, a baseline's cause), which can
//! change with no verdict moving, as a refusal's text is not rendered. A program that states no
//! expectation has no row, so a corpus that states none writes the bytes it did before the rows.
//!
//! The rows follow the rule of the section they are in: they are written exactly when `[run]`
//! is ([`Lock::settle`]), and never read as an input (no run depends on an expectation). Under
//! `--locked` a row that moved, was added or was removed is a change, named on its program
//! (`lock.program_changes`, `kink.lock: program c1: expectation holds -> does-not-hold`), exit 1,
//! as a moved mutation row is; `--only` selects mutations, and every program's baseline is
//! judged whatever it selects, so the rows are compared under it too. A lock written before the
//! rows reads, recording no verdict ([`Lock::expectations`] is empty, and the `schema` is
//! unchanged); under `--locked` it is stale wherever the corpus states an expectation, since it
//! does not record that verdict and so cannot confirm it, and unchanged where the corpus states
//! none. A program whose baseline the clock stopped is `inconclusive` for the host's reason, so
//! its recorded verdict is kept by the clock rule ([`crate::clock`]): named in `lock.kept` where
//! it differs, the baseline in `lock.clock_stopped`, and `--locked` `undecided` where nothing
//! else differs; without a recorded verdict the run's own is written.
//!
//! Reading: `schema` must be `kink-flow-verdicts`, the command's section, where there is one, must
//! be a table and begin with its own `[run]`, `[coverage]`, `[compare]` or `[query]` line, and each
//! row (`[[run.mutation]]`, `[[coverage.flip]]`) must have a string `id` and may have a string
//! `killer`, a run row may have a `killed_by` that is an array of strings holding its `killer`
//! where it has one (read as a set; a lock written before the field has none, which reads as not
//! attested, so the `schema` is unchanged), a run row's `projections` being, where it has one, an
//! array of tables each with a
//! string `name` (no name twice) and strings `status` and `killer` where it has them, each
//! `[[query.pattern]]` a string `id` and may have a string `witness`, and each
//! `[[compare.verdict]]` a string `implementation`, `program` and `view`, and each
//! `[[run.program]]` a string `id` and `expectation`, a string `waiver` where it has one, and no
//! id twice; a compare row's `status` (`verdict`),
//! `reason`, `difference`, `horizon`, `refused`, `outcome` and `failure`, when they are strings,
//! are read only to report what changed (a compare row written before outcomes has none, which
//! reads, so the `schema` is unchanged; under `--locked` such a row differs from every row a run
//! decides, which states one, so the section is stale until a write records them, as a `[run]`
//! section written before its `[[run.program]]` rows is), and its `assumes`, where it is an array
//! of strings, is read likewise as a set (a row without it states no hypothesis, as an empty one
//! does, so a lock written before the member is not stale for it), and its `class`, where it is
//! a string, likewise (a row without it states no class, so a lock written before the member is
//! not stale for it either). A file
//! that is not TOML, has another schema, or repeats an id does not decode, and the command is
//! refused ([`Lock::read`]).
//!
//! A lock states no `version`: a file whose top level or command's section names one, or whose
//! top level names a `document` (one command's rendering at the top of the file, rows
//! `[[mutation]]` or `[[flip]]`), is a record in a layout kink no longer reads, and the command
//! is refused with or without `--locked`, the file left as it is; deleting it and running the
//! command without `--locked` records the section anew. A coverage section's family that lists
//! its waived obligations as `argued` rather than `waived` is read as `waived`, so `--locked`
//! names what a rewrite would change.

use crate::verdicts::{
    ASSUMED_TOTALS, PROGRAM_ROW, UNDERSPECIFIED, VERDICTS_SCHEMA, expectation_rows,
    lock_section_with, record_header, rendered_killed_by,
};
use kink_corpus::Store;
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

/// The record's file name in a corpus directory, the path the krs front end gives `run --lock`
/// and `coverage --lock` (kink-flow itself has no default path): kink's record of the corpus,
/// named for the tool, as `Cargo.lock` is for Cargo, since it holds every command's section.
pub const LOCK_FILE: &str = "kink.lock";

/// Which command's section of the record a lock is: a run's verdicts (`[run]`), one row per
/// mutation, a coverage command's (`[coverage]`), one row per flip, a compare command's
/// (`[compare]`), one row per (implementation, program, view), or a query command's (`[query]`),
/// one row per pattern (module documentation).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum LockKind {
    /// `run --lock`: `[run]`, `[[run.mutation]]` rows.
    #[default]
    Run,
    /// `coverage --lock`: `[coverage]`, `[[coverage.flip]]` rows.
    Coverage,
    /// `compare --lock`: `[compare]`, `[[compare.verdict]]` rows, each keyed by its
    /// `implementation`, `program` and `view` rather than an `id` ([`row_id`]).
    Compare,
    /// `query --lock`: `[query]`, `[[query.pattern]]` rows, each a pattern's obligation, with its
    /// recorded `witness` where it is a hit.
    Query,
}

/// The sections of a record, in the order a record writes them.
const SECTIONS: [LockKind; 4] = [
    LockKind::Run,
    LockKind::Coverage,
    LockKind::Compare,
    LockKind::Query,
];

impl LockKind {
    /// The command, and the name of its section (`run`, `coverage`, `compare`, `query`).
    #[must_use]
    pub const fn document(self) -> &'static str {
        match self {
            Self::Run => "run",
            Self::Coverage => "coverage",
            Self::Compare => "compare",
            Self::Query => "query",
        }
    }

    /// The name of a row's table inside the section (`mutation`, `flip`, `verdict`, `pattern`).
    #[must_use]
    pub const fn row(self) -> &'static str {
        match self {
            Self::Run => "mutation",
            Self::Coverage => "flip",
            Self::Compare => "verdict",
            Self::Query => "pattern",
        }
    }

    /// The section's first line (`[run]`, `[coverage]`, `[compare]`, `[query]`).
    fn heading(self) -> &'static str {
        match self {
            Self::Run => "[run]",
            Self::Coverage => "[coverage]",
            Self::Compare => "[compare]",
            Self::Query => "[query]",
        }
    }

    /// The key whose line opens a row's table in the rendering: `id`, and for a compare row
    /// `implementation`, the first of its three keys.
    const fn key_line(self) -> &'static str {
        match self {
            Self::Run | Self::Coverage | Self::Query => "id",
            Self::Compare => "implementation",
        }
    }

    /// The kind of the lock `document`'s rendering is: a coverage document's is a coverage lock,
    /// a compare document's a compare lock, a query document's a query lock, every other a run's.
    pub(crate) fn of(document: &Value) -> Self {
        if document["schema"] == crate::coverage::COVERAGE_SCHEMA {
            Self::Coverage
        } else if document["schema"] == crate::compare::COMPARE_SCHEMA {
            Self::Compare
        } else if document["schema"] == crate::query::QUERY_SCHEMA {
            Self::Query
        } else {
            Self::Run
        }
    }

    /// The rows of `document` a lock of this kind records: a run's mutations, a coverage
    /// document's flips, a compare document's verdict rows as the lock holds them
    /// (`verdicts`, which [`crate::compare::keep`] sets on the document a lock settles), a query
    /// document's obligations.
    fn rows(self, document: &Value) -> &[Value] {
        let rows = match self {
            Self::Run => &document["mutations"],
            Self::Coverage => &document["families"]["flips"]["items"],
            Self::Compare => &document["verdicts"],
            Self::Query => &document["obligations"],
        };
        rows.as_array().map_or(&[][..], Vec::as_slice)
    }

    /// What the rendering writes of a row of `document` that a lock compares: `{status, killer,
    /// reason}`, with a run row's `killed_by` where the section states one ([`rendered_killed_by`])
    /// and its `projections` (`[{name, status, killer}]`) where it has them (a
    /// horizon is rendered, and compared only as the rendering's text); for a
    /// compare row `{verdict, reason, difference, outcome}`, with `horizon`, `refused` and
    /// `failure` where the row has them, `class` where it is a string, and `assumes` where it is a
    /// nonempty array (its digests are compared as the rendering's text); for a query row
    /// `{status, witness}`.
    fn now(self, row: &Value) -> Value {
        match self {
            Self::Run => {
                let mut now = json!({
                    "status": row["status"],
                    "killer": row["killer"],
                    "reason": crate::verdicts::rendered_reason(row),
                });
                if let Some(set) = rendered_killed_by(row) {
                    now["killed_by"] = json!(set);
                }
                if let Some(projections) = row["projections"].as_array() {
                    now["projections"] = projections
                        .iter()
                        .map(crate::verdicts::rendered_projection)
                        .collect();
                }
                now
            }
            Self::Coverage => {
                let rendered = crate::verdicts::rendered_flip(row);
                json!({
                    "status": rendered["status"],
                    "killer": rendered["killer"],
                    "reason": rendered["reason"],
                })
            }
            Self::Compare => {
                let mut now = json!({
                    "verdict": row["verdict"],
                    "reason": row["reason"],
                    "difference": row["difference"],
                });
                if let Some(horizon) = row["horizon"].as_str() {
                    now["horizon"] = json!(horizon);
                }
                if let Some(refused) = row["refused"].as_str() {
                    now["refused"] = json!(refused);
                }
                // Every row a run decides has an outcome, so a recorded row without one (a lock
                // written before outcomes) differs from it: it does not record the outcome. A
                // kept row is the recorded one, and has one where the record does.
                for key in ["outcome", "failure"] {
                    if let Some(value) = row[key].as_str() {
                        now[key] = json!(value);
                    }
                }
                // A row whose answer states no class has no `class`, so a recorded row without
                // one (a lock written before the member) equals a row whose answer states none.
                if let Some(class) = row["class"].as_str() {
                    now["class"] = json!(class);
                }
                // A row that states no hypothesis has no `assumes`, so a recorded row without
                // one (a lock written before the member) equals a row whose answer states none.
                if let Some(assumes) = row["assumes"].as_array().filter(|names| !names.is_empty()) {
                    now["assumes"] = Value::Array(assumes.clone());
                }
                now
            }
            Self::Query => {
                let mut now = json!({"status": row["status"], "witness": row["witness"]});
                if let Some(claims) = row["claims"].as_array().filter(|claims| !claims.is_empty()) {
                    now["claims"] = Value::Array(claims.clone());
                }
                now
            }
        }
    }

    /// The members that name the row `id` in a change or a kept entry: `{mutation: id}`,
    /// `{flip: id}`, `{pattern: id}`, and for a compare row `{implementation, program, view}`.
    pub(crate) fn keyed(self, id: &str) -> Map<String, Value> {
        let mut keyed = Map::new();
        match self {
            Self::Run | Self::Coverage | Self::Query => {
                keyed.insert(self.row().into(), json!(id));
            }
            Self::Compare => {
                let parts: Vec<String> = serde_json::from_str(id).unwrap_or_default();
                for (key, part) in ["implementation", "program", "view"].iter().zip(parts) {
                    keyed.insert((*key).into(), json!(part));
                }
            }
        }
        keyed
    }

    /// How a line names the row a change or kept entry names ([`LockKind::keyed`]): its id, and
    /// for a compare row `IMPLEMENTATION PROGRAM VIEW`, as `compare --output text` does.
    pub(crate) fn named(self, entry: &Value) -> String {
        match self {
            Self::Run | Self::Coverage | Self::Query => {
                entry[self.row()].as_str().unwrap_or("?").to_owned()
            }
            Self::Compare => ["implementation", "program", "view"]
                .iter()
                .map(|key| entry[*key].as_str().unwrap_or("?"))
                .collect::<Vec<_>>()
                .join(" "),
        }
    }
}

/// The id of a compare row, its `(implementation, program, view)` as one JSON array: a function
/// of the three that no two rows share, whatever their names hold.
#[must_use]
pub fn compare_row_id(implementation: &str, program: &str, view: &str) -> String {
    json!([implementation, program, view]).to_string()
}

/// The id of a row of a `kind` section as TOML: its `id`, and for a compare row its three keys
/// ([`compare_row_id`]); `None` where one is not a string.
fn row_id(kind: LockKind, row: &toml::Table) -> Option<String> {
    let string = |key: &str| row.get(key).and_then(toml::Value::as_str);
    match kind {
        LockKind::Run | LockKind::Coverage | LockKind::Query => string("id").map(str::to_owned),
        LockKind::Compare => Some(compare_row_id(
            string("implementation")?,
            string("program")?,
            string("view")?,
        )),
    }
}

/// What a lock decodes to: the command's section's recorded facts, each row in the file's order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Lock {
    /// The command whose section this is.
    pub kind: LockKind,
    /// The path the command reads and writes.
    pub path: PathBuf,
    /// The file's text; `None` when the file is absent.
    pub text: Option<String>,
    /// The command's section's text, from its `[run]` or `[coverage]` line, ending with one
    /// newline; `None` when the file has none (it is absent, or only other commands wrote it).
    pub section: Option<String>,
    /// The line of the file, counted from 1, that `section` starts at.
    pub section_line: u64,
    /// The rows, in the file's order.
    pub rows: Vec<LockRow>,
    /// The section's header: each key outside its rows (a sub-table's as `table.key`, a coverage
    /// section's families left out) with its value, read only to name what changed
    /// ([`header_values`]).
    pub header: BTreeMap<String, Value>,
    /// A coverage section's open obligations by family (`[coverage.rules] open`, ...), read only
    /// to report what changed; empty for a run's.
    pub open: BTreeMap<String, Vec<String>>,
    /// A coverage section's waived obligations by family (each `waived` entry's `id`; an `argued`
    /// entry's in a lock written before waivers), read only to report what changed; empty for a
    /// run's and for a lock written before waivers were rendered.
    pub waived: BTreeMap<String, Vec<String>>,
    /// A coverage section's standing of each waived item (a `waived` entry's `standing`, a
    /// waived flip's), by id, read only to report what changed; empty for a run's and for a lock
    /// written before standings were rendered. A value that is not a string is left out, as an
    /// `open` that is not an array of ids is.
    pub standings: BTreeMap<String, String>,
    /// The definition the command's flow is for, which a write states in the record's header
    /// ([`Lock::for_definition`]); `None` for a K flow.
    pub definition: Option<String>,
    /// The definition the file's header names; `None` when the file is absent or names none (a K
    /// flow's record, or one written before records named their definition).
    pub recorded_definition: Option<String>,
    /// The definition's reachable assumed totalities, each its symbol and its reason, sorted and
    /// deduplicated by symbol ([`Lock::with_assumed_totals`]), which a write states in the
    /// command's section.
    pub assumed_totals: Vec<(String, String)>,
    /// The definition's reachable underspecified functions, each its symbol and its reason, sorted
    /// and deduplicated by symbol ([`Lock::with_underspecified`]), which a write states in the
    /// command's section.
    pub underspecified: Vec<(String, String)>,
    /// The identities of the hook modules the definition is run with, sorted
    /// ([`Lock::with_hook_modules`]), which a write states in the command's section.
    pub hook_modules: Vec<String>,
    /// A run section's expectation verdicts (`[[run.program]]`, module documentation, "Each
    /// program's expectation"), in the file's order; empty for every other section and for a run
    /// section written before them or whose corpus states no expectation.
    pub programs: Vec<LockedExpectation>,
}

/// One `[[run.program]]` row: a program that states an expectation, and the verdict of the
/// definition's baseline against it, as the run document's program row has it
/// ([`crate::verdicts::expectation_rows`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LockedExpectation {
    /// The program's id.
    pub id: String,
    /// The verdict word (`holds`, `does-not-hold`, `inconclusive`, `waived`).
    pub expectation: String,
    /// The outcome of the flow's waiver of the expectation, where it has one (`waived`,
    /// `lapsed`, `not-waived`).
    pub waiver: Option<String>,
}

impl LockedExpectation {
    /// The row as a lock compares it, `{expectation, waiver}`
    /// ([`crate::verdicts::expectation_rows`]'s shape).
    pub(crate) fn value(&self) -> Value {
        json!({"expectation": self.expectation, "waiver": self.waiver})
    }
}

/// One row of a lock's section (`[[run.mutation]]`, `[[coverage.flip]]`, `[[compare.verdict]]`,
/// `[[query.pattern]]`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LockRow {
    /// The row's `id`; a compare row's [`compare_row_id`].
    pub id: String,
    /// The recorded killer of a run or coverage row, the one fact a run reads; none in a compare
    /// or a query row.
    pub killer: Option<String>,
    /// A run row's recorded `killed_by`, sorted and without a repeat: every program whose
    /// comparison distinguished the mutant in a run that compared every program of O on it
    /// (`run --full`, [`Lock::killed_by`]). `None` where the row has none, which says only that
    /// the run that wrote it did not attest the set (a first-kill run, or a full run some run of
    /// which the clock stopped with nothing recorded to keep), never that no other program kills;
    /// none in every other section. Where it and `killer` are both present the killer is one of
    /// it (a lock where it is not does not decode).
    pub killed_by: Option<Vec<String>>,
    /// The recorded witness of a query row, the one fact a query reads; none in every other row.
    pub witness: Option<String>,
    /// The recorded status (a compare row's `verdict`) and reason, read only to report what
    /// changed.
    pub status: Option<String>,
    pub reason: Option<String>,
    /// A compare row's first difference, as the section writes it; read only to report what
    /// changed.
    pub difference: Option<String>,
    /// A compare row's horizon (an `agree-up-to` verdict's), as the section writes it; read only
    /// to report what changed. None in every other row.
    pub horizon: Option<String>,
    /// A compare row's refusal, the parts of a rejection both sides stated and agree on, as the
    /// section writes it; read only to report what changed. None in every other row.
    pub refused: Option<String>,
    /// A compare row's outcome, the implementation's own end on the program (the end its answer
    /// states, `failed` or `not-asked`, [`crate::compare::verdict_rows`]), and a failed run's
    /// kind, as the section writes them; read only to report what changed. `outcome` is none in
    /// a compare row of a lock written before outcomes, and both are none in every other row.
    pub outcome: Option<String>,
    pub failure: Option<String>,
    /// A compare row's `assumes`, the names of the hypotheses the implementation's answer rests
    /// on ([`crate::compare::read_assumes`]), sorted, as the section writes them; read only to
    /// report what changed. Empty where the row has none, which states no hypothesis, and in
    /// every other row.
    pub assumes: Vec<String>,
    /// A compare row's `class`, the word a `could-not-apply` answer states for what kind of
    /// could-not-apply it is ([`crate::compare::read_class`]), as the section writes it; read only
    /// to report what changed. None where the row has none, which states no class, and in every
    /// other row.
    pub class: Option<String>,
    /// A run row's entry under each projection the run listed (`projections`, projections
    /// PJ-11), in the row's order; `None` where the row has none (a flow that declares no
    /// projection, and every other section). Each entry's killer is a fact a run reads
    /// ([`Lock::projection_killers`]); its status is read only to report what changed.
    pub projections: Option<Vec<LockedProjection>>,
    /// A query row's per-program claim verdicts (`claims`), sorted by program id; `None` where
    /// the pattern declares no explicit `programs` (or in a lock written before claims were
    /// recorded), and in every other section.
    pub claims: Option<Vec<LockedClaim>>,
}

/// One entry of a query row's `claims`: one explicitly claimed program and its verdict (`holds`,
/// `does-not-hold`, or `inconclusive`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LockedClaim {
    pub program: String,
    pub verdict: String,
}

impl LockedClaim {
    /// The entry as a lock compares it, `{program, verdict}`.
    pub(crate) fn value(&self) -> Value {
        json!({"program": self.program, "verdict": self.verdict})
    }
}

/// One entry of a run row's `projections`: the mutation's status and, where it is killed, its
/// killer under one projection.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LockedProjection {
    pub name: String,
    pub status: Option<String>,
    pub killer: Option<String>,
}

impl LockedProjection {
    /// The entry as a lock compares it, `{name, status, killer}`
    /// ([`crate::verdicts::rendered_projection`]'s shape).
    pub(crate) fn value(&self) -> Value {
        json!({"name": self.name, "status": self.status, "killer": self.killer})
    }
}

impl LockRow {
    /// What a lock compares of the recorded row ([`LockKind::now`]'s shape for `kind`).
    fn recorded(&self, kind: LockKind) -> Value {
        match kind {
            LockKind::Run | LockKind::Coverage => {
                let mut recorded =
                    json!({"status": self.status, "killer": self.killer, "reason": self.reason});
                if let Some(set) = &self.killed_by {
                    recorded["killed_by"] = json!(set);
                }
                if let Some(projections) = &self.projections {
                    recorded["projections"] =
                        projections.iter().map(LockedProjection::value).collect();
                }
                recorded
            }
            LockKind::Query => {
                let mut recorded = json!({"status": self.status, "witness": self.witness});
                if let Some(claims) = &self.claims {
                    recorded["claims"] = claims.iter().map(LockedClaim::value).collect();
                }
                recorded
            }
            LockKind::Compare => {
                let mut recorded = json!({"verdict": self.status, "reason": self.reason,
                       "difference": self.difference});
                if let Some(horizon) = &self.horizon {
                    recorded["horizon"] = json!(horizon);
                }
                if let Some(refused) = &self.refused {
                    recorded["refused"] = json!(refused);
                }
                if let Some(outcome) = &self.outcome {
                    recorded["outcome"] = json!(outcome);
                }
                if let Some(failure) = &self.failure {
                    recorded["failure"] = json!(failure);
                }
                if let Some(class) = &self.class {
                    recorded["class"] = json!(class);
                }
                if !self.assumes.is_empty() {
                    recorded["assumes"] = json!(self.assumes);
                }
                recorded
            }
        }
    }
}

/// How a run ended, for [`Lock::settle`].
#[derive(Clone, Copy, Debug)]
pub struct Settle<'a> {
    /// `--locked`: compare, and leave the lock unwritten.
    pub locked: bool,
    /// `--verify`: leave the lock unwritten.
    pub verify: bool,
    /// The ids `--only` selected (empty: every mutation).
    pub only: &'a [String],
    /// A corpus error stopped the run, so some mutation of the list has no row.
    pub stopped: bool,
}

/// The keys of a coverage lock's family table that list its waived obligations: `waived`, and
/// `argued` in a lock written before waivers; read only to report what changed.
const WAIVED_KEYS: &[&str] = &["waived", "argued"];

/// A coverage lock family table's list of waived obligations ([`WAIVED_KEYS`]).
fn waived_key(section: &toml::Value) -> Option<&toml::Value> {
    WAIVED_KEYS.iter().find_map(|key| section.get(*key))
}

/// The next step of a lock that does not decode.
const REFUSED_NEXT: &str = "resolve the file, or delete it to start from the search's killers";

/// How [`Lock::write_section`] left the file.
enum Outcome {
    /// The file already held the text it would write.
    Unchanged,
    /// The file had no section for the command (or was absent), and now has one.
    Created,
    /// The command's section was replaced.
    Replaced,
}

impl Lock {
    /// Read the run's section of the record at `path` ([`Lock::read_kind`]).
    pub fn read(path: &Path) -> Result<Self, String> {
        Self::read_kind(path, LockKind::Run)
    }

    /// Read `kind`'s section of the record at `path`: an absent file, or one with no such
    /// section, is an empty lock; a file that does not decode is the refusal's detail (module
    /// documentation).
    pub fn read_kind(path: &Path, kind: LockKind) -> Result<Self, String> {
        let refused = |what: String| format!("{}: {what}; {REFUSED_NEXT}", path.display());
        let text = match fs::read_to_string(path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(Self {
                    kind,
                    path: path.to_path_buf(),
                    ..Self::default()
                });
            }
            Err(e) => return Err(refused(format!("cannot be read: {e}"))),
        };
        Self::decode(path, text, kind)
    }

    /// The lock as the record of a flow for `definition` (`PACKAGE:FACET`; `None` for a K flow),
    /// which a write then states in the record's header. A file that names another definition is
    /// refused, whatever the command: its sections are that definition's verdicts, so this
    /// command's rows would replace them (or, read as this flow's, give killers and statuses of
    /// another specification). A file that names none is read: it is a K flow's record, or one
    /// written before the record named it, which a command without `--locked` rewrites with the
    /// name (under `--locked` it is stale: its header lacks the line).
    pub fn for_definition(mut self, definition: Option<&str>) -> Result<Self, String> {
        if let Some(recorded) = &self.recorded_definition
            && Some(recorded.as_str()) != definition
        {
            let flow = definition.map_or_else(
                || "this flow names no definition (a K flow)".to_owned(),
                |definition| format!("this flow is for `{definition}`"),
            );
            return Err(format!(
                "{}: it is the record of the definition `{recorded}`, and {flow}: every section \
                 holds that definition's verdicts, which this command would replace with \
                 another's; give --lock this flow's own file",
                self.path.display()
            ));
        }
        self.definition = definition.map(str::to_owned);
        Ok(self)
    }

    /// The lock as the record of a definition whose reachable functions `assumed` (each a symbol
    /// and its reason) are total on its author's word, which a write states in the command's
    /// section (`[<command>.assumed_totals]`, [`crate::verdicts::lock_section_with`]). Entries are
    /// sorted and deduplicated by symbol. Every verdict of the section may rest on each: a backend
    /// takes a total function's application to have a value. So a change of the list changes the
    /// section, as a change of the definition's verdicts does, and `--locked` finds the section
    /// stale; a definition with none writes no such table, so its section is the one it was.
    #[must_use]
    pub fn with_assumed_totals(mut self, assumed: &[(String, String)]) -> Self {
        self.assumed_totals = normalize_table_entries(assumed);
        self
    }

    /// The lock as the record of a definition whose reachable functions `underspecified` (each a
    /// symbol and its reason) are explicitly marked underspecified, which a write states in the
    /// command's section (`[<command>.underspecified]`, [`crate::verdicts::lock_section_with`]),
    /// right after `[<command>.assumed_totals]`. Entries are sorted and deduplicated by symbol. A
    /// change of the list changes the section, so `--locked` finds it stale; a definition with
    /// none writes no such table, preserving byte-identical lockfiles.
    #[must_use]
    pub fn with_underspecified(mut self, underspecified: &[(String, String)]) -> Self {
        self.underspecified = normalize_table_entries(underspecified);
        self
    }

    /// The lock as the record of a definition run with the hook modules `modules`
    /// ([`crate::manifest::FlowManifest::hook_modules`]), whose identities, sorted, a write states
    /// in the command's `[<command>.spec]` table (`hook_modules`,
    /// [`crate::verdicts::lock_section_with`]); never their paths, which name where a module was
    /// read, not what it is. A module computes the values of the hooks its namespace serves, so
    /// every verdict of the section is relative to its bytes, and a module whose bytes changed
    /// changes no K and may move no verdict on today's corpus: the identities are what tell a
    /// section computed with other modules. A changed module therefore changes the section's
    /// header, and `--locked` finds it stale, naming `spec.hook_modules` among its header
    /// changes; a definition without modules writes no such key, so its section is the one it
    /// was.
    #[must_use]
    pub fn with_hook_modules(mut self, modules: &[crate::manifest::HookModule]) -> Self {
        let mut identities = modules
            .iter()
            .map(|module| module.sha256.to_string())
            .collect::<Vec<_>>();
        identities.sort();
        self.hook_modules = identities;
        self
    }

    /// Read `kind`'s section of the record at `path` for a command whose flow is for
    /// `definition`: [`Lock::read_kind`], then [`Lock::for_definition`].
    pub fn read_for(path: &Path, kind: LockKind, definition: Option<&str>) -> Result<Self, String> {
        Self::read_kind(path, kind)?.for_definition(definition)
    }

    /// The lock `text` of the file at `path` decodes to, for `kind`'s section; a text that does
    /// not decode is the refusal's detail ([`Lock::read_kind`]).
    fn decode(path: &Path, text: String, kind: LockKind) -> Result<Self, String> {
        let refused = |what: String| format!("{}: {what}; {REFUSED_NEXT}", path.display());
        let table: toml::Table = text
            .parse()
            .map_err(|e: toml::de::Error| refused(format!("is not TOML: {}", e.message())))?;
        if table.get("schema").and_then(toml::Value::as_str) != Some(VERDICTS_SCHEMA) {
            return Err(refused(format!("its schema is not {VERDICTS_SCHEMA:?}")));
        }
        let recorded_definition = match table.get("definition") {
            None => None,
            Some(toml::Value::String(definition)) => Some(definition.clone()),
            Some(_) => return Err(refused("its definition is not a string".to_owned())),
        };
        let name = kind.document();
        let source = match table.get(name) {
            None => None,
            Some(toml::Value::Table(section)) => Some(section),
            Some(_) => return Err(refused(format!("its {name} is not a table"))),
        };
        // A lock states no `version`; one that names it, at its top or in the command's section,
        // is a record kink no longer reads, as is one with a `document` at its top (one command's
        // rendering as the whole file).
        if table.contains_key("version") || source.is_some_and(|s| s.contains_key("version")) {
            return Err(refused(
                "it names `version`, which a lock no longer states (delete the line)".to_owned(),
            ));
        }
        if table.contains_key("document") {
            return Err(refused(
                "it names a `document` at its top, a layout kink no longer reads".to_owned(),
            ));
        }
        let empty = toml::Table::new();
        let source = source.unwrap_or(&empty);
        let found = sections(&text)
            .into_iter()
            .find(|(found, _, _)| *found == kind);
        let (section, section_line) = match found {
            Some((_, line, slice)) => (Some(trimmed(slice)), line),
            None if table.contains_key(name) => {
                return Err(refused(format!(
                    "its {name} section does not begin with a line `{}`",
                    kind.heading()
                )));
            }
            None => (None, 0),
        };
        let noun = kind.row();
        let listed_rows = match source.get(noun) {
            None => &[][..],
            Some(toml::Value::Array(rows)) => rows.as_slice(),
            Some(_) => return Err(refused(format!("its {noun} is not an array of tables"))),
        };
        let mut rows = Vec::with_capacity(listed_rows.len());
        let mut seen = BTreeSet::new();
        for (index, row) in listed_rows.iter().enumerate() {
            let Some(row) = row.as_table() else {
                return Err(refused(format!("{noun} {} is not a table", index + 1)));
            };
            let Some(id) = row_id(kind, row) else {
                return Err(refused(match kind {
                    LockKind::Compare => format!(
                        "{noun} {} has no string implementation, program and view",
                        index + 1
                    ),
                    _ => format!("{noun} {} has no string id", index + 1),
                }));
            };
            let id = id.as_str();
            if !seen.insert(id.to_owned()) {
                let shown = match kind {
                    LockKind::Compare => id.to_owned(),
                    _ => format!("{id:?}"),
                };
                return Err(refused(format!("the {noun} {shown} is listed twice")));
            }
            // A query row's recorded fact is its witness, a run's and a flip's its killer; a row
            // holds only its own section's.
            let fact = |key: &str, applies: bool| match row.get(key) {
                Some(toml::Value::String(value)) if applies => Ok(Some(value.clone())),
                Some(_) if applies => Err(refused(format!("the {key} of {id:?} is not a string"))),
                _ => Ok(None),
            };
            let killer = fact("killer", matches!(kind, LockKind::Run | LockKind::Coverage))?;
            let killed_by = match row.get("killed_by") {
                Some(set) if kind == LockKind::Run => {
                    let set = killer_set(set).ok_or_else(|| {
                        refused(format!(
                            "the killed_by of {id:?} is not an array of strings"
                        ))
                    })?;
                    if killer.as_ref().is_some_and(|killer| !set.contains(killer)) {
                        return Err(refused(format!(
                            "the killer of {id:?} is not one of its killed_by"
                        )));
                    }
                    Some(set)
                }
                _ => None,
            };
            let witness = fact("witness", kind == LockKind::Query)?;
            let projections = match row.get("projections") {
                Some(entries) if kind == LockKind::Run => Some(
                    locked_projections(entries)
                        .map_err(|what| refused(format!("the projections of {id:?} {what}")))?,
                ),
                _ => None,
            };
            let claims = match row.get("claims") {
                Some(entries) if kind == LockKind::Query => Some(
                    locked_claims(entries)
                        .map_err(|what| refused(format!("the claims of {id:?} {what}")))?,
                ),
                _ => None,
            };
            let string = |key: &str| {
                row.get(key)
                    .and_then(toml::Value::as_str)
                    .map(str::to_owned)
            };
            rows.push(LockRow {
                id: id.to_owned(),
                killer,
                killed_by,
                witness,
                status: string(if kind == LockKind::Compare {
                    "verdict"
                } else {
                    "status"
                }),
                reason: string("reason"),
                difference: string("difference"),
                horizon: string("horizon").filter(|_| kind == LockKind::Compare),
                refused: string("refused").filter(|_| kind == LockKind::Compare),
                outcome: string("outcome").filter(|_| kind == LockKind::Compare),
                failure: string("failure").filter(|_| kind == LockKind::Compare),
                assumes: row
                    .get("assumes")
                    .filter(|_| kind == LockKind::Compare)
                    .and_then(killer_set)
                    .unwrap_or_default(),
                class: string("class").filter(|_| kind == LockKind::Compare),
                projections,
                claims,
            });
        }
        // A run section's expectation verdicts: each `[[run.program]]` a string `id`, no id twice,
        // a string `expectation` and, where it has one, a string `waiver`.
        let programs = match source.get(PROGRAM_ROW) {
            Some(rows) if kind == LockKind::Run => locked_expectations(rows)
                .map_err(|what| refused(format!("its {PROGRAM_ROW} {what}")))?,
            _ => Vec::new(),
        };
        // A coverage section's open and waived obligations: each family table's `open`, an array
        // of ids, and `waived` (`argued` in a lock written before waivers), an array of
        // `{ id, standing }` entries; read only to report what changed.
        let open_id = |entry: &toml::Value| entry.as_str().map(str::to_owned);
        let entry_id = |entry: &toml::Value| entry.get("id")?.as_str().map(str::to_owned);
        let families = || {
            source
                .iter()
                .filter(|(family, _)| crate::coverage::FAMILIES.contains(&family.as_str()))
        };
        let listed = |keys: &[&str], id: &dyn Fn(&toml::Value) -> Option<String>| match kind {
            LockKind::Run | LockKind::Compare | LockKind::Query => BTreeMap::new(),
            LockKind::Coverage => families()
                .filter_map(|(family, section)| {
                    let ids = keys.iter().find_map(|key| section.get(*key))?.as_array()?;
                    let ids = ids.iter().map(id).collect::<Option<Vec<_>>>()?;
                    Some((family.clone(), ids))
                })
                .collect(),
        };
        // Each waived item's standing: a `waived` (`argued`) entry's, and a waived flip's on its
        // row. A standing that is not a string is left out, as an `open` that is not an array of
        // ids is.
        let standings = match kind {
            LockKind::Run | LockKind::Compare | LockKind::Query => BTreeMap::new(),
            LockKind::Coverage => {
                let standing = |entry: &toml::Value| {
                    Some((
                        entry_id(entry)?,
                        entry.get("standing")?.as_str()?.to_owned(),
                    ))
                };
                let entries = families()
                    .filter_map(|(_, section)| waived_key(section)?.as_array())
                    .flatten()
                    .chain(listed_rows);
                entries.filter_map(standing).collect()
            }
        };
        Ok(Self {
            kind,
            path: path.to_path_buf(),
            text: Some(text),
            section,
            section_line,
            rows,
            header: header_values(source, kind),
            open: listed(&["open"], &open_id),
            waived: listed(WAIVED_KEYS, &entry_id),
            standings,
            definition: None,
            recorded_definition,
            assumed_totals: Vec::new(),
            underspecified: Vec::new(),
            hook_modules: Vec::new(),
            programs,
        })
    }

    /// The table of the command's recorded facts, as TOML: its section's table; `None` where
    /// nothing is recorded or the file no longer reads.
    /// [`crate::clock`] reads a kept row's `horizon` and the `undecided` ids from it, which
    /// [`Lock`] does not decode.
    #[must_use]
    pub fn recorded_table(&self) -> Option<toml::Table> {
        let table = self.text.as_deref()?.parse::<toml::Table>().ok()?;
        match table.get(self.kind.document()) {
            Some(toml::Value::Table(section)) => Some(section.clone()),
            _ => None,
        }
    }

    /// Whether the file records anything for the command: a section.
    #[must_use]
    pub fn records(&self) -> bool {
        self.section.is_some() || !self.header.is_empty() || !self.rows.is_empty()
    }

    /// Each mutation (or flip) id with its recorded killer; empty for a compare or query section,
    /// whose rows record none ([`Lock::witnesses`]).
    #[must_use]
    pub fn killers(&self) -> BTreeMap<String, String> {
        self.rows
            .iter()
            .filter_map(|row| Some((row.id.clone(), row.killer.clone()?)))
            .collect()
    }

    /// Each mutation id of a run section with its recorded `killed_by`, the set of every program
    /// that kills it as a run that compared every program on it attested ([`LockRow::killed_by`]);
    /// a row with none is left out: its set is not attested. Empty for every other section.
    #[must_use]
    pub fn killed_by(&self) -> BTreeMap<String, Vec<String>> {
        self.rows
            .iter()
            .filter_map(|row| Some((row.id.clone(), row.killed_by.clone()?)))
            .collect()
    }

    /// Each mutation id of a run section with its recorded killer under each projection, by
    /// projection name (a row's `projections` entries that name one): the killer a run tries
    /// first under that projection while it kills there (decision U2, per projection); empty for
    /// every other section and for a flow that declares no projection.
    #[must_use]
    pub fn projection_killers(&self) -> BTreeMap<String, BTreeMap<String, String>> {
        self.rows
            .iter()
            .filter_map(|row| {
                let killers = row
                    .projections
                    .iter()
                    .flatten()
                    .filter_map(|entry| Some((entry.name.clone(), entry.killer.clone()?)))
                    .collect::<BTreeMap<_, _>>();
                (!killers.is_empty()).then(|| (row.id.clone(), killers))
            })
            .collect()
    }

    /// Each pattern id of a query section with its recorded witness; empty for every other
    /// section, whose rows record none.
    #[must_use]
    pub fn witnesses(&self) -> BTreeMap<String, String> {
        self.rows
            .iter()
            .filter_map(|row| Some((row.id.clone(), row.witness.clone()?)))
            .collect()
    }

    /// The run document's `lock` of a run that has not finished, which every report written
    /// before the last one carries: nothing written yet.
    #[must_use]
    pub fn pending(&self) -> Value {
        self.not_written("stopped")
    }

    /// The run document's `lock` when nothing was compared or written, for `reason`.
    #[must_use]
    pub fn not_written(&self, reason: &str) -> Value {
        not_written(&self.path, reason)
    }

    /// Settle the command's section after a run whose document is `document`: compare the
    /// section the run would write with the file's, and write it after a run that judged every
    /// mutation of its list in search mode without `--locked`. The value is the document's
    /// `lock`: `{path, status, reason, header, header_changes, changes, difference, clock_stopped,
    /// kept}` (README, "The corpus record"), with `detail` when a write failed; the flag is false
    /// when a write failed. An entry of the command's section that a run the clock stopped could
    /// change keeps its recorded value ([`crate::clock`]: `clock_stopped`, `kept`), so the
    /// section written holds it, and under `--locked` a section that differs in nothing else is
    /// `undecided`; the other command's section is untouched by it, as by every write.
    ///
    /// Under `--locked` a section that differs from the rendering only in its header is `stale`,
    /// like one whose rows differ. In particular a section recorded on another Z3 build (its
    /// `z3_version` or `z3_library_sha256`) is a finding even when every row agrees. Under the Z3
    /// profile a verdict is a function of the inputs and of the solver build, so the build is part
    /// of the instrument the section was measured with, as the profile is. `--locked` asks whether
    /// this run, on this instrument, writes the committed section. A run on another build cannot
    /// confirm that, because rows that agree on today's corpus do not make two builds
    /// interchangeable for the next edit. Passing it would leave the repository's lock naming a
    /// build no check ran on, so a later moved row would be blamed on the corpus while the header
    /// misnamed the solver. When every row agrees the fix is a header-only rewrite (a run
    /// without `--locked`), which review sees as exactly that. The other command's section is
    /// neither compared nor written.
    #[must_use]
    pub fn settle(&self, store: &Store, document: &Value, run: Settle<'_>) -> (Value, bool) {
        let path = self.path.display().to_string();
        let refused = document["spec"]["outcome"] == "refused";
        if refused || run.stopped {
            let reason = if refused { "refused" } else { "stopped" };
            return (self.not_written(reason), true);
        }
        // An entry of the command's section that a run the clock stopped decided keeps its
        // recorded value: the section compared and written is the rendering of the document with
        // those values ([`crate::clock`]).
        let mut clock = crate::clock::keep(self, document);
        self.attest(run.locked, &mut clock);
        self.keep_expectations(&mut clock);
        let document = &clock.document;
        let section = match lock_section_with(
            document,
            &self.assumed_totals,
            &self.underspecified,
            &self.hook_modules,
        ) {
            Ok(section) if LockKind::of(document) == self.kind => section,
            _ => return (self.not_written("refused"), true),
        };
        let kind = self.kind;
        // The record's header is the file's: a file whose header is not the one a write gives
        // differs in its header, as one with no section for the command does.
        let file_header = self.text.as_deref().is_some_and(|text| {
            split(text).0.trim_end_matches('\n')
                == record_header(self.definition.as_deref()).trim_end()
        });
        let header = !file_header
            || self
                .section
                .as_deref()
                .is_none_or(|old| head(kind, old) != head(kind, &section));
        let header_changes = self.header_changes(&section);
        let changes = self.changes(document, run.only);
        // A run section's expectation rows that moved, compared under `--only` too: `--only`
        // selects mutations, and every program's baseline, so its expectation, is judged whatever
        // it selects.
        let program_changes = self.program_changes(document);
        // Under `--only` the rows it did not select may differ from the file's: only the selected
        // rows and the header are compared, so no first difference of the whole section is
        // named.
        let difference = if run.only.is_empty() {
            self.difference(&section)
        } else {
            Value::Null
        };
        let open = (kind == LockKind::Coverage).then(|| self.open_changes(document));
        // A compare section's check rows that moved (`crate::compare::claims`), named where any
        // did; and whether the section holds the pair rows of a build before checks, which this
        // run's section replaces.
        let (check_changes, holds_pairs) = if kind == LockKind::Compare {
            let recorded = self.recorded_table();
            (
                crate::compare::claims::check_changes(recorded.as_ref(), document),
                crate::compare::claims::holds_pairs(recorded.as_ref()),
            )
        } else {
            (Vec::new(), false)
        };
        let standings = (kind == LockKind::Coverage).then(|| self.waiver_changes(document));
        let value = |status: &str, reason: Option<&str>, header: bool, changes: Vec<Value>| {
            let mut value = json!({
                "path": path,
                "status": status,
                "reason": reason,
                "header": header,
                "header_changes": header_changes,
                "changes": changes,
                "difference": difference,
                "clock_stopped": clock.stopped,
                "kept": clock.kept,
            });
            if let Some(open) = &open {
                value["open_changes"] = json!(open);
            }
            if let Some(standings) = &standings {
                value["waiver_changes"] = json!(standings);
            }
            if !check_changes.is_empty() {
                value["check_changes"] = json!(check_changes);
            }
            if holds_pairs {
                value["holds_pairs"] = json!(true);
            }
            // Absent where no expectation row moved, so such a lock value is the one it was.
            if !program_changes.is_empty() {
                value["program_changes"] = json!(program_changes);
            }
            // A run's entries under a projection it left undecided over a recorded verdict, where
            // there are any (a flow that declares none has no member).
            if kind == LockKind::Compare || !clock.failed.is_empty() {
                value["failed"] = json!(clock.failed);
            }
            value
        };
        if run.locked {
            // Under `--only` the checks it evaluated are compared row by row too: each is one
            // whose implementation subjects are all selected. A section of pair rows differs
            // whatever was selected: its rows are replaced.
            let differs = if run.only.is_empty() {
                !file_header || self.section.as_deref() != Some(section.as_str())
            } else {
                header
                    || !changes.is_empty()
                    || !check_changes.is_empty()
                    || holds_pairs
                    || !program_changes.is_empty()
            };
            // Not a difference, and not confirmed either: some entry rests on a run the clock
            // stopped (or, for `compare`, on a run of an implementation that gave no answer), so
            // this host cannot decide it.
            let status = if differs {
                "stale"
            } else if clock.stopped.is_empty() && clock.failed.is_empty() {
                "unchanged"
            } else {
                "undecided"
            };
            let mut locked = value(status, Some("locked"), header, changes);
            // A whole section found stale says whether any value differs, or only how the
            // values are written ([`Lock::rendering_only`]).
            if status == "stale" && run.only.is_empty() {
                locked["rendering_only"] = json!(self.rendering_only(&section));
            }
            return (locked, true);
        }
        let not_written = |reason: &str, changes: Vec<Value>| {
            (value("not-written", Some(reason), header, changes), true)
        };
        if run.verify {
            return not_written("verify", changes);
        }
        if !run.only.is_empty() {
            return not_written("only", changes);
        }
        match self.write_section(store, &section) {
            Ok(written) => {
                let status = match written {
                    Outcome::Unchanged => "unchanged",
                    Outcome::Created => "created",
                    Outcome::Replaced => "written",
                };
                (value(status, None, header, changes), true)
            }
            Err(e) => {
                let mut failed = value("not-written", Some("write-failed"), header, changes);
                failed["detail"] = json!(format!("cannot write {path}: {e}"));
                (failed, false)
            }
        }
    }

    /// Give each row of a run's kept document (`clock.document`, [`crate::clock::keep`]) the
    /// `killed_by` its section states (module documentation, "Every killer"): a killed row's set
    /// where this run attests it, the recorded set where the clock rule keeps it, and, under
    /// `--locked` (`locked`), the recorded set where this run did not compare every program on
    /// the row but its killer is one of it, so that the set is not compared there; none otherwise.
    /// A row whose set depends on a run the clock stopped and that keeps the recorded set names
    /// the stopped runs (`clock.stopped`) and, where the set differs, the kept set
    /// (`clock.kept`). A set that does not hold the row's killer is stated nowhere: the search's
    /// killer of a full row is one of its `killed_by`, and the record is read back after a write.
    fn attest(&self, locked: bool, clock: &mut crate::clock::Kept) {
        if self.kind != LockKind::Run {
            return;
        }
        let baseline = clock.document["programs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|row| crate::clock::baseline_stopped(row))
            .filter_map(|row| row["id"].as_str().map(str::to_owned))
            .collect::<Vec<_>>();
        let Some(rows) = clock
            .document
            .get_mut("mutations")
            .and_then(Value::as_array_mut)
        else {
            return;
        };
        let mut on_baseline = false;
        for row in rows {
            let Some(id) = row["id"].as_str().map(str::to_owned) else {
                continue;
            };
            let recorded = self
                .rows
                .iter()
                .find(|recorded| recorded.id == id)
                .and_then(|recorded| recorded.killed_by.clone());
            let killer = row["killer"].as_str().map(str::to_owned);
            let set = if row["status"] != "killed" {
                None
            } else if let Some(computed) = row["killed_by"].as_array() {
                // A full row: every program of O was a cell. The set is this run's unless a run
                // it depends on was stopped by the clock: each program whose run on the mutant
                // timed out, and each whose baseline did (it would be comparable on a faster
                // host), could have distinguished.
                let now = computed
                    .iter()
                    .filter_map(Value::as_str)
                    .map(str::to_owned)
                    .collect::<BTreeSet<_>>();
                let mutant = crate::clock::mutant_timeouts(row);
                let stops = mutant
                    .iter()
                    .chain(&baseline)
                    .cloned()
                    .collect::<BTreeSet<_>>();
                if stops.is_empty() {
                    Some(now.into_iter().collect())
                } else {
                    // The recorded set is kept where it holds every program that distinguished
                    // here, and each of its others is one whose run here the clock stopped;
                    // otherwise a run that ended contradicts it, and no set is attested.
                    let kept = recorded.filter(|set| {
                        now.iter().all(|program| set.contains(program))
                            && set
                                .iter()
                                .all(|program| now.contains(program) || stops.contains(program))
                    });
                    if let Some(set) = &kept {
                        on_baseline |= !baseline.is_empty();
                        for program in &mutant {
                            let stop = json!({"program": program, "run": "mutant", "mutation": id});
                            if !clock.stopped.contains(&stop) {
                                clock.stopped.push(stop);
                            }
                        }
                        let now = now.into_iter().collect::<Vec<_>>();
                        if *set != now {
                            let side = |set: &[String]| {
                                json!({"status": row["status"], "killer": row["killer"],
                                       "killed_by": set})
                            };
                            clock
                                .kept
                                .push(json!({"mutation": id, "recorded": side(set),
                                             "now": side(&now)}));
                        }
                    }
                    kept
                }
            } else if locked {
                // Not compared: a run that did not compare every program on the row cannot know
                // its set, only that its killer is one of it.
                recorded.filter(|set| killer.as_ref().is_some_and(|killer| set.contains(killer)))
            } else {
                None
            };
            let set = set.filter(|set| killer.as_ref().is_some_and(|killer| set.contains(killer)));
            row["killed_by"] = set.map_or(Value::Null, |set| json!(set));
        }
        let listed = clock.stopped.iter().any(|stop| stop["run"] == "baseline");
        if on_baseline && !listed {
            let stops = baseline
                .iter()
                .map(|program| json!({"program": program, "run": "baseline"}));
            clock.stopped.splice(0..0, stops);
        }
    }

    /// Give each program row of a run's kept document (`clock.document`) whose baseline the clock
    /// stopped ([`crate::clock::baseline_stopped`]) and that states an expectation the verdict its
    /// `[[run.program]]` row records, where it has one: the run's `inconclusive` is the host's
    /// (on a faster host the baseline could have ended, and been checked), so it neither confirms
    /// nor contradicts the recorded verdict, which is kept, named in `clock.kept` where it
    /// differs, and the stopped baseline is named in `clock.stopped`, so `--locked` finds a
    /// section that differs in nothing else `undecided`. A program the lock records no verdict
    /// for is written with the run's own (module documentation, "Each program's expectation").
    fn keep_expectations(&self, clock: &mut crate::clock::Kept) {
        if self.kind != LockKind::Run {
            return;
        }
        let Some(rows) = clock
            .document
            .get_mut("programs")
            .and_then(Value::as_array_mut)
        else {
            return;
        };
        for row in rows {
            if !crate::clock::baseline_stopped(row) || row["expectation"]["verdict"].is_null() {
                continue;
            }
            let Some(id) = row["id"].as_str().map(str::to_owned) else {
                continue;
            };
            let stop = json!({"program": id, "run": "baseline"});
            if !clock.stopped.contains(&stop) {
                let at = clock
                    .stopped
                    .iter()
                    .take_while(|stop| stop["run"] == "baseline")
                    .count();
                clock.stopped.insert(at, stop);
            }
            let Some(recorded) = self.programs.iter().find(|recorded| recorded.id == id) else {
                continue;
            };
            let now = json!({"expectation": row["expectation"]["verdict"],
                             "waiver": row["expectation"]["waiver"]["outcome"]});
            if now != recorded.value() {
                clock
                    .kept
                    .push(json!({"program": id, "recorded": recorded.value(), "now": now}));
            }
            row["expectation"] = json!({
                "verdict": recorded.expectation,
                "waiver": recorded.waiver.as_ref().map(|outcome| json!({"outcome": outcome})),
            });
        }
    }

    /// Each program whose expectation verdict differs between the run section's
    /// `[[run.program]]` rows and `document`'s program rows ([`expectation_rows`]): `{program,
    /// recorded, now}`, each side `{expectation, waiver}` or null where that side has no row, in
    /// id order. Empty for every other section. A run section that has no such row (one written
    /// before them) differs from a run whose programs state expectations in each of their rows:
    /// it does not record that verdict, so it cannot confirm it.
    fn program_changes(&self, document: &Value) -> Vec<Value> {
        if self.kind != LockKind::Run {
            return Vec::new();
        }
        let recorded = self
            .programs
            .iter()
            .map(|row| (row.id.clone(), row.value()))
            .collect::<BTreeMap<_, _>>();
        let now = expectation_rows(document)
            .into_iter()
            .collect::<BTreeMap<_, _>>();
        recorded
            .keys()
            .chain(now.keys())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter_map(|id| {
                let (before, after) = (recorded.get(id), now.get(id));
                (before != after).then(|| json!({"program": id, "recorded": before, "now": after}))
            })
            .collect()
    }

    /// The document's `lock` under `run --baselines-only --locked` (`crate::search::RunMode::
    /// BaselinesOnly`): the run section's `[[run.program]]` rows compared with `document`'s
    /// program rows ([`Self::program_changes`]), and nothing else of the section. That run
    /// judged no mutation list, so the mutation rows and the section's header (the solver build
    /// and work budget its mutation verdicts were decided under) are not compared, and nothing
    /// is written. A program whose baseline the clock stopped keeps its recorded verdict
    /// ([`Self::keep_expectations`]), as under a run of a list. The status is `stale` where some
    /// expectation row moved (`program_changes` names each), else `undecided` where a recorded
    /// verdict rests on a baseline the clock stopped, else `unchanged`; the value has the members
    /// [`Self::settle`] gives under `--locked`, with `reason` `baselines-only`, `header` false
    /// and no `changes` or `difference`, so every reader of a locked run's `lock` reads it.
    #[must_use]
    pub fn check_expectations(&self, document: &Value) -> Value {
        if document["spec"]["outcome"] == "refused" {
            return self.not_written("refused");
        }
        let mut clock = crate::clock::Kept {
            document: document.clone(),
            stopped: Vec::new(),
            kept: Vec::new(),
            failed: Vec::new(),
        };
        self.keep_expectations(&mut clock);
        let program_changes = self.program_changes(&clock.document);
        let status = if !program_changes.is_empty() {
            "stale"
        } else if clock.stopped.is_empty() {
            "unchanged"
        } else {
            "undecided"
        };
        let mut value = json!({
            "path": self.path.display().to_string(),
            "status": status,
            "reason": crate::search::BASELINES_ONLY,
            "header": false,
            "header_changes": [],
            "changes": [],
            "difference": null,
            "clock_stopped": clock.stopped,
            "kept": clock.kept,
        });
        if !program_changes.is_empty() {
            value["program_changes"] = json!(program_changes);
        }
        value
    }

    /// Each program id of a run section with the expectation verdict its `[[run.program]]` row
    /// records (module documentation, "Each program's expectation"); empty for every other
    /// section, for a run section written before the rows, and for a corpus that states no
    /// expectation.
    #[must_use]
    pub fn expectations(&self) -> BTreeMap<String, String> {
        self.programs
            .iter()
            .map(|row| (row.id.clone(), row.expectation.clone()))
            .collect()
    }

    /// Write `section` as the command's section of the record: under an exclusive lock of the
    /// file's directory, read the file again, keep the other command's section as its text is
    /// (trailing blank lines aside), and publish the record's header and the sections by rename
    /// ([`Store::write_text`]); nothing when the file already holds that text. A file that no
    /// longer decodes as a record the command may write is not overwritten.
    fn write_section(&self, store: &Store, section: &str) -> Result<Outcome, String> {
        let directory = match self.path.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
            _ => PathBuf::from("."),
        };
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let guard = fs::File::open(&directory).map_err(|e| e.to_string())?;
        guard
            .lock()
            .map_err(|e| format!("cannot lock {}: {e}", directory.display()))?;
        let fresh = match fs::read_to_string(&self.path) {
            Ok(text) => Some(text),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(e.to_string()),
        };
        // Another command may have written the file since it was read: what it holds now is
        // what this write keeps, and it must still be a record this command may write.
        let current = match &fresh {
            Some(text) => Some(
                Self::decode(&self.path, text.clone(), self.kind)?
                    .for_definition(self.definition.as_deref())?,
            ),
            None => None,
        };
        let kept = fresh.as_deref().map_or_else(Vec::new, |text| {
            sections(text)
                .into_iter()
                .filter(|(found, _, _)| *found != self.kind)
                .map(|(found, _, slice)| (found, trimmed(slice)))
                .collect()
        });
        let mut text = record_header(self.definition.as_deref());
        for kind in SECTIONS {
            let part = if kind == self.kind {
                Some(section.to_owned())
            } else {
                kept.iter()
                    .find(|(found, _)| *found == kind)
                    .map(|(_, slice)| slice.clone())
            };
            if let Some(part) = part {
                text.push('\n');
                text.push_str(&part);
            }
        }
        if fresh.as_deref() == Some(text.as_str()) {
            return Ok(Outcome::Unchanged);
        }
        // The record must read back with the section written and the other kept.
        Self::decode(&self.path, text.clone(), self.kind)?;
        store
            .write_text(&self.path, &text)
            .map_err(|e| e.to_string())?;
        drop(guard);
        Ok(
            if current
                .as_ref()
                .is_some_and(|current| current.section.is_some())
            {
                Outcome::Replaced
            } else {
                Outcome::Created
            },
        )
    }

    /// Where the command's section first differs from `section`, the section the run would
    /// write: `{kind, line, recorded, now}`, `line` counted from 1 in the file; null when the file
    /// has no section for the command, or an equal one. `kind` is `order` when the two hold the
    /// same rows in another order: then `line` is the file's line of the `id` of its first row out
    /// of the rendering's order, `recorded` that line and `now` the `id` line of the row the
    /// rendering puts there, whatever else (a comment, spacing) differs before it. Otherwise
    /// `kind` is `text` (a comment, spacing, or a key the rendering does not write, beside what
    /// the header and the row changes say), and `line` is the first line in which the two differ,
    /// `recorded` and `now` that line of each (null past its end).
    fn difference(&self, section: &str) -> Value {
        let Some(old) = self.section.as_deref() else {
            return Value::Null;
        };
        if old == section {
            return Value::Null;
        }
        let offset = self.section_line.saturating_sub(1);
        let ids = |rows: &mut dyn Iterator<Item = String>| {
            let mut ids = rows.collect::<Vec<_>>();
            let order = ids.clone();
            ids.sort();
            (order, ids)
        };
        let (old_order, old_set) = ids(&mut self.rows.iter().map(|row| row.id.clone()));
        let rendered = Lock::read_text(section, self.kind);
        let (new_order, new_set) = ids(&mut rendered.into_iter());
        if old_order != new_order && old_set == new_set {
            let (old_ids, new_ids) = (id_lines(old, self.kind), id_lines(section, self.kind));
            let first = old_order.iter().zip(&new_order).position(|(a, b)| a != b);
            if let Some(((line, recorded), (_, now))) =
                first.and_then(|at| old_ids.get(at).zip(new_ids.get(at)))
            {
                return json!({"kind": "order", "line": line + offset, "recorded": recorded,
                              "now": now});
            }
        }
        let (mut recorded, mut now) = (old.split('\n'), section.split('\n'));
        let mut line = 1_u64;
        let (recorded, now) = loop {
            match (recorded.next(), now.next()) {
                (Some(a), Some(b)) if a == b => line += 1,
                (a, b) => break (a, b),
            }
        };
        // A line of the assumed totalities or underspecified functions is named by its place alone
        // ([`Lock::with_assumed_totals`], [`Lock::with_underspecified`]).
        let at = usize::try_from(line - 1).unwrap_or(usize::MAX);
        if in_assumed_totals(old, at) || in_assumed_totals(section, at) {
            return json!({"kind": ASSUMED_TOTALS, "line": line + offset});
        }
        if in_underspecified(old, at) || in_underspecified(section, at) {
            return json!({"kind": UNDERSPECIFIED, "line": line + offset});
        }
        json!({"kind": "text", "line": line + offset, "recorded": recorded, "now": now})
    }

    /// Whether the file's section holds every value `section`, the section the run would write,
    /// holds, and the record's header every value a write gives, so that they differ only in how
    /// those values are written: comments, spacing, key order, or the count rows derived from the
    /// rows (a run section's `[[run.projection]]`, a compare section's `[[compare.view]]`,
    /// `[[compare.snapshot]]` and `[[compare.metric]]`), which another build of kink may render
    /// otherwise for the same rows. Two sections are compared as TOML values, with those count
    /// rows left out: a count row is a function of the rows, so with equal rows the file's counts
    /// are either the rendering's or missing, and no verdict, killer, horizon or header value
    /// moved. False where the file has no section for the command or a side does not decode, and
    /// where the rows are in another order (an order is what a run changes, `difference`).
    fn rendering_only(&self, section: &str) -> bool {
        let Some(old) = self.section.as_deref() else {
            return false;
        };
        let kind = self.kind;
        let values = |text: &str| {
            let mut table = text.parse::<toml::Table>().ok()?;
            if let Some(toml::Value::Table(inner)) = table.get_mut(kind.document()) {
                inner.retain(|key, value| !(value.is_array() && count_rows(kind, key)));
            }
            Some(table)
        };
        let record = self.text.as_deref().is_some_and(|text| {
            let file = split(text).0.parse::<toml::Table>().ok();
            file.is_some()
                && file
                    == record_header(self.definition.as_deref())
                        .parse::<toml::Table>()
                        .ok()
        });
        record && values(old).is_some_and(|old| Some(old) == values(section))
    }

    /// Each key of the section's header whose value differs between the file and `section`, the
    /// section the run would write: `{key, recorded, now}`, either side null where that side has
    /// no such key, in the order of the section's lines, then the keys only the file has, in key
    /// order. Empty when the file records nothing for the command (there is no recorded header to
    /// compare) or the headers' values are equal (they may still differ in a comment or spacing,
    /// which `header` and `difference` show).
    fn header_changes(&self, section: &str) -> Vec<Value> {
        if !self.records() {
            return Vec::new();
        }
        let name = self.kind.document();
        let now = section
            .parse::<toml::Table>()
            .ok()
            .and_then(|table| table.get(name).and_then(toml::Value::as_table).cloned())
            .map(|table| header_values(&table, self.kind))
            .unwrap_or_default();
        let mut keys = header_key_order(section, name);
        keys.retain(|key| now.contains_key(key));
        keys.extend(
            self.header
                .keys()
                .filter(|key| !now.contains_key(*key))
                .cloned(),
        );
        keys.into_iter()
            .filter_map(|key| {
                let (recorded, now) = (self.header.get(&key), now.get(&key));
                (recorded != now).then(|| json!({"key": key, "recorded": recorded, "now": now}))
            })
            .collect()
    }

    /// The row ids (mutations, flips) of the section `text` of a lock of `kind` (or of a record
    /// holding it), in its order; none for a text that does not decode, which a rendering always
    /// does.
    fn read_text(text: &str, kind: LockKind) -> Vec<String> {
        let Ok(table) = text.parse::<toml::Table>() else {
            return Vec::new();
        };
        table
            .get(kind.document())
            .and_then(|section| section.get(kind.row()))
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|row| row_id(kind, row.as_table()?))
            .collect()
    }

    /// Each mutation whose `(status, killer, reason)` differs between the lock and `document`'s
    /// rows: `{mutation, recorded, now}`, either side null for a row only the other has, in the
    /// document's order, then the lock's rows the document has no row for. Under `--only`
    /// (`only` not empty) only the selected rows are compared.
    fn changes(&self, document: &Value, only: &[String]) -> Vec<Value> {
        let selected = |id: &str| selected(self.kind, only, id);
        let recorded = self
            .rows
            .iter()
            .map(|row| (row.id.as_str(), row.recorded(self.kind)))
            .collect::<BTreeMap<_, _>>();
        let mut seen = BTreeSet::new();
        let mut changes = Vec::new();
        for row in self.kind.rows(document) {
            let id = row["id"].as_str().unwrap_or_default();
            if !selected(id) {
                continue;
            }
            seen.insert(id.to_owned());
            let now = self.kind.now(row);
            let before = recorded.get(id).cloned();
            if before.as_ref() != Some(&now) {
                let mut change = self.kind.keyed(id);
                change.insert("recorded".into(), json!(before));
                change.insert("now".into(), now);
                changes.push(Value::Object(change));
            }
        }
        for row in &self.rows {
            if selected(&row.id) && only.is_empty() && !seen.contains(&row.id) {
                let mut change = self.kind.keyed(&row.id);
                change.insert("recorded".into(), recorded[row.id.as_str()].clone());
                change.insert("now".into(), Value::Null);
                changes.push(Value::Object(change));
            }
        }
        changes
    }

    /// Each obligation of a coverage lock whose state differs between the lock and `document`:
    /// `{family, obligation, recorded, now}`, each side `"open"` or `"waived"` where that side
    /// lists it so and null where it lists it neither way (it is covered, or no longer an
    /// obligation), in family order, then the document's order, then the lock's order.
    fn open_changes(&self, document: &Value) -> Vec<Value> {
        // Each family's ids by state, on one side.
        let states = |open: Vec<(String, Vec<String>)>, waived: Vec<(String, Vec<String>)>| {
            let mut states = BTreeMap::<String, Vec<(String, &'static str)>>::new();
            for (family, ids) in open {
                let entry = states.entry(family).or_default();
                entry.extend(ids.into_iter().map(|id| (id, "open")));
            }
            for (family, ids) in waived {
                let entry = states.entry(family).or_default();
                entry.extend(ids.into_iter().map(|id| (id, "waived")));
            }
            states
        };
        let owned = |ids: Vec<(&'static str, Vec<String>)>| {
            ids.into_iter()
                .map(|(family, ids)| (family.to_owned(), ids))
                .collect::<Vec<_>>()
        };
        let now = states(
            owned(crate::coverage::open_ids(document)),
            owned(crate::coverage::waived_ids(document)),
        );
        let recorded = states(
            self.open.clone().into_iter().collect(),
            self.waived.clone().into_iter().collect(),
        );
        let mut changes = Vec::new();
        for family in crate::coverage::FAMILIES {
            let (recorded, current) = (recorded.get(family), now.get(family));
            let state = |ids: Option<&Vec<(String, &'static str)>>, id: &str| {
                ids.and_then(|ids| ids.iter().find(|(listed, _)| listed == id))
                    .map(|(_, state)| *state)
            };
            for (id, state_now) in current.into_iter().flatten() {
                let before = state(recorded, id);
                if before != Some(*state_now) {
                    changes.push(json!({"family": family, "obligation": id,
                                        "recorded": before, "now": state_now}));
                }
            }
            for (id, state_before) in recorded.into_iter().flatten() {
                if state(current, id).is_none() {
                    changes.push(json!({"family": family, "obligation": id,
                                        "recorded": state_before, "now": null}));
                }
            }
        }
        changes
    }

    /// Each waived item of a coverage lock whose standing differs between the lock's `waived`
    /// entries and `document`: `{obligation, recorded, now}`, either side null where that side
    /// has no standing for it, in the document's order, then the lock's ids the document does not
    /// waive, in id order.
    fn waiver_changes(&self, document: &Value) -> Vec<Value> {
        let now = crate::coverage::waiver_standings(document);
        let mut changes = Vec::new();
        for (id, standing) in &now {
            let recorded = self.standings.get(id);
            if recorded != Some(standing) {
                changes.push(json!({"obligation": id, "recorded": recorded, "now": standing}));
            }
        }
        for (id, recorded) in &self.standings {
            if !now.iter().any(|(waived, _)| waived == id) {
                changes.push(json!({"obligation": id, "recorded": recorded, "now": null}));
            }
        }
        changes
    }
}

/// A run row's `killed_by` as TOML, an array of strings, as the set it states: sorted, without a
/// repeat; `None` where it is not an array of strings.
fn killer_set(set: &toml::Value) -> Option<Vec<String>> {
    let set = set
        .as_array()?
        .iter()
        .map(|program| program.as_str().map(str::to_owned))
        .collect::<Option<BTreeSet<_>>>()?;
    Some(set.into_iter().collect())
}

/// A run row's `projections` as TOML (an array of tables, each with a string `name`, no name
/// twice, and a `status` and `killer` that are strings where present), or what is wrong with it.
fn locked_projections(entries: &toml::Value) -> Result<Vec<LockedProjection>, String> {
    let Some(entries) = entries.as_array() else {
        return Err("is not an array of tables".to_owned());
    };
    let mut locked = Vec::<LockedProjection>::with_capacity(entries.len());
    for (index, entry) in entries.iter().enumerate() {
        let at = index + 1;
        let Some(entry) = entry.as_table() else {
            return Err(format!("entry {at} is not a table"));
        };
        let text = |key: &str| match entry.get(key) {
            None => Ok(None),
            Some(toml::Value::String(value)) => Ok(Some(value.clone())),
            Some(_) => Err(format!("entry {at} has a {key} that is not a string")),
        };
        let Some(name) = text("name")? else {
            return Err(format!("entry {at} has no string name"));
        };
        if locked.iter().any(|seen| seen.name == name) {
            return Err(format!("name {name:?} twice"));
        }
        locked.push(LockedProjection {
            name,
            status: text("status")?,
            killer: text("killer")?,
        });
    }
    Ok(locked)
}

/// A query row's `claims` as TOML (an array of tables, each with a nonempty string `program`, no
/// program twice, and a `verdict` in `holds | does-not-hold | inconclusive`), or what is wrong
/// with it.
fn locked_claims(entries: &toml::Value) -> Result<Vec<LockedClaim>, String> {
    let Some(entries) = entries.as_array() else {
        return Err("is not an array of tables".to_owned());
    };
    if entries.is_empty() {
        return Err("must not be empty".to_owned());
    }
    let mut locked = Vec::<LockedClaim>::with_capacity(entries.len());
    for (index, entry) in entries.iter().enumerate() {
        let at = index + 1;
        let Some(entry) = entry.as_table() else {
            return Err(format!("entry {at} is not a table"));
        };
        let text = |key: &str| match entry.get(key) {
            None => Ok(None),
            Some(toml::Value::String(value)) => Ok(Some(value.clone())),
            Some(_) => Err(format!("entry {at} has a {key} that is not a string")),
        };
        let Some(program) = text("program")?.filter(|program| !program.is_empty()) else {
            return Err(format!("entry {at} has no nonempty string program"));
        };
        if locked.iter().any(|seen| seen.program == program) {
            return Err(format!("program {program:?} twice"));
        }
        let Some(verdict) = text("verdict")? else {
            return Err(format!("entry {at} has no string verdict"));
        };
        if !matches!(verdict.as_str(), "holds" | "does-not-hold" | "inconclusive") {
            return Err(format!(
                "entry {at} has unknown verdict {verdict:?} (expected holds, does-not-hold or inconclusive)"
            ));
        }
        locked.push(LockedClaim { program, verdict });
    }
    Ok(locked)
}

/// A run section's `program` rows as TOML (an array of tables, each with a string `id`, no id
/// twice, a string `expectation` and a `waiver` that is a string where present), or what is
/// wrong with them.
fn locked_expectations(rows: &toml::Value) -> Result<Vec<LockedExpectation>, String> {
    let Some(rows) = rows.as_array() else {
        return Err("is not an array of tables".to_owned());
    };
    let mut locked = Vec::<LockedExpectation>::with_capacity(rows.len());
    for (index, row) in rows.iter().enumerate() {
        let at = index + 1;
        let Some(row) = row.as_table() else {
            return Err(format!("{at} is not a table"));
        };
        let text = |key: &str| match row.get(key) {
            None => Ok(None),
            Some(toml::Value::String(value)) => Ok(Some(value.clone())),
            Some(_) => Err(format!("{at} has a {key} that is not a string")),
        };
        let Some(id) = text("id")? else {
            return Err(format!("{at} has no string id"));
        };
        if locked.iter().any(|seen| seen.id == id) {
            return Err(format!("{id:?} is listed twice"));
        }
        let Some(expectation) = text("expectation")? else {
            return Err(format!("{id:?} has no string expectation"));
        };
        locked.push(LockedExpectation {
            id,
            expectation,
            waiver: text("waiver")?,
        });
    }
    Ok(locked)
}

/// Whether `--only` (`only`, empty: every row) selects the row `id` of a `kind` section: by its
/// id, and for a compare row by its implementation, since `compare --only` names
/// implementations.
fn selected(kind: LockKind, only: &[String], id: &str) -> bool {
    only.is_empty()
        || match kind {
            LockKind::Run | LockKind::Coverage | LockKind::Query => only.iter().any(|o| o == id),
            LockKind::Compare => {
                let keyed = kind.keyed(id);
                only.iter().any(|o| keyed["implementation"] == o.as_str())
            }
        }
}

/// The run document's `lock` of a lock at `path` when nothing was compared or written, for
/// `reason`: also the lock of a run whose manifest or mutation list was refused before the lock
/// was read.
#[must_use]
pub fn not_written(path: &Path, reason: &str) -> Value {
    json!({
        "path": path.display().to_string(),
        "status": "not-written",
        "reason": reason,
        "header": false,
        "header_changes": [],
        "changes": [],
        "difference": null,
        "clock_stopped": [],
        "kept": [],
    })
}

/// The arrays of a compare section that count its rows (`crate::verdicts`, after the
/// `[[compare.verdict]]` rows): a function of the rows, so no header key.
const COMPARE_COUNT_ROWS: [&str; 3] = ["view", "snapshot", "metric"];

/// Whether `key`, an array of a section of `kind`, is its count rows, a function of its rows: a
/// run section's counts per projection, a compare section's per view, snapshot and metric view.
fn count_rows(kind: LockKind, key: &str) -> bool {
    match kind {
        LockKind::Run => key == crate::verdicts::PROJECTION_COUNTS_ROW,
        LockKind::Compare => COMPARE_COUNT_ROWS.contains(&key),
        LockKind::Coverage | LockKind::Query => false,
    }
}

/// The header of a decoded section of `kind`: each key outside its rows (`mutation`, `flip`) and,
/// for a coverage section, its family tables (`rules`, ...; [`head`]), a sub-table's keys as
/// `table.key`, with its value as JSON (a string, an integer or a boolean as itself, any other
/// value as its TOML text).
fn header_values(table: &toml::Table, kind: LockKind) -> BTreeMap<String, Value> {
    let json = |value: &toml::Value| match value {
        toml::Value::String(text) => json!(text),
        toml::Value::Integer(number) => json!(number),
        toml::Value::Boolean(flag) => json!(flag),
        other => json!(other.to_string()),
    };
    let mut header = BTreeMap::new();
    for (key, value) in table {
        match value {
            // The assumed totalities and underspecified functions are classified via `difference`
            // rather than `header_changes`.
            _ if key == kind.row() || key == ASSUMED_TOTALS || key == UNDERSPECIFIED => {}
            // A run section's expectation rows are rows, whose changes name them.
            toml::Value::Array(_) if kind == LockKind::Run && key == PROGRAM_ROW => {}
            // A run section's counts per projection are a function of its rows, whose changes
            // name them.
            // So are a compare section's counts per view, snapshot and metric view
            // (`[[compare.view]]`, `[[compare.snapshot]]`, `[[compare.metric]]`).
            toml::Value::Array(_) if count_rows(kind, key) => {}
            // A compare section's check rows (`[[compare.check]]`) are rows, compared as the
            // section's text is; so are the pair rows of a build before checks, which
            // `check_changes` names as replaced.
            toml::Value::Array(_)
                if kind == LockKind::Compare
                    && (key == crate::compare::claims::CHECK_ROW
                        || key == crate::compare::claims::PAIR_ROW) => {}
            toml::Value::Table(_)
                if kind == LockKind::Coverage
                    && crate::coverage::FAMILIES.contains(&key.as_str()) => {}
            toml::Value::Table(section) => {
                for (inner, value) in section {
                    header.insert(format!("{key}.{inner}"), json(value));
                }
            }
            value => {
                header.insert(key.clone(), json(value));
            }
        }
    }
    header
}

/// The header keys of the section `text` of the command `name`, in the order of its lines, as
/// [`header_values`] names them: a key of `[<name>]`, or `table.key` in a `[<name>.table]`; none
/// in a row (`[[<name>.mutation]]`), none from a comment, and none from the continuation lines of
/// a multi-line array (a value, a string or an inline table, or its closing `]`), which belong to
/// the key that opened it, nor from a line whose key is quoted: the rendering quotes no header
/// key, so such a line is no header line.
fn header_key_order(text: &str, name: &str) -> Vec<String> {
    let mut keys = Vec::new();
    let mut table: Option<String> = None;
    for line in text.split('\n') {
        let trimmed = line.trim();
        if trimmed.starts_with(['"', '{', ']', '#']) {
            continue;
        }
        if trimmed.starts_with("[[") {
            table = None;
        } else if let Some(heading) = trimmed.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
            let heading = heading.trim();
            table = if heading == name {
                Some(String::new())
            } else {
                heading
                    .strip_prefix(name)
                    .and_then(|rest| rest.strip_prefix('.'))
                    .map(str::to_owned)
            };
        } else if let (Some(table), Some((key, _))) = (&table, trimmed.split_once('=')) {
            let key = key.trim();
            keys.push(if table.is_empty() {
                key.to_owned()
            } else {
                format!("{table}.{key}")
            });
        }
    }
    keys
}

/// The `id` line of each row of `kind`'s section `text` (`[[run.mutation]]`, `[[coverage.flip]]`;
/// a `[[compare.verdict]]`'s `implementation` line), in order, with its line number counted from
/// 1 in `text`: the first line of the row's table that sets that key.
fn id_lines(text: &str, kind: LockKind) -> Vec<(u64, &str)> {
    let table = format!("[[{}.{}]]", kind.document(), kind.row());
    let key = kind.key_line();
    let mut lines = Vec::new();
    let mut in_row = false;
    for (number, line) in (1_u64..).zip(text.split('\n')) {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_row = trimmed == table;
        } else if in_row
            && trimmed
                .strip_prefix(key)
                .is_some_and(|rest| rest.trim_start().starts_with('='))
        {
            lines.push((number, line));
            in_row = false;
        }
    }
    lines
}

/// Normalize `(symbol, reason)` lock table entries: sorted and deduplicated by symbol.
fn normalize_table_entries(entries: &[(String, String)]) -> Vec<(String, String)> {
    let mut map = BTreeMap::new();
    for (symbol, reason) in entries {
        map.entry(symbol.clone()).or_insert_with(|| reason.clone());
    }
    map.into_iter().collect()
}

/// Whether line `at` (from 0) of the section `text` is inside its `[<cmd>.<name>]` sub-table, its
/// heading included.
fn in_section_table(text: &str, at: usize, name: &str) -> bool {
    let mut inside = false;
    for (index, line) in text.split('\n').enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            inside = trimmed
                .trim_start_matches('[')
                .trim_end_matches(']')
                .rsplit('.')
                .next()
                == Some(name)
                && !trimmed.starts_with("[[");
        } else if trimmed.is_empty() {
            inside = false;
        }
        if index == at {
            return inside;
        }
    }
    false
}

/// Whether line `at` (from 0) of the section `text` is inside its `assumed_totals` table
/// ([`Lock::with_assumed_totals`]), its heading included.
fn in_assumed_totals(text: &str, at: usize) -> bool {
    in_section_table(text, at, ASSUMED_TOTALS)
}

/// Whether line `at` (from 0) of the section `text` is inside its `underspecified` table
/// ([`Lock::with_underspecified`]), its heading included.
fn in_underspecified(text: &str, at: usize) -> bool {
    in_section_table(text, at, UNDERSPECIFIED)
}

/// The header of a section of `kind`: a run section's lines before its first `[[run.mutation]]`
/// (the profile and build lines and `[run.spec]`, with the comments before the rows), a coverage
/// section's before its first family table or `[[coverage.flip]]` (the profile, build and
/// `krs_annotation` lines, `[coverage.spec]` and `[coverage.settings]`), a compare section's
/// before its first `[[compare.verdict]]`, `[[compare.check]]`, `[[compare.snapshot]]` or
/// `[[compare.metric]]` (the profile, build and `evidence` lines and `[compare.spec]`, without
/// any trailing table legend), a query section's before its first `[[query.pattern]]` (the profile
/// and build lines and `[query.spec]`).
fn head(kind: LockKind, text: &str) -> &str {
    let end = match kind {
        // The expectation rows follow the mutation rows; a section with none of those starts its
        // rows at its first expectation row.
        LockKind::Run => text
            .find("\n[[run.mutation]]")
            .or_else(|| text.find("\n[[run.program]]")),
        LockKind::Query => text.find("\n[[query.pattern]]"),
        LockKind::Compare => {
            let end = text
                .find("\n[[compare.verdict]]")
                .or_else(|| text.find("\n[[compare.check]]"))
                .or_else(|| text.find("\n[[compare.snapshot]]"))
                .or_else(|| text.find("\n[[compare.metric]]"));
            let mut slice = end.map_or(text, |end| &text[..end]);
            // Strip only the contiguous legend comment block immediately preceding the first row
            // table (stopping at the blank separator line so any header comments stay part of
            // `head`), and normalize trailing newlines whether or not rows follow.
            if end.is_some() {
                slice = slice.trim_end_matches('\n');
                while slice
                    .rsplit_once('\n')
                    .map_or(slice, |(_, line)| line)
                    .starts_with('#')
                {
                    match slice.rsplit_once('\n') {
                        Some((prefix, _)) => slice = prefix,
                        None => break,
                    }
                }
            }
            return slice.trim_end_matches('\n');
        }
        LockKind::Coverage => text.match_indices("\n[").map(|(at, _)| at).find(|&at| {
            let line = text[at + 1..].lines().next().unwrap_or_default();
            line == "[[coverage.flip]]"
                || crate::coverage::FAMILIES.iter().any(|family| {
                    line.strip_prefix("[coverage.")
                        .and_then(|l| l.strip_suffix(']'))
                        == Some(family)
                })
        }),
    };
    end.map_or(text, |end| &text[..end])
}

/// A record's text split at its sections: the header, the text before the first section, and
/// each section ([`sections`]).
fn split(text: &str) -> (&str, Vec<(LockKind, u64, &str)>) {
    let sections = sections(text);
    let end = sections
        .first()
        .map_or(text.len(), |(_, _, slice)| offset_of(text, slice));
    (&text[..end], sections)
}

/// The byte offset of `slice`, a part of `text`, in `text`.
fn offset_of(text: &str, slice: &str) -> usize {
    slice.as_ptr() as usize - text.as_ptr() as usize
}

/// Each section of a record's text, in the file's order: the command, the line it starts at
/// (counted from 1), and its text, from its `[run]` or `[coverage]` line to the next such line or
/// the end of the file.
fn sections(text: &str) -> Vec<(LockKind, u64, &str)> {
    let mut starts = Vec::new();
    let mut at = 0;
    for (number, line) in (1_u64..).zip(text.split('\n')) {
        if let Some(kind) = SECTIONS.into_iter().find(|kind| line == kind.heading()) {
            starts.push((kind, number, at));
        }
        at += line.len() + 1;
    }
    starts
        .iter()
        .enumerate()
        .map(|(index, &(kind, number, start))| {
            let end = starts
                .get(index + 1)
                .map_or(text.len(), |&(_, _, next)| next);
            (kind, number, &text[start..end.min(text.len())])
        })
        .collect()
}

/// A section's text without its trailing blank lines, ending with one newline: the bytes a
/// record keeps of it, the blank line before the next section being the record's.
fn trimmed(slice: &str) -> String {
    format!("{}\n", slice.trim_end_matches('\n'))
}

/// The run document's `lock` of a lock that does not decode: `{path, outcome: "refused",
/// detail}`.
#[must_use]
pub fn refused_value(path: &Path, detail: &str) -> Value {
    json!({"path": path.display().to_string(), "outcome": "refused", "detail": detail})
}

/// One line per change of a run document whose lock is `stale` (`--locked` found that the run
/// would change it), as `kink-flow` prints them on stderr: one per header key whose value differs
/// (`lock.header_changes`: `` kink.lock: [run] z3_library_sha256 differs: recorded
/// "7ca2…", now "1f0e…" (another Z3 build) ``), or one saying that the header differs when no
/// value does (the file is absent, or a comment or spacing differs); then one per row,
/// `kink.lock: plus/a: killer t4 -> t2 (t4: not-in-corpus)`, `kink.lock: plus/c:
/// killed -> survived`, and for a coverage lock one per obligation whose openness differs
/// (`lock.open_changes`: `kink.lock: rules: rule:x is open`, `kink.lock: requirements:
/// requirement:x:held is no longer open`, `kink.lock: rules: rule:x is waived (was open)`)
/// and one per waived item whose standing differs where no such line names it
/// (`lock.waiver_changes`: `kink.lock: rule:x: standing text -> unchecked`) before them;
/// when neither the header nor any obligation nor any standing nor any row's verdict differs,
/// one line naming the first difference
/// (`lock.difference`: the rows' order, or a line of text); empty otherwise.
#[must_use]
pub fn stale_lines(document: &Value) -> Vec<String> {
    let lock = &document["lock"];
    if lock["status"] != "stale" {
        return Vec::new();
    }
    let kind = LockKind::of(document);
    let path = lock["path"].as_str().unwrap_or(LOCK_FILE);
    let section = kind.heading();
    let mut lines = Vec::new();
    if lock["header"] == true {
        let header_changes = lock["header_changes"]
            .as_array()
            .map_or(&[][..], Vec::as_slice);
        if header_changes.is_empty() {
            let first = match kind {
                LockKind::Run => "its first mutation",
                LockKind::Coverage => "its first family",
                LockKind::Compare => "its first verdict",
                LockKind::Query => "its first pattern",
            };
            lines.push(format!(
                "{path}: the {section} section's header differs (the file has no {section} \
                 section, or the record's header, or a comment or spacing before {first}, \
                 differs)"
            ));
        }
        for change in header_changes {
            let key = change["key"].as_str().unwrap_or("?");
            let side = |value: &Value| {
                if value.is_null() {
                    "absent".to_owned()
                } else {
                    value.to_string()
                }
            };
            let why = match key {
                "profile" => " (another solver profile)",
                "z3_version" | "z3_library_sha256" => " (another Z3 build)",
                _ => "",
            };
            lines.push(format!(
                "{path}: {section} {key} differs: recorded {}, now {}{why}",
                side(&change["recorded"]),
                side(&change["now"])
            ));
        }
    }
    let rows = kind.rows(document);
    let changes = lock["changes"].as_array().map_or(&[][..], Vec::as_slice);
    let open = lock["open_changes"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    // A standing whose item an obligation's or a row's change already names moved with the item's
    // waived state (a waiver added or removed): that line says so.
    let named = open
        .iter()
        .map(|change| &change["obligation"])
        .chain(changes.iter().map(|change| &change[kind.row()]))
        .filter(|_| kind != LockKind::Compare)
        .filter_map(Value::as_str)
        .collect::<BTreeSet<_>>();
    let standings = lock["waiver_changes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|change| {
            change["obligation"]
                .as_str()
                .is_some_and(|id| !named.contains(id))
        })
        .collect::<Vec<_>>();
    // A file that differs neither in its header nor in an obligation nor in a standing nor in a
    // row's verdict differs in its row order or its text: the first difference says which.
    let programs = lock["program_changes"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let difference = &lock["difference"];
    if lock["header"] != true
        && changes.is_empty()
        && open.is_empty()
        && standings.is_empty()
        && programs.is_empty()
        && difference.is_object()
    {
        let side = |value: &Value| {
            value.as_str().map_or_else(
                || "the end of the file".to_owned(),
                |line| format!("`{line}`"),
            )
        };
        let at = format!(
            "line {}: recorded {}, now {}",
            difference["line"],
            side(&difference["recorded"]),
            side(&difference["now"])
        );
        let (order, written) = match kind {
            LockKind::Run => ("the mutation list's", "the list's order"),
            LockKind::Coverage => ("the flips family's", "the family's order"),
            LockKind::Compare => (
                "the declarations'",
                "implementation, program and view order",
            ),
            LockKind::Query => ("the pattern list's", "the list's order"),
        };
        lines.push(if difference["kind"] == "order" {
            format!(
                "{path}: its rows are in another order than {order} (first at {at}); a run \
                 writes them in {written}"
            )
        } else {
            format!(
                "{path}: it differs from the rendering the run would write at {at} (a comment, \
                 spacing, or a key the rendering does not write); a run rewrites it"
            )
        });
    }
    for change in open {
        let (family, id) = (
            change["family"].as_str().unwrap_or("?"),
            change["obligation"].as_str().unwrap_or("?"),
        );
        let what = match (change["recorded"].as_str(), change["now"].as_str()) {
            (Some(before), None) => format!("is no longer {before}"),
            (None, Some(now)) => format!("is {now}"),
            (Some(before), Some(now)) => format!("is {now} (was {before})"),
            (None, None) => "is unchanged".to_owned(),
        };
        lines.push(format!("{path}: {family}: {id} {what}"));
    }
    for change in standings {
        let side = |value: &Value| value.as_str().unwrap_or("none").to_owned();
        lines.push(format!(
            "{path}: {}: standing {} -> {}",
            change["obligation"].as_str().unwrap_or("?"),
            side(&change["recorded"]),
            side(&change["now"])
        ));
    }
    // A row whose entries under its projections differ in their order alone (`[run]
    // projections` reordered): named once, at the first.
    let mut reordered = None;
    for change in changes {
        let id = kind.named(change);
        let (recorded, now) = (&change["recorded"], &change["now"]);
        let text = |value: &Value| value.as_str().unwrap_or("none").to_owned();
        if kind == LockKind::Compare {
            lines.push(format!("{path}: {id}: {}", compare_change(recorded, now)));
            continue;
        }
        let line = match (recorded.is_null(), now.is_null()) {
            (true, _) => format!("added, {}", text(&now["status"])),
            (_, true) => format!("removed, was {}", text(&recorded["status"])),
            _ if recorded["status"] != now["status"] || recorded["reason"] != now["reason"] => {
                let with = |side: &Value| match side["reason"].as_str() {
                    Some(reason) => format!("{} ({reason})", text(&side["status"])),
                    None => text(&side["status"]),
                };
                format!("{} -> {}", with(recorded), with(now))
            }
            // Only a run row's projections or a query row's claims moved: each says how, below.
            _ if (kind == LockKind::Run && recorded["killer"] == now["killer"])
                || (kind == LockKind::Query && recorded["witness"] == now["witness"]) =>
            {
                String::new()
            }
            _ => {
                // A query row's fact is its witness, which moves for its `witness_change`.
                let (fact, change) = if kind == LockKind::Query {
                    ("witness", "witness_change")
                } else {
                    ("killer", "killer_change")
                };
                let why = rows
                    .iter()
                    .find(|row| row["id"] == id)
                    .and_then(|row| row[change].as_str());
                let because = match (recorded[fact].as_str(), why) {
                    (Some(killer), Some(why)) => format!(" ({killer}: {why})"),
                    _ => String::new(),
                };
                format!(
                    "{fact} {} -> {}{because}",
                    text(&recorded[fact]),
                    text(&now[fact])
                )
            }
        };
        if !line.is_empty() {
            lines.push(format!("{path}: {id}: {line}"));
        }
        if kind == LockKind::Run
            && !recorded.is_null()
            && !now.is_null()
            && recorded["status"] == now["status"]
            && recorded["killed_by"] != now["killed_by"]
        {
            lines.push(format!(
                "{path}: {id}: {}",
                killed_by_change(&recorded["killed_by"], &now["killed_by"], &now["killer"])
            ));
        }
        if kind == LockKind::Query && !recorded.is_null() && !now.is_null() {
            let moved = claim_changes(&recorded["claims"], &now["claims"]);
            if moved.is_empty() && recorded["claims"] != now["claims"] {
                lines.push(format!("{path}: {id}: claims reordered"));
            }
            for claim_line in moved {
                lines.push(format!("{path}: {id}: {claim_line}"));
            }
        }
        if kind == LockKind::Run && !recorded.is_null() && !now.is_null() {
            let moved = projection_changes(&recorded["projections"], &now["projections"]);
            if moved.is_empty()
                && recorded["projections"] != now["projections"]
                && reordered.is_none()
            {
                let names = |side: &Value| {
                    side.as_array()
                        .into_iter()
                        .flatten()
                        .map(|entry| entry["name"].as_str().unwrap_or("?"))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                reordered = Some(format!(
                    "{path}: the entries under each projection are in another order than `[run] \
                     projections` lists them (first at {id}: recorded [{}], now [{}]); a run \
                     writes them in the listed order",
                    names(&recorded["projections"]),
                    names(&now["projections"])
                ));
            }
            for (name, line) in moved {
                lines.push(format!("{path}: {id}: under {name}: {line}"));
            }
        }
    }
    lines.extend(reordered);
    // A program whose expectation verdict moved: `kink.lock: program c1: expectation holds ->
    // does-not-hold`.
    for change in programs {
        let verdict = |side: &Value| {
            let word = side["expectation"].as_str().unwrap_or("none");
            match side["waiver"].as_str() {
                Some(waiver) => format!("{word} (waiver {waiver})"),
                None => word.to_owned(),
            }
        };
        let (recorded, now) = (&change["recorded"], &change["now"]);
        let what = match (recorded.is_null(), now.is_null()) {
            (true, _) => format!(
                "expectation {} is not recorded (a run section written before expectation \
                 rows, or a program or expectation added)",
                verdict(now)
            ),
            (_, true) => format!(
                "expectation removed, was {} (the program or its expectation is gone)",
                verdict(recorded)
            ),
            _ => format!("expectation {} -> {}", verdict(recorded), verdict(now)),
        };
        lines.push(format!(
            "{path}: program {}: {what}",
            change["program"].as_str().unwrap_or("?")
        ));
    }
    lines.extend(crate::compare::claims::check_change_lines(path, lock));
    if lock["rendering_only"] == true {
        lines.push(format!(
            "{path}: no verdict moved: the {section} section holds the values this run writes and \
             differs only in how they are written (comments, spacing, or the counts derived from \
             its rows, as another build of kink renders them); a run without --locked rewrites \
             it"
        ));
    }
    lines
}

/// How a run row's `killed_by` moved between `recorded` and `now`, each an array of program ids or
/// null where that side states none, with `killer` the row's killer now: `killed_by [a, b] -> [a,
/// c]`, `killed_by none -> [a]`, and, where this run states none over a recorded set, why: its
/// killer is not one of the set (a run that does not compare every program on the row checks
/// only that), or a run that ended contradicts the set where the clock stopped others.
fn killed_by_change(recorded: &Value, now: &Value, killer: &Value) -> String {
    let set = |side: &Value| {
        side.as_array().map_or_else(
            || "none".to_owned(),
            |set| {
                let ids = set.iter().map(|id| id.as_str().unwrap_or("?"));
                format!("[{}]", ids.collect::<Vec<_>>().join(", "))
            },
        )
    };
    let why = match (recorded.as_array(), now.is_null(), killer.as_str()) {
        (Some(listed), true, Some(killer)) if !listed.iter().any(|id| id == killer) => {
            format!(" (the killer {killer} is not one of the recorded set: the lock is stale)")
        }
        (Some(_), true, _) => " (a run that ended contradicts the recorded set, and the clock \
                               (budget.time_ms) stopped a run the set depends on, so this host \
                               attests none)"
            .to_owned(),
        _ => String::new(),
    };
    format!("killed_by {} -> {}{why}", set(recorded), set(now))
}

/// Each entry of a run row's `projections` (`[{name, status, killer}]`, either side null where
/// it has none) that differs between `recorded` and `now`, by projection name, in `now`'s order
/// then `recorded`'s: `added, killed (killer K)`, `removed, was survived`, `survived -> killed
/// (killer K)`, or `killer A -> B`.
pub(crate) fn projection_changes(recorded: &Value, now: &Value) -> Vec<(String, String)> {
    let entries = |side: &Value| side.as_array().cloned().unwrap_or_default();
    let (recorded, now) = (entries(recorded), entries(now));
    let find = |entries: &[Value], name: &Value| {
        entries.iter().find(|entry| entry["name"] == *name).cloned()
    };
    let verdict = |side: &Value| {
        let status = side["status"].as_str().unwrap_or("none");
        match side["killer"].as_str() {
            Some(killer) => format!("{status} (killer {killer})"),
            None => status.to_owned(),
        }
    };
    let mut changes = Vec::new();
    for entry in &now {
        let name = entry["name"].as_str().unwrap_or("?").to_owned();
        let line = match find(&recorded, &entry["name"]) {
            None => format!("added, {}", verdict(entry)),
            Some(before) if before["status"] != entry["status"] => {
                format!("{} -> {}", verdict(&before), verdict(entry))
            }
            Some(before) if before["killer"] != entry["killer"] => format!(
                "killer {} -> {}",
                before["killer"].as_str().unwrap_or("none"),
                entry["killer"].as_str().unwrap_or("none")
            ),
            Some(_) => continue,
        };
        changes.push((name, line));
    }
    for entry in &recorded {
        if find(&now, &entry["name"]).is_none() {
            let name = entry["name"].as_str().unwrap_or("?").to_owned();
            changes.push((name, format!("removed, was {}", verdict(entry))));
        }
    }
    changes
}

/// One change line per explicit `programs` claim of a query row that moved between `recorded` and
/// `now`, in `now`'s sorted program order then removed claims in `recorded`'s order.
fn claim_changes(recorded: &Value, now: &Value) -> Vec<String> {
    let entries = |side: &Value| side.as_array().cloned().unwrap_or_default();
    let (recorded, now) = (entries(recorded), entries(now));
    let find = |entries: &[Value], program: &Value| {
        entries
            .iter()
            .find(|entry| entry["program"] == *program)
            .cloned()
    };
    let verdict = |side: &Value| side["verdict"].as_str().unwrap_or("none").to_owned();
    let mut changes = Vec::new();
    for entry in &now {
        let program = entry["program"].as_str().unwrap_or("?");
        let line = match find(&recorded, &entry["program"]) {
            None => format!("claim {program}: added, {}", verdict(entry)),
            Some(before) if before["verdict"] != entry["verdict"] => {
                format!(
                    "claim {program}: {} -> {}",
                    verdict(&before),
                    verdict(entry)
                )
            }
            Some(_) => continue,
        };
        changes.push(line);
    }
    for entry in &recorded {
        if find(&now, &entry["program"]).is_none() {
            let program = entry["program"].as_str().unwrap_or("?");
            changes.push(format!("claim {program}: removed, was {}", verdict(entry)));
        }
    }
    changes
}

/// What a line says of a compare row whose `{verdict, reason, difference, horizon, refused,
/// outcome, failure, class, assumes}` moved from `recorded` to `now` (either null for a row only
/// the other side has): `added, equal`, `removed, was different`, `equal -> different`,
/// `not-compared (omitted) -> equal`, or, where only the first difference, the horizon, the
/// refusal, the outcome, the class or the assumptions moved, both of its forms (an outcome with
/// its failure's kind, `failed (timeout)`; assumptions as their names joined by `, `; `none`
/// where the row records none).
fn compare_change(recorded: &Value, now: &Value) -> String {
    let verdict = |side: &Value| {
        let word = side["verdict"].as_str().unwrap_or("none");
        match side["reason"].as_str() {
            Some(reason) => format!("{word} ({reason})"),
            None => word.to_owned(),
        }
    };
    match (recorded.is_null(), now.is_null()) {
        (true, _) => format!("added, {}", verdict(now)),
        (_, true) => format!("removed, was {}", verdict(recorded)),
        _ if recorded["verdict"] != now["verdict"] || recorded["reason"] != now["reason"] => {
            format!("{} -> {}", verdict(recorded), verdict(now))
        }
        _ => {
            let side = |value: &Value| value.as_str().unwrap_or("none").to_owned();
            let (what, key) = if recorded["difference"] != now["difference"] {
                ("first difference", "difference")
            } else if recorded["horizon"] != now["horizon"] {
                ("horizon", "horizon")
            } else if recorded["refused"] != now["refused"] {
                ("refusal", "refused")
            } else if recorded["outcome"] != now["outcome"] || recorded["failure"] != now["failure"]
            {
                let outcome = |side: &Value| {
                    let word = side["outcome"].as_str().unwrap_or("none");
                    match side["failure"].as_str() {
                        Some(failure) => format!("{word} ({failure})"),
                        None => word.to_owned(),
                    }
                };
                return format!(
                    "{}: its outcome moved: recorded {}, now {}",
                    verdict(now),
                    outcome(recorded),
                    outcome(now)
                );
            } else if recorded["class"] != now["class"] {
                ("class", "class")
            } else {
                let assumes = |side: &Value| {
                    let names = side["assumes"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_str)
                        .collect::<Vec<_>>();
                    if names.is_empty() {
                        "none".to_owned()
                    } else {
                        names.join(", ")
                    }
                };
                return format!(
                    "{}: its assumptions moved: recorded {}, now {}",
                    verdict(now),
                    assumes(recorded),
                    assumes(now)
                );
            };
            format!(
                "{}: its {what} moved: recorded {}, now {}",
                verdict(now),
                side(&recorded[key]),
                side(&now[key])
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verdicts::{PROJECTION_COUNTS_LEGEND, PROJECTIONS_LEGEND, lock_section, lock_text};

    /// A run document judging `rows` (`(id, status, killer)`), admitted, under `profile`.
    fn run_document(rows: &[(&str, &str, Option<&str>)]) -> Value {
        json!({
            "schema": crate::report::RUN_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "mutations": rows
                .iter()
                .map(|(id, status, killer)| json!({"id": id, "status": status, "killer": killer}))
                .collect::<Vec<_>>(),
        })
    }

    /// A coverage document waiving `waived` (`(id, standing)`) and leaving `open` open, of a
    /// front end that derives no flips.
    fn coverage_document(waived: &[(&str, &str)], open: &[&str]) -> Value {
        let mut items = waived
            .iter()
            .map(|(id, standing)| {
                json!({"id": id, "status": "waived", "waiver_check": {"standing": standing}})
            })
            .collect::<Vec<_>>();
        items.extend(open.iter().map(
            |id| json!({"id": id, "status": "matched", "obligation": true, "covered": false}),
        ));
        json!({
            "schema": crate::coverage::COVERAGE_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "settings": {"tiers": [1], "depth": 1, "mcdc": []},
            "families": {
                "rules": {"items": items},
                "requirements": {"items": []},
                "syntax": {"items": []},
                "flips": {"run": false},
            },
        })
    }

    /// A fresh directory of this test process.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join(format!("kink-flow-lock-unit-{}", std::process::id()))
            .join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    const LOCKED: Settle<'static> = Settle {
        locked: true,
        verify: false,
        only: &[],
        stopped: false,
    };

    const WRITE: Settle<'static> = Settle {
        locked: false,
        verify: false,
        only: &[],
        stopped: false,
    };

    /// `kind`'s section of `text`, as a file at `kink.lock` decodes it.
    fn decoded(text: &str, kind: LockKind) -> Lock {
        Lock::decode(Path::new(LOCK_FILE), text.to_owned(), kind).unwrap()
    }

    /// A view of a compare row: its name, whether it is required, its verdict, and its other
    /// members (`difference`, `reason`, `detail`).
    fn view(name: &str, required: bool, verdict: &str, extra: Value) -> Value {
        let mut view = json!({"view": name, "required": required, "verdict": verdict,
                              "difference": null, "reason": null, "detail": null});
        for (key, value) in extra.as_object().into_iter().flatten() {
            view[key] = value.clone();
        }
        view
    }

    /// The row of the implementation `cpu` on `program`: its views, its failure and which run
    /// the clock stopped.
    fn compare_row(program: &str, views: Vec<Value>, failure: Value, clock: Value) -> Value {
        json!({"implementation": "cpu", "program": program,
               "request_sha256": format!("r-{program}"), "failure": failure,
               "clock_stopped": clock, "views": views})
    }

    /// The row of `cpu` on `program`, whose answer ends `final`, with its two views judged
    /// `equal` (`whole`, required) and `different` at `parity` (reported), the difference at
    /// `cell`.
    fn answered(program: &str, cell: &str) -> Value {
        with_end(compare_row(
            program,
            vec![
                view("whole", true, "equal", json!({})),
                view(
                    "parity",
                    false,
                    "different",
                    json!({"difference": {"format": "krs-difference/3", "path": cell,
                                          "definition": 1, "implementation": 3}}),
                ),
            ],
            Value::Null,
            Value::Null,
        ))
    }

    /// `row` whose implementation answered `final`, the end its answer states.
    fn with_end(mut row: Value) -> Value {
        row["answer"] = json!({"end": "final", "reason": null});
        row
    }

    /// A compare document of `cpu` (identity digest `aa`) on the programs `p1` and `p2`.
    fn compare_document(rows: Vec<Value>) -> Value {
        json!({
            "schema": crate::compare::COMPARE_SCHEMA,
            "profile": "no-z3",
            "evidence": crate::compare::EVIDENCE,
            "spec": {"outcome": "admitted"},
            "refusal": null,
            "implementations": [{"name": "cpu", "identity": {"file": "bin/cpu", "sha256": "aa"}}],
            "programs": [{"id": "p1", "class": "comparable"}, {"id": "p2", "class": "comparable"}],
            "rows": rows,
        })
    }

    /// The compare section of `cpu` answering both programs, as the record writes it.
    fn compare_section_text() -> String {
        let legend = crate::verdicts::COMPARE_LEGEND
            .iter()
            .map(|line| format!("# {line}\n"))
            .collect::<String>();
        let preamble = crate::verdicts::COMPARE_PREAMBLE
            .iter()
            .map(|line| format!("# {line}\n"))
            .collect::<String>();
        let rows = ["p1", "p2"]
            .iter()
            .map(|program| {
                format!(
                    "[[compare.verdict]]\nimplementation = \"cpu\"\nprogram = \"{program}\"\n\
                     view = \"whole\"\nrequired = true\nverdict = \"equal\"\n\
                     outcome = \"final\"\n\
                     request_sha256 = \"r-{program}\"\nidentity_sha256 = \"aa\"\n\n\
                     [[compare.verdict]]\nimplementation = \"cpu\"\nprogram = \"{program}\"\n\
                     view = \"parity\"\nrequired = false\nverdict = \"different\"\n\
                     difference = '{{\"definition\":1,\"format\":\"krs-difference/3\",\
                     \"implementation\":3,\"path\":\"acc\"}}'\n\
                     outcome = \"final\"\n\
                     request_sha256 = \"r-{program}\"\nidentity_sha256 = \"aa\"\n"
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let counts_legend = crate::verdicts::VIEW_COUNTS_LEGEND
            .iter()
            .map(|line| format!("# {line}\n"))
            .collect::<String>();
        let counts = "[[compare.view]]\nimplementation = \"cpu\"\nview = \"whole\"\n\
                      required = true\ncompared = 2\nagreeing = 2\n\n[[compare.view]]\n\
                      implementation = \"cpu\"\nview = \"parity\"\nrequired = false\n\
                      compared = 2\nagreeing = 0\n";
        format!(
            "[compare]\n{preamble}profile = \"no-z3\"\n\n[compare.spec]\noutcome = \
             \"admitted\"\n\n{legend}{rows}\n{counts_legend}{counts}"
        )
    }

    /// A compare section is one `[[compare.verdict]]` per (implementation, program, view) in
    /// the declarations' order, keyed by its three names, with `required`, the verdict, a
    /// different view's first difference as canonical JSON, and the request's and the
    /// identity's digests; its header names no protocol. It renders the same bytes every time,
    /// decodes to its rows, and a write then `--locked` finds it unchanged.
    #[test]
    fn a_compare_section_renders_decodes_and_round_trips() {
        let document = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let section = lock_section(&document).unwrap();
        assert_eq!(section, compare_section_text());
        assert_eq!(lock_section(&document).unwrap(), section);
        let text = lock_text(&document).unwrap();
        let lock = decoded(&text, LockKind::Compare);
        assert_eq!(lock.section.as_deref(), Some(section.as_str()));
        assert_eq!(
            lock.rows
                .iter()
                .map(|row| row.id.clone())
                .collect::<Vec<_>>(),
            [
                compare_row_id("cpu", "p1", "whole"),
                compare_row_id("cpu", "p1", "parity"),
                compare_row_id("cpu", "p2", "whole"),
                compare_row_id("cpu", "p2", "parity"),
            ]
        );
        assert_eq!(lock.rows[1].status.as_deref(), Some("different"));
        assert_eq!(
            lock.rows[1].difference.as_deref(),
            Some(
                "{\"definition\":1,\"format\":\"krs-difference/3\",\"implementation\":3,\
                 \"path\":\"acc\"}"
            )
        );
        assert!(!lock.header.contains_key("protocols"), "{:?}", lock.header);
        assert!(!lock.header.contains_key("protocol"), "{:?}", lock.header);
        assert!(!lock.header.contains_key("version"), "{:?}", lock.header);
        // A row with no implementation, program or view does not decode.
        let broken = text.replacen("view = \"whole\"\n", "", 1);
        assert!(
            Lock::decode(Path::new(LOCK_FILE), broken, LockKind::Compare)
                .unwrap_err()
                .contains("verdict 1 has no string implementation, program and view")
        );

        let dir = scratch("compare-round-trip");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let (value, ok) = read().settle(&store, &document, WRITE);
        assert!(ok);
        assert_eq!(value["status"], "created", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        let (value, _) = read().settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(value["failed"], json!([]), "{value:#}");
        let (value, _) = read().settle(&store, &document, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        // `--only` compares the selected implementations' rows, and writes nothing.
        let only = ["cpu".to_owned()];
        let (value, _) = read().settle(
            &store,
            &document,
            Settle {
                only: &only,
                ..WRITE
            },
        );
        assert_eq!(
            (&value["status"], &value["reason"]),
            (&json!("not-written"), &json!("only"))
        );
    }

    /// A definition with no assumed totality writes the section it wrote before; one with some
    /// states them in a table of the section's header, which the verdicts rendering never holds;
    /// a change of them makes the section stale under `--locked`, and the change is named by its
    /// line alone, in no header change, and with neither symbol nor reason.
    #[test]
    fn the_assumed_totalities_are_in_the_section_and_a_change_of_them_is_stale() {
        let document = run_document(&[("m1", "killed", Some("p1")), ("m2", "survived", None)]);
        assert_eq!(
            crate::verdicts::lock_section_with(&document, &[], &[], &[]).unwrap(),
            lock_section(&document).unwrap()
        );
        let first = [("Lblsame".to_owned(), "the first reason".to_owned())];
        let section = crate::verdicts::lock_section_with(&document, &first, &[], &[]).unwrap();
        assert!(
            section.contains("\n[run.assumed_totals]\n")
                && section.contains("\n\"Lblsame\" = \"the first reason\"\n"),
            "{section}"
        );
        assert!(!lock_text(&document).unwrap().contains("assumed_totals"));
        // The table is in the section's header, before its rows.
        assert!(section.find("assumed_totals") < section.find("[[run.mutation]]"));

        let dir = scratch("assumed-totals");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = |assumed: &[(String, String)]| {
            Lock::read_kind(&path, LockKind::Run)
                .unwrap()
                .with_assumed_totals(assumed)
        };
        let (value, ok) = read(&first).settle(&store, &document, WRITE);
        assert!(ok);
        assert_eq!(value["status"], "created", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        assert!(written.contains("the first reason"), "{written}");
        let (value, _) = read(&first).settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");

        let other = [("Lblsame".to_owned(), "another reason".to_owned())];
        for assumed in [&other[..], &[][..]] {
            let (value, _) = read(assumed).settle(&store, &document, LOCKED);
            assert_eq!(value["status"], "stale", "{value:#}");
            assert_eq!(value["header"], true, "{value:#}");
            assert_eq!(value["header_changes"], json!([]), "{value:#}");
            assert_eq!(value["difference"]["kind"], ASSUMED_TOTALS, "{value:#}");
            let shown = value.to_string();
            for hidden in ["Lblsame", "the first reason", "another reason"] {
                assert!(!shown.contains(hidden), "{value:#}");
            }
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        // A run without --locked rewrites the section with the list it has.
        let (value, _) = read(&other).settle(&store, &document, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        assert!(
            fs::read_to_string(&path)
                .unwrap()
                .contains("another reason")
        );
    }

    /// Reachable `underspecified` functions are persisted in `[<cmd>.underspecified]` right after
    /// `[<cmd>.assumed_totals]` across all four lock sections (`run`, `coverage`, `compare`,
    /// `query`), omitted completely when empty, never included in `--output verdicts`, sorted and
    /// deduplicated by symbol, decoded cleanly, and detected as `difference.kind = "underspecified"`
    /// under `--locked` when added, removed, or changed.
    #[test]
    fn the_underspecified_functions_are_in_all_sections_and_a_change_of_them_is_stale() {
        let query = json!({
            "schema": crate::query::QUERY_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "obligations": [],
        });
        let sections = [
            (
                LockKind::Run,
                "run",
                run_document(&[("m1", "killed", Some("p1")), ("m2", "survived", None)]),
            ),
            (
                LockKind::Coverage,
                "coverage",
                coverage_document(&[], &["rule:a"]),
            ),
            (
                LockKind::Compare,
                "compare",
                compare_document(vec![answered("p1", "acc")]),
            ),
            (LockKind::Query, "query", query),
        ];
        let assumed = [("Lblassumed".to_owned(), "assumed reason".to_owned())];
        let first = [("Lblunder".to_owned(), "first underspec".to_owned())];
        let changed = [("Lblunder".to_owned(), "second underspec".to_owned())];
        let added = [
            ("Lblunder".to_owned(), "first underspec".to_owned()),
            ("Lblzebra".to_owned(), "extra underspec".to_owned()),
        ];

        // Normalization sorts and deduplicates by symbol.
        let unsorted = [
            ("Lblz".to_owned(), "z-reason".to_owned()),
            ("Lbla".to_owned(), "a-first".to_owned()),
            ("Lbla".to_owned(), "a-dup".to_owned()),
        ];
        let normalized = Lock::default()
            .with_assumed_totals(&unsorted)
            .with_underspecified(&unsorted);
        let expected_norm = vec![
            ("Lbla".to_owned(), "a-first".to_owned()),
            ("Lblz".to_owned(), "z-reason".to_owned()),
        ];
        assert_eq!(normalized.assumed_totals, expected_norm);
        assert_eq!(normalized.underspecified, expected_norm);

        for (kind, name, document) in sections {
            // Empty underspecified is byte-identical to lock_section.
            assert_eq!(
                crate::verdicts::lock_section_with(&document, &[], &[], &[]).unwrap(),
                lock_section(&document).unwrap(),
                "{name}"
            );
            assert!(
                !lock_text(&document).unwrap().contains(UNDERSPECIFIED),
                "{name}"
            );

            // Emitted right after assumed_totals when both are present.
            let both =
                crate::verdicts::lock_section_with(&document, &assumed, &first, &[]).unwrap();
            let assumed_heading = format!("\n[{name}.{ASSUMED_TOTALS}]\n");
            let underspec_heading = format!("\n[{name}.{UNDERSPECIFIED}]\n");
            let assumed_pos = both
                .find(&assumed_heading)
                .unwrap_or_else(|| panic!("{name}: missing assumed_totals:\n{both}"));
            let underspec_pos = both
                .find(&underspec_heading)
                .unwrap_or_else(|| panic!("{name}: missing underspecified:\n{both}"));
            assert!(assumed_pos < underspec_pos, "{name}:\n{both}");
            assert!(
                both.contains("\n\"Lblunder\" = \"first underspec\"\n"),
                "{name}:\n{both}"
            );

            // Round-trip write, decode, and --locked staleness checks.
            let dir = scratch(&format!("underspecified-{name}"));
            let path = dir.join(LOCK_FILE);
            let store = Store::new(&dir);
            let read = |a: &[(String, String)], u: &[(String, String)]| {
                Lock::read_kind(&path, kind)
                    .unwrap()
                    .with_assumed_totals(a)
                    .with_underspecified(u)
            };

            // Start with assumed + first underspecified.
            let (value, ok) = read(&assumed, &first).settle(&store, &document, WRITE);
            assert!(ok, "{name}: {value:#}");
            assert_eq!(value["status"], "created", "{name}: {value:#}");
            let written = fs::read_to_string(&path).unwrap();
            assert!(
                written.contains(&format!("[{name}.{UNDERSPECIFIED}]"))
                    && written.contains("\"Lblunder\" = \"first underspec\""),
                "{name}:\n{written}"
            );

            // Unchanged passes --locked cleanly (and decodes `[<cmd>.underspecified]`).
            let (value, _) = read(&assumed, &first).settle(&store, &document, LOCKED);
            assert_eq!(value["status"], "unchanged", "{name}: {value:#}");

            // Changing reason, adding an entry, or removing all underspecified entries is stale
            // with difference.kind == "underspecified".
            for next in [&changed[..], &added[..], &[][..]] {
                let (value, _) = read(&assumed, next).settle(&store, &document, LOCKED);
                assert_eq!(value["status"], "stale", "{name}: {value:#}");
                assert_eq!(value["header"], true, "{name}: {value:#}");
                assert_eq!(value["header_changes"], json!([]), "{name}: {value:#}");
                assert_eq!(
                    value["difference"]["kind"], UNDERSPECIFIED,
                    "{name}: {value:#}"
                );
                assert_eq!(value["rendering_only"], false, "{name}: {value:#}");
                let shown = value.to_string();
                for hidden in [
                    "Lblunder",
                    "Lblzebra",
                    "first underspec",
                    "second underspec",
                    "extra underspec",
                ] {
                    assert!(!shown.contains(hidden), "{name}: {value:#}");
                }
            }

            // Rewriting without --locked clears the table when empty, then adding one back is
            // detected under --locked with difference.kind == "underspecified".
            let (value, ok) = read(&assumed, &[]).settle(&store, &document, WRITE);
            assert!(ok, "{name}: {value:#}");
            assert_eq!(value["status"], "written", "{name}: {value:#}");
            let without = fs::read_to_string(&path).unwrap();
            assert!(!without.contains(UNDERSPECIFIED), "{name}:\n{without}");

            let (value, _) = read(&assumed, &first).settle(&store, &document, LOCKED);
            assert_eq!(value["status"], "stale", "{name}: {value:#}");
            assert_eq!(
                value["difference"]["kind"], UNDERSPECIFIED,
                "{name}: {value:#}"
            );
        }
    }

    /// A definition run without hook modules writes the section it wrote before; one run with
    /// some states their identities, sorted and without their paths, in the section's `spec`
    /// table, before its rows, which the verdicts rendering never holds. A changed module, with
    /// every verdict the same, makes the section stale under `--locked`, naming
    /// `spec.hook_modules` among the header changes; a run without `--locked` rewrites it.
    #[test]
    fn the_hook_module_identities_are_in_the_section_and_a_changed_module_is_stale() {
        use crate::manifest::HookModule;
        let document = run_document(&[("m1", "killed", Some("p1")), ("m2", "survived", None)]);
        assert_eq!(
            crate::verdicts::lock_section_with(&document, &[], &[], &[]).unwrap(),
            lock_section(&document).unwrap()
        );
        assert_eq!(
            Lock::default().with_hook_modules(&[]).hook_modules,
            Vec::<String>::new()
        );
        let one = HookModule::built("/target/krs/hook-modules/B/module.wasm", b"\0asm one");
        let two = HookModule::built("/target/krs/hook-modules/A/module.wasm", b"\0asm two");
        let changed = HookModule::built("/target/krs/hook-modules/B/module.wasm", b"\0asm 1");
        let mut sorted = [one.sha256.to_string(), two.sha256.to_string()];
        sorted.sort();
        let modules = [one.clone(), two.clone()];
        let lock = Lock::default().with_hook_modules(&modules);
        assert_eq!(lock.hook_modules, sorted);
        // The order the modules are given in does not change the record.
        assert_eq!(
            Lock::default()
                .with_hook_modules(&[two.clone(), one.clone()])
                .hook_modules,
            sorted
        );
        let section =
            crate::verdicts::lock_section_with(&document, &[], &[], &lock.hook_modules).unwrap();
        let expected = format!(
            "\n[run.spec]\noutcome = \"admitted\"\nhook_modules = [\n  \"{}\",\n  \"{}\",\n]\n",
            sorted[0], sorted[1]
        );
        assert!(section.contains(&expected), "{section}");
        assert!(!section.contains("module.wasm"), "{section}");
        assert!(section.find("hook_modules") < section.find("[[run.mutation]]"));
        assert!(!lock_text(&document).unwrap().contains("hook_modules"));

        let dir = scratch("hook-modules");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = |modules: &[HookModule]| {
            Lock::read_kind(&path, LockKind::Run)
                .unwrap()
                .with_hook_modules(modules)
        };
        let (value, ok) = read(&modules).settle(&store, &document, WRITE);
        assert!(ok);
        assert_eq!(value["status"], "created", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        let (value, _) = read(&modules).settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");

        for other in [
            &[one.clone(), changed.clone()][..],
            &[two.clone()][..],
            &[][..],
        ] {
            let (value, _) = read(other).settle(&store, &document, LOCKED);
            assert_eq!(value["status"], "stale", "{value:#}");
            assert_eq!(value["header"], true, "{value:#}");
            assert_eq!(value["changes"], json!([]), "{value:#}");
            let keys = value["header_changes"]
                .as_array()
                .unwrap()
                .iter()
                .map(|change| change["key"].as_str().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(keys, ["spec.hook_modules"], "{value:#}");
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        // A run without --locked rewrites the section with the modules it ran with.
        let (value, _) = read(&[one, changed.clone()]).settle(&store, &document, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        assert!(
            fs::read_to_string(&path)
                .unwrap()
                .contains(&changed.sha256.to_string())
        );
    }

    /// Under `--locked` a verdict that moved, or the first difference of a reported view, is a
    /// lock difference, named by its implementation, program and view.
    #[test]
    fn a_moved_verdict_or_first_difference_makes_the_compare_section_stale() {
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let lock = decoded(&lock_text(&recorded).unwrap(), LockKind::Compare);
        let store = Store::new("/nonexistent");
        let stale = |document: &Value| {
            let (value, _) = lock.settle(&store, document, LOCKED);
            assert_eq!(value["status"], "stale", "{value:#}");
            let mut with_lock = document.clone();
            with_lock["lock"] = value;
            assert_eq!(crate::cli::lock_status(&with_lock), crate::cli::EXIT_NO);
            stale_lines(&with_lock)
        };
        let moved = compare_document(vec![answered("p1", "n"), answered("p2", "acc")]);
        assert_eq!(
            stale(&moved),
            [
                "kink.lock: cpu p1 parity: different: its first difference moved: recorded \
              {\"definition\":1,\"format\":\"krs-difference/3\",\"implementation\":3,\
              \"path\":\"acc\"}, now {\"definition\":1,\"format\":\"krs-difference/3\",\
              \"implementation\":3,\"path\":\"n\"}"
            ]
        );
        let mut differs = answered("p2", "acc");
        differs["views"][0] = view(
            "whole",
            true,
            "different",
            json!({"difference": {"at": "end"}}),
        );
        let changed = compare_document(vec![answered("p1", "acc"), differs]);
        let (value, _) = lock.settle(&store, &changed, LOCKED);
        assert_eq!(
            value["changes"][0],
            json!({"implementation": "cpu", "program": "p2", "view": "whole",
                   "recorded": {"verdict": "equal", "reason": null, "difference": null,
                                "outcome": "final"},
                   "now": {"verdict": "different", "reason": null,
                           "difference": "{\"at\":\"end\"}", "outcome": "final"}})
        );
        assert_eq!(
            stale(&changed),
            ["kink.lock: cpu p2 whole: equal -> different"]
        );
        // A program the corpus no longer has: its rows are removed.
        let fewer = compare_document(vec![answered("p1", "acc")]);
        let mut fewer = fewer;
        fewer["programs"] = json!([{"id": "p1", "class": "comparable"}]);
        assert_eq!(
            stale(&fewer),
            [
                "kink.lock: cpu p2 whole: removed, was equal",
                "kink.lock: cpu p2 parity: removed, was different"
            ]
        );
    }

    /// The compare section of `cpu` answering both programs as a build of version 28 wrote it
    /// (taken from that build's rendering): before a section named its protocols, and before a
    /// verdict could hold a horizon.
    const COMPARE_SECTION_28: &str = r#"[compare]
# The verdicts of kink's `compare` command (`krs kink compare`, `kink-flow compare`): a run
# without --locked rewrites this section, and `compare --locked` checks that it is current.
version = 28
profile = "no-z3"
protocol = "kink-implementation/1"

[compare.spec]
outcome = "admitted"

# Each [[compare.verdict]] is one view of one implementation on one program, and its verdict:
# equal (its end agrees with the definition's under the view), different (`difference`, the
# first difference), could-not-apply (it declined the program; `reason`, its own words) or
# not-compared (`reason` says why). `request_sha256` names the request it was given, and
# `identity_sha256` its build (its `identity` file); a run that gave no answer keeps its rows.
[[compare.verdict]]
implementation = "cpu"
program = "p1"
view = "whole"
required = true
verdict = "equal"
request_sha256 = "r-p1"
identity_sha256 = "aa"

[[compare.verdict]]
implementation = "cpu"
program = "p1"
view = "parity"
required = false
verdict = "different"
difference = '{"definition":1,"format":"krs-difference/3","implementation":3,"path":"acc"}'
request_sha256 = "r-p1"
identity_sha256 = "aa"

[[compare.verdict]]
implementation = "cpu"
program = "p2"
view = "whole"
required = true
verdict = "equal"
request_sha256 = "r-p2"
identity_sha256 = "aa"

[[compare.verdict]]
implementation = "cpu"
program = "p2"
view = "parity"
required = false
verdict = "different"
difference = '{"definition":1,"format":"krs-difference/3","implementation":3,"path":"acc"}'
request_sha256 = "r-p2"
identity_sha256 = "aa"
"#;

    /// A compare section written by a build before its `[[compare.view]]` counts, with another
    /// comment (Foldiboy round 2, R2-2): no verdict moved, so `--locked` finds it stale (the file
    /// is not what this build writes, exit 1) and says it differs only in how its values are
    /// written; a moved verdict, a changed digest or another order is no such difference.
    #[test]
    fn a_section_that_differs_only_in_its_rendering_says_no_verdict_moved() {
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let current = lock_text(&recorded).unwrap();
        let counts = current.find("# Each [[compare.view]]").unwrap();
        let first_comment = crate::verdicts::COMPARE_LEGEND[0];
        let older = current[..counts]
            .trim_end()
            .replace(first_comment, "An older build's wording of what a row is.")
            + "\n";
        assert_ne!(older, current);
        let store = Store::new("/nonexistent");
        let settle = |text: &str, document: &Value| {
            let (value, _) = decoded(text, LockKind::Compare).settle(&store, document, LOCKED);
            let mut with_lock = document.clone();
            with_lock["lock"] = value.clone();
            (value, stale_lines(&with_lock))
        };
        let (value, lines) = settle(&older, &recorded);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(value["rendering_only"], true, "{value:#}");
        assert_eq!(
            lines.last().map(String::as_str),
            Some(
                "kink.lock: no verdict moved: the [compare] section holds the values this run \
                 writes and differs only in how they are written (comments, spacing, or the \
                 counts derived from its rows, as another build of kink renders them); a run \
                 without --locked rewrites it"
            ),
            "{lines:#?}"
        );
        // The current rendering is unchanged, and has no such member.
        let (value, lines) = settle(&current, &recorded);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert!(value.get("rendering_only").is_none(), "{value:#}");
        assert!(lines.is_empty(), "{lines:#?}");
        // A moved verdict is a value.
        let moved = compare_document(vec![answered("p1", "n"), answered("p2", "acc")]);
        let (value, lines) = settle(&older, &moved);
        assert_eq!(value["rendering_only"], false, "{value:#}");
        assert!(
            lines.iter().all(|line| !line.contains("no verdict moved")),
            "{lines:#?}"
        );
        // So is a digest no change names: the identity of the build that answered.
        let other_build =
            current.replacen("identity_sha256 = \"aa\"", "identity_sha256 = \"bb\"", 1);
        let (value, _) = settle(&other_build, &recorded);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["rendering_only"], false, "{value:#}");
    }

    /// A compare section differs from the one version 28 wrote in its header, the `version`
    /// line and the line that names the protocol, which it lacks, and the comments, which say
    /// what a verdict is, in the per-view counts after its rows, and in each verdict row's
    /// `outcome` line, which version 28 did not state. Every verdict row is otherwise the bytes
    /// it was.
    #[test]
    fn a_compare_section_differs_from_version_28_in_its_header_and_outcomes_only() {
        let document = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let section = lock_section(&document).unwrap();
        let parts = |text: &str| {
            let (header, rows) = text
                .split_once("\n[[compare.verdict]]\n")
                .expect("the section has rows");
            let stated = header
                .lines()
                .filter(|line| !line.starts_with('#'))
                .map(str::to_owned)
                .collect::<Vec<_>>();
            (stated, rows.to_owned())
        };
        // The rendering names neither a version nor a protocol: the old one's lines are the
        // ones it lacks.
        let (before, rows_before) = parts(
            &COMPARE_SECTION_28
                .replace("version = 28\n", "")
                .replace("protocol = \"kink-implementation/1\"\n", ""),
        );
        let (now, rows_now) = parts(&section);
        let (rows_now, counts) = rows_now
            .split_once("\n\n# Each [[compare.view]]")
            .expect("the section counts each view");
        assert_eq!(rows_now.matches("\noutcome = \"final\"\n").count(), 4);
        assert_eq!(
            format!("{}\n", rows_now.replace("\noutcome = \"final\"\n", "\n")),
            rows_before
        );
        assert!(counts.contains("\n[[compare.view]]\n"), "{counts}");
        assert_eq!(before, now);
        // The comments say that a verdict is a test, and of what.
        for said in [
            "# Each verdict is a test of one build of an implementation on this corpus's programs",
            "it relates\n# no two definitions.",
            "point k is the implementation's claim",
        ] {
            assert!(section.contains(said), "{said}\n{section}");
        }
        // A record that rendering wrote names `version` in its section, and is refused; without
        // that line it reads, its rows without what it lacked.
        let old = format!("{}\n{COMPARE_SECTION_28}", record_header(None));
        let refused = Lock::decode(Path::new(LOCK_FILE), old.clone(), LockKind::Compare);
        assert_eq!(
            refused.unwrap_err(),
            format!(
                "{LOCK_FILE}: it names `version`, which a lock no longer states (delete the \
                 line); {REFUSED_NEXT}"
            )
        );
        let lock = decoded(&old.replace("version = 28\n", ""), LockKind::Compare);
        assert!(lock.rows.iter().all(|row| row.horizon.is_none()));
        assert!(lock.rows.iter().all(|row| row.outcome.is_none()));
    }

    /// The row of `cpu` on `program` whose one view, the trace view `ticks`, agrees with the
    /// definition through `elements` elements, the definition's horizon.
    fn traced(program: &str, elements: u64) -> Value {
        with_end(compare_row(
            program,
            vec![view(
                "ticks",
                true,
                "agree-up-to",
                json!({"correspondence": "implementation-claim",
                       "horizon": {"ticks": {"elements": elements, "limited_by": "definition",
                                             "definition": "bound", "implementation": null}}}),
            )],
            Value::Null,
            Value::Null,
        ))
    }

    /// A trace view's row holds its horizon, as canonical JSON in a literal string, and the
    /// header names no protocol. The section decodes to it and `--locked` finds it
    /// unchanged; a horizon that moved, the verdict being the same, makes the section stale.
    #[test]
    fn a_moved_horizon_makes_the_compare_section_stale() {
        let recorded = compare_document(vec![traced("p1", 6), answered("p2", "acc")]);
        let text = lock_text(&recorded).unwrap();
        let horizon = |elements: u64| {
            format!(
                "{{\"ticks\":{{\"definition\":\"bound\",\"elements\":{elements},\
                 \"implementation\":null,\"limited_by\":\"definition\"}}}}"
            )
        };
        assert!(
            text.contains(&format!(
                "[[compare.verdict]]\nimplementation = \"cpu\"\nprogram = \"p1\"\nview = \
                 \"ticks\"\nrequired = true\nverdict = \"agree-up-to\"\nhorizon = \
                 '{}'\noutcome = \"final\"\nrequest_sha256 = \"r-p1\"\n\
                 identity_sha256 = \"aa\"\n",
                horizon(6)
            )),
            "{text}"
        );
        assert!(
            !text.contains("\nprotocols = ") && !text.contains("\nprotocol = "),
            "{text}"
        );
        let lock = decoded(&text, LockKind::Compare);
        assert_eq!(lock.rows[0].status.as_deref(), Some("agree-up-to"));
        assert_eq!(lock.rows[0].horizon, Some(horizon(6)));
        assert!(lock.rows[1..].iter().all(|row| row.horizon.is_none()));
        let store = Store::new("/nonexistent");
        let (value, _) = lock.settle(&store, &recorded, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");

        let moved = compare_document(vec![traced("p1", 5), answered("p2", "acc")]);
        let (value, _) = lock.settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            value["changes"],
            json!([{"implementation": "cpu", "program": "p1", "view": "ticks",
                    "recorded": {"verdict": "agree-up-to", "reason": null, "difference": null,
                                 "horizon": horizon(6), "outcome": "final"},
                    "now": {"verdict": "agree-up-to", "reason": null, "difference": null,
                            "horizon": horizon(5), "outcome": "final"}}])
        );
        let mut with_lock = moved.clone();
        with_lock["lock"] = value;
        assert_eq!(crate::cli::lock_status(&with_lock), crate::cli::EXIT_NO);
        assert_eq!(
            stale_lines(&with_lock),
            [format!(
                "kink.lock: cpu p1 ticks: agree-up-to: its horizon moved: recorded {}, now {}",
                horizon(6),
                horizon(5)
            )]
        );
        // A verdict that moved from a horizon to both sides' closure is a moved verdict.
        let mut closed = traced("p1", 6);
        closed["views"][0] = view(
            "ticks",
            true,
            "equal",
            json!({"correspondence": "implementation-claim", "horizon": null}),
        );
        let closed = compare_document(vec![closed, answered("p2", "acc")]);
        let (value, _) = lock.settle(&store, &closed, LOCKED);
        let mut with_lock = closed.clone();
        with_lock["lock"] = value;
        assert_eq!(
            stale_lines(&with_lock),
            ["kink.lock: cpu p1 ticks: agree-up-to -> equal"]
        );
        // A run of the implementation that gave no answer keeps the recorded row, its horizon
        // included: the section is undecided, not stale.
        let failed = compare_document(vec![
            compare_row(
                "p1",
                vec![],
                json!({"kind": "exit", "detail": "status 3"}),
                Value::Null,
            ),
            answered("p2", "acc"),
        ]);
        let (value, _) = lock.settle(&store, &failed, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
    }

    /// A recorded row whose verdict stayed and whose agreed refusal moved names the refusal.
    #[test]
    fn a_moved_refusal_is_named() {
        let row = |refused: &str| json!({"verdict": "equal", "reason": null, "difference": null, "refused": refused});
        assert_eq!(
            compare_change(&row("{\"end\":\"a\"}"), &row("{\"end\":\"b\"}")),
            "equal: its refusal moved: recorded {\"end\":\"a\"}, now {\"end\":\"b\"}"
        );
    }

    /// The not-compared views of `cpu` on `program` whose definition has no end, beside the
    /// implementation's `answer` and `failure` (each null where it has none).
    fn no_end(program: &str, answer: Value, failure: Value) -> Value {
        let views = ["whole", "parity"]
            .iter()
            .map(|name| {
                view(
                    name,
                    *name == "whole",
                    "not-compared",
                    json!({"reason": "definition"}),
                )
            })
            .collect();
        let mut row = compare_row(program, views, failure, Value::Null);
        row["answer"] = answer;
        row
    }

    /// `document` whose implementation `cpu` declares its views `whole` and `parity`.
    fn declared(mut document: Value) -> Value {
        document["implementations"][0]["views"] = json!([{"name": "whole"}, {"name": "parity"}]);
        document
    }

    /// Each compare row states `outcome`, the implementation's own end on the program, which
    /// its verdict does not say: the end its answer states, `failed` with the failure's kind
    /// where its run gave no answer, `not-asked` where nothing asked it. The section decodes
    /// to it, and a write then `--locked` finds it unchanged.
    #[test]
    fn a_compare_row_states_the_implementations_outcome() {
        let rejected = json!({"end": "rejected", "reason": null, "message": "no", "refused": null});
        let unavailable = json!({"kind": "unavailable", "detail": "no tool"});
        for (p2, outcome, failure) in [
            (no_end("p2", Value::Null, Value::Null), "not-asked", None),
            (no_end("p2", rejected, Value::Null), "rejected", None),
            (
                no_end("p2", Value::Null, unavailable),
                "failed",
                Some("unavailable"),
            ),
        ] {
            let document = declared(compare_document(vec![answered("p1", "acc"), p2]));
            let text = lock_text(&document).unwrap();
            let failure_line =
                failure.map_or(String::new(), |kind| format!("failure = \"{kind}\"\n"));
            assert!(
                text.contains(&format!(
                    "program = \"p2\"\nview = \"whole\"\nrequired = true\nverdict = \
                     \"not-compared\"\nreason = \"definition\"\noutcome = \"{outcome}\"\n\
                     {failure_line}request_sha256 = \"r-p2\"\n"
                )),
                "{text}"
            );
            let lock = decoded(&text, LockKind::Compare);
            assert_eq!(lock.rows[0].outcome.as_deref(), Some("final"));
            assert_eq!(lock.rows[0].failure, None);
            for row in &lock.rows[2..] {
                assert_eq!(row.outcome.as_deref(), Some(outcome), "{row:?}");
                assert_eq!(row.failure.as_deref(), failure, "{row:?}");
            }
            let dir = scratch("compare-outcome");
            let path = dir.join(LOCK_FILE);
            let store = Store::new(&dir);
            let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
            let (value, _) = read().settle(&store, &document, WRITE);
            assert_eq!(value["status"], "created", "{value:#}");
            assert_eq!(fs::read_to_string(&path).unwrap(), text);
            let (value, _) = read().settle(&store, &document, LOCKED);
            // A failed run is undecided: its rows rest on nothing the host decided.
            let status = if failure.is_some() {
                "undecided"
            } else {
                "unchanged"
            };
            assert_eq!(value["status"], status, "{value:#}");
            assert_eq!(value["changes"], json!([]), "{value:#}");
        }
    }

    /// An outcome that moved, every verdict staying, is a moved row under `--locked`: stale,
    /// named on the row with both outcomes, a failed run's with its kind.
    #[test]
    fn a_moved_outcome_makes_the_compare_section_stale() {
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let lock = decoded(&lock_text(&recorded).unwrap(), LockKind::Compare);
        let store = Store::new("/nonexistent");
        let mut stopped = answered("p1", "acc");
        stopped["answer"]["end"] = json!("stopped");
        let moved = compare_document(vec![stopped, answered("p2", "acc")]);
        let (value, _) = lock.settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            value["changes"][0],
            json!({"implementation": "cpu", "program": "p1", "view": "whole",
                   "recorded": {"verdict": "equal", "reason": null, "difference": null,
                                "outcome": "final"},
                   "now": {"verdict": "equal", "reason": null, "difference": null,
                           "outcome": "stopped"}})
        );
        let mut with_lock = moved.clone();
        with_lock["lock"] = value;
        assert_eq!(crate::cli::lock_status(&with_lock), crate::cli::EXIT_NO);
        assert_eq!(
            stale_lines(&with_lock),
            [
                "kink.lock: cpu p1 whole: equal: its outcome moved: recorded final, now stopped",
                "kink.lock: cpu p1 parity: different: its outcome moved: recorded final, now \
                 stopped",
            ]
        );
        let row = |outcome: &str, failure: Value| {
            json!({"verdict": "different", "reason": null, "difference": null,
                   "outcome": outcome, "failure": failure})
        };
        assert_eq!(
            compare_change(&row("final", Value::Null), &row("failed", json!("exit"))),
            "different: its outcome moved: recorded final, now failed (exit)"
        );
    }

    /// A compare section written before rows stated an outcome reads, its rows recording none.
    /// It does not record what a run decides of each row, so `--locked` finds it stale, as a
    /// run section without its `[[run.program]]` rows is where the corpus states an
    /// expectation, each decided row named with the outcome it lacks; a row that rests on a run
    /// that gave no answer keeps its recorded value, without an outcome. A write records them.
    #[test]
    fn a_compare_section_without_outcomes_reads_and_is_stale() {
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let current = lock_text(&recorded).unwrap();
        let old = current.replace("outcome = \"final\"\n", "");
        assert_ne!(old, current);
        let lock = decoded(&old, LockKind::Compare);
        assert_eq!(lock.rows.len(), 4);
        assert!(lock.rows.iter().all(|row| row.outcome.is_none()));
        let store = Store::new("/nonexistent");
        let settle = |document: &Value| {
            let (value, _) = lock.settle(&store, document, LOCKED);
            let mut with_lock = document.clone();
            with_lock["lock"] = value.clone();
            (value, stale_lines(&with_lock))
        };
        let (value, lines) = settle(&recorded);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["rendering_only"], false, "{value:#}");
        assert_eq!(value["changes"].as_array().map(Vec::len), Some(4));
        assert_eq!(
            lines[0],
            "kink.lock: cpu p1 whole: equal: its outcome moved: recorded none, now final"
        );
        // p1's run failed: its rows keep their recorded values, outcome-less, and only p2's are
        // named.
        let failed = compare_document(vec![
            compare_row(
                "p1",
                vec![],
                json!({"kind": "malformed", "detail": "not JSON"}),
                Value::Null,
            ),
            answered("p2", "acc"),
        ]);
        let (value, lines) = settle(&failed);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["changes"].as_array().map(Vec::len), Some(2));
        assert!(
            lines.iter().all(|line| !line.contains(" p1 ")),
            "{lines:#?}"
        );
        // A write records every decided row's outcome.
        let dir = scratch("compare-without-outcomes");
        let path = dir.join(LOCK_FILE);
        fs::write(&path, &old).unwrap();
        let (value, _) = Lock::read_kind(&path, LockKind::Compare).unwrap().settle(
            &Store::new(&dir),
            &recorded,
            WRITE,
        );
        assert_eq!(value["status"], "written", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), current);
    }

    /// A run that gave no answer decides no outcome: where its pair's rows are written anyway
    /// (a view whose definition has no end, judged beside a check's run that failed), each keeps
    /// the outcome its recorded row states, so a host that cannot run the implementation leaves
    /// the record undecided, not stale. A crash no acceptance view judged is such a run too; one
    /// its acceptance views judged is the run's end (projections D1), so its outcome is decided
    /// and replaces the recorded one.
    #[test]
    fn a_run_that_gave_no_answer_keeps_the_recorded_outcome() {
        let final_end = json!({"end": "final", "reason": null});
        let recorded = declared(compare_document(vec![
            no_end("p1", final_end, Value::Null),
            answered("p2", "acc"),
        ]));
        let text = lock_text(&recorded).unwrap();
        let lock = decoded(&text, LockKind::Compare);
        let store = Store::new("/nonexistent");
        let unavailable = declared(compare_document(vec![
            no_end(
                "p1",
                Value::Null,
                json!({"kind": "unavailable", "detail": "no tool"}),
            ),
            answered("p2", "acc"),
        ]));
        let (value, _) = lock.settle(&store, &unavailable, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(value["kept"], json!([]), "{value:#}");
        assert_eq!(
            crate::verdicts::lock_section(&crate::compare::keep(&lock, &unavailable).document)
                .unwrap(),
            lock.section.clone().unwrap()
        );
        let crashed = declared(compare_document(vec![
            no_end(
                "p1",
                Value::Null,
                json!({"kind": "exit", "detail": "status 3"}),
            ),
            answered("p2", "acc"),
        ]));
        let (value, _) = lock.settle(&store, &crashed, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(
            crate::verdicts::lock_section(&crate::compare::keep(&lock, &crashed).document).unwrap(),
            lock.section.clone().unwrap()
        );
    }

    /// `row` whose answer states the hypotheses `names` (the document's row's `assumes`).
    fn assuming(mut row: Value, names: &[&str]) -> Value {
        row["assumes"] = json!(names);
        row
    }

    /// A compare row whose answer states hypotheses records them as `assumes`, inline and
    /// sorted, right after its outcome; the section decodes to them, and a write then `--locked`
    /// finds it unchanged. A row whose answer states none has no `assumes` line.
    #[test]
    fn a_compare_row_records_the_answer_s_assumptions() {
        let document = compare_document(vec![
            assuming(answered("p1", "acc"), &["a-later-one", "free-constructors"]),
            answered("p2", "acc"),
        ]);
        let text = lock_text(&document).unwrap();
        assert!(
            text.contains(
                "program = \"p1\"\nview = \"whole\"\nrequired = true\nverdict = \"equal\"\n\
                 outcome = \"final\"\nassumes = [\"a-later-one\", \"free-constructors\"]\n\
                 request_sha256 = \"r-p1\"\n"
            ),
            "{text}"
        );
        assert_eq!(text.matches("\nassumes = ").count(), 2, "{text}");
        let lock = decoded(&text, LockKind::Compare);
        assert_eq!(lock.rows[0].assumes, ["a-later-one", "free-constructors"]);
        assert_eq!(lock.rows[1].assumes, ["a-later-one", "free-constructors"]);
        assert!(lock.rows[2..].iter().all(|row| row.assumes.is_empty()));
        let dir = scratch("compare-assumes");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let (value, _) = read().settle(&store, &document, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        let (value, _) = read().settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
    }

    /// A row without `assumes` and a row whose answer states `[]` are one record: the section is
    /// the same bytes, and a lock written before the member is unchanged under `--locked`
    /// against a run whose answers state none.
    #[test]
    fn absent_assumptions_are_none() {
        let plain = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let empty = compare_document(vec![
            assuming(answered("p1", "acc"), &[]),
            answered("p2", "acc"),
        ]);
        let text = lock_text(&plain).unwrap();
        assert_eq!(lock_text(&empty).unwrap(), text);
        assert!(!text.contains("assumes"), "{text}");
        let lock = decoded(&text, LockKind::Compare);
        let store = Store::new("/nonexistent");
        for document in [&plain, &empty] {
            let (value, _) = lock.settle(&store, document, LOCKED);
            assert_eq!(value["status"], "unchanged", "{value:#}");
        }
    }

    /// Assumptions that moved, every verdict and outcome staying, are a moved row under
    /// `--locked`: stale, named on the row with both sides' names.
    #[test]
    fn moved_assumptions_make_the_compare_section_stale() {
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let lock = decoded(&lock_text(&recorded).unwrap(), LockKind::Compare);
        let store = Store::new("/nonexistent");
        let moved = compare_document(vec![
            assuming(answered("p1", "acc"), &["free-constructors"]),
            answered("p2", "acc"),
        ]);
        let (value, _) = lock.settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            value["changes"][0],
            json!({"implementation": "cpu", "program": "p1", "view": "whole",
                   "recorded": {"verdict": "equal", "reason": null, "difference": null,
                                "outcome": "final"},
                   "now": {"verdict": "equal", "reason": null, "difference": null,
                           "outcome": "final", "assumes": ["free-constructors"]}})
        );
        let mut with_lock = moved.clone();
        with_lock["lock"] = value;
        assert_eq!(crate::cli::lock_status(&with_lock), crate::cli::EXIT_NO);
        assert_eq!(
            stale_lines(&with_lock)[0],
            "kink.lock: cpu p1 whole: equal: its assumptions moved: recorded none, now \
             free-constructors"
        );
        // And back: a recorded hypothesis the run no longer states.
        let lock = decoded(&lock_text(&moved).unwrap(), LockKind::Compare);
        let (value, _) = lock.settle(&store, &recorded, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let mut with_lock = recorded.clone();
        with_lock["lock"] = value;
        assert_eq!(
            stale_lines(&with_lock)[0],
            "kink.lock: cpu p1 whole: equal: its assumptions moved: recorded free-constructors, \
             now none"
        );
    }

    /// A run that gave no answer states no hypothesis, and decides none: the rows of its pair
    /// keep the `assumes` their recorded rows state, both where they are kept as recorded and
    /// where they are written anyway (a view whose definition has no end, beside a failed run),
    /// so the record is undecided, not stale.
    #[test]
    fn a_run_that_gave_no_answer_keeps_the_recorded_assumptions() {
        let final_end = json!({"end": "final", "reason": null});
        let recorded = declared(compare_document(vec![
            assuming(no_end("p1", final_end, Value::Null), &["free-constructors"]),
            assuming(answered("p2", "acc"), &["free-constructors"]),
        ]));
        let text = lock_text(&recorded).unwrap();
        assert_eq!(text.matches("\nassumes = ").count(), 4, "{text}");
        let lock = decoded(&text, LockKind::Compare);
        let store = Store::new("/nonexistent");
        let failed = declared(compare_document(vec![
            no_end(
                "p1",
                Value::Null,
                json!({"kind": "unavailable", "detail": "no tool"}),
            ),
            compare_row(
                "p2",
                vec![],
                json!({"kind": "malformed", "detail": "not JSON"}),
                Value::Null,
            ),
        ]));
        let (value, _) = lock.settle(&store, &failed, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(value["kept"], json!([]), "{value:#}");
        assert_eq!(
            crate::verdicts::lock_section(&crate::compare::keep(&lock, &failed).document).unwrap(),
            lock.section.clone().unwrap()
        );
    }

    /// The row of `cpu` on `program`, whose answer is `could-not-apply`, with the class `class`
    /// where it states one: both its views (`whole`, required, and `parity`) judged
    /// `could-not-apply`.
    fn could_not_apply(program: &str, class: Option<&str>) -> Value {
        let views = ["whole", "parity"]
            .iter()
            .map(|name| view(name, *name == "whole", "could-not-apply", json!({})))
            .collect();
        let mut row = compare_row(program, views, Value::Null, Value::Null);
        row["answer"] = json!({"end": "could-not-apply", "reason": "the adapter's words"});
        if let Some(class) = class {
            row["class"] = json!(class);
        }
        row
    }

    /// A compare row whose `could-not-apply` answer states a class records it as `class`, right
    /// after its outcome; the section decodes to it, and a write then `--locked` finds it
    /// unchanged. A row whose answer states none has no `class` line.
    #[test]
    fn a_compare_row_records_the_answer_s_class() {
        let document = compare_document(vec![
            could_not_apply("p1", Some("backend-refused")),
            could_not_apply("p2", None),
        ]);
        let text = lock_text(&document).unwrap();
        assert!(
            text.contains(
                "program = \"p1\"\nview = \"whole\"\nrequired = true\n\
                 verdict = \"could-not-apply\"\noutcome = \"could-not-apply\"\n\
                 class = \"backend-refused\"\nrequest_sha256 = \"r-p1\"\n"
            ),
            "{text}"
        );
        assert_eq!(text.matches("\nclass = ").count(), 2, "{text}");
        let lock = decoded(&text, LockKind::Compare);
        assert_eq!(lock.rows[0].class.as_deref(), Some("backend-refused"));
        assert_eq!(lock.rows[1].class.as_deref(), Some("backend-refused"));
        assert!(lock.rows[2..].iter().all(|row| row.class.is_none()));
        let dir = scratch("compare-class");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let (value, _) = read().settle(&store, &document, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        let (value, _) = read().settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
    }

    /// A row without `class` states none: a lock written before the member, whose rows have no
    /// `class` line, is unchanged under `--locked` against a run whose answers state none.
    #[test]
    fn an_absent_class_is_none() {
        let document = compare_document(vec![could_not_apply("p1", None), answered("p2", "acc")]);
        let text = lock_text(&document).unwrap();
        assert!(!text.contains("class ="), "{text}");
        let lock = decoded(&text, LockKind::Compare);
        assert!(lock.rows.iter().all(|row| row.class.is_none()));
        let (value, _) = lock.settle(&Store::new("/nonexistent"), &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
    }

    /// A class that moved, every verdict and outcome staying, is a moved row under `--locked`:
    /// stale, named on the row with both sides' words (`none` where a side states none).
    #[test]
    fn a_moved_class_makes_the_compare_section_stale() {
        let store = Store::new("/nonexistent");
        let documents = [None, Some("backend-refused"), Some("adapter-refused")].map(|class| {
            compare_document(vec![could_not_apply("p1", class), answered("p2", "acc")])
        });
        for (recorded, now, line) in [
            (0, 1, "recorded none, now backend-refused"),
            (1, 2, "recorded backend-refused, now adapter-refused"),
            (2, 0, "recorded adapter-refused, now none"),
        ] {
            let lock = decoded(&lock_text(&documents[recorded]).unwrap(), LockKind::Compare);
            let (value, _) = lock.settle(&store, &documents[now], LOCKED);
            assert_eq!(value["status"], "stale", "{value:#}");
            let mut with_lock = documents[now].clone();
            with_lock["lock"] = value;
            assert_eq!(crate::cli::lock_status(&with_lock), crate::cli::EXIT_NO);
            assert_eq!(
                stale_lines(&with_lock)[0],
                format!("kink.lock: cpu p1 whole: could-not-apply: its class moved: {line}")
            );
        }
    }

    /// A run that gave no answer states no class, and decides none: the rows of its pair keep
    /// the `class` their recorded rows state, both where they are kept as recorded and where
    /// they are written anyway (a view whose definition has no end, beside a failed run), so the
    /// record is undecided, not stale.
    #[test]
    fn a_run_that_gave_no_answer_keeps_the_recorded_class() {
        let answer = json!({"end": "could-not-apply", "reason": "the adapter's words"});
        let mut p1 = no_end("p1", answer, Value::Null);
        p1["class"] = json!("backend-internal-error");
        let recorded = declared(compare_document(vec![
            p1,
            could_not_apply("p2", Some("backend-refused")),
        ]));
        let text = lock_text(&recorded).unwrap();
        assert_eq!(text.matches("\nclass = ").count(), 4, "{text}");
        let lock = decoded(&text, LockKind::Compare);
        let store = Store::new("/nonexistent");
        let failed = declared(compare_document(vec![
            no_end(
                "p1",
                Value::Null,
                json!({"kind": "unavailable", "detail": "no tool"}),
            ),
            compare_row(
                "p2",
                vec![],
                json!({"kind": "malformed", "detail": "not JSON"}),
                Value::Null,
            ),
        ]));
        let (value, _) = lock.settle(&store, &failed, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(value["kept"], json!([]), "{value:#}");
        assert_eq!(
            crate::verdicts::lock_section(&crate::compare::keep(&lock, &failed).document).unwrap(),
            lock.section.clone().unwrap()
        );
    }

    /// A crash on a program whose acceptance the definition states decides its acceptance views
    /// (projections D1): their rows are written and compared under `--locked` as any verdict,
    /// while the implementation's other views keep their recorded rows, and the pair is
    /// `failed` only where such a view exists.
    #[test]
    fn a_crash_decides_its_acceptance_rows_and_keeps_the_others() {
        let dir = scratch("compare-crash-accepts");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let document = |rows: Vec<Value>, views: &[&str]| {
            let mut document = compare_document(rows);
            document["implementations"][0]["views"] = json!(
                views
                    .iter()
                    .map(|name| json!({"name": name}))
                    .collect::<Vec<_>>()
            );
            document
        };
        let both = |program: &str| {
            compare_row(
                program,
                vec![
                    view("whole", true, "equal", json!({})),
                    view("accepts", true, "equal", json!({})),
                ],
                Value::Null,
                Value::Null,
            )
        };
        let crashed_accepts = view(
            "accepts",
            true,
            "different",
            json!({"difference": {"format": "kink-accepts/1", "definition": "accepts",
                                  "implementation": "crashed"}}),
        );
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let _ = read().settle(
            &store,
            &document(vec![both("p1"), both("p2")], &["whole", "accepts"]),
            WRITE,
        );
        let crash = document(
            vec![
                both("p1"),
                compare_row(
                    "p2",
                    vec![crashed_accepts.clone()],
                    json!({"kind": "exit", "detail": "status 3", "decided": false}),
                    Value::Null,
                ),
            ],
            &["whole", "accepts"],
        );
        let (value, _) = read().settle(&store, &crash, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            value["failed"],
            json!([{"implementation": "cpu", "program": "p2", "failure": "exit"}]),
            "{value:#}"
        );
        let (value, _) = read().settle(&store, &crash, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        // The whole view keeps its recorded verdict; the acceptance view is the crash's, and so
        // is its outcome: the run failed, by its exit.
        assert!(
            written.contains(
                "\"implementation\":\"crashed\"}'\noutcome = \"failed\"\nfailure = \"exit\"\n"
            ),
            "{written}"
        );
        assert!(
            written.contains(
                "program = \"p2\"\nview = \"whole\"\nrequired = true\nverdict = \"equal\"\n"
            ) && written.contains(
                "program = \"p2\"\nview = \"accepts\"\nrequired = true\nverdict = \
                 \"different\"\n"
            ),
            "{written}"
        );
        // An implementation compared on acceptance alone: the crash decides every view.
        let _ = fs::remove_file(&path);
        let only = |program: &str, accepts: Value, failure: Value| {
            compare_row(program, vec![accepts], failure, Value::Null)
        };
        let _ = read().settle(
            &store,
            &document(
                vec![
                    only("p1", view("accepts", true, "equal", json!({})), Value::Null),
                    only("p2", view("accepts", true, "equal", json!({})), Value::Null),
                ],
                &["accepts"],
            ),
            WRITE,
        );
        let crash = document(
            vec![
                only("p1", view("accepts", true, "equal", json!({})), Value::Null),
                only(
                    "p2",
                    crashed_accepts,
                    json!({"kind": "exit", "detail": "status 3", "decided": true}),
                ),
            ],
            &["accepts"],
        );
        let (value, _) = read().settle(&store, &crash, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["failed"], json!([]), "{value:#}");
    }

    /// FX1 (review lock-clock 8): a host-dependent metric's view never has a row, so a crash
    /// whose acceptance views judged it is decided where the implementation's other views are
    /// such views only: the pair is not `failed` (exit 3 for ever) for a view that has no row.
    #[test]
    fn a_host_dependent_metric_view_does_not_keep_a_crash_undecided() {
        let dir = scratch("compare-crash-host-metric");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let document = |rows: Vec<Value>| {
            let mut document = compare_document(rows);
            document["implementations"][0]["views"] =
                json!([{"name": "accepts"}, {"name": "wall", "projection": "wall"}]);
            document["projections"] = json!([
                {"name": "wall", "kind": "metric", "metric": "wall_ns", "direction": "lower",
                 "host_dependent": true},
            ]);
            document
        };
        let accepts = |program: &str| {
            compare_row(
                program,
                vec![view("accepts", true, "equal", json!({}))],
                Value::Null,
                Value::Null,
            )
        };
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let _ = read().settle(&store, &document(vec![accepts("p1"), accepts("p2")]), WRITE);
        let crash = document(vec![
            accepts("p1"),
            compare_row(
                "p2",
                vec![view(
                    "accepts",
                    true,
                    "different",
                    json!({"difference": {"format": "kink-accepts/1", "definition": "accepts",
                                          "implementation": "crashed"}}),
                )],
                json!({"kind": "exit", "detail": "status 3", "decided": true}),
                Value::Null,
            ),
        ]);
        let (value, _) = read().settle(&store, &crash, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["failed"], json!([]), "{value:#}");
    }

    /// FX1 (review lock-clock 7): a compare section's counts (`[[compare.view]]`, and likewise
    /// `[[compare.snapshot]]` and `[[compare.metric]]`) are a function of its rows, so a moved
    /// row moves no header key.
    #[test]
    fn a_compare_sections_counts_are_no_header_key() {
        let dir = scratch("compare-counts-header");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let _ = read().settle(
            &store,
            &compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]),
            WRITE,
        );
        let written = fs::read_to_string(&path).unwrap();
        assert!(written.contains("[[compare.view]]"), "{written}");
        let moved = compare_row(
            "p2",
            vec![
                view("whole", true, "equal", json!({})),
                view("parity", false, "equal", json!({})),
            ],
            Value::Null,
            Value::Null,
        );
        let (value, _) = read().settle(
            &store,
            &compare_document(vec![answered("p1", "acc"), moved]),
            LOCKED,
        );
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["header_changes"], json!([]), "{value:#}");
    }

    /// A view outside its projection's domain rests on no run (projections PJ-10): in a pair whose
    /// rows are kept, because the clock stopped the baseline or the implementation failed, its
    /// live `outside-domain` row is written, and every other view keeps its recorded row.
    #[test]
    fn a_view_outside_its_domain_is_written_live_in_a_kept_pair() {
        let dir = scratch("compare-outside-domain");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let document = |rows: Vec<Value>| {
            let mut document = compare_document(rows);
            document["implementations"][0]["views"] = json!([{"name": "whole"}, {"name": "p"}]);
            document
        };
        let both = |program: &str| {
            compare_row(
                program,
                vec![
                    view("whole", true, "equal", json!({})),
                    view("p", true, "equal", json!({})),
                ],
                Value::Null,
                Value::Null,
            )
        };
        let outside = view(
            "p",
            true,
            "not-compared",
            json!({"reason": "outside-domain", "status": 0}),
        );
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        for (what, kept) in [
            (
                "baseline stopped",
                compare_row(
                    "p2",
                    vec![
                        view(
                            "whole",
                            true,
                            "not-compared",
                            json!({"reason": "definition", "status": 3}),
                        ),
                        outside.clone(),
                    ],
                    Value::Null,
                    json!("baseline"),
                ),
            ),
            (
                "implementation failed",
                compare_row(
                    "p2",
                    vec![outside.clone()],
                    json!({"kind": "exit", "detail": "status 3"}),
                    Value::Null,
                ),
            ),
        ] {
            let _ = fs::remove_file(&path);
            let _ = read().settle(&store, &document(vec![both("p1"), both("p2")]), WRITE);
            let (value, _) = read().settle(&store, &document(vec![both("p1"), kept]), WRITE);
            assert_eq!(value["status"], "written", "{what}: {value:#}");
            let written = fs::read_to_string(&path).unwrap();
            assert!(
                written.contains(
                    "program = \"p2\"\nview = \"whole\"\nrequired = true\nverdict = \"equal\"\n"
                ) && written.contains(
                    "program = \"p2\"\nview = \"p\"\nrequired = true\nverdict = \
                     \"not-compared\"\nreason = \"outside-domain\"\n"
                ),
                "{what}: {written}"
            );
        }
    }

    /// A snapshot view's rows (projections PJ-20) are kept as any view's where its run gave no
    /// answer, and the `[[compare.snapshot]]` counts are those of the rows the section holds: a
    /// failed run moves neither. No row holds a snapshot's difference.
    #[test]
    fn a_snapshot_view_s_counts_are_those_of_the_kept_rows() {
        let dir = scratch("compare-snapshot-kept");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let document = |rows: Vec<Value>| {
            let mut document = compare_document(rows);
            document["implementations"][0]["views"] = json!([{"name": "msg", "projection": "msg"}]);
            document["projections"] =
                json!([{"name": "msg", "kind": "accepts", "relation": "snapshot"}]);
            document
        };
        let difference = json!({"format": "kink-snapshot/1", "snapshot": "bad token",
                                "observed": "bad tokens", "lines": ["-bad token", "+bad tokens"]});
        let answered = |program: &str, verdict: &str| {
            let extra = if verdict == "different" {
                json!({"difference": difference})
            } else {
                json!({})
            };
            compare_row(
                program,
                vec![view("msg", true, verdict, extra)],
                Value::Null,
                Value::Null,
            )
        };
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let (value, _) = read().settle(
            &store,
            &document(vec![answered("p1", "different"), answered("p2", "pending")]),
            WRITE,
        );
        assert_eq!(value["status"], "created", "{value:#}");
        let counts = "[[compare.snapshot]]\nprojection = \"msg\"\nimplementation = \"cpu\"\n\
                      equal = 0\ndifferent = 1\npending = 1\n";
        let written = fs::read_to_string(&path).unwrap();
        assert!(written.contains(counts), "{written}");
        assert!(!written.contains("bad token"), "{written}");
        assert!(!written.contains("kink-snapshot"), "{written}");
        // The implementation's run on p2 fails: its pending row and the counts stay as recorded.
        let failed = compare_row(
            "p2",
            vec![],
            json!({"kind": "exit", "detail": "status 3"}),
            Value::Null,
        );
        let (value, _) = read().settle(
            &store,
            &document(vec![answered("p1", "different"), failed]),
            WRITE,
        );
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        // A decided row moves its count.
        let (value, _) = read().settle(
            &store,
            &document(vec![answered("p1", "equal"), answered("p2", "pending")]),
            WRITE,
        );
        assert_eq!(value["status"], "written", "{value:#}");
        assert!(
            fs::read_to_string(&path)
                .unwrap()
                .contains("equal = 1\ndifferent = 0\npending = 1\n")
        );
    }

    /// A case's `provenance` on its program row (PJ-22) is in no lock section: the run,
    /// coverage, compare and query sections a document renders are the same with and without it,
    /// so stating, editing or removing it never makes `--locked` stale.
    #[test]
    fn a_case_provenance_is_in_no_lock_section() {
        let program = |provenance: bool| {
            let mut row = json!({"id": "p1", "class": "comparable", "cause": null});
            if provenance {
                row["provenance"] = crate::manifest::Provenance {
                    found_by: Some("cargo-fuzz".to_owned()),
                    reason: Some("a prefix read twice".to_owned()),
                }
                .value();
            }
            row
        };
        let query = json!({
            "schema": crate::query::QUERY_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "obligations": [],
        });
        for document in [
            run_document(&[("m1", "killed", Some("p1"))]),
            coverage_document(&[], &["r1"]),
            compare_document(vec![answered("p1", "acc")]),
            query,
        ] {
            let with = |provenance| {
                let mut document = document.clone();
                document["programs"] = json!([program(provenance)]);
                lock_section(&document).unwrap()
            };
            assert_eq!(with(false), with(true), "{document:#}");
        }
    }

    /// One entry of a test row's `projections`: `(name, status, killer, reason)`.
    type Entry<'a> = (&'a str, &'a str, Option<&'a str>, Option<&'a str>);

    /// A run document whose rows carry `projections` (`(id, status, killer, entries)`), of a
    /// flow that declares them.
    fn projected_document(rows: &[(&str, &str, Option<&str>, &[Entry<'_>])]) -> Value {
        let mut document = run_document(
            &rows
                .iter()
                .map(|(id, status, killer, _)| (*id, *status, *killer))
                .collect::<Vec<_>>(),
        );
        document["projections"] = json!([{"name": "p"}, {"name": "q"}]);
        for (row, (_, _, _, entries)) in document["mutations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .zip(rows)
        {
            row["projections"] = entries
                .iter()
                .map(|(name, status, killer, reason)| {
                    json!({"name": name, "status": status, "killer": killer, "reason": reason})
                })
                .collect();
        }
        document
    }

    /// PJ-11: a run row of a flow that declares projections records the mutation's status and
    /// killer under each listed projection, one line per projection, and the section counts the
    /// killed and the survivors under each after its rows; the lock reads each killer back per
    /// (mutation, projection), and a moved entry is stale and named on its own line.
    #[test]
    fn a_run_section_records_each_projections_killer_and_counts() {
        let document = projected_document(&[
            (
                "m1",
                "killed",
                Some("t1"),
                &[
                    ("p", "killed", Some("t2"), None),
                    ("q", "survived", None, None),
                ],
            ),
            (
                "m2",
                "survived",
                None,
                &[
                    ("p", "unknown", None, Some("work-budget")),
                    ("q", "survived", None, None),
                ],
            ),
        ]);
        let section = lock_section(&document).unwrap();
        assert!(
            section.contains(
                "id = \"m1\"\nstatus = \"killed\"\nkiller = \"t1\"\nprojections = [\n  \
                 { name = \"p\", status = \"killed\", killer = \"t2\" },\n  \
                 { name = \"q\", status = \"survived\" },\n]\n"
            ),
            "{section}"
        );
        assert!(
            section.ends_with(
                "[[run.projection]]\nname = \"p\"\nkilled = 1\nsurvivors = 1\n\n\
                 [[run.projection]]\nname = \"q\"\nkilled = 0\nsurvivors = 2\n"
            ),
            "{section}"
        );
        for line in PROJECTIONS_LEGEND.iter().chain(PROJECTION_COUNTS_LEGEND) {
            assert!(section.contains(&format!("# {line}\n")), "{section}");
        }
        let dir = scratch("run-projections");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &document, WRITE);
        assert!(ok && value["status"] == "created", "{value:#}");
        let lock = Lock::read(&path).unwrap();
        assert_eq!(
            lock.projection_killers(),
            BTreeMap::from([(
                "m1".to_owned(),
                BTreeMap::from([("p".to_owned(), "t2".to_owned())])
            )])
        );
        // The counts are no header key: a section the same run rewrites is unchanged.
        let (value, _) = lock.settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(value["header_changes"], json!([]), "{value:#}");
        let moved = projected_document(&[
            (
                "m1",
                "killed",
                Some("t1"),
                &[
                    ("p", "killed", Some("t3"), None),
                    ("q", "killed", Some("t1"), None),
                ],
            ),
            (
                "m2",
                "survived",
                None,
                &[
                    ("p", "unknown", None, Some("work-budget")),
                    ("q", "survived", None, None),
                ],
            ),
        ]);
        let (value, _) = lock.settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["header_changes"], json!([]), "{value:#}");
        let mut document = moved.clone();
        document["lock"] = value;
        assert_eq!(
            stale_lines(&document),
            [
                "kink.lock: m1: under p: killer t2 -> t3".to_owned(),
                "kink.lock: m1: under q: survived -> killed (killer t1)".to_owned(),
            ]
            .map(|line| line.replace("kink.lock", &path.display().to_string()))
        );
        // A row whose projections do not decode refuses the lock.
        let text = fs::read_to_string(&path).unwrap().replace(
            "{ name = \"q\", status = \"survived\" }",
            "{ status = \"survived\" }",
        );
        let error = Lock::decode(&path, text, LockKind::Run).unwrap_err();
        assert!(error.contains("has no string name"), "{error}");
    }

    /// An entry the run left `undecided` keeps the verdict the lock records for it, where it
    /// records one: the section written and its counts are the recorded ones, `--locked` is
    /// `undecided` (`failed` names the entry), and where nothing decided is recorded the entry
    /// is written `undecided` and compared as text, counting in neither column.
    #[test]
    fn an_undecided_projection_keeps_its_recorded_verdict() {
        let dir = scratch("run-projections-undecided");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let decided = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "killed", Some("t2"), None),
                ("q", "undecided", None, Some("projection-search")),
            ],
        )]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &decided, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        assert!(value.get("failed").is_none(), "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        assert!(
            written.contains("{ name = \"q\", status = \"undecided\" }"),
            "{written}"
        );
        assert!(
            written.contains("name = \"q\"\nkilled = 0\nsurvivors = 0\n"),
            "{written}"
        );
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &decided, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        let undecided = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "undecided", None, Some("projection-search")),
                ("q", "undecided", None, Some("projection-search")),
            ],
        )]);
        let (value, _) = Lock::read(&path)
            .unwrap()
            .settle(&store, &undecided, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            value["failed"],
            json!([{"mutation": "m1", "projection": "p", "reason": "projection-search"}]),
            "{value:#}"
        );
        assert_eq!(
            value["kept"],
            json!([{"mutation": "m1", "projection": "p",
                    "recorded": {"name": "p", "status": "killed", "killer": "t2"},
                    "now": {"name": "p", "status": "undecided", "killer": null}}]),
            "{value:#}"
        );
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &undecided, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        let mut document = undecided;
        document["lock"] = value;
        assert_eq!(
            crate::clock::clock_lines(&document),
            [
                format!(
                    "{}: m1 under p: kept killed (killer t2) unverified: this host gives undecided",
                    path.display()
                ),
                format!(
                    "{}: m1 under p: undecided (projection-search): the recorded verdict is \
                     kept, not confirmed",
                    path.display()
                ),
            ]
        );
    }

    /// An entry under a projection is kept by the clock's rule applied to it: a recorded kill by
    /// `t2` under `p` that this host gives `unknown` because the clock stopped `t2`'s run on the
    /// mutant is kept, unverified: `--locked` is `undecided` and names the stopped run under `p`,
    /// and the section written, its counts included, is the recorded one. The row's own entry,
    /// killed by its recorded killer, depends on no stopped run, and neither does `q`, whose
    /// domain does not hold `t2`.
    #[test]
    fn an_entry_under_a_projection_resting_on_a_stopped_run_is_kept() {
        let dir = scratch("run-projections-clock");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let decided = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "killed", Some("t2"), None),
                ("q", "survived", None, None),
            ],
        )]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &decided, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        let mut stopped = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "unknown", None, Some("timeout")),
                ("q", "survived", None, None),
            ],
        )]);
        stopped["mutations"][0]["executed"] = json!([
            {"program": "t1", "outcome": "distinguish", "projections": {"p": "agree", "q": "agree"}},
            {"program": "t2", "outcome": "timeout",
             "projections": {"p": "unknown", "q": "outside-domain"}},
        ]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            value["clock_stopped"],
            json!([{"program": "t2", "run": "mutant", "mutation": "m1", "projection": "p"}]),
            "{value:#}"
        );
        assert_eq!(
            value["kept"],
            json!([{"mutation": "m1", "projection": "p",
                    "recorded": {"name": "p", "status": "killed", "killer": "t2"},
                    "now": {"name": "p", "status": "unknown", "killer": null}}]),
            "{value:#}"
        );
        assert!(value.get("failed").is_none(), "{value:#}");
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        let mut document = stopped;
        document["lock"] = value;
        assert_eq!(
            crate::clock::clock_lines(&document)[0],
            format!(
                "{}: m1 under p: the clock (budget.time_ms) stopped the run of t2 on its mutant: \
                 its entry is not decided on this host",
                path.display()
            )
        );
    }

    /// Foldiboy round 2, R2-1: a program whose request the clock stopped past the run's first
    /// difference (`stopped_past`) is a stopped run for an entry under a projection that does not
    /// kill there: the recorded survival under `p`, which this host gives `unknown` because the
    /// request of `t2` the projection reads past `t2`'s first difference was stopped, is kept,
    /// unverified. The row's own entry, killed by `t2` at that difference, rests on no stopped
    /// run, and neither does `q`, which `t2` kills.
    #[test]
    fn an_entry_reading_a_request_the_clock_stopped_past_its_first_difference_is_kept() {
        let dir = scratch("run-projections-clock-past");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let decided = projected_document(&[(
            "m1",
            "killed",
            Some("t2"),
            &[
                ("p", "survived", None, None),
                ("q", "killed", Some("t2"), None),
            ],
        )]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &decided, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let mut stopped = projected_document(&[(
            "m1",
            "killed",
            Some("t2"),
            &[
                (
                    "p",
                    "unknown",
                    None,
                    Some("the exit-stop slot is `timeout`"),
                ),
                ("q", "killed", Some("t2"), None),
            ],
        )]);
        stopped["mutations"][0]["executed"] = json!([
            {"program": "t2", "outcome": "distinguish", "stopped_past": true,
             "projections": {"p": "unknown", "q": "killed"}},
        ]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            value["clock_stopped"],
            json!([{"program": "t2", "run": "mutant", "mutation": "m1", "projection": "p"}]),
            "{value:#}"
        );
        assert_eq!(
            value["kept"],
            json!([{"mutation": "m1", "projection": "p",
                    "recorded": {"name": "p", "status": "survived", "killer": null},
                    "now": {"name": "p", "status": "unknown", "killer": null}}]),
            "{value:#}"
        );
    }

    /// A run of a flow that declares projections whose rows judge none (`--verify`) neither
    /// confirms nor contradicts the recorded entries (FX1): a row its programs decide is given
    /// them, each decided one named in `failed`, so `--locked` is `undecided` (exit 3) where
    /// nothing else differs, never `unchanged`; a row no program decides (an `error` of
    /// `--verify`'s own) has its status under every recorded projection, as a search run gives
    /// it.
    #[test]
    fn a_verify_run_keeps_the_recorded_projections() {
        let dir = scratch("run-projections-verify");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let decided = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "killed", Some("t2"), None),
                ("q", "survived", None, None),
            ],
        )]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &decided, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let mut verified = run_document(&[("m1", "killed", Some("t1"))]);
        verified["mutations"][0]["executed"] = json!([{"program": "t1", "outcome": "distinguish"}]);
        verified["projections"] = decided["projections"].clone();
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &verified, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        assert_eq!(
            value["failed"],
            json!([
                {"mutation": "m1", "projection": "p",
                 "reason": crate::projected::VERIFY_JUDGES_NO_PROJECTION},
                {"mutation": "m1", "projection": "q",
                 "reason": crate::projected::VERIFY_JUDGES_NO_PROJECTION},
            ]),
            "{value:#}"
        );
        let mut document = verified.clone();
        document["lock"] = value;
        assert_eq!(
            crate::clock::clock_lines(&document)[0],
            format!(
                "{}: m1 under p: undecided (verify-judges-no-projection): the recorded verdict \
                 is kept, not confirmed",
                path.display()
            )
        );
        // `--verify`'s own `error` (a record that does not describe the live run): the row's
        // status under every projection, no recorded `killed` entry kept beside it.
        let mut mismatch = run_document(&[("m1", "error", None)]);
        mismatch["mutations"][0]["reason"] = json!("outcome-mismatch:t1");
        mismatch["projections"] = decided["projections"].clone();
        let kept = crate::clock::keep(&Lock::read(&path).unwrap(), &mismatch);
        assert_eq!(
            kept.document["mutations"][0]["projections"],
            json!([
                {"name": "p", "status": "error", "killer": null, "reason": "outcome-mismatch:t1"},
                {"name": "q", "status": "error", "killer": null, "reason": "outcome-mismatch:t1"},
            ])
        );
        assert_eq!(kept.failed, Vec::<Value>::new());
        // An `error` its programs gave (a slot's `error`, no kill), which the search judges per
        // projection: the recorded entries, unconfirmed, never the row's status (`stale`).
        let _ = fs::remove_file(&path);
        let errored = projected_document(&[(
            "m2",
            "error",
            None,
            &[("p", "unknown", None, None), ("q", "unknown", None, None)],
        )]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &errored, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let mut verified = run_document(&[("m2", "error", None)]);
        verified["mutations"][0]["executed"] = json!([{"program": "t1", "outcome": "error"}]);
        verified["projections"] = errored["projections"].clone();
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &verified, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            value["failed"].as_array().map(Vec::len),
            Some(2),
            "{value:#}"
        );
    }

    /// FX1 (review lock-clock 4): an `undecided` entry keeps only a recorded verdict a run
    /// decides (killed, survived, unknown, timeout); a recorded status no run of a row its
    /// programs decide can give (here `error`, a row-level status) is contradicted, so the entry
    /// is written `undecided` and is stale, never kept with exit 3 for ever.
    #[test]
    fn an_undecided_entry_keeps_no_status_a_run_does_not_decide() {
        let dir = scratch("run-projections-undecided-guard");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let recorded = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "error", None, Some("infrastructure")),
                ("q", "survived", None, None),
            ],
        )]);
        let _ = Lock::read(&path).unwrap().settle(&store, &recorded, WRITE);
        let undecided = projected_document(&[(
            "m1",
            "killed",
            Some("t1"),
            &[
                ("p", "undecided", None, Some("projection-search")),
                ("q", "undecided", None, Some("projection-search")),
            ],
        )]);
        let (value, _) = Lock::read(&path)
            .unwrap()
            .settle(&store, &undecided, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            value["failed"],
            json!([{"mutation": "m1", "projection": "q", "reason": "projection-search"}]),
            "{value:#}"
        );
    }

    /// FX1 (review lock-clock 5): a baseline the clock stopped matters to an entry under a
    /// projection only where its domain holds the program (`projection_domains`): `q`, whose
    /// domain holds `t1` alone, is decided on this host whatever `t9`'s baseline would have
    /// given, while `p`, which holds every program, keeps its recorded verdict.
    #[test]
    fn a_stopped_baseline_outside_a_domain_keeps_no_entry_under_it() {
        let dir = scratch("run-projections-domain-baseline");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let recorded = projected_document(&[(
            "m1",
            "survived",
            None,
            &[("p", "survived", None, None), ("q", "survived", None, None)],
        )]);
        let _ = Lock::read(&path).unwrap().settle(&store, &recorded, WRITE);
        let mut now = projected_document(&[(
            "m1",
            "survived",
            None,
            &[
                ("p", "unknown", None, Some("u")),
                ("q", "unknown", None, Some("u")),
            ],
        )]);
        now["programs"] = json!([
            {"id": "t1", "class": "comparable"},
            {"id": "t9", "class": "timeout"},
        ]);
        now["projection_domains"] = json!({"q": ["t1"]});
        let kept = crate::clock::keep(&Lock::read(&path).unwrap(), &now);
        let statuses = kept.document["mutations"][0]["projections"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| (entry["name"].clone(), entry["status"].clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            statuses,
            [
                (json!("p"), json!("survived")),
                (json!("q"), json!("unknown"))
            ]
        );
        assert!(
            kept.kept.iter().all(|entry| entry["projection"] != "q"),
            "{:#?}",
            kept.kept
        );
        // Without `projection_domains` every projection holds every program, as before.
        now.as_object_mut().unwrap().remove("projection_domains");
        let kept = crate::clock::keep(&Lock::read(&path).unwrap(), &now);
        assert_eq!(
            kept.document["mutations"][0]["projections"][1]["status"],
            "survived"
        );
    }

    /// Feedback R2: a program whose membership of a projection's behavioral domain the clock left
    /// undecided (`projection_domains_undecided` with `clock_stopped`) may be held by the
    /// projection, so the run the clock stopped counts as a stopped baseline of it: `q`'s
    /// recorded verdict is kept, and the lock names the run (`run: "domain"`). An undecided
    /// membership that rests on no stopped run is a fact of the corpus and keeps nothing.
    #[test]
    fn a_membership_the_clock_left_undecided_keeps_the_entry_under_it() {
        let dir = scratch("run-projections-domain-undecided");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let recorded = projected_document(&[(
            "m1",
            "survived",
            None,
            &[("p", "survived", None, None), ("q", "survived", None, None)],
        )]);
        let _ = Lock::read(&path).unwrap().settle(&store, &recorded, WRITE);
        let mut now = projected_document(&[(
            "m1",
            "survived",
            None,
            &[
                ("p", "survived", None, None),
                ("q", "unknown", None, Some("u")),
            ],
        )]);
        now["programs"] = json!([
            {"id": "t1", "class": "comparable"},
            {"id": "t9", "class": "comparable"},
        ]);
        now["projection_domains"] = json!({"q": ["t1"]});
        let undecided = |clock: Value| {
            json!({"q": [{"program": "t9", "detail": "whether `x` hits ...",
                          "clock_stopped": clock}]})
        };
        now["projection_domains_undecided"] = undecided(json!("search"));
        let kept = crate::clock::keep(&Lock::read(&path).unwrap(), &now);
        assert_eq!(
            kept.document["mutations"][0]["projections"][1]["status"], "survived",
            "{:#}",
            kept.document
        );
        assert_eq!(
            kept.stopped,
            [json!({"program": "t9", "run": "domain", "projection": "q"})]
        );
        now["projection_domains_undecided"] = undecided(Value::Null);
        let kept = crate::clock::keep(&Lock::read(&path).unwrap(), &now);
        assert_eq!(
            kept.document["mutations"][0]["projections"][1]["status"],
            "unknown"
        );
        assert!(kept.stopped.is_empty(), "{:#?}", kept.stopped);
    }

    /// FX1 (review lock-clock 6): a reordered `[run] projections` moves every row's entries
    /// and no entry's verdict: `stale`, with one line that says so.
    #[test]
    fn a_reordered_run_projections_is_named() {
        let dir = scratch("run-projections-reordered");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let entries: &[Entry<'_>] = &[
            ("p", "killed", Some("t2"), None),
            ("q", "survived", None, None),
        ];
        let recorded = projected_document(&[("m1", "killed", Some("t1"), entries)]);
        let _ = Lock::read(&path).unwrap().settle(&store, &recorded, WRITE);
        let reversed = entries.iter().rev().copied().collect::<Vec<_>>();
        let now = projected_document(&[("m1", "killed", Some("t1"), &reversed)]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &now, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let mut document = now;
        document["lock"] = value;
        assert_eq!(
            stale_lines(&document),
            [format!(
                "{}: the entries under each projection are in another order than `[run] \
                 projections` lists them (first at m1: recorded [p, q], now [q, p]); a run \
                 writes them in the listed order",
                path.display()
            )]
        );
    }

    /// The projections a document names are in no lock section (projections PJ-10): every
    /// section of a flow that declares projections renders the rows and header it renders
    /// without the member, so a flow without `[[projection]]` keeps its lock byte for byte and
    /// `VERDICTS_VERSION` stays. (Only a run row's own `projections` is rendered, PJ-11.)
    #[test]
    fn projections_are_in_no_lock_section() {
        let query = json!({
            "schema": crate::query::QUERY_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "obligations": [],
        });
        let projections = json!([
            {"name": "p", "kind": "end", "compare": ["k"]},
            {"name": "v", "kind": "end", "views": {"k": "KView"}, "observation": {"x": 1}},
        ]);
        for document in [
            run_document(&[("m1", "killed", Some("p1"))]),
            coverage_document(&[], &["r1"]),
            compare_document(vec![answered("p1", "acc")]),
            query,
        ] {
            let mut named = document.clone();
            named["projections"] = projections.clone();
            assert_eq!(
                lock_section(&named).unwrap(),
                lock_section(&document).unwrap(),
                "{document:#}"
            );
        }
    }

    /// A row of a run that gave no answer (the implementation failed, the clock cancelled it, or
    /// the clock stopped the definition's baseline) keeps its recorded verdicts: under `--locked`
    /// the section is `undecided` (exit 3), not stale, and a write leaves the file as it was.
    #[test]
    fn a_run_with_no_answer_keeps_its_compare_rows() {
        let dir = scratch("compare-no-answer");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let recorded = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let read = || Lock::read_kind(&path, LockKind::Compare).unwrap();
        let _ = read().settle(&store, &recorded, WRITE);
        let text = fs::read_to_string(&path).unwrap();
        let timeout = json!({"kind": "timeout", "detail": "cancelled"});
        let exit = json!({"kind": "exit", "detail": "status 3"});
        let cancelled = compare_document(vec![
            compare_row("p1", vec![], timeout, json!("implementation")),
            answered("p2", "acc"),
        ]);
        let crashed = compare_document(vec![
            answered("p1", "acc"),
            compare_row("p2", vec![], exit, Value::Null),
        ]);
        let mut baseline = compare_document(vec![
            compare_row(
                "p1",
                vec![
                    view(
                        "whole",
                        true,
                        "not-compared",
                        json!({"reason": "definition"}),
                    ),
                    view(
                        "parity",
                        false,
                        "not-compared",
                        json!({"reason": "definition"}),
                    ),
                ],
                Value::Null,
                json!("baseline"),
            ),
            answered("p2", "acc"),
        ]);
        baseline["programs"][0]["class"] = json!("timeout");
        for (document, stopped, failed, kept) in [
            (
                &cancelled,
                json!([{"implementation": "cpu", "program": "p1", "run": "implementation"}]),
                json!([]),
                0,
            ),
            (
                &crashed,
                json!([]),
                json!([{"implementation": "cpu", "program": "p2", "failure": "exit"}]),
                0,
            ),
            (
                &baseline,
                json!([{"program": "p1", "run": "baseline"}]),
                json!([]),
                2,
            ),
        ] {
            let (value, _) = read().settle(&store, document, LOCKED);
            assert_eq!(value["status"], "undecided", "{value:#}");
            assert_eq!(value["clock_stopped"], stopped, "{value:#}");
            assert_eq!(value["failed"], failed, "{value:#}");
            assert_eq!(
                value["kept"].as_array().map(Vec::len),
                Some(kept),
                "{value:#}"
            );
            let mut with_lock = document.clone();
            with_lock["lock"] = value;
            assert_eq!(
                crate::cli::lock_status(&with_lock),
                crate::cli::EXIT_UNANSWERED
            );
            assert!(!crate::clock::clock_lines(&with_lock).is_empty());
            let (value, _) = read().settle(&store, document, WRITE);
            assert_eq!(value["status"], "unchanged", "{value:#}");
            assert_eq!(fs::read_to_string(&path).unwrap(), text);
        }
        let mut with_lock = baseline.clone();
        with_lock["lock"] = read().settle(&store, &baseline, LOCKED).0;
        with_lock["lock"]["path"] = json!(LOCK_FILE);
        assert_eq!(
            crate::clock::clock_lines(&with_lock),
            [
                "kink.lock: the clock (budget.time_ms) stopped the baseline run of p1: its \
                 compare rows are not decided on this host",
                "kink.lock: cpu p1 whole: kept equal unverified: this host gives not-compared \
                 (definition)",
                "kink.lock: cpu p1 parity: kept different unverified: this host gives \
                 not-compared (definition)",
            ]
        );
        // A row the lock does not record is written from the run, but a run with no answer
        // writes none.
        fs::remove_file(&path).unwrap();
        let _ = read().settle(&store, &cancelled, WRITE);
        let only_p2 = decoded(&fs::read_to_string(&path).unwrap(), LockKind::Compare);
        assert_eq!(
            only_p2
                .rows
                .iter()
                .map(|row| row.id.clone())
                .collect::<Vec<_>>(),
            [
                compare_row_id("cpu", "p2", "whole"),
                compare_row_id("cpu", "p2", "parity")
            ]
        );
    }

    /// `compare` writes its section after the other two, keeping their text byte for byte, a
    /// hand comment included; and a write of another section keeps the compare section's.
    #[test]
    fn the_compare_section_keeps_the_other_sections_byte_for_byte() {
        let dir = scratch("compare-own-section");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let run = run_document(&[("m", "killed", Some("t1"))]);
        let coverage = coverage_document(&[("rule:a", "text")], &["rule:b"]);
        let _ = Lock::read_kind(&path, LockKind::Run)
            .unwrap()
            .settle(&store, &run, WRITE);
        let _ = Lock::read_kind(&path, LockKind::Coverage)
            .unwrap()
            .settle(&store, &coverage, WRITE);
        let both = fs::read_to_string(&path)
            .unwrap()
            .replace("[run.spec]\n", "[run.spec]\n# kept by hand\n");
        fs::write(&path, &both).unwrap();
        let compare = compare_document(vec![answered("p1", "acc"), answered("p2", "acc")]);
        let (value, _) = Lock::read_kind(&path, LockKind::Compare)
            .unwrap()
            .settle(&store, &compare, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let all = fs::read_to_string(&path).unwrap();
        assert_eq!(all, format!("{both}\n{}", compare_section_text()));
        // `run` and `coverage` find their sections as they were, and `run` rewrites its own
        // keeping the compare section.
        let (value, _) = Lock::read_kind(&path, LockKind::Coverage)
            .unwrap()
            .settle(&store, &coverage, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        let moved = run_document(&[("m", "survived", None)]);
        let _ = Lock::read_kind(&path, LockKind::Run)
            .unwrap()
            .settle(&store, &moved, WRITE);
        let rewritten = fs::read_to_string(&path).unwrap();
        assert!(
            rewritten.ends_with(&format!("\n{}", compare_section_text())),
            "{rewritten}"
        );
        let (value, _) = Lock::read_kind(&path, LockKind::Compare)
            .unwrap()
            .settle(&store, &compare, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
    }

    /// A record is its header and one section per command that wrote it: a command's rendering
    /// is the record holding its section alone, which starts at its `[run]` or `[coverage]`
    /// line; the record's header holds the comment and `schema` only, and every value a verdict
    /// depends on (version, profile) is in the section.
    #[test]
    fn a_record_is_its_header_and_one_section_per_command() {
        let run = lock_text(&run_document(&[("a", "killed", Some("t1"))])).unwrap();
        let header = record_header(None);
        assert!(run.starts_with(&format!("{header}\n[run]\n# ")), "{run}");
        assert!(!header.contains("version"), "{header}");
        assert!(
            run.contains("\nprofile = \"no-z3\"\n\n[run.spec]\noutcome = \"admitted\"\n"),
            "{run}"
        );
        assert!(
            run.ends_with("[[run.mutation]]\nid = \"a\"\nstatus = \"killed\"\nkiller = \"t1\"\n"),
            "{run}"
        );
        let (head_text, found) = split(&run);
        assert_eq!(head_text, format!("{header}\n"));
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].0, found[0].1), (LockKind::Run, 7));
        let lock = decoded(&run, LockKind::Run);
        assert_eq!(lock.section.as_deref(), Some(&run[header.len() + 1..]));
        assert_eq!(
            lock.killers(),
            BTreeMap::from([("a".to_owned(), "t1".to_owned())])
        );
        assert!(!lock.header.contains_key("version"), "{:?}", lock.header);
        // The other command finds no section of its own: it records nothing, and is no error.
        let coverage = decoded(&run, LockKind::Coverage);
        assert_eq!(
            (coverage.section.as_deref(), coverage.rows.len()),
            (None, 0)
        );
        assert!(!coverage.records());
    }

    /// The record of a flow that names its definition states it in its header, and a command
    /// whose flow is for another definition (or for none) is refused before it compares or writes,
    /// the file left as it was. A record that names none (a K flow's, or one written before
    /// version 28) is read; `--locked` finds its header stale, and a write adds the name.
    #[test]
    fn a_record_names_its_definition_and_refuses_another() {
        let dir = scratch("definition");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let run = run_document(&[("m", "killed", Some("t1"))]);
        let read = |definition: Option<&str>| Lock::read_for(&path, LockKind::Run, definition);
        let (value, _) = read(Some("plus:main")).unwrap().settle(&store, &run, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();
        let header = record_header(Some("plus:main"));
        assert!(
            header.ends_with("schema = \"kink-flow-verdicts\"\ndefinition = \"plus:main\"\n"),
            "{header}"
        );
        assert_eq!(
            written,
            format!("{header}\n{}", lock_section(&run).unwrap())
        );
        let (value, _) = read(Some("plus:main"))
            .unwrap()
            .settle(&store, &run, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");

        // Another definition's flow, and a flow that names none, are refused; nothing is written.
        for other in [Some("refined:main"), Some("plus:other"), None] {
            let detail = read(other).unwrap_err();
            assert!(
                detail.contains("it is the record of the definition `plus:main`")
                    && detail.contains(other.unwrap_or("names no definition")),
                "{detail}"
            );
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        // So is a write whose file came to name another definition after it was read.
        let lock = read(Some("plus:main")).unwrap();
        let theirs = written.replace("plus:main", "refined:main");
        fs::write(&path, &theirs).unwrap();
        let moved = run_document(&[("m", "survived", None)]);
        let (value, ok) = lock.settle(&store, &moved, WRITE);
        assert!(!ok);
        assert_eq!(value["reason"], "write-failed", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), theirs);

        // A record that names no definition: stale in its header under `--locked`, rewritten
        // with the name otherwise, its rows kept.
        let unnamed = lock_text(&run).unwrap();
        assert!(!unnamed.contains("definition ="), "{unnamed}");
        fs::write(&path, &unnamed).unwrap();
        let (value, _) = read(Some("plus:main"))
            .unwrap()
            .settle(&store, &run, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["header"], true, "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        let (value, _) = read(Some("plus:main")).unwrap().settle(&store, &run, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
        // A definition that is not a string does not decode.
        fs::write(
            &path,
            unnamed.replace("\n\n[run]", "\ndefinition = 1\n\n[run]"),
        )
        .unwrap();
        assert!(
            read(None)
                .unwrap_err()
                .contains("its definition is not a string")
        );
    }

    /// Each command rewrites only its own section and keeps the other's text byte for byte
    /// (trailing blank lines aside), in the record's order `[run]`, `[coverage]`; `--locked`
    /// compares only the command's own section, so a stale `[run]` leaves `coverage --locked`
    /// unchanged, and the reverse.
    #[test]
    fn each_command_keeps_and_checks_only_its_own_section() {
        let dir = scratch("own-section");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let coverage = coverage_document(&[("rule:a", "text")], &["rule:b"]);
        let read = |kind| Lock::read_kind(&path, kind).unwrap();
        let (value, ok) = read(LockKind::Coverage).settle(&store, &coverage, WRITE);
        assert!(ok);
        assert_eq!(value["status"], "created", "{value:#}");
        let only_coverage = fs::read_to_string(&path).unwrap();
        assert_eq!(only_coverage, lock_text(&coverage).unwrap());

        let run = run_document(&[("m", "killed", Some("t1"))]);
        let (value, _) = read(LockKind::Run).settle(&store, &run, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let both = fs::read_to_string(&path).unwrap();
        let run_section = lock_section(&run).unwrap();
        let coverage_section = lock_section(&coverage).unwrap();
        assert_eq!(
            both,
            format!("{}\n{run_section}\n{coverage_section}", record_header(None))
        );

        // A stale `[run]`: `coverage --locked` is unchanged, `run --locked` is stale.
        let moved = run_document(&[("m", "survived", None)]);
        let (value, _) = read(LockKind::Coverage).settle(&store, &coverage, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        let (value, _) = read(LockKind::Run).settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["header"], false, "{value:#}");
        assert_eq!(
            value["difference"]["line"],
            u64::try_from(
                both.lines()
                    .position(|l| l == "status = \"killed\"")
                    .unwrap()
                    + 1
            )
            .unwrap()
        );

        // `run` rewrites its section; the coverage section's bytes are as they were, a hand
        // comment in it included, and its trailing blank lines are the record's.
        let commented =
            both.replace("[coverage.rules]\n", "[coverage.rules]\n# kept by hand\n") + "\n\n";
        fs::write(&path, &commented).unwrap();
        let (value, _) = read(LockKind::Run).settle(&store, &moved, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        let rewritten = fs::read_to_string(&path).unwrap();
        let kept = trimmed(sections(&commented)[1].2);
        assert!(kept.contains("# kept by hand\n"));
        assert_eq!(
            rewritten,
            format!(
                "{}\n{}\n{kept}",
                record_header(None),
                lock_section(&moved).unwrap()
            )
        );
        // `coverage --locked` now finds its own hand comment, and nothing of `[run]`.
        let (value, _) = read(LockKind::Coverage).settle(&store, &coverage, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["changes"], json!([]), "{value:#}");
        let (value, _) = read(LockKind::Run).settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        // Writing what the file holds writes nothing.
        let (value, _) = read(LockKind::Run).settle(&store, &moved, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), rewritten);
    }

    /// Two commands writing their sections at once never lose one: each write reads the file
    /// again under the directory's lock and keeps the other section the file then holds.
    #[test]
    fn concurrent_writes_of_the_two_sections_lose_neither() {
        let dir = scratch("concurrent");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let runs = (0..24)
            .map(|n| run_document(&[("m", "killed", Some(&*format!("t{n}")))]))
            .collect::<Vec<_>>();
        let coverages = (0..24)
            .map(|n| coverage_document(&[], &[&*format!("rule:{n}")]))
            .collect::<Vec<_>>();
        std::thread::scope(|scope| {
            for (kind, documents) in [(LockKind::Run, &runs), (LockKind::Coverage, &coverages)] {
                let (path, store) = (&path, &store);
                scope.spawn(move || {
                    for document in documents {
                        let lock = Lock::read_kind(path, kind).unwrap();
                        let (value, ok) = lock.settle(store, document, WRITE);
                        assert!(ok, "{value:#}");
                    }
                });
            }
        });
        let last = fs::read_to_string(&path).unwrap();
        assert_eq!(
            last,
            format!(
                "{}\n{}\n{}",
                record_header(None),
                lock_section(runs.last().unwrap()).unwrap(),
                lock_section(coverages.last().unwrap()).unwrap()
            )
        );
    }

    /// A section whose rows are the rendering's in another order differs from it with kind
    /// `order`, at its first reordered row's `id` line in the file, a comment before it
    /// included; one that differs only in its text with kind `text`, at the first line that
    /// differs; an equal or absent section has no difference.
    #[test]
    fn the_first_difference_names_a_reordering_or_a_line() {
        let ab = run_document(&[("a", "survived", None), ("b", "survived", None)]);
        let rendered = lock_section(&ab).unwrap();
        let text = lock_text(&ab).unwrap();
        let ba = text
            .replace("id = \"a\"", "id = \"x\"")
            .replace("id = \"b\"", "id = \"a\"")
            .replace("id = \"x\"", "id = \"b\"");
        let line = |text: &str, wanted: &str| {
            u64::try_from(text.split('\n').position(|l| l == wanted).unwrap() + 1).unwrap()
        };
        assert_eq!(
            decoded(&ba, LockKind::Run).difference(&rendered),
            json!({"kind": "order", "line": line(&ba, "id = \"b\""), "recorded": "id = \"b\"",
                   "now": "id = \"a\""})
        );
        let commented = text.replace("[run.spec]\n", "[run.spec]\n# kept by hand\n");
        assert_eq!(
            decoded(&commented, LockKind::Run).difference(&rendered),
            json!({"kind": "text", "line": line(&commented, "# kept by hand"),
                   "recorded": "# kept by hand", "now": "outcome = \"admitted\""})
        );
        // A hand comment before reordered rows: the order is what a run changes.
        let commented_ba = ba.replace("[run.spec]\n", "[run.spec]\n# kept by hand\n");
        assert_eq!(
            decoded(&commented_ba, LockKind::Run).difference(&rendered)["kind"],
            "order"
        );
        assert_eq!(
            decoded(&text, LockKind::Run).difference(&rendered),
            Value::Null
        );
        assert_eq!(Lock::default().difference(&rendered), Value::Null);
    }

    /// The header keys of a section are named relative to it, in its line order, and no comment,
    /// row, continuation line or family names one.
    #[test]
    fn a_sections_header_keys_are_its_own() {
        let coverage =
            lock_section(&coverage_document(&[("rule:a", "text")], &["rule:b"])).unwrap();
        assert_eq!(
            header_key_order(&coverage, "coverage"),
            [
                "profile",
                "spec.outcome",
                "settings.depth",
                "settings.mcdc",
                "rules.open",
                "rules.waived",
                "requirements.open",
                "requirements.waived",
                "syntax.open",
                "syntax.waived",
                "flips.run",
            ]
        );
        let lock = decoded(
            &format!("{}\n{coverage}", record_header(None)),
            LockKind::Coverage,
        );
        assert_eq!(
            lock.header.keys().collect::<Vec<_>>(),
            ["profile", "settings.depth", "settings.mcdc", "spec.outcome",]
        );
        assert_eq!(lock.waived["rules"], ["rule:a"]);
        assert_eq!(lock.open["rules"], ["rule:b"]);
        assert_eq!(lock.standings["rule:a"], "text");
        assert!(!head(LockKind::Coverage, &coverage).contains("rule:"));
    }

    /// `stale_lines` names the first difference only when neither the header nor a row's verdict
    /// explains the stale lock.
    #[test]
    fn a_stale_lock_with_no_change_names_its_first_difference() {
        let document = |header: bool, changes: Value| {
            json!({
                "mutations": [],
                "lock": {
                    "path": "kink.lock",
                    "status": "stale",
                    "header": header,
                    "changes": changes,
                    "difference": {"kind": "order", "line": 9, "recorded": "id = \"b\"", "now": "id = \"a\""},
                },
            })
        };
        assert_eq!(
            stale_lines(&document(false, json!([]))),
            [
                "kink.lock: its rows are in another order than the mutation list's (first at \
                 line 9: recorded `id = \"b\"`, now `id = \"a\"`); a run writes them in the list's \
                 order"
            ]
        );
        let changed = json!([{"mutation": "a", "recorded": null, "now": {"status": "survived"}}]);
        assert_eq!(
            stale_lines(&document(false, changed)),
            ["kink.lock: a: added, survived"]
        );
        assert_eq!(
            stale_lines(&document(true, json!([]))),
            [
                "kink.lock: the [run] section's header differs (the file has no [run] section, \
                 or the record's header, or a comment or spacing before its first mutation, \
                 differs)"
            ]
        );
    }

    /// A section recorded on another Z3 build differs from the rendering in its header's values
    /// only: `header_changes` names each key whose value differs, in the section's line order,
    /// and `stale_lines` names each with why it matters; a key only one side has is null on the
    /// other.
    #[test]
    fn a_lock_of_another_z3_build_names_the_build_lines() {
        let document = |build: Value| {
            let mut document = run_document(&[("a", "survived", None)]);
            document["profile"] = json!("z3");
            document["z3"] = build;
            document
        };
        let now = document(json!({"version": "5.3.3.0", "library_sha256": "bbbb"}));
        let section = lock_section(&now).unwrap();
        let recorded = |build: Value| decoded(&lock_text(&document(build)).unwrap(), LockKind::Run);
        let other = recorded(json!({"version": "5.3.3.0", "library_sha256": "aaaa"}));
        let changes = other.header_changes(&section);
        assert_eq!(
            changes,
            [json!({"key": "z3_library_sha256", "recorded": "aaaa", "now": "bbbb"})]
        );
        // A build that could not name its library has no digest line.
        assert_eq!(
            recorded(json!({"version": "5.3.3.0"})).header_changes(&section),
            [json!({"key": "z3_library_sha256", "recorded": null, "now": "bbbb"})]
        );
        let mut portable = run_document(&[("a", "survived", None)]);
        portable["profile"] = json!("no-z3");
        assert_eq!(
            other.header_changes(&lock_section(&portable).unwrap()),
            [
                json!({"key": "profile", "recorded": "z3", "now": "no-z3"}),
                json!({"key": "z3_library_sha256", "recorded": "aaaa", "now": null}),
                json!({"key": "z3_version", "recorded": "5.3.3.0", "now": null}),
            ]
        );
        assert_eq!(
            other.header_changes(other.section.as_deref().unwrap()),
            [] as [Value; 0]
        );
        assert_eq!(Lock::default().header_changes(&section), [] as [Value; 0]);
        let mut stale = now.clone();
        stale["lock"] = json!({
            "path": "kink.lock",
            "status": "stale",
            "header": true,
            "header_changes": changes,
            "changes": [],
            "difference": {"kind": "text", "line": 9, "recorded": "z3_library_sha256 = \"aaaa\"", "now": "z3_library_sha256 = \"bbbb\""},
        });
        assert_eq!(
            stale_lines(&stale),
            [
                "kink.lock: [run] z3_library_sha256 differs: recorded \"aaaa\", now \"bbbb\" \
                 (another Z3 build)"
            ]
        );
    }

    /// A coverage section gives each waived item once, in its family's `waived` with its
    /// standing: a standing that moves makes a `--locked` run stale, with no header change, the
    /// lock's state naming the item (`waiver_changes`) and the line (`difference`), and
    /// `stale_lines` the move. A waiver removed is named once, by its obligation's change.
    #[test]
    fn a_moved_standing_makes_the_lock_stale_and_names_its_line() {
        let recorded = coverage_document(&[("rule:a", "text"), ("rule:b", "text")], &[]);
        let recorded_text = lock_text(&recorded).unwrap();
        let entry =
            |id: &str, standing: &str| format!("  {{ id = \"{id}\", standing = \"{standing}\" }},");
        assert!(
            recorded_text.contains(&format!(
                "\n[coverage.rules]\nopen = [\n]\nwaived = [\n{}\n{}\n]\n",
                entry("rule:a", "text"),
                entry("rule:b", "text")
            )),
            "{recorded_text}"
        );
        assert!(!recorded_text.contains("arguments"), "{recorded_text}");
        let lock = decoded(&recorded_text, LockKind::Coverage);
        let store = Store::new("/nonexistent");
        let (same, _) = lock.settle(&store, &recorded, LOCKED);
        assert_eq!(same["status"], "unchanged", "{same:#}");
        assert_eq!(same["waiver_changes"], json!([]));

        let moved = coverage_document(&[("rule:a", "text"), ("rule:b", "unchecked")], &[]);
        let (stale, _) = lock.settle(&store, &moved, LOCKED);
        assert_eq!(
            (&stale["status"], &stale["header"], &stale["header_changes"]),
            (&json!("stale"), &json!(false), &json!([])),
            "{stale:#}"
        );
        assert_eq!(
            stale["waiver_changes"],
            json!([{"obligation": "rule:b", "recorded": "text", "now": "unchecked"}])
        );
        let line = recorded_text
            .split('\n')
            .position(|line| line == entry("rule:b", "text"))
            .unwrap()
            + 1;
        assert_eq!(
            stale["difference"],
            json!({"kind": "text", "line": line, "recorded": entry("rule:b", "text"),
                   "now": entry("rule:b", "unchecked")})
        );
        let mut with_lock = moved.clone();
        with_lock["lock"] = stale;
        assert_eq!(
            stale_lines(&with_lock),
            ["kink.lock: rule:b: standing text -> unchecked"]
        );

        let reopened = coverage_document(&[("rule:a", "text")], &["rule:b"]);
        let (stale, _) = lock.settle(&store, &reopened, LOCKED);
        let mut with_lock = reopened.clone();
        with_lock["lock"] = stale;
        assert_eq!(
            stale_lines(&with_lock),
            ["kink.lock: rules: rule:b is open (was waived)"]
        );

        // A standing removed by hand, the item still waived: the standing's change names it.
        let edited = recorded_text.replace(&entry("rule:b", "text"), "  { id = \"rule:b\" },");
        let lock = decoded(&edited, LockKind::Coverage);
        let (stale, _) = lock.settle(&store, &recorded, LOCKED);
        let mut with_lock = recorded.clone();
        with_lock["lock"] = stale;
        assert_eq!(
            stale_lines(&with_lock),
            ["kink.lock: rule:b: standing none -> text"]
        );
    }

    /// A lock states no `version`: one that names it in the command's section, or at its top, is
    /// refused for every command, as is one whose top level names a `document` (one command's
    /// rendering as the whole file, rows `[[mutation]]` or `[[flip]]`), whatever else it holds.
    /// A section that names no `version` reads.
    #[test]
    fn a_lock_that_names_a_version_or_a_document_is_refused() {
        let versioned = format!(
            "{LOCK_FILE}: it names `version`, which a lock no longer states (delete the line); \
             {REFUSED_NEXT}"
        );
        let refusal = |text: &str, kind: LockKind| {
            Lock::decode(Path::new(LOCK_FILE), text.to_owned(), kind).unwrap_err()
        };
        // In the command's section.
        let current = lock_text(&coverage_document(&[("rule:a", "text")], &[])).unwrap();
        assert!(!current.contains("\nversion = "), "{current}");
        let in_section = current.replacen("\nprofile = ", "\nversion = 29\nprofile = ", 1);
        assert_ne!(
            in_section, current,
            "the rendering has a `profile` line to put it before"
        );
        assert_eq!(refusal(&in_section, LockKind::Coverage), versioned);
        assert_eq!(
            decoded(&current, LockKind::Coverage).header.get("version"),
            None
        );
        // Another command's section is not this command's: the run reads no section of its own.
        assert!(!decoded(&in_section, LockKind::Run).records());
        // At the top of the file, before every section.
        let at_top = current.replacen(
            "schema = \"kink-flow-verdicts\"\n",
            "schema = \"kink-flow-verdicts\"\nversion = 30\n",
            1,
        );
        assert_ne!(at_top, current);
        for kind in SECTIONS {
            assert_eq!(refusal(&at_top, kind), versioned, "{kind:?}");
        }
        // A lock of one command's rendering as the whole file, which named its version.
        let whole = "schema = \"kink-flow-verdicts\"\nversion = 23\ndocument = \"coverage\"\n\n\
                     [spec]\noutcome = \"admitted\"\n\n[rules]\nopen = [\n]\nargued = [\n  \
                     \"rule:a\",\n]\n\n[arguments]\n\"rule:a\" = \"text\"\n\n[[flip]]\nid = \
                     \"flip--a+b--Y\"\nstatus = \"distinguished\"\nkiller = \"t1\"\n";
        for kind in SECTIONS {
            assert_eq!(refusal(whole, kind), versioned, "{kind:?}");
        }
        // Without its version line it is still that layout, and refused.
        let unversioned = whole.replace("version = 23\n", "");
        for kind in SECTIONS {
            assert_eq!(
                refusal(&unversioned, kind),
                format!(
                    "{LOCK_FILE}: it names a `document` at its top, a layout kink no longer \
                     reads; {REFUSED_NEXT}"
                ),
                "{kind:?}"
            );
        }
    }

    /// A coverage section written before waivers lists each family's waived obligations as
    /// `argued`, entries `{ id, standing }`: read as `waived`, so `--locked` names what a rewrite
    /// changes, and an entry that is a bare id is no list of waived obligations.
    #[test]
    fn a_coverage_section_that_lists_argued_obligations_reads_them_as_waived() {
        let current = lock_text(&coverage_document(&[("rule:a", "text")], &["rule:b"])).unwrap();
        assert!(current.contains("\nwaived = [\n"), "{current}");
        let argued = current.replacen("\nwaived = [\n", "\nargued = [\n", 1);
        let (now, then) = (
            decoded(&current, LockKind::Coverage),
            decoded(&argued, LockKind::Coverage),
        );
        assert_eq!(then.waived["rules"], ["rule:a"]);
        assert_eq!(then.waived, now.waived);
        assert_eq!(then.open["rules"], ["rule:b"]);
        assert_eq!(
            then.standings,
            BTreeMap::from([("rule:a".to_owned(), "text".to_owned())])
        );
        let bare = argued.replacen("{ id = \"rule:a\", standing = \"text\" }", "\"rule:a\"", 1);
        assert_ne!(bare, argued);
        let bare = decoded(&bare, LockKind::Coverage);
        assert!(!bare.waived.contains_key("rules"), "{:?}", bare.waived);
        assert!(bare.standings.is_empty(), "{:?}", bare.standings);
    }

    /// A row of [`sets_document`]: `(id, status, killer, killed_by)`.
    type SetsRow<'a> = (&'a str, &'a str, Option<&'a str>, Option<&'a [&'a str]>);

    /// A run document judging `rows` (`(id, status, killer, killed_by)`), admitted: a full run's
    /// where a row's `killed_by` is given (corpus order, as the search lists it), a first-kill
    /// run's where none is.
    fn sets_document(rows: &[SetsRow<'_>]) -> Value {
        let mut document = run_document(
            &rows
                .iter()
                .map(|(id, status, killer, _)| (*id, *status, *killer))
                .collect::<Vec<_>>(),
        );
        for (row, (_, _, _, set)) in document["mutations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .zip(rows)
        {
            row["killed_by"] = json!(set);
        }
        document
    }

    /// A full run writes each killed row's `killed_by`, sorted and without a repeat, with its
    /// legend, and the killer stays the row's; the lock reads the set back, and the same run
    /// under `--locked` finds the section unchanged.
    #[test]
    fn a_full_run_writes_every_killer_sorted() {
        let dir = scratch("killed-by-full");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let full = sets_document(&[
            ("m1", "killed", Some("t2"), Some(&["t2", "t1", "t2"])),
            ("m2", "survived", None, Some(&[])),
        ]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &full, WRITE);
        assert!(ok && value["status"] == "created", "{value:#}");
        let text = fs::read_to_string(&path).unwrap();
        assert!(
            text.contains(
                "id = \"m1\"\nstatus = \"killed\"\nkiller = \"t2\"\nkilled_by = [\n  \"t1\",\n  \
                 \"t2\",\n]\n"
            ),
            "{text}"
        );
        for line in crate::verdicts::KILLED_BY_LEGEND {
            assert!(text.contains(&format!("# {line}\n")), "{text}");
        }
        assert_eq!(text.matches("killed_by").count(), 2 + 1, "{text}");
        let lock = Lock::read(&path).unwrap();
        assert_eq!(
            lock.killed_by(),
            BTreeMap::from([("m1".to_owned(), vec!["t1".to_owned(), "t2".to_owned()])])
        );
        assert_eq!(lock.killers()["m1"], "t2");
        let (value, _) = lock.settle(&store, &full, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
    }

    /// A first-kill run states no `killed_by`, and its write carries no set over from the file:
    /// the section is the first-kill rendering, the bytes a lock without the field had.
    #[test]
    fn a_first_kill_run_writes_no_killed_by() {
        let dir = scratch("killed-by-first-kill");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let full = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1", "t2"]))]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &full, WRITE);
        assert!(ok && value["status"] == "created", "{value:#}");
        let first = sets_document(&[("m1", "killed", Some("t1"), None)]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &first, WRITE);
        assert!(ok && value["status"] == "written", "{value:#}");
        let text = fs::read_to_string(&path).unwrap();
        assert!(!text.contains("killed_by"), "{text}");
        assert_eq!(text, lock_text(&first).unwrap());
        assert_eq!(text, crate::verdicts::verdicts(&first).unwrap());
        assert!(Lock::read(&path).unwrap().killed_by().is_empty());
    }

    /// Under `--locked` a full run compares each row's set: a set that differs is stale, and
    /// named on its row.
    #[test]
    fn a_locked_full_run_names_a_changed_set() {
        let dir = scratch("killed-by-changed");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let full = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1", "t2"]))]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &full, WRITE);
        assert!(ok, "{value:#}");
        let moved = sets_document(&[("m1", "killed", Some("t1"), Some(&["t3", "t1"]))]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &moved, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let mut document = moved.clone();
        document["lock"] = value;
        assert_eq!(
            stale_lines(&document),
            [format!(
                "{}: m1: killed_by [t1, t2] -> [t1, t3]",
                path.display()
            )]
        );
        // A full run over a lock a first-kill run wrote attests a set the lock lacks. The
        // `killed_by` legend comes with the first attested set, so the header's comments differ
        // too: the legend is written only where some row has a set, which keeps a lock that
        // attests none (an old one, or a first-kill run's) unchanged under `--locked`.
        let first = sets_document(&[("m1", "killed", Some("t1"), None)]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &first, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &full, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let mut document = full.clone();
        document["lock"] = value;
        assert_eq!(
            stale_lines(&document),
            [
                format!(
                    "{}: the [run] section's header differs (the file has no [run] section, or \
                     the record's header, or a comment or spacing before its first mutation, \
                     differs)",
                    path.display()
                ),
                format!("{}: m1: killed_by none -> [t1, t2]", path.display()),
            ]
        );
    }

    /// Under `--locked` a run that did not compare every program on a row does not compare its
    /// set, but its killer must be one of the recorded set: a killer outside it is stale, named.
    #[test]
    fn a_locked_first_kill_run_checks_its_killer_against_the_set() {
        let dir = scratch("killed-by-membership");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let full = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1", "t2"]))]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &full, WRITE);
        assert!(ok, "{value:#}");
        let lock = Lock::read(&path).unwrap();
        // The recorded killer, and another killer of the set (a stale `killer` line, but no set).
        let same = sets_document(&[("m1", "killed", Some("t1"), None)]);
        let (value, _) = lock.settle(&store, &same, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        let other = sets_document(&[("m1", "killed", Some("t2"), None)]);
        let (value, _) = lock.settle(&store, &other, LOCKED);
        let mut document = other.clone();
        document["lock"] = value;
        let lines = stale_lines(&document);
        assert!(
            lines.iter().all(|line| !line.contains("killed_by")),
            "{lines:?}"
        );
        let outside = sets_document(&[("m1", "killed", Some("t3"), None)]);
        let (value, _) = lock.settle(&store, &outside, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let mut document = outside.clone();
        document["lock"] = value;
        let lines = stale_lines(&document);
        assert!(
            lines.contains(&format!(
                "{}: m1: killed_by [t1, t2] -> none (the killer t3 is not one of the recorded \
                 set: the lock is stale)",
                path.display()
            )),
            "{lines:?}"
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), lock.text.unwrap());
    }

    /// A lock written before `killed_by` reads, each row's set not attested; a set that is not an
    /// array of strings, or that does not hold the row's killer, does not decode.
    #[test]
    fn a_lock_without_killed_by_reads_and_a_bad_set_is_refused() {
        let first = sets_document(&[
            ("m1", "killed", Some("t1"), None),
            ("m2", "survived", None, None),
        ]);
        let text = lock_text(&first).unwrap();
        let lock = decoded(&text, LockKind::Run);
        assert!(lock.killed_by().is_empty());
        assert_eq!(lock.rows[0].killed_by, None);
        assert_eq!(lock.killers()["m1"], "t1");
        let with = |set: &str| {
            text.replace(
                "killer = \"t1\"\n",
                &format!("killer = \"t1\"\nkilled_by = {set}\n"),
            )
        };
        let read = decoded(&with("[\"t2\", \"t1\", \"t1\"]"), LockKind::Run);
        assert_eq!(
            read.rows[0].killed_by,
            Some(vec!["t1".to_owned(), "t2".to_owned()])
        );
        for (set, why) in [
            (
                "[\"t2\"]",
                "the killer of \"m1\" is not one of its killed_by",
            ),
            ("[1]", "the killed_by of \"m1\" is not an array of strings"),
            (
                "\"t1\"",
                "the killed_by of \"m1\" is not an array of strings",
            ),
        ] {
            let error = Lock::decode(Path::new(LOCK_FILE), with(set), LockKind::Run).unwrap_err();
            assert!(error.contains(why), "{error}");
        }
    }

    /// A full row's set depends on every run on its mutant the clock stopped: the recorded set is
    /// kept where every program that distinguished here is in it and each of its others timed
    /// out here, and `--locked` is undecided; a set that a run that ended contradicts is not
    /// attested, and the row states none.
    #[test]
    fn a_set_a_stopped_run_could_change_keeps_the_recorded_one() {
        let dir = scratch("killed-by-clock");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let full = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1", "t3"]))]);
        let (value, ok) = Lock::read(&path).unwrap().settle(&store, &full, WRITE);
        assert!(ok, "{value:#}");
        let mut slow = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1"]))]);
        slow["mutations"][0]["executed"] = json!([
            {"program": "t1", "outcome": "distinguish"},
            {"program": "t2", "outcome": "agree"},
            {"program": "t3", "outcome": "timeout"},
        ]);
        let lock = Lock::read(&path).unwrap();
        let (value, _) = lock.settle(&store, &slow, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            value["clock_stopped"],
            json!([{"program": "t3", "run": "mutant", "mutation": "m1"}])
        );
        assert_eq!(
            value["kept"][0]["recorded"]["killed_by"],
            json!(["t1", "t3"])
        );
        let mut document = slow.clone();
        document["lock"] = value;
        assert!(
            crate::clock::clock_lines(&document).contains(&format!(
                "{}: m1: kept killed (killer t1) killed_by [t1, t3] unverified: this host gives \
                 killed (killer t1) killed_by [t1]",
                path.display()
            )),
            "{:?}",
            crate::clock::clock_lines(&document)
        );
        let (value, _) = lock.settle(&store, &slow, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        // t2 ended and did not distinguish: a recorded set that holds it is contradicted.
        let contradicted = sets_document(&[("m1", "killed", Some("t1"), Some(&["t1", "t2"]))]);
        fs::write(&path, lock_text(&contradicted).unwrap()).unwrap();
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &slow, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &slow, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        assert!(Lock::read(&path).unwrap().killed_by().is_empty());
    }

    /// A program's expectation in [`expecting_document`]: `(verdict, waiver outcome)`.
    type Expectation<'a> = (&'a str, Option<&'a str>);

    /// A run document of `run_document`'s rows whose programs are `programs` (`(id, class,
    /// expectation)`, the expectation `(verdict, waiver outcome)` or none).
    fn expecting_document(
        rows: &[(&str, &str, Option<&str>)],
        programs: &[(&str, &str, Option<Expectation<'_>>)],
    ) -> Value {
        let mut document = run_document(rows);
        document["programs"] = programs
            .iter()
            .map(|(id, class, expectation)| {
                let mut row = json!({"id": id, "class": class});
                if let Some((verdict, waiver)) = expectation {
                    row["expectation"] = json!({"verdict": verdict, "detail": "prose",
                                                "difference": null});
                    if let Some(outcome) = waiver {
                        row["expectation"]["waiver"] = json!({"outcome": outcome});
                    }
                }
                row
            })
            .collect();
        document
    }

    /// The stderr lines of `document` under the lock value `value` ([`stale_lines`]), the lock
    /// named by its file name.
    fn lines_of(document: &Value, value: &Value) -> Vec<String> {
        let mut document = document.clone();
        document["lock"] = value.clone();
        document["lock"]["path"] = json!(LOCK_FILE);
        stale_lines(&document)
    }

    /// Each program that states an expectation has a `[[run.program]]` row, sorted by id, with
    /// its verdict word and its waiver's outcome where the flow waives it, after the mutation
    /// rows; a program without one has none, and the detail is not stated. The rows decode, are
    /// no header key, and a run that writes the same verdicts confirms them; a moved verdict is
    /// stale under `--locked`, with or without `--only`, named on its program, and a run without
    /// `--locked` rewrites it.
    #[test]
    fn each_program_expectation_is_a_row_and_a_moved_one_is_stale() {
        let rows = [("m1", "killed", Some("c2")), ("m2", "survived", None)];
        let document = expecting_document(
            &rows,
            &[
                ("c2", "comparable", Some(("holds", None))),
                ("c1", "comparable", Some(("does-not-hold", None))),
                ("p0", "comparable", None),
                ("c3", "comparable", Some(("waived", Some("waived")))),
            ],
        );
        let section = lock_section(&document).unwrap();
        let rows_text = "[[run.program]]\nid = \"c1\"\nexpectation = \"does-not-hold\"\n\n\
                         [[run.program]]\nid = \"c2\"\nexpectation = \"holds\"\n\n\
                         [[run.program]]\nid = \"c3\"\nexpectation = \"waived\"\nwaiver = \
                         \"waived\"\n";
        assert!(section.ends_with(rows_text), "{section}");
        assert!(
            section.contains(crate::verdicts::PROGRAMS_LEGEND[0]),
            "{section}"
        );
        assert!(section.find("[[run.mutation]]") < section.find("[[run.program]]"));
        assert!(
            !section.contains("p0") && !section.contains("prose"),
            "{section}"
        );
        // The verdicts rendering is the section.
        assert!(
            crate::verdicts::verdicts(&document)
                .unwrap()
                .ends_with(&section)
        );

        let dir = scratch("program-expectations");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let read = || Lock::read(&path).unwrap();
        let (value, ok) = read().settle(&store, &document, WRITE);
        assert!(ok);
        assert_eq!(value["status"], "created", "{value:#}");
        let lock = read();
        assert_eq!(
            lock.programs,
            vec![
                LockedExpectation {
                    id: "c1".into(),
                    expectation: "does-not-hold".into(),
                    waiver: None,
                },
                LockedExpectation {
                    id: "c2".into(),
                    expectation: "holds".into(),
                    waiver: None,
                },
                LockedExpectation {
                    id: "c3".into(),
                    expectation: "waived".into(),
                    waiver: Some("waived".into()),
                },
            ]
        );
        assert_eq!(lock.expectations()["c2"], "holds");
        assert!(!lock.header.contains_key(PROGRAM_ROW), "{:?}", lock.header);
        let (value, _) = read().settle(&store, &document, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert!(value.get("program_changes").is_none(), "{value:#}");

        let moved = expecting_document(
            &rows,
            &[
                ("c2", "comparable", Some(("does-not-hold", None))),
                ("c1", "comparable", Some(("does-not-hold", None))),
                ("p0", "comparable", None),
                ("c3", "comparable", Some(("holds", Some("lapsed")))),
            ],
        );
        let only = ["m1".to_owned()];
        for settle in [
            LOCKED,
            Settle {
                only: &only,
                ..LOCKED
            },
        ] {
            let (value, _) = read().settle(&store, &moved, settle);
            assert_eq!(value["status"], "stale", "{value:#}");
            assert_eq!(value["changes"], json!([]), "{value:#}");
            assert_eq!(value["header"], false, "{value:#}");
            assert_eq!(
                value["program_changes"],
                json!([
                    {"program": "c2", "recorded": {"expectation": "holds", "waiver": null},
                     "now": {"expectation": "does-not-hold", "waiver": null}},
                    {"program": "c3", "recorded": {"expectation": "waived", "waiver": "waived"},
                     "now": {"expectation": "holds", "waiver": "lapsed"}},
                ]),
                "{value:#}"
            );
            assert_eq!(
                lines_of(&moved, &value),
                [
                    "kink.lock: program c2: expectation holds -> does-not-hold",
                    "kink.lock: program c3: expectation waived (waiver waived) -> holds (waiver \
                     lapsed)",
                ],
                "{value:#}"
            );
        }
        let (value, _) = read().settle(&store, &moved, WRITE);
        assert_eq!(value["status"], "written", "{value:#}");
        assert_eq!(read().expectations()["c2"], "does-not-hold");
        // A program that no longer states an expectation is a removed row.
        let gone = expecting_document(
            &rows,
            &[
                ("c2", "comparable", Some(("does-not-hold", None))),
                ("c1", "comparable", None),
                ("c3", "comparable", Some(("holds", Some("lapsed")))),
            ],
        );
        let (value, _) = read().settle(&store, &gone, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(
            lines_of(&gone, &value),
            [
                "kink.lock: program c1: expectation removed, was does-not-hold (the program or \
                 its expectation is gone)"
            ],
            "{value:#}"
        );
    }

    /// A lock written before expectation rows (a run section with none) still reads, with no
    /// recorded verdict. A corpus that states no expectation renders the bytes it did, so such a
    /// lock stays `unchanged`; where programs state expectations it does not record their
    /// verdicts and cannot confirm them, so `--locked` finds it stale, naming each program.
    #[test]
    fn a_lock_without_expectation_rows_reads_and_is_stale_where_expectations_are_stated() {
        let rows = [("m1", "killed", Some("c1"))];
        let without = run_document(&rows);
        let unstated = expecting_document(&rows, &[("c1", "comparable", None)]);
        assert_eq!(
            lock_section(&without).unwrap(),
            lock_section(&unstated).unwrap()
        );
        let dir = scratch("program-expectations-old");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        fs::write(&path, lock_text(&without).unwrap()).unwrap();
        let lock = Lock::read(&path).unwrap();
        assert!(lock.programs.is_empty() && lock.expectations().is_empty());
        let (value, _) = lock.settle(&store, &unstated, LOCKED);
        assert_eq!(value["status"], "unchanged", "{value:#}");

        let stated = expecting_document(&rows, &[("c1", "comparable", Some(("holds", None)))]);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stated, LOCKED);
        assert_eq!(value["status"], "stale", "{value:#}");
        assert_eq!(value["rendering_only"], false, "{value:#}");
        assert_eq!(
            lines_of(&stated, &value),
            [
                "kink.lock: program c1: expectation holds is not recorded (a run section \
                 written before expectation rows, or a program or expectation added)"
            ],
            "{value:#}"
        );
    }

    /// A program whose baseline the clock stopped is `inconclusive` for the host's reason: the
    /// verdict its row records is kept, in the section compared and written, the stopped
    /// baseline is named, and `--locked` is `undecided`. Without a recorded verdict the run's
    /// own is written.
    #[test]
    fn a_stopped_baseline_keeps_the_recorded_expectation() {
        let rows = [("m1", "killed", Some("c2"))];
        let ended = expecting_document(
            &rows,
            &[
                ("c1", "comparable", Some(("holds", None))),
                ("c2", "comparable", None),
            ],
        );
        let stopped = expecting_document(
            &rows,
            &[
                ("c1", "timeout", Some(("inconclusive", None))),
                ("c2", "comparable", None),
            ],
        );
        let dir = scratch("program-expectations-clock");
        let path = dir.join(LOCK_FILE);
        let store = Store::new(&dir);
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        assert_eq!(
            Lock::read(&path).unwrap().expectations()["c1"],
            "inconclusive"
        );
        fs::remove_file(&path).unwrap();
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &ended, WRITE);
        assert_eq!(value["status"], "created", "{value:#}");
        let written = fs::read_to_string(&path).unwrap();

        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, LOCKED);
        assert_eq!(value["status"], "undecided", "{value:#}");
        let stop = json!({"program": "c1", "run": "baseline"});
        assert!(
            value["clock_stopped"]
                .as_array()
                .is_some_and(|stops| stops.contains(&stop)),
            "{value:#}"
        );
        assert_eq!(
            value["kept"],
            json!([{"program": "c1",
                    "recorded": {"expectation": "holds", "waiver": null},
                    "now": {"expectation": "inconclusive", "waiver": null}}]),
            "{value:#}"
        );
        let (value, _) = Lock::read(&path).unwrap().settle(&store, &stopped, WRITE);
        assert_eq!(value["status"], "unchanged", "{value:#}");
        assert_eq!(fs::read_to_string(&path).unwrap(), written);
    }

    /// An expectation row with no string id or expectation, or an id listed twice, does not
    /// decode, and the command is refused.
    #[test]
    fn a_malformed_expectation_row_does_not_decode() {
        let head = format!("{}\n[run]\n", record_header(None));
        for (rows, why) in [
            (
                "[[run.program]]\nexpectation = \"holds\"\n",
                "has no string id",
            ),
            (
                "[[run.program]]\nid = \"c1\"\n",
                "has no string expectation",
            ),
            (
                "[[run.program]]\nid = \"c1\"\nexpectation = \"holds\"\n\n[[run.program]]\nid = \
                 \"c1\"\nexpectation = \"holds\"\n",
                "listed twice",
            ),
            (
                "[[run.program]]\nid = \"c1\"\nexpectation = 1\n",
                "not a string",
            ),
        ] {
            let refused = Lock::decode(
                Path::new(LOCK_FILE),
                format!("{head}\n{rows}"),
                LockKind::Run,
            )
            .unwrap_err();
            assert!(refused.contains(why), "{refused}");
        }
        // Another command's section is unaffected by them.
        let text = format!("{head}\n[[run.program]]\nid = \"c1\"\nexpectation = \"holds\"\n");
        assert!(decoded(&text, LockKind::Coverage).programs.is_empty());
    }
}
