//! The classification of every kink-flow source file for the evaluation identity
//! ([`crate::evaluation`]; README, "The cache directory"): whether its code can change what a
//! store record holds.
//!
//! kink-flow's build script includes this file (`#[path]`) and digests every file classified
//! [`Class::Outcome`], and every file under `src` this table does not name, into the evaluation
//! identity that keys every store; `evaluation::tests` fails when a file under `src` is not named
//! here, or when a name here is no file, so a new module cannot escape the classification.
//!
//! The rule: a file is [`Class::Presentation`] only when no value it computes can reach a
//! record's content, by one of two arguments, which `evaluation::tests::
//! presentation_files_give_nothing_back` checks the shape of on every presentation file:
//! - **silent**: its code gives the rest of the crate nothing back. Its visible functions
//!   return nothing, `Self`, an opaque type of its own (whose content no other file can read)
//!   or a type parameter (which a function generic in it can only obtain from the caller's own
//!   closure); they take no `&mut` but their own state's; and its shipped code keeps no shared
//!   state and implements no formatting a caller could read. What it computes then leaves it only
//!   as its writes to stderr or to the front end's progress sink, which no record, row, document
//!   or lock reads, or as a panic, which ends the command: no `catch_unwind` of kink encloses a
//!   presentation call (the job pools re-raise a worker's panic), so a panic writes no record,
//!   it only leaves records unwritten. `src/progress.rs`, `src/search/progress.rs` and
//!   `src/heap.rs`;
//! - **input-only**: its values are only a command's inputs (which programs a command runs), and
//!   no file but the listed callers names it. A record is a function of its key's inputs and the
//!   outcome code (the premise of every store, which must already hold for one build under
//!   different command lines), so code that only chooses the inputs chooses which records are
//!   read and written, never what one holds. `src/compare/summary.rs`.
//!
//! When in doubt a file is [`Class::Outcome`]. Edits of a presentation file keep every record;
//! edits of an outcome file, its doc comments and inline test modules included, miss every
//! record once.
//!
//! Judgement calls (2026-11-30):
//! - `src/cli.rs` is outcome: beside the command line it defines `FrontEnd` (the renderers whose
//!   kill evidence `killed` records store), the exit statuses `lock.rs` and `answer_records.rs`
//!   read, and the run command itself;
//! - `src/report.rs` is outcome: `evidence.rs` builds a record's slots with its `slots_value`;
//! - `src/verdicts.rs` is outcome: `lock.rs` and `clock.rs` write its renderings into `kink.lock`;
//! - every progress line's text is in `src/progress.rs` (the outcome code builds a
//!   [`crate::progress::Line`] of its facts and hands it to `say`) or, for `run --progress`'s
//!   slice, heartbeat and rate lines, in `src/search/progress.rs`: editing a line keeps every
//!   record. Adding a line, or a fact to one, edits the outcome file that builds it;
//! - `src/main.rs` is outcome: it declares kink-flow's own front end, which decides the
//!   identity's form (`crate::evaluation`, "Front ends");
//! - `src/heap.rs` (giving freed memory back to the kernel) and `src/compare/summary.rs` (a
//!   pure function of a saved compare document, whose `selected_programs` / `programs_from_file`
//!   only choose which programs a command runs, each keyed on its own) are presentation;
//! - `src/compare/serve.rs` (2026-12-05) is outcome: it hands the record path a row's status,
//!   stdout and stderr, which it decodes from the server's `{"row": ..}` line, and it decides
//!   that a row is `timeout`, or lost and asked again of `command`. The record path reads those
//!   bytes as it reads a run's, so a correct server keeps every record a run writes, but a
//!   decoding or framing defect in this file would change what a record holds: it is neither
//!   silent (it gives values back) nor input-only (it does not only choose which programs run);
//! - `src/search/tests.rs` and `src/compare/tests.rs` are [`Class::Test`]: `#[cfg(test)]`
//!   modules, compiled into no build that writes a record kept across commands.

/// What a source file's code can change.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Class {
    /// Its code can change a record's content: digested into the evaluation identity.
    Outcome,
    /// Its code changes no record: not digested.
    Presentation,
    /// A `#[cfg(test)]` module: not digested.
    Test,
}

/// Every source file of kink-flow under `src`, relative to the crate's directory, with its class,
/// sorted by path.
pub const MODULES: &[(&str, Class)] = &[
    ("src/accept.rs", Class::Outcome),
    ("src/admit.rs", Class::Outcome),
    ("src/answer_records.rs", Class::Outcome),
    ("src/candidates.rs", Class::Outcome),
    ("src/check.rs", Class::Outcome),
    ("src/cli.rs", Class::Outcome),
    ("src/clock.rs", Class::Outcome),
    ("src/compare.rs", Class::Outcome),
    ("src/compare/claims.rs", Class::Outcome),
    ("src/compare/command.rs", Class::Outcome),
    ("src/compare/explain.rs", Class::Outcome),
    ("src/compare/fill.rs", Class::Outcome),
    ("src/compare/jobs.rs", Class::Outcome),
    ("src/compare/protocol.rs", Class::Outcome),
    ("src/compare/report.rs", Class::Outcome),
    ("src/compare/rows.rs", Class::Outcome),
    ("src/compare/serve.rs", Class::Outcome),
    ("src/compare/silence.rs", Class::Outcome),
    ("src/compare/staged.rs", Class::Outcome),
    ("src/compare/store.rs", Class::Outcome),
    ("src/compare/summary.rs", Class::Presentation),
    ("src/compare/tests.rs", Class::Test),
    ("src/compare/vocabulary.rs", Class::Outcome),
    ("src/compose.rs", Class::Outcome),
    ("src/coverage.rs", Class::Outcome),
    ("src/coverage/equations.rs", Class::Outcome),
    ("src/coverage/evidence.rs", Class::Outcome),
    ("src/coverage/invariants.rs", Class::Outcome),
    ("src/coverage/paths.rs", Class::Outcome),
    ("src/coverage/scope.rs", Class::Outcome),
    ("src/coverage/windows.rs", Class::Outcome),
    ("src/declared_ends.rs", Class::Outcome),
    ("src/determination.rs", Class::Outcome),
    ("src/digest.rs", Class::Outcome),
    ("src/domain.rs", Class::Outcome),
    ("src/evaluation.rs", Class::Outcome),
    ("src/evaluation/modules.rs", Class::Outcome),
    ("src/evidence.rs", Class::Outcome),
    ("src/exclusion.rs", Class::Outcome),
    ("src/expect.rs", Class::Outcome),
    ("src/expect/ends.rs", Class::Outcome),
    ("src/flips.rs", Class::Outcome),
    ("src/fuzz.rs", Class::Outcome),
    ("src/fuzz_filter.rs", Class::Outcome),
    ("src/fuzz_goal.rs", Class::Outcome),
    ("src/gc.rs", Class::Outcome),
    ("src/grammar_set.rs", Class::Outcome),
    ("src/guards.rs", Class::Outcome),
    ("src/heap.rs", Class::Presentation),
    ("src/invariance.rs", Class::Outcome),
    ("src/jobs.rs", Class::Outcome),
    ("src/lib.rs", Class::Outcome),
    ("src/lock.rs", Class::Outcome),
    ("src/main.rs", Class::Outcome),
    ("src/manifest.rs", Class::Outcome),
    ("src/manifest/case_document.rs", Class::Outcome),
    ("src/manifest/case_pattern.rs", Class::Outcome),
    ("src/manifest/check.rs", Class::Outcome),
    ("src/manifest/ends.rs", Class::Outcome),
    ("src/manifest/implementation.rs", Class::Outcome),
    ("src/manifest/pattern_sources.rs", Class::Outcome),
    ("src/manifest/projection.rs", Class::Outcome),
    ("src/manifest/waiver.rs", Class::Outcome),
    ("src/memo.rs", Class::Outcome),
    ("src/metric.rs", Class::Outcome),
    ("src/mutant_ends.rs", Class::Outcome),
    ("src/mutation.rs", Class::Outcome),
    ("src/names.rs", Class::Outcome),
    ("src/observed.rs", Class::Outcome),
    ("src/outcomes.rs", Class::Outcome),
    ("src/own_vocabulary.rs", Class::Outcome),
    ("src/pattern.rs", Class::Outcome),
    ("src/pattern/chain.rs", Class::Outcome),
    ("src/pattern/declared.rs", Class::Outcome),
    ("src/pattern/explain.rs", Class::Outcome),
    ("src/progress.rs", Class::Presentation),
    ("src/projected.rs", Class::Outcome),
    ("src/prune.rs", Class::Outcome),
    ("src/query.rs", Class::Outcome),
    ("src/query/explain.rs", Class::Outcome),
    ("src/reparse.rs", Class::Outcome),
    ("src/report.rs", Class::Outcome),
    ("src/results.rs", Class::Outcome),
    ("src/search.rs", Class::Outcome),
    ("src/search/ahead.rs", Class::Outcome),
    ("src/search/calls.rs", Class::Outcome),
    ("src/search/decisions.rs", Class::Outcome),
    ("src/search/document.rs", Class::Outcome),
    ("src/search/entries.rs", Class::Outcome),
    ("src/search/grammar.rs", Class::Outcome),
    ("src/search/kill.rs", Class::Outcome),
    ("src/search/progress.rs", Class::Presentation),
    ("src/search/projections.rs", Class::Outcome),
    ("src/search/session.rs", Class::Outcome),
    ("src/search/tests.rs", Class::Test),
    ("src/search/waived.rs", Class::Outcome),
    ("src/snapshot.rs", Class::Outcome),
    ("src/verdicts.rs", Class::Outcome),
    ("src/whole_text.rs", Class::Outcome),
];
