//! `compare`: other implementations of the corpus's system, each run on every program of the
//! corpus and compared with the definition under each view it declares (README, "Comparing
//! implementations: `kink-flow compare`").
//!
//! An `[[implementation]]` ([`ImplementationSection`]) is a command kink runs once per program,
//! one JSON request on its stdin ([`PROTOCOL`]: its inputs as typed values, the corpus's stop
//! count, and the definition's start when `given = "start"`, never the program's id), and whose
//! answer is one JSON document on its stdout: how its run ended, `stopped` (it reached the
//! corpus's `[stop]`), `final` (it ended on its own) or `could-not-apply` (with a `reason`), and
//! for the first two its end's cells in the definition's cell vocabulary; every answer also lists
//! the ids of the readings its run took (`readings`, [`read_readings`]), which no comparison
//! reads and a difference of two subjects whose lists differ carries ([`with_readings`]), and
//! may list the registry rows at which its run picked a value where the definition names none
//! (`picks`, [`read_picks`]), which no comparison reads either and a gap the definition leaves
//! or a difference carries ([`with_registry`]), and the hypotheses its adapter adopted to make
//! the run possible (`assumes`, [`read_assumes`]), evidence the row and the lock's verdict rows
//! record and no comparison reads; a `could-not-apply` answer may state its kind in one word
//! (`class`, [`read_class`]), evidence alike. The definition's side is the program's baseline run as every command observes it (`[stop]`,
//! `[budget]`, the cells the projections keep, the result cache), its ends named by the same
//! words: an end some path reached at its last stop is `stopped`, one every path reached on its
//! own is `final`. Neither side names a rule or the computation: the words are the corpus's
//! observation, which both sides share.
//!
//! The comparison of cells is the front end's ([`Vocabulary`]): a front end that reads the
//! definition's values has a cell vocabulary of typed values an implementation can write (krs:
//! cells by Rust field path, values as documents of the typed encoding) and views, functions of
//! those values. kink-flow's own front end reads K terms ([`crate::own_vocabulary`]): on a K flow
//! it compares an implementation given `inputs` (the program's K texts) by its acceptance views
//! and its metric views and by end views of K cells, each cell's content
//! stated as K text, read by the reader of a K flow's expectations and compared with the
//! definition's end as an expectation is matched (so up to the definition's own structure), and a
//! refusal's reason stated as K text, compared as a term. Every other implementation it selects
//! refuses the command before anything runs (stage `implementation`, reason
//! `unsupported-front-end`, naming what needs typed values: `given = "start"`, `omits`, a trace
//! view, one of functions of values or of a snapshot);
//! [`front_end_compares`] is that rule, by which `check` reports the same declarations refused.
//!
//! Each (implementation, program, view) has one verdict: `equal`, `different` (with the first
//! difference), `could-not-apply` (the implementation's own answer, a disagreement with a reason
//! that is reported and never locked) or `not-compared` (with the reason: a compared cell the
//! implementation omits, a definition run with no end or several, a view that could not be
//! evaluated, a program outside the domain of the projection the view names, for which nothing
//! is asked and nothing counted). An *acceptance view* (`kind = "accepts"`) compares whether
//! each side accepts the program ([`Acceptance`], [`acceptance_row`]): the definition accepts at
//! an end reached at the corpus's stop or of a declared `finished` class, and rejects at one of a
//! declared `refused` class or of none; an implementation accepts by `stopped` or `final` and
//! rejects by `rejected`
//! (with its own `message` and the definition's refusal it names,
//! `refused`, compared by the front end where both sides state a part,
//! [`Vocabulary::judge_refusal`]). An end view of a program the definition refuses at every end
//! is judged so too, and so is one of a program the definition rejects before it runs (its entry
//! states `expect = { rejected = .. }` and admission rejected it there: [`Definition::Rejected`]),
//! which has no end, no run and no start; a view that needs one of these is `not-compared`
//! (`rejected-before-run`), and an implementation given `start` is not asked about it. Where a
//! side ends at an end the flow declares incomplete, an acceptance or end view compares nothing:
//! `agree-incomplete` where both do, `incomplete` where one does and the other answers, status 0
//! (`compare/silence.rs`). A run of
//! the implementation that exits non-zero, writes no answer the protocol reads, cannot be
//! started, answers that it is not set up on this host (`unavailable`: a fact
//! of the host, which says nothing of the program and is read as a command that cannot be
//! started is), answers that its run spent a deterministic budget of its own (`exhausted`:
//! no answer within that budget, which is a function of the request and the
//! build, so it is cached as an answer, and is status 3 for a required view), or that the clock
//! cancels is a failure of the implementation, not a verdict: its row has `failure` and no verdicts, but for a crash (a
//! failure of kind `exit`) on a program whose acceptance the definition states, which its
//! acceptance views judge `different`. The clock (`time_ms`) only cancels a run, which then has
//! no answer; it never decides a verdict.
//!
//! A view naming a projection whose `relation` is `snapshot` judges the implementation's value
//! against the one a user accepted for the program, a file beside the flow ([`crate::snapshot`]),
//! and reads no side of the definition ([`snapshot_rows`]): under an `accepts` projection the
//! implementation's whole answer to whether it accepts the program (`accepted`, `rejected` with
//! its `message` and `refused`, or `crashed`), under an `end` projection the end as the answer
//! states it. A program with no accepted value is `pending`, which is no answer, never a failure.
//!
//! A view naming a `metric` projection measures one metric the implementation's answer states
//! (`metrics`; [`crate::metric`]) and reads no side of the definition
//! ([`metric_rows`]): a deterministic metric is judged against the baseline a user accepted for
//! the program (a snapshot, `{metric, value}`) in the projection's direction, `improved`,
//! `regressed` or `stayed` with the change, or `pending` without a baseline; a regression beyond
//! the projection's `max_regression` is a finding (status 1), and no other metric verdict decides
//! a status. A metric declared `host_dependent` is reported only (`measured`): no baseline, no
//! gate, no lock row, and its value is never read from or written to the answer cache. The front
//! end never sees a metric view: it compares no cell.
//!
//! Only a required view decides the exit status ([`compare_status`]); every other verdict is
//! reported.
//!
//! An implementation may also declare *trace views*, each over channels of the flow's `[observe]`. Its request then has `observe`: each
//! channel a trace view names, with its shape in the front end's vocabulary
//! ([`Vocabulary::observe_request`]) and `positions`, the number of indices from 0 the answer is
//! asked to state: the definition's channel has N elements, and `positions` is N where it is open
//! after them and N + 1 where it is closed after them (its closure is a position, at which an
//! implementation that goes on shows its element). Its answer has `observations`, the elements
//! it states for those channels, and may end in `horizon`: it stated the positions asked and
//! has not ended ([`read_answer`]). The definition's side is the values of the baseline run's
//! channels (`BaselineRunner::observed_values`, one more run of the baseline, shown to be the
//! recorded one), so a program whose baseline its bounds cut (`comparable-prefix`) is compared
//! by its trace views, and its end views are `not-compared` (`no-end`).
//! Those values are a function of the baseline's request and the channels asked, so a completed
//! value run's are kept in the cache directory (`definition-traces/`, [`TraceKey`]) under the
//! program's result key and the channels, and read by a later command only for the same
//! observation record; no document says which of the two a command did.
//!
//! A trace view compares elements at equal indices, which is the front end's
//! ([`Vocabulary::judge_trace`]); the verdict is kink-flow's ([`judged_row`]): `equal` only where
//! both sides close every channel after the same elements; `agree-up-to` where nothing differs
//! and some channel was compared only up to a horizon, the row's `horizon` naming per channel
//! how many elements agree and which side states nothing further (`limited_by`: the
//! `definition`, whose run was cut, or the `implementation`, whose answer stops before the
//! positions asked, which leaves a required view unanswered); `different` with the first
//! difference (`kink-trace/1`); `not-compared` where no element was compared
//! (`observed-nothing`), the baseline has several paths (`several-paths`) or an element is not
//! decided (`undecided`).
//!
//! Every verdict is a test of one build on the corpus's programs. A trace verdict also rests on
//! a claim kink cannot check, that the implementation's element k is its state at the
//! definition's point k: its row says so (`correspondence: "implementation-claim"`), as does the
//! document of a flow with an implementation of `/2` (`evidence: "testing"`). No verdict says
//! anything of other programs, of a longer run, or of how two definitions stand to each other.
//!
//! With `--lock FILE` the verdicts are the record's `[compare]` section ([`crate::lock`]), one
//! `[[compare.verdict]]` per (implementation, program, view) in the declarations' order
//! ([`verdict_rows`]), each with the digest of the request and of the implementation's
//! `identity`. A run without `--locked` rewrites it, as `run` and `coverage` rewrite theirs, and
//! `--locked` compares the section the run would write with the file's. A row whose verdict rests
//! on a run that gave no answer (the implementation's run failed or the clock cancelled it, or
//! the clock stopped the definition's baseline or depth-0 run) keeps its recorded value
//! ([`keep`]): no verdict was decided, so none can contradict the record.
//!
//! A flow may also declare what it claims of an implementation's verdicts ([`claims`]): a
//! difference from the definition it waives on one (program, view) (`[[waiver]] check = "view"`,
//! whose `different` is then status 0 and whose `equal` a finding, the waiver `lapsed`), and the
//! checks between subjects (`[[check]]`): the specification and implementations that give one
//! value of a projection, each (check, program) one row of the classes the subjects that answered
//! fall into, compared also on a program where the definition gives no end.
//!
//! An implementation that declares `identity` has its answers cached
//! ([`IMPLEMENTATION_ANSWER_VERSION`]): the protocol answer of a run that exited 0 (an answer the
//! protocol reads, `exhausted` included, and no other failure) is stored in the result cache
//! (`--cache DIR`) under the protocol, the identity's digest (of its `file`, or of the digests of
//! its `files` in the order written), the command and the request's digest, and a later run with the same four reads it instead of starting the
//! implementation. What the cache trusts
//! is that the same binary, given the same request, gives the same answer. An implementation
//! one of whose views measures a host-dependent metric is never answered from the cache and
//! never written to it, on every program: the value is the host's, so it must be this run's,
//! and no cached answer holds it. The verdict is
//! computed again from the answer on every run, against the definition's ends and the views as
//! they are then, so an edit of the definition, the corpus or a view is never answered from the
//! cache. Without `identity` nothing says which build answered, and the implementation always
//! runs.
//!
//! An implementation that also declares `answers` keeps its answers as committed records beside
//! the flow ([`crate::answer_records`]), in the cache's format, read before the cache: each row
//! names where its answer came from (`answer_source`), and the document lists the records the run
//! wrote, those `--locked` found missing (a finding), and those no request of the run reads
//! (`records`).

pub mod claims;

mod command;
pub mod explain;
pub mod fill;
pub(crate) mod jobs;
mod protocol;
mod report;
mod rows;
mod serve;
mod silence;
mod staged;
mod store;
pub mod summary;
mod vocabulary;

pub use command::*;
pub use protocol::*;
pub use report::*;
pub use rows::*;
pub use serve::SERVE_PROTOCOL;
pub use silence::{AGREE_INCOMPLETE, INCOMPLETE_VERDICT, Silence};
pub(crate) use staged::CallKey;
pub use staged::{
    CALLS_PROTOCOL, IMPLEMENTATION_CALL_VERSION, IMPLEMENTATION_CALLS_ANSWER_VERSION, UNRECORDED,
};
pub(crate) use store::*;
pub use vocabulary::*;

use crate::admit::{InputFiles, case_root};
use crate::answer_records::{AnswerSource, RecordMode, Records};
use crate::cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, exit_join};
use crate::clock::Kept;
use crate::lock::{Lock, LockKind, Settle, compare_row_id};
use crate::manifest::{
    CheckSection, FlowManifest, Given, IdentityFiles, IdentitySection, ImplementationSection,
    Membership, MetricSection, ObserveSection, Program, ProjectionDomain, ProjectionSection,
    RejectedStage, ViewSection,
};
use crate::own_vocabulary::OwnVocabulary;
use crate::results::{
    BaselineRunner, ProgramRow, ResultClass, cache_directory, current_record,
    record_final_configuration, result_key, result_store, runner_refusal,
};
use crate::snapshot::{self, Judgement, SNAPSHOT_DIFFERENCE_FORMAT, SnapshotKind};
use k_rust::kore::{ast::Pattern, parser::parse_pattern};
use kink_campaign::{
    ChannelEnd, ChannelValues, Closure, Element, Opened, Opening, StopSide, ValueElement,
    ValuesEnd, ValuesRefusal,
};
use kink_corpus::Store;
use kink_corpus::admission::{AdmissionRecord, AdmissionRefusal};
use kink_native::execution::SolverProfile;
use kink_patch::{canonical_json, sha256};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{Arc, mpsc},
    time::{Duration, Instant},
};

/// The schema of the `compare` document.
pub const COMPARE_SCHEMA: &str = "kink-flow-compare";
/// The compare document's member naming, with `--jobs` above one, each selected implementation
/// that declares no `memory_mb`: its runs are admitted on the memory reserve alone, nothing
/// held for their own peak. Absent with one run at a time, and where every one declares it.
pub const ADMITTED_ON_RESERVE: &str = "admitted_on_reserve";
/// The protocol every request names (`protocol`) and every answer is read by
/// ([`read_answer`]): the one protocol kink speaks with implementations. An adapter checks the name
/// to refuse a request of another build's protocol; it is also in every answer record's key, so a
/// record of it stays valid while the protocol does.
///
/// `/6` adds `readings`, required in every answer ([`read_readings`]): the ids of the readings
/// the run took. A required member under the old name would have broken every adapter with no
/// signal, since an adapter learns what to answer only from the request's `protocol`; under a new
/// name an adapter of `/5` can see it is asked another protocol, and its answer, which has no
/// `readings`, is `malformed`. kink speaks one protocol, so `/6` replaces `/5`: a record of `/5`
/// is no record of a `/6` request (its key names the protocol), and `--locked` reports it
/// missing until the implementation's answers are recorded again.
pub const PROTOCOL: &str = "kink-implementation/6";
/// The format of a trace view's first difference ([`TraceDifference`]).
pub const TRACE_DIFFERENCE_FORMAT: &str = "kink-trace/1";
/// What a trace row's `correspondence` says: that the implementation's element k is its state
/// at the definition's point k is the implementation's claim, which kink does not check.
pub const CORRESPONDENCE: &str = "implementation-claim";
/// What `evidence` says of a compare document: its verdicts are tests of one build on these
/// programs, up to the horizons named.
pub const EVIDENCE: &str = "testing";
/// The format of a cached answer of an implementation (module documentation): a record
/// `{version, protocol, identity_sha256, command, request_sha256, answer}` whose name is the
/// digest of all but `answer`, the implementation's stdout. Every build reads `answer` again by
/// the protocol, so the record holds nothing kink's build decides. A new protocol changes what
/// `answer` holds (`/6`: its `readings`) and neither the key nor the layout, and the key's
/// `protocol` already tells a record of one protocol from another's, so the version stays.
pub const IMPLEMENTATION_ANSWER_VERSION: &str = "kink-flow/implementation-answer/v1";
/// The directory of the result cache that holds the cached answers.
pub(crate) const ANSWERS_DIRECTORY: &str = "implementation-answers";
/// The directory of the definition trace cache in the cache directory: the values of the
/// channels of a program's baseline run ([`TraceKey`]).
pub(crate) const DEFINITION_TRACES_DIRECTORY: &str = "definition-traces";
/// The format and meaning of a definition trace entry (its key's `version` and its digest's
/// domain).
const DEFINITION_TRACE_VERSION: &str = "kink-flow/definition-trace/v2";
/// The bytes of an implementation's stderr a failure quotes at each end ([`protocol::quoted_end`]).
const STDERR_QUOTED: usize = 2000;

#[cfg(test)]
mod tests;
