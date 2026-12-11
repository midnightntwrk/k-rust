//! The options, the words of an end, what is compared and how a vocabulary judges it.

use super::*;

/// `compare`'s options.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CompareOptions {
    /// `--only NAME`: compare only these implementations; empty: every one.
    pub only: Vec<String>,
    /// `--program ID`: compare only these programs of the corpus; empty with `programs_from`
    /// `None`: every program. The lock is left unwritten; refused with `--locked`.
    pub programs: Vec<String>,
    /// `--programs-from FILE`: also compare the programs listed in `FILE` (a saved
    /// `compare --summary` JSON document when its trimmed text starts with `{`, else a plain-text
    /// file with one program id per line ignoring blank lines and `#` comments). The lock is left
    /// unwritten; refused with `--locked`.
    pub programs_from: Option<PathBuf>,
    /// `--cache DIR`: the result cache of the definition's baseline runs, which also holds the
    /// cached answers of the implementations that declare `identity`.
    pub cache: Option<PathBuf>,
    /// `--lock FILE`: the corpus record whose `[compare]` section the command reads and writes.
    pub lock: Option<PathBuf>,
    /// `--locked`: compare the section the run would write with the file's, and write nothing.
    pub locked: bool,
    /// `--jobs N` (or `auto`, the host's available parallelism, which the caller resolves):
    /// the most runs of the implementations in flight at once; `None` is one, each run after
    /// the one before ([`super::jobs`]). Above one, a run also waits until the host's memory
    /// admits it beside the runs in flight.
    pub jobs: Option<std::num::NonZeroUsize>,
    /// `--memory-reserve GIB`, in KiB: the memory admission keeps free with `jobs` above one;
    /// `None`, a tenth of the host's total.
    pub memory_reserve_kib: Option<u64>,
    /// `--explain`: explain each difference by the mutants whose recorded end matches the
    /// answer ([`explain`]).
    pub explain: bool,
    /// `--mutations MUTATIONS`: the mutation list `--explain` reads; `None`, the flow's
    /// `[mutations] lists`.
    pub mutations: Option<PathBuf>,
    /// `--summary DOCUMENT`: run nothing, and answer with the summary of the compare document
    /// the file holds ([`super::summary`]).
    pub summary: Option<PathBuf>,
    /// `--fill`: run the selected implementations' requests and keep their answers (their
    /// records and the cache), computing no baseline of the definition and judging nothing
    /// ([`super::fill`]).
    pub fill: bool,
}

impl CompareOptions {
    /// Whether the command selects a subset of the corpus's programs (`--program` or
    /// `--programs-from`).
    #[must_use]
    pub const fn selects_programs(&self) -> bool {
        !self.programs.is_empty() || self.programs_from.is_some()
    }
}

/// How a run of an implementation ended, by its own answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndWord {
    /// It reached the corpus's `[stop]`.
    Stopped,
    /// It ended on its own.
    Final,
}

impl EndWord {
    /// The word as the protocol writes it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Stopped => "stopped",
            Self::Final => "final",
        }
    }
}

/// Why a view of a program is not compared, which says what to do next.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NotCompared {
    /// The view compares a cell the implementation omits (`omits`): fix the declaration (2).
    Omitted(Vec<String>),
    /// The view compares a cell the corpus's ends leave out (cells no projection compares,
    /// unobservable cells), which the definition's side does not state: fix the declaration or the
    /// corpus (2).
    LeftOut(String),
    /// The definition's run has several ends under the view (or ends both at the stop and on
    /// its own): one answer against several ends is a question of inclusion, which `compare`
    /// does not decide (3).
    SeveralEnds(String),
    /// A view's evaluation stopped before it ended, or the comparison cannot conclude (3).
    Undecided(String),
    /// The clock (`budget.time_ms`) stopped the definition's depth-0 run, which gives the start:
    /// reason `undecided`, but its row rests on a run the clock stopped (3).
    ClockStopped(String),
    /// The definition's side cannot be stated in the front end's vocabulary (an end or a start
    /// with no document) (2).
    Unreadable(String),
    /// A trace view of a program whose baseline has several paths: its record holds prefix sets
    /// over the paths, and no one sequence of elements to compare an answer's with (3).
    SeveralPaths(String),
    /// A trace view none of whose channels was compared at any index: both sides agree through
    /// no element and state nothing further. A comparison of nothing is no agreement (3).
    ObservedNothing(String),
    /// An end view whose comparison compares no cell (an inline view without `compare` whose
    /// implementation states no cell the corpus's ends keep, or omits every one): it would agree
    /// with any answer whatever its cells, and a comparison of nothing is no agreement. The
    /// view, the implementation's `omits` and the cells the record keeps decide it, so the
    /// declaration or the corpus must change (2).
    ComparedNothing(String),
    /// An end view of a program whose baseline its bounds cut before it ended: the definition
    /// has no end there. `carried`: the same implementation declares a required trace view,
    /// which then carries the program's requirement (0); otherwise the question is open (3).
    NoEnd { detail: String, carried: bool },
    /// A view naming a projection whose `domain` (its case patterns, as
    /// [`crate::manifest::ProjectionDomain::describe`] names them) does not hold the program:
    /// the projection does not apply to it, so the view asks and decides nothing there (0).
    OutsideDomain { projection: String, domain: String },
    /// A view naming a projection whose behavioral domain (`hits`, `excludes_hit`) leaves the
    /// program's membership undecided (`crate::domain`): whether the projection applies is not
    /// known, so the view asks and decides nothing there (3).
    DomainUndecided { projection: String, detail: String },
    /// A snapshot view whose snapshot file cannot be read as a value of its kind: fix the file
    /// (2).
    SnapshotUnreadable(String),
    /// The definition rejects the program before it runs, as its entry states (class
    /// `rejected`), and the view or the request needs what such a program does not have: a
    /// start (`given = "start"`), a run whose channels a trace view compares, or inputs with a
    /// document in the definition's vocabulary (a program rejected at `input`). Neither the
    /// declaration nor the corpus is at fault and no run can answer, so it decides nothing (0).
    RejectedBeforeRun(String),
    /// A metric view whose answer states no value of its metric (`metrics`): fix the
    /// implementation or the projection's `metric` (2).
    MetricUnstated(String),
    /// An acceptance the definition's ends do not decide because it declares no `finished`
    /// end: some end is reached off the stop and is of no declared `refused` class, which
    /// without a `finished` end is not told from an end the run completed at
    /// ([`ends_acceptance_of`]). The definition must declare its finished ends (2).
    NoFinishedEnd(String),
    /// An implementation declared `auxiliary = [...]`, and the case does not declare one of
    /// those keys in `[auxiliary]` or its file reference cannot be read (2).
    MissingAuxiliary(String),
}

/// The reason of a view a program rejected before it runs leaves without what it compares
/// ([`NotCompared::RejectedBeforeRun`]).
const REJECTED_BEFORE_RUN_REASON: &str = "rejected-before-run";

/// The reason of an acceptance the definition's ends leave undecided because it declares no
/// `finished` end ([`NotCompared::NoFinishedEnd`]).
pub const NO_FINISHED_END_REASON: &str = "no-finished-end";

/// The reason of a view outside its projection's domain ([`NotCompared::OutsideDomain`]).
pub(crate) const OUTSIDE_DOMAIN_REASON: &str = "outside-domain";

/// The reason of a view whose projection's behavioral domain leaves the program's membership
/// undecided ([`NotCompared::DomainUndecided`]).
pub(crate) const DOMAIN_UNDECIDED_REASON: &str = "domain-undecided";

impl NotCompared {
    /// The reason's name in documents.
    #[must_use]
    pub const fn reason(&self) -> &'static str {
        match self {
            Self::Omitted(_) => "omitted",
            Self::LeftOut(_) => "left-out",
            Self::SeveralEnds(_) => "several-ends",
            Self::Undecided(_) | Self::ClockStopped(_) => "undecided",
            Self::Unreadable(_) => "unreadable",
            Self::SeveralPaths(_) => "several-paths",
            Self::ObservedNothing(_) => "observed-nothing",
            Self::ComparedNothing(_) => "compared-nothing",
            Self::NoEnd { .. } => "no-end",
            Self::OutsideDomain { .. } => OUTSIDE_DOMAIN_REASON,
            Self::DomainUndecided { .. } => DOMAIN_UNDECIDED_REASON,
            Self::SnapshotUnreadable(_) => "snapshot-unreadable",
            Self::RejectedBeforeRun(_) => REJECTED_BEFORE_RUN_REASON,
            Self::MetricUnstated(_) => "metric-unstated",
            Self::NoFinishedEnd(_) => NO_FINISHED_END_REASON,
            Self::MissingAuxiliary(_) => "missing-auxiliary",
        }
    }

    /// What the reason says.
    #[must_use]
    pub fn detail(&self) -> String {
        match self {
            Self::Omitted(cells) => format!(
                "the view compares {} the implementation omits (`omits`): its answer does not \
                 state {}",
                cells
                    .iter()
                    .map(|cell| format!("`{cell}`"))
                    .collect::<Vec<_>>()
                    .join(", "),
                if cells.len() == 1 { "it" } else { "them" }
            ),
            Self::LeftOut(detail)
            | Self::SeveralEnds(detail)
            | Self::Undecided(detail)
            | Self::ClockStopped(detail)
            | Self::Unreadable(detail)
            | Self::SeveralPaths(detail)
            | Self::ObservedNothing(detail)
            | Self::ComparedNothing(detail)
            | Self::NoEnd { detail, .. }
            | Self::SnapshotUnreadable(detail)
            | Self::RejectedBeforeRun(detail)
            | Self::MetricUnstated(detail)
            | Self::NoFinishedEnd(detail)
            | Self::MissingAuxiliary(detail) => detail.clone(),
            Self::OutsideDomain { projection, domain } => format!(
                "the program is outside the domain of the projection `{projection}` ({domain}): \
                 the projection does not apply to it"
            ),
            Self::DomainUndecided { projection, detail } => format!(
                "whether the domain of the projection `{projection}` holds the program is not \
                 decided: {detail}"
            ),
        }
    }

    /// The status of a required view not compared for this reason: [`EXIT_UNANSWERED`] where
    /// another approach may answer (a view that did not end, several ends), [`EXIT_UNASKED`]
    /// where the declaration or the corpus must change. An end view of a program with no end
    /// ([`Self::NoEnd`]) is [`EXIT_YES`] where a required trace view carries the requirement, and
    /// a view outside its projection's domain ([`Self::OutsideDomain`]) or left without what it
    /// compares by a program rejected before it runs ([`Self::RejectedBeforeRun`]) is
    /// [`EXIT_YES`]: it decides nothing, as a view that is not required decides nothing.
    #[must_use]
    pub const fn status(&self) -> u8 {
        match self {
            Self::SeveralEnds(_)
            | Self::Undecided(_)
            | Self::ClockStopped(_)
            | Self::SeveralPaths(_)
            | Self::ObservedNothing(_)
            | Self::NoEnd { carried: false, .. }
            | Self::DomainUndecided { .. } => EXIT_UNANSWERED,
            Self::Omitted(_)
            | Self::LeftOut(_)
            | Self::ComparedNothing(_)
            | Self::Unreadable(_)
            | Self::SnapshotUnreadable(_)
            | Self::MetricUnstated(_)
            | Self::NoFinishedEnd(_)
            | Self::MissingAuxiliary(_) => EXIT_UNASKED,
            Self::NoEnd { carried: true, .. }
            | Self::OutsideDomain { .. }
            | Self::RejectedBeforeRun(_) => EXIT_YES,
        }
    }
}

/// How far apart two ends are under a view (an end view entry's `distance`): the compared cells
/// at which they differ and the view's compared cells. `differing_cells` counts the first
/// difference's cell and every other cell the front end names as differing (krs: `cell` and
/// `also_differ`, an instance of a `List` or `Map` collection counted at each index or key that
/// differs, a `Set` collection once); `compared_cells` counts the view's compared leaf cells by
/// declared path. The two are not on one scale where a collection differs at several instances,
/// so `differing_cells` may exceed `compared_cells`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Distance {
    pub differing_cells: usize,
    pub compared_cells: usize,
}

impl Distance {
    /// The distance's member of its entry.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({"differing_cells": self.differing_cells, "compared_cells": self.compared_cells})
    }
}

/// The front end's comparison of one view: equal, different with the first difference (the
/// front end's document), or not compared.
#[derive(Clone, Debug, PartialEq)]
pub enum Judged {
    /// Every end of the definition agrees with the answer on the view's cells; `omitted` lists
    /// the cells the comparison left out because the implementation omits them, and
    /// `compared_cells` counts the view's compared leaf cells ([`Distance`]).
    Equal {
        omitted: Vec<String>,
        compared_cells: usize,
    },
    /// They differ, first here, and this far apart.
    Different {
        difference: Value,
        omitted: Vec<String>,
        distance: Distance,
    },
    /// The view is not compared.
    NotCompared(NotCompared),
}

impl Judged {
    /// The distance this comparison found: none for a view not compared.
    #[must_use]
    pub const fn distance(&self) -> Option<Distance> {
        match self {
            Self::Equal { compared_cells, .. } => Some(Distance {
                differing_cells: 0,
                compared_cells: *compared_cells,
            }),
            Self::Different { distance, .. } => Some(*distance),
            Self::NotCompared(_) => None,
        }
    }
}

/// The `distance` of an end view entry whose cells were not counted: an answer that states no
/// cells (`horizon`), or a word difference whose comparison of cells did not conclude.
pub(super) const UNCOUNTED: Value = Value::Null;

/// One question to the front end: the answer's cells against the definition's ends, under one
/// view of one implementation.
pub struct Question<'a> {
    pub implementation: &'a ImplementationSection,
    pub view: &'a ViewSection,
    /// The answer's `cells`, as the implementation wrote them; [`Vocabulary::read_answer`]
    /// accepted them.
    pub cells: &'a Value,
    /// The definition's ends for the program, final configurations of the K kink judges as its
    /// result slot compares them: each cell of `not_compared` replaced by `\top` of its sort.
    pub ends: &'a BTreeSet<Pattern>,
    /// The cells the corpus's ends leave out, by K cell name.
    pub not_compared: &'a [String],
}

/// What a front end that reads the definition's values adds for `compare`: its cell
/// vocabulary, in which the implementation is given the start and writes its end, and the
/// comparison of an end under a view. kink-flow's own front end reads K terms: on a K flow its
/// cell vocabulary is K cells stated as K text (`crate::own_vocabulary::OwnVocabulary`).
pub trait Vocabulary {
    /// Check `implementation`'s declaration against the definition before any run: each cell
    /// of `omits` is a cell of the definition, and each view's front-end keys (`compare`,
    /// `views`, `observer`) resolve. `Err` is the refusal's detail, naming the key.
    ///
    /// # Errors
    ///
    /// Why the declaration does not hold of the definition.
    fn check(&self, implementation: &ImplementationSection) -> Result<(), String>;

    /// The document of the definition's start `state` (a configuration of the K kink judges,
    /// every cell stated) in the vocabulary an implementation reads: the request's `start`.
    ///
    /// # Errors
    ///
    /// Why the state has no document.
    fn start(&self, state: &Pattern) -> Result<Value, String>;

    /// `program`'s inputs as typed values, by input name: the request's `inputs`. `files`
    /// reads the files they name, relative to the file the case is written in.
    ///
    /// # Errors
    ///
    /// Why an input has no document.
    fn inputs(&self, program: &Program, files: &mut dyn InputFiles) -> Result<Value, String>;

    /// Check an answer's `cells` before any view compares them: each names a cell of the
    /// definition and holds a value of its type, and every cell a view of `implementation`
    /// compares that it does not omit is stated. `Err` makes the answer malformed, naming the
    /// cell.
    ///
    /// # Errors
    ///
    /// Why the cells are no end of the definition the implementation's views can compare.
    fn read_answer(
        &self,
        implementation: &ImplementationSection,
        cells: &Value,
    ) -> Result<(), String>;

    /// Compare one view ([`Question`]).
    ///
    /// # Errors
    ///
    /// A failure of the comparison itself (a definition that does not load), which fails the
    /// command.
    fn compare(&self, question: &Question<'_>) -> Result<Judged, String>;

    /// What a request asks of another producer for each channel of `channels` (channels of the
    /// flow's `[observe]`, in its order, those the trace views of one implementation name): one
    /// JSON object per channel, in their order, each with `name`, the channel's name, and the
    /// channel's shape in the vocabulary an implementation writes its elements in (its kind, its
    /// components or element with the types their values are documents at, its stuttering mode,
    /// its points as written), and no `positions`, which kink-flow adds per program. The objects
    /// are a function of the definition and the declaration, so a changed declaration is another
    /// request. Asked once per implementation that declares a trace view, before any run.
    ///
    /// # Errors
    ///
    /// Why a channel cannot be asked of an implementation (a component whose values have no
    /// document, a front end that compares no trace): the command is refused, stage
    /// `implementation`, reason `declaration`.
    fn observe_request(&self, channels: &[String]) -> Result<Vec<Value>, String>;

    /// Compare an answer's `observations` with the definition's values under each trace view of
    /// the implementation ([`TraceQuestion`]): [`TraceAnswer::Malformed`] where the answer's
    /// record is no record of the channels asked (the run then failed, `malformed`), else one
    /// [`TraceJudged`] per trace view, in the declaration's order.
    ///
    /// # Errors
    ///
    /// A failure of the comparison itself, which fails the command.
    fn judge_trace(&self, question: &TraceQuestion<'_>) -> Result<TraceAnswer, String>;

    /// Whether the definition declares a `finished` end, without which an end it reaches off the
    /// stop and of no declared `refused` class is not told from one it has no rule for: the
    /// acceptance of a program with such an end is not known ([`ends_acceptance_of`], reason
    /// `no-finished-end`), while ends at the stop and declared `refused` ends still decide it.
    /// None by default.
    fn declares_finished_end(&self) -> bool {
        false
    }

    /// Check a `rejected` answer's `refused` (`{end, reason}`) against the definition before it
    /// is compared: `end` an item of a declared refused end, `reason` a document at that end's
    /// reason type. The value is its canonical document, `{end, reason}` (`reason` null where it
    /// is not stated), which a lock row holds where it was compared. `Err` makes the answer
    /// malformed, naming the part.
    ///
    /// # Errors
    ///
    /// Why `refused` names no refusal of the definition; by default, that the front end reads no
    /// declared end.
    fn read_refusal(&self, refused: &Value) -> Result<Value, String> {
        let _ = refused;
        Err("this front end reads no declared end, so it cannot read `refused`".to_owned())
    }

    /// [`Self::read_refusal`] of an answer of `implementation`, for a front end whose reading
    /// depends on the implementation (kink-flow's own: a K flow's `refused.reason`, read as K
    /// text); by default, [`Self::read_refusal`].
    ///
    /// # Errors
    ///
    /// As [`Self::read_refusal`].
    fn read_refusal_of(
        &self,
        implementation: &ImplementationSection,
        refused: &Value,
    ) -> Result<Value, String> {
        let _ = implementation;
        self.read_refusal(refused)
    }

    /// The document of the reason of `canonical`, a canonical refusal ([`Self::read_refusal`]),
    /// for a reader of the row, where the front end writes its reason as text and the reason's
    /// value has a document (kink-flow's own: a string's, `crate::declared_ends::string_document`);
    /// `None` by default, where the canonical reason is already the document. It is reported,
    /// never compared: the canonical document, which a lock row holds, is unchanged.
    fn refusal_reason_document(&self, canonical: &Value) -> Option<Value> {
        let _ = canonical;
        None
    }

    /// Compare the definition's ends with a mutant's ends of one program under one `end`
    /// projection of the flow ([`EndsQuestion`]), for `run`'s judgement of a kill under it
    /// ([`crate::projected`]): equal when the two sets of ends are equal under the projection's
    /// cells and views (its views evaluated at both sides in the projection's one observer),
    /// different with the first difference otherwise, inconclusive where a view's evaluation is
    /// undecided or a side cannot be read. Never a difference that is not one: `run` counts a
    /// difference as a kill.
    ///
    /// # Errors
    ///
    /// Why the front end cannot compare ends under the projection; by default, that it compares
    /// none. `run` makes the program `unknown` under the projection, with the error as its reason.
    fn compare_ends(&self, question: &EndsQuestion<'_>) -> Result<EndsJudged, String> {
        let _ = question;
        Err("this front end compares no ends under a projection".to_owned())
    }

    /// Whether the front end compares two answers' cells ([`Self::compare_answers`]). A check
    /// with two implementation subjects under an `end` projection is a declaration `compare`
    /// refuses before anything runs where it does not ([`checks_compare`], stage `check`, reason
    /// `unsupported-front-end`), so no two answers are reported as compared where nothing was.
    /// False by default: a front end that compares an answer only with the definition's ends.
    fn compares_answer_cells(&self) -> bool {
        false
    }

    /// Compare the cells of two implementations' answers under their views of one projection
    /// ([`AnswersQuestion`], "Checks between subjects" in [`claims`]), as [`Self::compare`]
    /// compares an answer's cells with the definition's end: equal, different with the first
    /// difference (its format [`ANSWERS_DIFFERENCE_FORMAT`], `at = "cell"`, the sides named
    /// `first` and `second`), or not compared. Asked only of a front end that
    /// [`Self::compares_answer_cells`]; by default unsupported, an error.
    ///
    /// # Errors
    ///
    /// A failure of the comparison itself, which fails the command; by default, that the front
    /// end compares no two answers' cells.
    fn compare_answers(&self, question: &AnswersQuestion<'_>) -> Result<Judged, String> {
        let _ = question;
        Err(claims::NO_ANSWER_COMPARISON.to_owned())
    }

    /// Compare two `rejected` answers' refusals ([`AnswerRefusals`]) on the parts both state,
    /// as [`Self::judge_refusal`] compares one with the definition's ends: the refused ends, and
    /// their reasons where both state one. By default from their canonical documents
    /// ([`Self::read_refusal_of`]): two ends of other names differ, and two reasons agree where
    /// their documents are one and are not decided otherwise (a document's spelling is the front
    /// end's, so two documents may be one value), which is status 3, never a pass.
    ///
    /// # Errors
    ///
    /// A failure of the comparison itself, which fails the command.
    fn judge_answer_refusals(
        &self,
        question: &AnswerRefusals<'_>,
    ) -> Result<RefusalJudged, String> {
        let [first, second] = question.canonical;
        if first["end"] != second["end"] {
            return Ok(RefusalJudged::Different(json!({
                "format": ANSWERS_DIFFERENCE_FORMAT,
                "at": "refused",
                "first": first,
                "second": second,
            })));
        }
        Ok(
            if first["reason"].is_null() || second["reason"].is_null() || first == second {
                RefusalJudged::Agree
            } else {
                RefusalJudged::Undecided(
                    "the two reasons are other documents, and this front end does not decide \
                     whether two documents are one value"
                        .to_owned(),
                )
            },
        )
    }

    /// Compare a `rejected` answer's `refused` with each of the definition's ends (every one of
    /// them rejected), on the parts of their declared class both state ([`RefusalJudged`]).
    ///
    /// # Errors
    ///
    /// A failure of the comparison itself, which fails the command.
    fn judge_refusal(&self, question: &RefusalQuestion<'_>) -> Result<RefusalJudged, String> {
        let _ = question;
        Err("this front end compares no refusal".to_owned())
    }
}

/// The format of a difference between two implementations' answers ([`claims`]): `{format,
/// at, first, second}`, `at` naming what differs (`accepts`, whether each accepts; `end`, the
/// words of two ends; `refused`, two refusals; `cell`, with `cell`, a compared cell) and each
/// side's part, `first` the subject first in the check's order and `second` the other.
pub const ANSWERS_DIFFERENCE_FORMAT: &str = "kink-answers/1";

/// One question to the front end ([`Vocabulary::compare_answers`]): the cells of two
/// implementations' answers on one program, under their views of one projection.
pub struct AnswersQuestion<'a> {
    /// The two implementations, the first in the check's order then the other.
    pub implementations: [&'a ImplementationSection; 2],
    /// The view, the first's view of the projection.
    pub view: &'a ViewSection,
    /// Each answer's `cells`, as its implementation wrote them; [`Vocabulary::read_answer`]
    /// accepted both.
    pub cells: [&'a Value; 2],
    /// The cells the corpus's ends leave out, by the front end's cell names.
    pub not_compared: &'a [String],
}

/// One question to the front end ([`Vocabulary::judge_answer_refusals`]): the refusals of two
/// `rejected` answers on one program, each as written and as its canonical document.
pub struct AnswerRefusals<'a> {
    /// The two implementations, the first in the check's order then the other.
    pub implementations: [&'a ImplementationSection; 2],
    /// Each answer's `refused`, as written.
    pub written: [&'a Value; 2],
    /// Each answer's canonical `refused` ([`Vocabulary::read_refusal_of`]).
    pub canonical: [&'a Value; 2],
}

/// One question to the front end for `run` ([`Vocabulary::compare_ends`]): the definition's ends
/// and a mutant's ends of one program, compared under one `end` projection of the flow.
pub struct EndsQuestion<'a> {
    /// The projection, as the flow declares it (its `compare` in the front end's spelling).
    pub projection: &'a ProjectionSection,
    /// The definition's ends, final configurations of the K kink judges as its result slot
    /// compares them: each cell of `not_compared` replaced by `\top` of its sort, the counter
    /// erased.
    pub baseline: &'a BTreeSet<Pattern>,
    /// The mutant's ends, every one of them (the mutant's run is complete), projected as the
    /// definition's are; each is data under the definition.
    pub mutant: &'a BTreeSet<Pattern>,
    /// The cells the corpus's ends leave out, by K cell name.
    pub not_compared: &'a [String],
}

/// The front end's comparison of two sets of ends under a projection ([`EndsQuestion`]).
#[derive(Clone, Debug, PartialEq)]
pub enum EndsJudged {
    /// The sets of ends are equal under the projection.
    Equal,
    /// They differ: the first difference (the front end's document).
    Different(Value),
    /// The comparison does not conclude: why.
    Inconclusive(String),
}

/// One question to the front end: a `rejected` answer's `refused` against the definition's ends
/// on a program the definition rejects at every end ([`Vocabulary::judge_refusal`]).
pub struct RefusalQuestion<'a> {
    /// The answer's `refused`, as written; [`Vocabulary::read_refusal`] accepted it.
    pub refused: &'a Value,
    /// The definition's ends, as [`Question::ends`].
    pub ends: &'a BTreeSet<Pattern>,
    /// The cells the corpus's ends leave out, by K cell name.
    pub not_compared: &'a [String],
}

/// The front end's comparison of an answer's refusal with the definition's ends, on the parts of
/// their declared class both state (krs: an end's `class`, `end` and `reason`).
#[derive(Clone, Debug, PartialEq)]
pub enum RefusalJudged {
    /// It agrees with every end.
    Agree,
    /// It agrees with no end: the first difference (the front end's document).
    Different(Value),
    /// It agrees with some ends and not others: one answer against several ends is inclusion.
    SeveralEnds(String),
    /// A comparison could not conclude.
    Undecided(String),
}

/// The format of an acceptance difference ([`acceptance_difference`]).
pub const ACCEPTS_DIFFERENCE_FORMAT: &str = "kink-accepts/1";

/// Whether the definition accepts a program, from its baseline's ends: every end accepted (one
/// reached at the corpus's stop, or of a declared `finished` class), every end rejected (of a
/// declared `refused` class, or, where the definition declares a `finished` end, `none`: no
/// declared end holds where no rule applies), or why neither is known.
#[derive(Clone, Debug, PartialEq)]
pub enum Acceptance {
    Accepted,
    Rejected,
    NotCompared(NotCompared),
}

/// The detail of [`NotCompared::NoFinishedEnd`] for the run `side` names.
fn no_finished_end(side: &str) -> String {
    format!(
        "an end of {side} is reached off the stop and is of no declared `refused` class, and the \
         definition declares no `finished` end: without one an end it completes is not told from \
         one it has no rule for, so whether it accepts the program is not known"
    )
}

/// The definition's acceptance of a program whose baseline ends are summarized by `summaries`
/// (a program row's `ends`, with `halt` under `[stop]` and `declared` where the definition
/// declares ends), `finished` whether the definition declares a `finished` end
/// ([`ends_acceptance_of`]).
pub(crate) fn ends_acceptance(summaries: &[Value], finished: bool) -> Acceptance {
    match ends_acceptance_of(
        summaries,
        "the definition's run",
        "one answer against both is a question of inclusion, which compare does not decide",
        finished,
    ) {
        Some(acceptance) => acceptance,
        None => Acceptance::NotCompared(NotCompared::Unreadable(
            "the baseline's record names no end".to_owned(),
        )),
    }
}

/// The definition's acceptance of a program from its program row (`row`): [`ends_acceptance`]
/// of the row's `ends`. An undefined step's pre-step configuration is final and one of those
/// ends (t02 [ruling.kore] (3)), so the listed ends are every way the run stops. The mutant's
/// side follows the same rule (`crate::projected::mutant_acceptance`). `finished`: whether the
/// definition declares a `finished` end.
pub(crate) fn row_acceptance(row: &Value, finished: bool) -> Acceptance {
    ends_acceptance(
        row["ends"].as_array().map_or(&[][..], Vec::as_slice),
        finished,
    )
}

/// [`ends_acceptance`] of the run `side` names (its reasons say whose run it is, and `several`
/// why ends of both kinds decide nothing), `None` where `summaries` is empty: the same rule, for
/// the baseline's ends and for a mutant's (`crate::projected`, a kill under an `accepts`
/// projection).
///
/// Each end is read on its own, by what decides it and nothing else:
///
/// - one reached at the stop (`halt = "stop"`) is accepted: the corpus's stop says the run
///   completed, whatever the definition declares;
/// - one of a declared `finished` class is accepted and one of a declared `refused` class is
///   rejected, by the definition's own declaration, also where it gives several refusals there
///   (`several-ends`, every end that holds refused);
/// - any other end (`none`, or no class at all) is one at which no rule applies and no declared
///   end holds. Where the definition declares a `finished` end (`finished`), a completed run
///   ends at one, so such an end is a gap: rejected. Where it declares none, nothing tells such
///   an end from one the run completed at, so its acceptance is not known
///   ([`NotCompared::NoFinishedEnd`]), unless the run's other ends already accept the program
///   on one path and reject it on another (inclusion, whatever this end is).
pub(crate) fn ends_acceptance_of(
    summaries: &[Value],
    side: &str,
    several: &str,
    finished: bool,
) -> Option<Acceptance> {
    let (mut accepted, mut rejected, mut open) = (0_usize, 0_usize, 0_usize);
    for summary in summaries {
        if summary["halt"] == "stop" {
            accepted += 1;
            continue;
        }
        match summary["declared"].as_str() {
            Some("finished") => accepted += 1,
            // Several refusals reject the program at the end as one does: each end that holds
            // there is refused.
            Some("refused" | "several-ends") => rejected += 1,
            Some("none") if finished => rejected += 1,
            Some("none") => open += 1,
            None if !finished => open += 1,
            Some(class @ ("undecided" | "overlap")) => {
                return Some(Acceptance::NotCompared(NotCompared::Undecided(format!(
                    "the class of an end of {side} is `{class}`{}: whether it accepts the \
                     program is not known",
                    summary["declared_detail"]
                        .as_str()
                        .map(|detail| format!(" ({detail})"))
                        .unwrap_or_default()
                ))));
            }
            _ => {
                return Some(Acceptance::NotCompared(NotCompared::Undecided(format!(
                    "an end of {side} has no declared class: whether it accepts the program is \
                     not known"
                ))));
            }
        }
    }
    Some(match (accepted, rejected, open) {
        (0, 0, 0) => return None,
        (1.., 1.., _) => Acceptance::NotCompared(NotCompared::SeveralEnds(format!(
            "{side} accepts the program on some path and rejects it on another: {several}"
        ))),
        (_, _, 1..) => Acceptance::NotCompared(NotCompared::NoFinishedEnd(no_finished_end(side))),
        (_, 0, 0) => Acceptance::Accepted,
        (0, _, 0) => Acceptance::Rejected,
    })
}

/// The definition's acceptance of the program whose definition side is `definition` and whose
/// baseline row is `row`; `finished`: whether the definition declares a `finished` end.
pub(super) fn definition_acceptance(
    definition: &Definition,
    row: &Value,
    finished: bool,
) -> Acceptance {
    match definition {
        Definition::Ends { .. } => row_acceptance(row, finished),
        Definition::Prefix => Acceptance::NotCompared(NotCompared::NoEnd {
            detail: "the definition's run of the program is cut by its bounds before it ends \
                     (`comparable-prefix`): whether it accepts the program is not known yet"
                .to_owned(),
            carried: false,
        }),
        Definition::None { class, .. } => Acceptance::NotCompared(NotCompared::Unreadable(
            format!("the definition's run of the program is `{class}`: it has no end"),
        )),
        // A rejection before the run is a rejection (README D2: the stage is not observed).
        Definition::Rejected { .. } => Acceptance::Rejected,
    }
}

/// An acceptance difference: `{format: "kink-accepts/1", definition, implementation}`, each side
/// `accepts`, `rejects`, or, for the implementation, what it answered instead (`horizon`: it did
/// not end; `crashed`: its run failed with kind `exit`).
pub(super) fn acceptance_difference(definition: &str, implementation: &str) -> Value {
    json!({
        "format": ACCEPTS_DIFFERENCE_FORMAT,
        "definition": definition,
        "implementation": implementation,
    })
}

/// How an answer stands to acceptance: `accepts` (`stopped`, `final`), `rejects` (`rejected`),
/// `horizon` (it has not ended); `None` for `could-not-apply`, which has its own verdict.
const fn answer_acceptance(stated: &Stated) -> Option<&'static str> {
    match &stated.end {
        StatedEnd::Ended(_) => Some("accepts"),
        StatedEnd::Rejected { .. } => Some("rejects"),
        StatedEnd::Horizon => Some("horizon"),
        StatedEnd::CouldNotApply(_) => None,
    }
}

/// The verdict of a view judged by acceptance (an acceptance view, or an end view of a program
/// the definition refuses at every end), on an answer that is not `could-not-apply`: `equal`
/// where both sides accept, or both reject and agree on the refusal's parts both state
/// (`refusal`, the front end's comparison where the answer states `refused`, and `refused`,
/// its canonical document, which the row then holds); `different` otherwise, naming both
/// sides. It compares no cell, so its `distance` is null.
pub(super) fn acceptance_row(
    view: &ViewSection,
    definition: &Acceptance,
    stated: &Stated,
    refusal: Option<&(Value, RefusalJudged)>,
) -> Value {
    let mut row = view_row(view);
    let definition = match definition {
        Acceptance::NotCompared(reason) => {
            not_compared_row(&mut row, reason);
            return row;
        }
        Acceptance::Accepted => "accepts",
        Acceptance::Rejected => "rejects",
    };
    let answer = answer_acceptance(stated).unwrap_or("could-not-apply");
    if definition != answer {
        row["verdict"] = json!("different");
        row["difference"] = acceptance_difference(definition, answer);
        return row;
    }
    match refusal {
        None => row["verdict"] = json!("equal"),
        Some((refused, RefusalJudged::Agree)) => {
            row["verdict"] = json!("equal");
            row["refused"] = refused.clone();
        }
        Some((_, RefusalJudged::Different(difference))) => {
            row["verdict"] = json!("different");
            row["difference"] = difference.clone();
        }
        Some((_, RefusalJudged::SeveralEnds(detail))) => {
            not_compared_row(&mut row, &NotCompared::SeveralEnds(detail.clone()));
        }
        Some((_, RefusalJudged::Undecided(detail))) => {
            not_compared_row(&mut row, &NotCompared::Undecided(detail.clone()));
        }
    }
    row
}

/// The row of an acceptance view on a program whose implementation run crashed (a failure of
/// kind `exit`: it exited with a failure status or a signal ended it): `different`, the implementation side `crashed`, where the definition
/// states its acceptance (README D1: a crash on a program the definition accepts or rejects is
/// a defect of the implementation on it, a function of the binary and the request); `None`
/// where it does not, so the view has no verdict, as on every other failure.
pub(super) fn crashed_row(view: &ViewSection, definition: &Acceptance) -> Option<Value> {
    let definition = match definition {
        Acceptance::Accepted => "accepts",
        Acceptance::Rejected => "rejects",
        Acceptance::NotCompared(_) => return None,
    };
    let mut row = view_row(view);
    row["verdict"] = json!("different");
    row["difference"] = acceptance_difference(definition, "crashed");
    Some(row)
}

/// One channel a request asks for (`observe.channels[i]`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AskedChannel {
    /// The channel's name in `[observe]`.
    pub name: String,
    /// The number of indices from 0 the answer is asked to state: the number of elements the
    /// definition's channel holds where it is open after them, one more where it is closed.
    pub positions: u64,
}

/// One question to the front end: an answer's `observations` against the definition's values,
/// under every trace view of one implementation.
pub struct TraceQuestion<'a> {
    pub implementation: &'a ImplementationSection,
    /// The channels the request asked for, in its order: every channel a trace view of the
    /// implementation names.
    pub channels: &'a [AskedChannel],
    /// The answer's `observations`, as the implementation wrote it. kink-flow has checked only
    /// that it is an object whose `channels` are objects named, once each, exactly as the
    /// request's are; everything else of the record is the front end's to read.
    pub observations: &'a Value,
    /// The definition's side: the values of the baseline run's channels, found by name. It
    /// holds every channel of `channels`, and may hold others. An element is the K the run
    /// read (`Element::Content`), the front end's own document of it (`Element::Evaluated`) or
    /// undecided; a channel ends closed or open ([`ChannelValues::ending`]).
    pub definition: &'a [ChannelValues],
}

/// The front end's reading of an answer's `observations` ([`Vocabulary::judge_trace`]).
#[derive(Clone, Debug, PartialEq)]
pub enum TraceAnswer {
    /// The record is no record of the channels asked: why, naming the place in the document.
    Malformed(String),
    /// One comparison per trace view of the implementation, in the declaration's order.
    Judged(Vec<TraceJudged>),
}

/// The front end's comparison of one trace view: what the two sides' elements at equal indices
/// show. The verdict, its status and its words are kink-flow's ([`judged_row`]).
#[derive(Clone, Debug, PartialEq)]
pub enum TraceJudged {
    /// No decided difference: for each channel of the view, in the view's order, how far the two
    /// sides agree.
    Agree(Vec<ChannelAgreed>),
    /// They differ, first here.
    Different(TraceDifference),
    /// Before any difference an element of one side is not decided: the detail names the
    /// channel, the index and the side.
    Undecided(String),
}

/// How far the two sides of one channel agree ([`TraceJudged::Agree`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChannelAgreed {
    pub channel: String,
    /// The number of elements compared and equal, from index 0; a closure is not counted.
    pub elements: u64,
    pub reach: TraceReach,
}

/// Where the comparison of one channel ended without a difference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TraceReach {
    /// Both sides close the channel after the same elements, by the same closure.
    Closed,
    /// After the elements that agree, some side states nothing further (its channel is open
    /// there). `implementation` is the answer's own reason where its channel is open there;
    /// `None` where it states more, or closes there. Whether the definition's channel is open
    /// there is kink-flow's to read, from the values it gave.
    Bounded { implementation: Option<String> },
}

/// The first difference of a trace view. Its document is `{format: "kink-trace/1", channel,
/// kind, index, path, definition, implementation, correspondence}`.
#[derive(Clone, Debug, PartialEq)]
pub struct TraceDifference {
    /// The channel that differs first.
    pub channel: String,
    /// What differs, in the front end's word (a value, a closure).
    pub kind: String,
    /// The index of the differing position.
    pub index: u64,
    /// Where in the element's value, for a difference of values.
    pub path: Option<String>,
    /// The definition's side there: `{element, rule, side, steps}`, or `{closed, ..}` where its
    /// channel closes there; `rule` and `side` are null for an element read at no point.
    pub definition: Value,
    /// The implementation's side there: `{element, count}`, `count` its own `depth`, or
    /// `{closed}` where its channel closes there.
    pub implementation: Value,
}

impl TraceDifference {
    /// The difference's document.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "format": TRACE_DIFFERENCE_FORMAT,
            "channel": self.channel,
            "kind": self.kind,
            "index": self.index,
            "path": self.path,
            "definition": self.definition,
            "implementation": self.implementation,
            "correspondence": CORRESPONDENCE,
        })
    }
}
