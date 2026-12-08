//! kink's judgement of a candidate witness, as a k-rust-fuzz witness filter (fz26
//! FZ-COMPARABLE-B).
//!
//! kink refuses some fuzz witnesses for reasons that depend on the input: its end check (TV-01)
//! accepts valid non-wide UTF-8 for `STRING.String` (since `TERMINAL_VALUE_VERSION` v5) and for
//! nullary unhooked non-`SortBytes` token sorts (since `TERMINAL_VALUE_VERSION` v6), while keeping
//! unhooked `SortBytes` ASCII-only and refusing unsupported domain sorts such as `Float`/`MInt`,
//! invalid UTF-8 bytes, and wide payloads. Refusing
//! such a witness only after the campaign ends loses the search, so `kink-flow fuzz` runs its
//! campaign with [`KinkJudgement`] ([`k_rust_fuzz::WitnessFilter`]): each candidate hit and shrink
//! candidate is judged by the rules kink's runner judges a run by, on the same sides, and a
//! refused hit is repaired from the client's candidates ([`repair_candidates`]).
//!
//! **What is judged.** The filter reads the witness case the campaign built: each side's initial
//! configuration, the configuration and halt of every leaf and the rule of every undefined step.
//! It composes kink's own deciders, in the order kink's runner applies them to a
//! run (`kink-campaign` `Runtime::judge_with`, `judge_across`):
//! 1. the state exclusion of the baseline side's initial configuration as a route without
//!    k-rust's run lists reads it (`DefinitionExclusions::static_state_exclusion`: an
//!    implementation-chosen hook, or a function or operator whose value depends on the
//!    short-circuit reading, whatever the analysis flags), under each side's facts and
//!    definition: kink assembles every test's input from the baseline's grammar for both sides
//!    (cause `initial-state:<exclusion>`);
//! 2. the undefined-step exclusions of each side's run, under that side's facts, read by
//!    kink-native's `DefinitionExclusions::undefined_step_exclusions`, the one reading kink's own
//!    leaf predicates use: a `trivial` leaf of a `preserves-definedness` rule contradicts a claim
//!    (`preserves-definedness`), one of a rule whose result depends on the short-circuit reading
//!    is no evidence (`short-circuit-step`);
//! 3. TV-01 on every end's term under its own side's definition, with that side's collection
//!    trust and data facts (`ObservationDecider::terminal_value`; the cause is the first failing
//!    node's test, [`cause_of`], and an unhooked `SortBytes` domain value that is not ASCII is
//!    `domain-value-not-ascii`, the one refusal a repair of the holes can avoid). An end is a
//!    `stuck` leaf's term or a `trivial` leaf's: an undefined step's pre-step configuration exists
//!    and has no successor, so it is final and an end as a stuck one is (t02 [ruling.kore] (3);
//!    kink R1-UNDEF-REVERT);
//! 4. for a kill, every end's value judged under the other side's definition too, as
//!    `judge_ends` judges each side's ends (cause `cross-<test>`).
//!
//! Whether the mutant's run ends within kink's work budget is left to kink's own run (FB45-KINK):
//! the budget is a bound of polls, `max(work_factor × P, P_max)`, and a witness case records its
//! runs' states (`WitnessSide::work`), not their polls, so the filter cannot read it. v3 refused a
//! removed-end kill whose mutant run visited more states than the budget's bound of states
//! (`work-factor`); kink's confirmation now gives such a witness its `unknown`, as it gives an
//! added end that kink's run cuts, which may still kill through one-sided evidence of a
//! poll-bound mutant.
//!
//! A reach job judges the baseline alone (1 to 3, own definition); a pattern job judges only the
//! state exclusion (1): a query's stepped run stops at its first match, so the leaves the case
//! holds are not the run kink judges, and kink's own query decides about them.
//!
//! **Stack.** Every kink-native walk over a case's terms runs inside the backend's
//! `with_solver_over` with those terms, on a stack sized for them, as k-rust sizes one for a
//! request. Terms deeper than the largest stack the backend provides are refused with
//! `too-deep`, kink's name for an input past its depth limit: a function of the input under the
//! build's fixed reservation, never an overflow of the campaign's thread.
//!
//! **One verdict per case.** Each side's definition and solver are reached once, when the filter
//! is built ([`FilterSide::new`]); a side kink-native cannot reach then, or fails to reach later
//! for any reason but stack, accepts every case for the rest of the campaign, so a judgement of a
//! case before its confirmation and the judgement of the equal case after it never differ for a
//! reason outside the case (which would abort the campaign as a client defect). A stack segment
//! the host refuses is a fact of the environment: that judgement accepts too.
//!
//! **Stricter and laxer than kink.** The filter only removes candidates, and kink's own run of
//! the fragment stays the verdict (KF-T4). A difference costs a witness or leaves kink's refusal
//! to its confirmation, never a claim kink does not make:
//! - stricter: the initial-state check (1), on every definition, and the undefined-step check (2),
//!   on a definition whose short-circuit analysis flags a rule, read the analysis, where kink's
//!   runner judges each run by k-rust's `shortCircuitReadings` list of that run (kink-native
//!   `DefinitionExclusions::run_exclusion` and `state_exclusion`): a case whose runs read no
//!   skipped operand that counts is judged by kink but can be refused here, since the case
//!   k-rust-fuzz hands the filter carries no such list; and a term past the
//!   backend's depth is refused (`too-deep`) where kink's runner, judging it without a stack sized
//!   for it, may overflow instead. (Leaves kink drops as solver-refuted, `Unsat`, never reach TV-01
//!   here either: [`leaf_term`] gives a term only for a decided state, which the adapter never
//!   refutes.)
//! - laxer: a leaf whose state is not one decided term (a constrained state kink may show
//!   feasible and judge), leaf diagnostics (kink makes a diagnosed leaf incomplete), a halt
//!   outside the bridge's contract, a configuration that does not parse, a side kink-native could
//!   not reach, the mutant's single path of a one-path campaign (which is not its set of ends),
//!   a kill (removed or added end) whose mutant run kink's work budget cuts, a `trivial` leaf kink
//!   does not show to exist, everything
//!   after a pattern's first match, the run's `implementationChosenValues` list (since kink27
//!   R3-CENSUS-RUNLEVEL a definition that applies a k-rust class reaches fuzz jobs; the filter
//!   judges leaves and halts, not that list, so it can keep a witness kink refuses as
//!   `implementation-chosen-value`), and the run's `shortCircuitReadings` list (since CF-03 a
//!   definition whose short-circuit analysis flags a rule reaches fuzz jobs; a run of a flagged
//!   rule whose skipped operand is undefined need not end in that rule's `trivial` leaf, for
//!   instance when the operand is in the rule's condition, which then does not apply, so the
//!   filter can keep a witness kink refuses as `short-circuit-reading`) are left to kink's
//!   confirmation.
//!
//! **Identity.** [`KinkJudgement::id`] names [`FILTER_VERSION`] (this composition: the deciders,
//! the leaves, the cause tokens, the repair), the `KINK_IDENTITY` components it composes or
//! assumes (`terminal_value`, `data_facts`, `definition_exclusion`, `execution_request` and
//! `k_rust_revision`). It never names `kink_build`, which changes with every rebuild of an
//! identical filter, nor the flow's work budget, which no step reads since v4.
//!
//! **Memory.** The filter keeps each side's kink load (a backend and its parsed KORE) for the
//! whole campaign, beside the campaign's own backends: about +90 MB of peak resident memory on
//! TRIAL3's SIMPLE job (478 MB against 385-390 MB), not measurable on IMP. `--no-filter` drops
//! the loads.

use k_rust::{
    backend::{BackendError, BackendErrorKind},
    kore::{
        ast::{Definition as KoreDefinition, Pattern, Sort as KoreSort},
        parser::parse_pattern,
    },
};
use k_rust_fuzz::{
    FilterRefusal, Value, WitnessFilter,
    report::{WitnessCase, WitnessSide},
};
use kink_campaign::KINK_IDENTITY;
use kink_native::{
    bridge::{LeafTerm, leaf_term},
    data::{DataFacts, data_ends},
    exclusion::{CeilMemo, DefinitionExclusions, Exclusion, ValidatedLoad},
    execution::HaltClass,
    feasibility::TestInitialState,
    step_events::{LocalTest, NonValue, ObservationDecider},
};
use kink_pattern::SymbolSorts;
use std::collections::BTreeSet;

use crate::cli::{CommandSpelling, Verb};
use crate::results::non_value_text;

/// The version of the filter's composition: which deciders it applies to which leaves, in which
/// order, its cause tokens and its repair. Bumped when any of them changes. Its history is in git.
pub const FILTER_VERSION: &str = "kink-flow/witness-filter/v7";

/// The repair candidates a refused hit gets at most ([`repair_candidates`]).
const REPAIR_CANDIDATES: usize = 2;

/// The cause of a TV-01 refusal a repair of the String holes can avoid ([`repairable`]).
pub const NOT_ASCII: &str = "domain-value-not-ascii";

/// The job a filter judges for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FilterJob {
    /// A kill: both sides.
    Kill,
    /// A reach: the baseline alone.
    Reach,
    /// A pattern: the baseline's state exclusion alone.
    Pattern,
}

/// What a guarded call on a side gave ([`FilterSide::values`], [`FilterSide::state_exclusion`]).
enum Guarded<T> {
    /// Its result.
    Done(T),
    /// The terms are deeper than the largest stack the backend provides (`too-deep`).
    TooDeep,
    /// The side was not reached: the judgement accepts.
    Unreached,
}

/// One side as the filter judges it: kink's load of it and the exclusions read from it, its
/// symbol sorts, its data facts under the campaign's assumed names, and whether kink-native
/// reaches its definition and solver.
pub struct FilterSide {
    load: ValidatedLoad,
    sorts: SymbolSorts,
    data: DataFacts,
    /// Reached at construction, and on every guarded call since; once `false`, every judgement
    /// of the side accepts for the rest of the campaign (module documentation, "One verdict per
    /// case").
    reachable: bool,
    /// The ceil-theory judgements of the state exclusions judged on the side's definition, the
    /// one its backend selects for the default module on every call.
    ceil_memo: CeilMemo,
}

impl FilterSide {
    /// The side of `load` with the data facts `data`, its definition and solver reached once.
    #[must_use]
    pub fn new(load: ValidatedLoad, data: DataFacts) -> Self {
        let sorts = SymbolSorts::from_definition(&load.kore);
        let mut side = Self {
            load,
            sorts,
            data,
            reachable: true,
            ceil_memo: CeilMemo::default(),
        };
        side.reachable = side
            .load
            .backend
            .with_solver(None, |_, _| Ok::<_, BackendError>(()))
            .is_ok();
        side
    }

    /// Whether kink-native reached the side's definition and solver.
    #[must_use]
    pub const fn reachable(&self) -> bool {
        self.reachable
    }

    /// The side's data facts recomputed under `assume_joined` (in the K spelling) on its own
    /// load (the campaign's names, when the command line adds names the flow lacks), printing
    /// names in the front end's spelling `spelling`.
    ///
    /// # Errors
    ///
    /// The backend's refusal to select the side's definition.
    pub fn recompute_data(
        &mut self,
        assume_joined: &[String],
        spelling: &kink_native::data::SentenceNames,
    ) -> Result<(), String> {
        let selected = self
            .load
            .backend
            .select_definition(None)
            .map_err(|error| error.to_string())?;
        self.data = DataFacts::spelled(&selected, assume_joined, spelling.clone());
        Ok(())
    }

    /// The exclusions read from the side's load.
    #[must_use]
    pub const fn exclusions(&self) -> &DefinitionExclusions {
        &self.load.exclusions
    }

    /// The parsed KORE of the side.
    #[must_use]
    pub const fn kore(&self) -> &KoreDefinition {
        &self.load.kore
    }

    /// `result` of a guarded call, its error read as the module documentation says.
    fn guarded<T>(&mut self, result: Result<T, BackendError>) -> Guarded<T> {
        match result {
            Ok(value) => Guarded::Done(value),
            Err(error) => match error.kind() {
                Some(BackendErrorKind::InsufficientStack) => Guarded::TooDeep,
                Some(BackendErrorKind::StackSegmentRefused) => Guarded::Unreached,
                _ => {
                    self.reachable = false;
                    Guarded::Unreached
                }
            },
        }
    }

    /// The state exclusion of `initial` on this side, by name, if any.
    fn state_exclusion(&mut self, initial: &Pattern) -> Guarded<Option<&'static str>> {
        if !self.reachable {
            return Guarded::Unreached;
        }
        let exclusions = &self.load.exclusions;
        let memo = &mut self.ceil_memo;
        let result = self
            .load
            .backend
            .with_solver_over(None, &[initial], |definition, _| {
                Ok::<_, BackendError>(
                    exclusions
                        .static_state_exclusion_memoized(definition, initial, memo)
                        .map(Exclusion::name),
                )
            });
        self.guarded(result)
    }

    /// The terminal value of each of `terms` under this side's definition, or why it has none
    /// (with whether a repair of the holes can avoid it, [`repairable`]).
    fn values(&mut self, initial: &Pattern, terms: &[Pattern]) -> Guarded<Vec<Judged>> {
        if !self.reachable {
            return Guarded::Unreached;
        }
        let trusted = self.load.exclusions.collections_trusted();
        let own = data_ends(&self.data);
        let patterns: Vec<&Pattern> = std::iter::once(initial).chain(terms).collect();
        let result = self
            .load
            .backend
            .with_solver_over(None, &patterns, |definition, solver| {
                let decider =
                    ObservationDecider::new(definition, solver, TestInitialState::of_test(initial))
                        .trusting_collections(trusted)
                        .judging_data(own, own);
                // A host's refusal of a stack a judgement needed is no answer about the terms.
                Ok::<_, BackendError>(decider.host_refusal_during(|| {
                    terms
                        .iter()
                        .map(|term| match decider.terminal_value(term) {
                            Some(value) => Judged::Value(value),
                            None => {
                                decider
                                    .first_non_value(term)
                                    .map_or(Judged::Changed, |failure| {
                                        let hook = |name: &str| {
                                            definition.sorts().get(name).map(|info| {
                                                info.hook.as_ref().map(ToString::to_string)
                                            })
                                        };
                                        let repairable = repairable(&failure, &hook);
                                        Judged::NoValue(Box::new(failure), repairable)
                                    })
                            }
                        })
                        .collect::<Vec<_>>()
                }))
            });
        match self.guarded(result) {
            Guarded::Done(Ok(judged)) => Guarded::Done(judged),
            Guarded::Done(Err(_)) | Guarded::Unreached => Guarded::Unreached,
            Guarded::TooDeep => Guarded::TooDeep,
        }
    }
}

/// What one side's decider says of one term ([`FilterSide::values`]).
enum Judged {
    /// Its terminal value.
    Value(Pattern),
    /// It has none: the first failing node, and whether a repair of the holes can avoid it.
    NoValue(Box<NonValue>, bool),
    /// It has a value, but not itself (the cross judgement asks for the term itself): no node
    /// fails, the canonical value differs.
    Changed,
}

/// Whether `failure` is a domain value that fails only because its bytes are not ASCII: an
/// unhooked `SortBytes` domain value (`hook`, which reads the definition's sort table), whose
/// ASCII values have a trusted injective codec (kink-native's TV-01; `STRING.String` and nullary
/// unhooked non-`SortBytes` token sorts accept all valid UTF-8 since `TERMINAL_VALUE_VERSION` v6).
/// A `Float` or `MInt` domain value, or an invalid UTF-8 payload, is refused for every value (a
/// hooked `Bytes` value has a codec; only a payload outside its sort's form, which k-rust never
/// stores, is refused), and no repair helps.
fn repairable(failure: &NonValue, hook: &dyn Fn(&str) -> Option<Option<String>>) -> bool {
    let Pattern::DomainValue {
        sort: KoreSort::Application { name, arguments },
        value,
    } = &failure.node
    else {
        return false;
    };
    arguments.is_empty()
        && name == "SortBytes"
        && !value.as_bytes().is_ascii()
        && hook(name).is_some_and(|hook| hook.is_none())
}

/// The cause token of a term that has no terminal value, by the test its first failing node
/// fails; a domain value a repair can avoid is [`NOT_ASCII`].
const fn cause_of(test: LocalTest, repairable: bool) -> &'static str {
    match test {
        LocalTest::IdentitySafeDomainValue if repairable => NOT_ASCII,
        LocalTest::TermKind => "term-kind",
        LocalTest::IdentitySafeDomainValue => "domain-value",
        LocalTest::CanonicalInjection => "injection",
        LocalTest::DeclaredSymbol => "undeclared-symbol",
        LocalTest::FreeConstructor => "not-constructor",
        LocalTest::OverloadData => "overload-not-data",
        LocalTest::Arity => "arity",
        LocalTest::CanonicalFreezer => "freezer-not-canonical",
        LocalTest::TrustedCollections => "collection-untrusted",
        LocalTest::CollectionSort
        | LocalTest::Ground
        | LocalTest::NaturalCollection
        | LocalTest::DistinctEntries => "collection-shape",
    }
}

/// A refusal, with whether [`repair_candidates`] can avoid it.
struct Refused {
    refusal: FilterRefusal,
    repairable: bool,
}

impl Refused {
    fn new(cause: impl Into<String>, detail: String, remedy: &str) -> Self {
        Self {
            refusal: FilterRefusal {
                cause: cause.into(),
                detail,
                remedy: Some(remedy.to_owned()),
            },
            repairable: false,
        }
    }

    /// The `too-deep` refusal of the `role` side's terms.
    fn too_deep(role: &str) -> Self {
        Self::new(
            "too-deep",
            format!(
                "the {role}'s terms are nested deeper than the largest stack the backend provides \
                 for one operation"
            ),
            DEEP_REMEDY,
        )
    }
}

/// The remedy of a refusal by kink's end check.
const VALUE_REMEDY: &str = "kink compares only ends whose every node has a definition-independent \
                            value (TV-01): constructors, normal-form injections, canonical Int and \
                            Bool values, valid UTF-8 strings and non-Bytes hookless tokens, \
                            hooked Bytes values (or ASCII unhooked Bytes), and trusted \
                            collections; choose a template or hole range whose runs end on such \
                            values (an ASCII token hole needs `choices`, or the repair the filter \
                            tries)";

/// The remedy of a refusal by an exclusion, naming the run command as `spelling` spells it.
fn exclusion_remedy(spelling: &dyn CommandSpelling) -> String {
    format!(
        "kink excludes such a run from every comparison ({} gives the program the exclusion as \
         its cause); choose a template whose runs avoid it",
        spelling.verb(Verb::Run)
    )
}

/// The remedy of a refusal of terms too deep.
const DEEP_REMEDY: &str = "choose a smaller hole range or a template whose runs build shallower \
                           terms";

/// kink's judgement of a candidate witness (module documentation).
pub struct KinkJudgement {
    job: FilterJob,
    baseline: FilterSide,
    mutant: Option<FilterSide>,
    id: String,
    /// The remedy of a refusal by an exclusion ([`Self::with_spelling`]).
    exclusion_remedy: String,
}

impl KinkJudgement {
    /// The filter of `job` on `baseline` (and `mutant` for a kill).
    #[must_use]
    pub fn new(job: FilterJob, baseline: FilterSide, mutant: Option<FilterSide>) -> Self {
        let component = |key: &str| {
            KINK_IDENTITY
                .iter()
                .find(|component| component.key == key)
                .map_or("", |component| component.value)
        };
        let id = format!(
            "{FILTER_VERSION};terminal_value={};data_facts={};definition_exclusion={};\
             execution_request={};k_rust_revision={}",
            component("terminal_value"),
            component("data_facts"),
            component("definition_exclusion"),
            component("execution_request"),
            component("k_rust_revision"),
        );
        Self {
            job,
            baseline,
            mutant,
            id,
            exclusion_remedy: exclusion_remedy(&crate::cli::KinkFlowSpelling),
        }
    }

    /// This filter with its remedies naming the commands as `spelling` spells them (kink-flow's
    /// own by default).
    #[must_use]
    pub fn with_spelling(mut self, spelling: &dyn CommandSpelling) -> Self {
        self.exclusion_remedy = exclusion_remedy(spelling);
        self
    }

    /// The baseline side.
    #[must_use]
    pub const fn baseline(&self) -> &FilterSide {
        &self.baseline
    }

    /// The state exclusion of `initial` on any side the job reads, as `(side, exclusion)`, for
    /// the job's setup check of the anchors.
    pub fn initial_exclusion(&mut self, initial: &Pattern) -> Option<(&'static str, &'static str)> {
        if let Guarded::Done(Some(exclusion)) = self.baseline.state_exclusion(initial) {
            return Some(("baseline", exclusion));
        }
        let mutant = self
            .mutant
            .as_mut()
            .filter(|_| self.job == FilterJob::Kill)?;
        match mutant.state_exclusion(initial) {
            Guarded::Done(Some(exclusion)) => Some(("mutant", exclusion)),
            _ => None,
        }
    }

    /// Every refusal kink's rules give `case` (module documentation), in the order kink applies
    /// them; the first is the case's verdict, and a repair is tried only when every one is
    /// repairable.
    fn refusals(&mut self, case: &WitnessCase) -> Vec<Refused> {
        let remedy = self.exclusion_remedy.clone();
        let mut refusals = Vec::new();
        let Some(Ok(initial)) = case
            .sides
            .first()
            .map(|side| parse_pattern(&side.initial_configuration))
        else {
            return refusals;
        };
        // 1. The state exclusion of the baseline's initial configuration, under each side's facts.
        let kill = self.job == FilterJob::Kill;
        let mutant = self.mutant.as_mut().filter(|_| kill);
        for (role, side) in std::iter::once(("baseline", &mut self.baseline))
            .chain(mutant.map(|mutant| ("mutant", mutant)))
        {
            match side.state_exclusion(&initial) {
                Guarded::Done(Some(exclusion)) => refusals.push(Refused::new(
                    format!("initial-state:{exclusion}"),
                    format!(
                        "the initial configuration has kink's exclusion {exclusion} on the \
                         {role}'s definition"
                    ),
                    &remedy,
                )),
                Guarded::TooDeep => refusals.push(Refused::too_deep(role)),
                Guarded::Done(None) | Guarded::Unreached => {}
            }
        }
        if self.job == FilterJob::Pattern {
            return refusals;
        }
        // 2 and 3, each side under its own facts and definition.
        let baseline = judge_side(
            "baseline",
            &case.sides[0],
            &mut self.baseline,
            &initial,
            &remedy,
            &mut refusals,
        );
        let pair = match (kill, self.mutant.as_mut(), case.sides.get(1)) {
            (true, Some(mutant), Some(side)) => Some((mutant, side)),
            _ => None,
        };
        let Some((mutant, mutant_case)) = pair else {
            return refusals;
        };
        let mutant_values = judge_side(
            "mutant",
            mutant_case,
            mutant,
            &initial,
            &remedy,
            &mut refusals,
        );
        // 4. Each side's values under the other side's definition.
        if let Some(values) = &baseline {
            cross(
                "baseline",
                values,
                "mutant",
                mutant,
                &initial,
                &mut refusals,
            );
        }
        if let Some(values) = &mutant_values {
            cross(
                "mutant",
                values,
                "baseline",
                &mut self.baseline,
                &initial,
                &mut refusals,
            );
        }
        refusals
    }
}

/// Push the refusals of `side`'s run, the `role` side's, by its undefined steps and by TV-01
/// under its own `facts`, onto `refusals`; the values of its ends that have one (`None` when the
/// side was not reached or its terms are too deep, which leaves no value to judge across).
fn judge_side(
    role: &str,
    side: &WitnessSide,
    facts: &mut FilterSide,
    initial: &Pattern,
    remedy: &str,
    refusals: &mut Vec<Refused>,
) -> Option<Vec<Pattern>> {
    undefined_steps(role, side, facts.exclusions(), remedy, refusals);
    let ends = ends(side, &facts.sorts);
    let terms: Vec<Pattern> = ends.iter().map(|(_, term)| term.clone()).collect();
    let judged = match facts.values(initial, &terms) {
        Guarded::Done(judged) => judged,
        Guarded::TooDeep => {
            refusals.push(Refused::too_deep(role));
            return None;
        }
        Guarded::Unreached => return None,
    };
    let mut values = Vec::new();
    for ((leaf, _), judged) in ends.iter().zip(judged) {
        match judged {
            Judged::Value(value) => values.push(value),
            Judged::NoValue(failure, repairable) => refusals.push(Refused {
                repairable,
                ..Refused::new(
                    cause_of(failure.test, repairable),
                    format!(
                        "the {role}'s leaf {leaf} has no value kink can compare: {}",
                        non_value_text(&failure)
                    ),
                    VALUE_REMEDY,
                )
            }),
            Judged::Changed => {}
        }
    }
    Some(values)
}

/// The ends of `side` whose state is one decided term, with their index: its `stuck` leaves and
/// its `trivial` ones, an undefined step's pre-step configuration being final as a stuck one is
/// (t02 [ruling.kore] (3)).
fn ends(side: &WitnessSide, sorts: &SymbolSorts) -> Vec<(usize, Pattern)> {
    side.final_configurations
        .iter()
        .zip(&side.halts)
        .enumerate()
        .filter_map(|(index, (state, halt))| {
            let halt = HaltClass::from_output(*halt);
            if !matches!(halt, HaltClass::Stuck | HaltClass::Trivial) {
                return None;
            }
            let state = parse_pattern(state).ok()?;
            match leaf_term(&state, halt, sorts) {
                Ok(LeafTerm::Term(term)) => Some((index, term)),
                _ => None,
            }
        })
        .collect()
}

/// Push the refusals of `side`'s run by its undefined steps, under its own `exclusions`
/// (`DefinitionExclusions::undefined_step_exclusions`, kink's one reading of them), onto
/// `refusals`.
fn undefined_steps(
    role: &str,
    side: &WitnessSide,
    exclusions: &DefinitionExclusions,
    remedy: &str,
    refusals: &mut Vec<Refused>,
) {
    let steps = side
        .halts
        .iter()
        .zip(&side.undefined_rules)
        .enumerate()
        .filter(|(_, (halt, _))| HaltClass::from_output(**halt) == HaltClass::Trivial)
        .filter_map(|(index, (_, rule))| Some((index, rule.as_ref()?)));
    for (index, rule) in steps {
        for exclusion in exclusions.undefined_step_exclusions(rule) {
            refusals.push(match exclusion {
                Exclusion::ContradictedClaim => Refused::new(
                    "preserves-definedness",
                    format!(
                        "the {role}'s leaf {index} is an undefined step of rule {rule}, written \
                         preserves-definedness: the run contradicts the claim, so kink takes no \
                         evidence from it"
                    ),
                    remedy,
                ),
                other => Refused::new(
                    if other == Exclusion::ShortCircuitReading {
                        "short-circuit-step".to_owned()
                    } else {
                        format!("undefined-step:{}", other.name())
                    },
                    format!(
                        "the {role}'s leaf {index} is an undefined step of rule {rule}, whose \
                         result depends on whether a short-circuit operator skips an undefined \
                         operand"
                    ),
                    remedy,
                ),
            });
        }
    }
}

/// Push the refusals of `values`, the `role` side's end values, under `other`'s definition onto
/// `refusals`: each must be its own terminal value there.
fn cross(
    role: &str,
    values: &[Pattern],
    other_role: &str,
    other: &mut FilterSide,
    initial: &Pattern,
    refusals: &mut Vec<Refused>,
) {
    let judged = match other.values(initial, values) {
        Guarded::Done(judged) => judged,
        Guarded::TooDeep => {
            refusals.push(Refused::too_deep(other_role));
            return;
        }
        Guarded::Unreached => return,
    };
    for (value, judged) in values.iter().zip(judged) {
        let (cause, detail, repairable) = match judged {
            Judged::Value(own) if own == *value => continue,
            Judged::Value(_) | Judged::Changed => (
                "cross-value-differs".to_owned(),
                "its value there is another term".to_owned(),
                false,
            ),
            Judged::NoValue(failure, repairable) => (
                format!("cross-{}", cause_of(failure.test, repairable)),
                non_value_text(&failure),
                repairable,
            ),
        };
        refusals.push(Refused {
            repairable,
            ..Refused::new(
                cause,
                format!(
                    "an end of the {role} is not a value under the {other_role}'s definition: \
                     {detail}"
                ),
                VALUE_REMEDY,
            )
        });
    }
}

impl WitnessFilter for KinkJudgement {
    fn id(&self) -> String {
        self.id.clone()
    }

    fn judge(&mut self, case: &WitnessCase) -> Result<(), FilterRefusal> {
        self.refusals(case)
            .into_iter()
            .next()
            .map_or(Ok(()), |refused| Err(refused.refusal))
    }

    /// Candidates only when every refusal of the case is one a repair of the holes can avoid (an
    /// unhooked `SortBytes` domain value that is not ASCII, [`NOT_ASCII`]): none when any refusal holds
    /// whatever the holes' strings are, such as a `Float` or `MInt` end, an invalid UTF-8 `String`,
    /// or an exclusion, so that no candidate runs in vain.
    fn repair(
        &mut self,
        case: &WitnessCase,
        values: &[Value],
        _refusal: &FilterRefusal,
    ) -> Vec<Vec<Value>> {
        let refusals = self.refusals(case);
        if !refusals.is_empty() && refusals.iter().all(|refused| refused.repairable) {
            repair_candidates(values)
        } else {
            Vec::new()
        }
    }
}

/// Repair candidates for hole values whose String text kink refuses: each candidate replaces only
/// the non-ASCII characters of the `String` values in `values` (nested in `List`, `Set`, `Map` and
/// constructor values too) by ASCII letters or digits, so every length, every ASCII character and
/// the equality of equal characters is kept, and distinct strings stay distinct (a candidate that
/// would merge two is dropped, as is one under which a `Set` or a `Map`'s keys would collapse).
///
/// In order: each distinct non-ASCII character, in order of first appearance, becomes the next
/// letter or digit that no string of the values holds (so the replaced characters stay distinct
/// from each other and from every kept character while there are enough), then each non-ASCII
/// character becomes the letter its code point selects modulo 26. At most [`REPAIR_CANDIDATES`];
/// none when no String value holds a non-ASCII character.
#[must_use]
pub fn repair_candidates(values: &[Value]) -> Vec<Vec<Value>> {
    let mut texts = Vec::new();
    for value in values {
        collect_strings(value, &mut texts);
    }
    if texts.iter().all(|text| text.is_ascii()) {
        return Vec::new();
    }
    let kept: BTreeSet<char> = texts
        .iter()
        .flat_map(|text| text.chars())
        .filter(char::is_ascii)
        .collect();
    let mut free: Vec<char> = ('a'..='z')
        .chain('A'..='Z')
        .chain('0'..='9')
        .filter(|c| !kept.contains(c))
        .collect();
    if free.is_empty() {
        free = ('a'..='z').collect();
    }
    let mut order: Vec<char> = Vec::new();
    for c in texts.iter().flat_map(|text| text.chars()) {
        if !c.is_ascii() && !order.contains(&c) {
            order.push(c);
        }
    }
    let by_appearance = |c: char| {
        let index = order.iter().position(|seen| *seen == c).unwrap_or(0);
        free[index % free.len()]
    };
    let by_code_point = |c: char| {
        let offset = u8::try_from(u32::from(c) % 26).unwrap_or(0);
        char::from(b'a' + offset)
    };
    let mappings: [&dyn Fn(char) -> char; 2] = [&by_appearance, &by_code_point];
    let distinct: BTreeSet<&String> = texts.iter().collect();
    let mut candidates: Vec<Vec<Value>> = Vec::new();
    for mapping in mappings {
        if candidates.len() == REPAIR_CANDIDATES {
            break;
        }
        let replace = |text: &str| -> String {
            text.chars()
                .map(|c| if c.is_ascii() { c } else { mapping(c) })
                .collect()
        };
        let repaired: BTreeSet<String> = distinct.iter().map(|text| replace(text)).collect();
        if repaired.len() != distinct.len() {
            continue;
        }
        let Some(candidate) = values
            .iter()
            .map(|value| replace_strings(value, &replace))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        if candidate != values && !candidates.contains(&candidate) {
            candidates.push(candidate);
        }
    }
    candidates
}

/// Every `String` text in `value`, in order.
fn collect_strings(value: &Value, out: &mut Vec<String>) {
    match value {
        Value::String(text) => out.push(text.clone()),
        Value::List(items) | Value::Set(items) => {
            for item in items {
                collect_strings(item, out);
            }
        }
        Value::Map(entries) => {
            for (key, value) in entries {
                collect_strings(key, out);
                collect_strings(value, out);
            }
        }
        Value::Apply { arguments, .. } => {
            for argument in arguments {
                collect_strings(argument, out);
            }
        }
        Value::Int(_)
        | Value::Bool(_)
        | Value::Bytes(_)
        | Value::MInt { .. }
        | Value::Token { .. } => {}
    }
}

/// `value` with every `String` text replaced by `replace`; a `Set` stays sorted and a `Map`
/// sorted by key, and `None` when either would lose an element or a key.
fn replace_strings(value: &Value, replace: &dyn Fn(&str) -> String) -> Option<Value> {
    Some(match value {
        Value::String(text) => Value::String(replace(text)),
        Value::List(items) => Value::List(
            items
                .iter()
                .map(|item| replace_strings(item, replace))
                .collect::<Option<_>>()?,
        ),
        Value::Set(items) => {
            let replaced: BTreeSet<Value> = items
                .iter()
                .map(|item| replace_strings(item, replace))
                .collect::<Option<_>>()?;
            if replaced.len() != items.len() {
                return None;
            }
            Value::Set(replaced.into_iter().collect())
        }
        Value::Map(entries) => {
            let replaced: std::collections::BTreeMap<Value, Value> = entries
                .iter()
                .map(|(key, value)| {
                    Some((
                        replace_strings(key, replace)?,
                        replace_strings(value, replace)?,
                    ))
                })
                .collect::<Option<_>>()?;
            if replaced.len() != entries.len() {
                return None;
            }
            Value::Map(replaced.into_iter().collect())
        }
        Value::Apply { symbol, arguments } => Value::Apply {
            symbol: symbol.clone(),
            arguments: arguments
                .iter()
                .map(|argument| replace_strings(argument, replace))
                .collect::<Option<_>>()?,
        },
        other => other.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::{
        backend::{Backend, BackendOptions, HaltReasonOutput},
        kore::parser::parse_definition,
    };
    use k_rust_fuzz::{
        OutcomeClass,
        report::{DefinitionRole, KillKind, Reaching},
    };

    /// Two constructors of one sort, `a` and `b`, a hooked String sort, an unhooked token sort,
    /// and an unhooked `SortBytes` sort.
    const DEFINITION: &str = r#"[]
        module MAIN
            sort SortS{} []
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortTok{} [hasDomainValues{}()]
            sort SortBytes{} [hasDomainValues{}()]
            symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
            symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
        endmodule []"#;

    /// [`DEFINITION`] with a unary constructor `c`.
    const WITH_C: &str = r#"[]
        module MAIN
            sort SortS{} []
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortTok{} [hasDomainValues{}()]
            sort SortBytes{} [hasDomainValues{}()]
            symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
            symbol Lblc{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
        endmodule []"#;

    /// [`DEFINITION`] without `b`.
    const WITHOUT_B: &str = r#"[]
        module MAIN
            sort SortS{} []
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortTok{} [hasDomainValues{}()]
            sort SortBytes{} [hasDomainValues{}()]
            symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
        endmodule []"#;

    /// A side of [`DEFINITION`] whose facts name `preserves` as `preserves-definedness` rules.
    fn side(preserves: &[&str]) -> FilterSide {
        side_of(DEFINITION, preserves)
    }

    /// A side of `definition` whose facts name `preserves` as `preserves-definedness` rules.
    fn side_of(definition: &str, preserves: &[&str]) -> FilterSide {
        let kore = parse_definition(definition).expect("the test definition parses");
        let mut backend = Backend::from_definition(kore.clone(), "MAIN", BackendOptions::default())
            .expect("the test definition loads");
        let selected = backend.select_definition(None).expect("a definition");
        let data = DataFacts::of(&selected, &[]);
        let exclusions = DefinitionExclusions {
            preserves_definedness: preserves.iter().map(|id| (*id).to_owned()).collect(),
            ..DefinitionExclusions::default()
        };
        FilterSide::new(
            ValidatedLoad {
                exclusions,
                backend,
                kore,
            },
            data,
        )
    }

    fn witness_side(
        role: DefinitionRole,
        leaves: &[(&str, HaltReasonOutput, Option<&str>)],
        work: u64,
    ) -> WitnessSide {
        let rules: Vec<Option<String>> = leaves
            .iter()
            .map(|(_, _, rule)| rule.map(str::to_owned))
            .collect();
        WitnessSide {
            role,
            initial_configuration: "Lbla{}()".into(),
            final_configurations: leaves
                .iter()
                .map(|(state, ..)| (*state).to_owned())
                .collect(),
            halts: leaves.iter().map(|(_, halt, _)| *halt).collect(),
            undefined_rules: if rules.iter().any(Option::is_some) {
                rules
            } else {
                Vec::new()
            },
            work: Some(work),
        }
    }

    fn kill(baseline: WitnessSide, mutant: WitnessSide, kind: KillKind) -> WitnessCase {
        WitnessCase {
            holes: Vec::new(),
            program: None,
            config_vars: std::collections::BTreeMap::new(),
            class: OutcomeClass::Hit,
            sides: vec![baseline, mutant],
            reaching: Reaching {
                role: DefinitionRole::Mutant,
                leaf: Some(0),
                step: None,
                configuration: None,
            },
            kill: Some(kind),
            steps: Some(1),
            comparable: None,
        }
    }

    const STUCK: HaltReasonOutput = HaltReasonOutput::Stuck;
    const TRIVIAL: HaltReasonOutput = HaltReasonOutput::Trivial;

    /// S1: each side's undefined steps are judged under that side's own facts, as kink's runner
    /// judges each run under its own side's exclusions. A rule whose `preserves-definedness`
    /// claim the claim-free mutant withdrew is in the baseline's facts alone: the mutant's
    /// undefined step of it is evidence for kink, and the baseline's is not.
    #[test]
    fn each_sides_undefined_steps_are_judged_under_its_own_facts() {
        let case = |baseline_rule, mutant_rule| {
            kill(
                witness_side(
                    DefinitionRole::Baseline,
                    &[("Lblb{}()", TRIVIAL, baseline_rule)],
                    1,
                ),
                witness_side(
                    DefinitionRole::Mutant,
                    &[("Lbla{}()", TRIVIAL, mutant_rule)],
                    1,
                ),
                KillKind::AddedEnd,
            )
        };
        let mut judgement =
            KinkJudgement::new(FilterJob::Kill, side(&["claimed"]), Some(side(&[])));
        assert_eq!(judgement.judge(&case(None, Some("claimed"))), Ok(()));
        let refused = judgement
            .judge(&case(Some("claimed"), None))
            .expect_err("the baseline's claim is contradicted");
        assert_eq!(refused.cause, "preserves-definedness");
        assert!(refused.detail.contains("baseline"), "{}", refused.detail);
        // And the other way round: a rule in the mutant's facts alone.
        let mut judgement =
            KinkJudgement::new(FilterJob::Kill, side(&[]), Some(side(&["claimed"])));
        assert_eq!(judgement.judge(&case(Some("claimed"), None)), Ok(()));
        assert_eq!(
            judgement
                .judge(&case(None, Some("claimed")))
                .map_err(|refusal| refusal.cause),
            Err("preserves-definedness".to_owned())
        );
    }

    /// FB45-KINK: the filter refuses no kill for its mutant run's work, a removed end and an added
    /// one alike: kink's work budget is a bound of polls, which the case does not record, so kink's
    /// own run decides; and the filter's identity names no work budget.
    #[test]
    fn a_kill_is_never_refused_for_its_mutant_runs_work() {
        let case = |kind, baseline_work, mutant_work| {
            kill(
                witness_side(
                    DefinitionRole::Baseline,
                    &[("Lbla{}()", STUCK, None)],
                    baseline_work,
                ),
                witness_side(
                    DefinitionRole::Mutant,
                    &[("Lblb{}()", STUCK, None)],
                    mutant_work,
                ),
                kind,
            )
        };
        let mut judgement = KinkJudgement::new(FilterJob::Kill, side(&[]), Some(side(&[])));
        for kind in [KillKind::RemovedEnd, KillKind::AddedEnd] {
            assert_eq!(judgement.judge(&case(kind, 1, 99_999)), Ok(()));
        }
        assert!(!judgement.id().contains("work="), "{}", judgement.id());
        assert!(!judgement.id().contains("kink_build"));
    }

    /// The identity names the filter's composition and the kink components it composes.
    #[test]
    fn the_identity_names_the_composition_and_kinks_components() {
        let judgement = KinkJudgement::new(FilterJob::Reach, side(&[]), None);
        let id = judgement.id();
        assert!(id.starts_with(&format!("{FILTER_VERSION};")), "{id}");
        for key in [
            "terminal_value",
            "data_facts",
            "definition_exclusion",
            "execution_request",
            "k_rust_revision",
        ] {
            let value = KINK_IDENTITY
                .iter()
                .find(|component| component.key == key)
                .expect("a component")
                .value;
            assert!(
                format!("{id};").contains(&format!("{key}={value};")),
                "{id}"
            );
        }
    }

    /// TV-01 runs on each side's ends under its own definition (valid UTF-8 `SortString` and
    /// unhooked `SortTok` ends pass, while a non-ASCII unhooked `SortBytes` end is refused
    /// repairably), and each kill end's value under the other side's too (`b` is no symbol of the
    /// mutant).
    #[test]
    fn ends_are_judged_under_their_own_and_the_other_sides_definition() {
        let mut judgement =
            KinkJudgement::new(FilterJob::Kill, side(&[]), Some(side_of(WITHOUT_B, &[])));
        let case = |baseline: &str, mutant: &str| {
            kill(
                witness_side(DefinitionRole::Baseline, &[(baseline, STUCK, None)], 1),
                witness_side(DefinitionRole::Mutant, &[(mutant, STUCK, None)], 1),
                KillKind::AddedEnd,
            )
        };
        let ascii = r#"\dv{SortString{}}("x")"#;
        let utf8_string = r#"\dv{SortString{}}("\u00e9")"#;
        let utf8_tok = r#"\dv{SortTok{}}("\u00c9lan")"#;
        let non_ascii_unhooked_bytes = r#"\dv{SortBytes{}}("\u00e9")"#;
        assert_eq!(judgement.judge(&case(ascii, "Lbla{}()")), Ok(()));
        assert_eq!(judgement.judge(&case(utf8_string, "Lbla{}()")), Ok(()));
        assert_eq!(judgement.judge(&case(utf8_tok, "Lbla{}()")), Ok(()));
        let bytes_case = case(non_ascii_unhooked_bytes, "Lbla{}()");
        let refused = judgement
            .judge(&bytes_case)
            .expect_err("a non-ASCII unhooked SortBytes end");
        assert_eq!(refused.cause, NOT_ASCII);
        assert!(
            refused.detail.contains("baseline's leaf 0"),
            "{}",
            refused.detail
        );
        assert!(
            judgement
                .refusals(&bytes_case)
                .iter()
                .all(|refused| refused.repairable)
        );
        let refused = judgement
            .judge(&case("Lblb{}()", "Lbla{}()"))
            .expect_err("b is no symbol of the mutant");
        assert_eq!(refused.cause, "cross-undeclared-symbol");
        // An undefined step's pre-step configuration is an end (t02 [ruling.kore] (3); kink
        // R1-UNDEF-REVERT), so it is judged under the other side's definition as a stuck end is
        // (the mutant declares no `b`)...
        let undefined = kill(
            witness_side(DefinitionRole::Baseline, &[("Lblb{}()", TRIVIAL, None)], 1),
            witness_side(DefinitionRole::Mutant, &[("Lbla{}()", STUCK, None)], 1),
            KillKind::AddedEnd,
        );
        let refused = judgement
            .judge(&undefined)
            .expect_err("an undefined step's end is judged across");
        assert_eq!(refused.cause, "cross-undeclared-symbol");
        // ...and needs a terminal value under its own (TV-01), as a stuck end does.
        let undefined = kill(
            witness_side(
                DefinitionRole::Baseline,
                &[(non_ascii_unhooked_bytes, TRIVIAL, None)],
                1,
            ),
            witness_side(DefinitionRole::Mutant, &[("Lbla{}()", STUCK, None)], 1),
            KillKind::AddedEnd,
        );
        let refused = judgement
            .judge(&undefined)
            .expect_err("an undefined step's end needs a terminal value");
        assert_eq!(refused.cause, NOT_ASCII);
        // A reach judges the baseline alone, under its own definition.
        let mut reach = KinkJudgement::new(FilterJob::Reach, side(&[]), None);
        let mut alone = case("Lblb{}()", "Lbla{}()");
        alone.sides.truncate(1);
        assert_eq!(reach.judge(&alone), Ok(()));
    }

    /// A side whose facts name `rules` as rules whose result depends on the short-circuit
    /// reading.
    fn short_circuit_side(rules: &[&str]) -> FilterSide {
        let mut side = side(&[]);
        side.load.exclusions.short_circuit_rules =
            rules.iter().map(|id| (*id).to_owned()).collect();
        side
    }

    /// The short-circuit reading of an undefined step, under each side's own facts (review S5):
    /// since CF-03 a job of a definition whose analysis flags a rule runs, and the judgement reads
    /// such a step without the run's list, as kink's leaf predicate did before CF-03.
    #[test]
    fn an_undefined_step_of_a_short_circuit_rule_is_refused_under_its_sides_facts() {
        let case = |baseline_rule, mutant_rule| {
            kill(
                witness_side(
                    DefinitionRole::Baseline,
                    &[("Lblb{}()", TRIVIAL, baseline_rule)],
                    1,
                ),
                witness_side(
                    DefinitionRole::Mutant,
                    &[("Lbla{}()", TRIVIAL, mutant_rule)],
                    1,
                ),
                KillKind::AddedEnd,
            )
        };
        let mut judgement = KinkJudgement::new(
            FilterJob::Kill,
            short_circuit_side(&["reading"]),
            Some(side(&[])),
        );
        assert_eq!(
            judgement
                .judge(&case(Some("reading"), None))
                .map_err(|refusal| refusal.cause),
            Err("short-circuit-step".to_owned())
        );
        assert_eq!(judgement.judge(&case(None, Some("reading"))), Ok(()));
        // A rule in both sets gives both readings, the contradicted claim first, as
        // `run_exclusion` orders them.
        let mut both = short_circuit_side(&["reading"]);
        both.load
            .exclusions
            .preserves_definedness
            .insert("reading".into());
        let mut judgement = KinkJudgement::new(FilterJob::Kill, both, Some(side(&[])));
        let causes: Vec<String> = judgement
            .refusals(&case(Some("reading"), None))
            .into_iter()
            .map(|refused| refused.refusal.cause)
            .collect();
        assert_eq!(causes, ["preserves-definedness", "short-circuit-step"]);
    }

    /// A case refused for a non-ASCII unhooked `SortBytes` end is repaired only when nothing else
    /// refuses it (review M6): beside a refusal no repair avoids (`b` is no symbol of the mutant),
    /// the repair proposes nothing.
    #[test]
    fn a_repair_is_proposed_only_when_every_refusal_is_repairable() {
        let mut judgement =
            KinkJudgement::new(FilterJob::Kill, side(&[]), Some(side_of(WITHOUT_B, &[])));
        let non_ascii_unhooked_bytes = r#"\dv{SortBytes{}}("\u00e9")"#;
        let case = |baseline: &str| {
            kill(
                witness_side(
                    DefinitionRole::Baseline,
                    &[(non_ascii_unhooked_bytes, STUCK, None), (baseline, STUCK, None)],
                    1,
                ),
                witness_side(DefinitionRole::Mutant, &[("Lbla{}()", STUCK, None)], 1),
                KillKind::AddedEnd,
            )
        };
        let values = [string("\u{e9}")];
        let alone = case("Lbla{}()");
        let refused = judgement.judge(&alone).expect_err("refused");
        assert_eq!(refused.cause, NOT_ASCII);
        assert!(!judgement.repair(&alone, &values, &refused).is_empty());
        let mixed = case("Lblb{}()");
        let refused = judgement.judge(&mixed).expect_err("refused");
        assert_eq!(
            refused.cause, NOT_ASCII,
            "the baseline's refusal comes first"
        );
        assert!(judgement.repair(&mixed, &values, &refused).is_empty());
    }

    /// A side kink-native cannot reach accepts every case, consistently (review M9): no
    /// judgement of a case can differ from the judgement of the equal case for a reason outside
    /// the case.
    #[test]
    fn an_unreached_side_accepts_every_case() {
        let mut unreached = side(&[]);
        unreached.reachable = false;
        let mut judgement = KinkJudgement::new(FilterJob::Reach, unreached, None);
        let mut case = kill(
            witness_side(
                DefinitionRole::Baseline,
                &[(r#"\dv{SortBytes{}}("\u00e9")"#, STUCK, None)],
                1,
            ),
            witness_side(DefinitionRole::Mutant, &[], 1),
            KillKind::AddedEnd,
        );
        case.sides.truncate(1);
        // Confirm a reached side actually refuses this case, while the unreached side accepts it.
        let mut reached = KinkJudgement::new(FilterJob::Reach, side(&[]), None);
        assert!(reached.judge(&case).is_err());
        assert_eq!(judgement.judge(&case), Ok(()));
        assert!(side(&[]).reachable());
    }

    /// A term deeper than the largest stack the backend provides is refused `too-deep` (review
    /// S1): the judgement's walks run on a stack sized for the case's terms, so the campaign's
    /// thread neither overflows nor accepts the case.
    #[test]
    fn a_term_too_deep_for_the_backend_is_refused_too_deep() {
        let refused = std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(|| {
                let depth = 2_000_000;
                let mut text = String::with_capacity(depth * 9 + 16);
                for _ in 0..depth {
                    text.push_str("Lblc{}(");
                }
                text.push_str("Lbla{}()");
                for _ in 0..depth {
                    text.push(')');
                }
                let mut judgement =
                    KinkJudgement::new(FilterJob::Reach, side_of(WITH_C, &[]), None);
                let mut case = kill(
                    witness_side(DefinitionRole::Baseline, &[(&text, STUCK, None)], 1),
                    witness_side(DefinitionRole::Mutant, &[], 1),
                    KillKind::AddedEnd,
                );
                case.sides.truncate(1);
                judgement.judge(&case).map_err(|refusal| refusal.cause)
            })
            .expect("a thread")
            .join()
            .expect("no overflow");
        assert_eq!(refused, Err("too-deep".to_owned()));
    }

    fn string(text: &str) -> Value {
        Value::String(text.into())
    }

    /// The repair replaces only the non-ASCII characters of String values, nested ones too,
    /// keeps every length and ASCII character, keeps distinct strings distinct, re-sorts a set,
    /// and proposes nothing for values it cannot change.
    #[test]
    fn a_repair_replaces_only_non_ascii_characters() {
        let values = vec![
            string("ab\u{e9}\u{e9}"),
            Value::List(vec![string("\u{e9}x"), string("\u{e8}x")]),
            Value::Int(7.into()),
        ];
        let candidates = repair_candidates(&values);
        assert!(!candidates.is_empty() && candidates.len() <= REPAIR_CANDIDATES);
        for candidate in &candidates {
            let mut texts = Vec::new();
            for value in candidate {
                collect_strings(value, &mut texts);
            }
            assert!(texts.iter().all(|text| text.is_ascii()), "{texts:?}");
            assert_eq!(
                texts
                    .iter()
                    .map(|text| text.chars().count())
                    .collect::<Vec<_>>(),
                [4, 2, 2]
            );
            assert!(texts[0].starts_with("ab"), "{texts:?}");
            assert_ne!(texts[1], texts[2], "distinct strings stay distinct");
            assert_eq!(candidate[2], Value::Int(7.into()));
        }
        // The first candidate maps each distinct character to a letter no string holds.
        assert_eq!(
            candidates[0],
            vec![
                string("abcc"),
                Value::List(vec![string("cx"), string("dx")]),
                Value::Int(7.into()),
            ]
        );
        // A set is re-sorted; one whose elements would collapse gives no candidate of that
        // mapping.
        let set = vec![Value::Set(vec![string("z"), string("\u{e9}")])];
        for candidate in repair_candidates(&set) {
            let Value::Set(items) = &candidate[0] else {
                panic!("a set");
            };
            assert!(items.windows(2).all(|pair| pair[0] < pair[1]), "{items:?}");
        }
        assert!(repair_candidates(&[string("ascii"), Value::Bytes(vec![0xff])]).is_empty());
        assert!(repair_candidates(&[Value::Int(1.into())]).is_empty());
    }
}
