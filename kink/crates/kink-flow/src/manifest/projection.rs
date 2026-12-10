//! `[[projection]]`: a named function under which the flow's corpus is measured (projections
//! package, README "The model"): what of each side's raw result is observed (`kind`, `compare`,
//! `views`, `observer`, `channels`) and on which cases (`domain`).
//!
//! A flow that declares no projection has one, `default`: every observable cell of the end and
//! every channel of `[observe]` ([`default_projection`]), which is what a kill compared before
//! projections existed. A flow that declares projections has exactly those.
//!
//! The result record keeps the cells the declared projections compare ([`record_cells`]), so that
//! every command reads the definition's side of each projection from one record: an `end`
//! projection keeps the cells its `compare` names (every observable cell without `compare`); an
//! `accepts` projection keeps every observable cell, since acceptance is the class of the
//! definition's declared ends, which the front end reads from the end's cells by functions
//! kink-flow cannot name; a `trace` projection keeps no cell, since channels are recorded during
//! the run, independent of the end; a snapshot projection keeps no cell, since it reads no side of
//! the definition (below). An implementation's views are not projections of the flow and keep
//! nothing: an `[[implementation]]` is no input of the definition's runs.
//!
//! A projection's `domain` is the programs it applies to ([`ProjectionSection::holds`]): those
//! whose id, or whose case document's path, one of its case patterns matches and none of its
//! `exclude` patterns matches ([`ProjectionDomain`]). `compare` measures a view naming the
//! projection on those programs only, and `run` judges a mutation under it on those programs only
//! (`crate::projected`).
//!
//! A projection's `relation` says what its observed values are judged against: absent, each
//! side's against the definition's; `snapshot`, an implementation's against the value a user
//! accepted for the case, a file beside the flow (`crate::snapshot`). A snapshot relation reads no
//! side of the definition: it keeps nothing in the result record, `run`, which judges mutants of
//! the definition, lists no snapshot projection ([`crate::FlowManifest::run_projections`]), and a
//! mutation's `expect` names none (`crate::MutationList::check_projections`).
//!
//! A `metric` projection ([`MetricSection`], projections PJ-21) observes one metric an
//! implementation's answer states (`metrics`, `kink-implementation/3`): it has no specification
//! side and keeps no cell. A deterministic metric is judged against its accepted baseline, a
//! snapshot (its relation is `snapshot`, written or not); a metric declared `host_dependent` is
//! reported only ([`Relation::Reported`]): no baseline, no gate, no cache, no lock.
//!
//! A `metric` projection with `source = "definition"` ([`MetricSource::Definition`], feedback
//! R4) counts the definition's run on the case instead ([`Count`]: the elements of an `[observe]`
//! channel; a step count is refused, [`STEPS_REFUSED`]), a fact of the definition
//! (`crate::metric`): it takes no
//! `metric` and no `host_dependent`, its relation is the snapshot of its accepted baseline, which
//! `check` judges, and `run` judges mutants under it (`crate::projected`). No implementation's
//! view may name it, since it measures nothing an implementation answers.
//!
//! kink-flow reads the declaration's shape and its own keys (`name`, `kind`, `compare`,
//! `channels`, `domain`, `relation`); `views` and `observer` are the front end's, as a view's are
//! ([`super::ViewSection::front_end`]), and kink-flow's own K front end refuses a projection that
//! has them (`crate::admit`, stage `projection`).

use super::{
    ManifestError, ObserveSection, Program, case_pattern::CasePattern, front_end_key, join,
    known_keys, names, required_string, table,
};
use std::{collections::BTreeMap, sync::Arc};
use toml::Value;

/// The name of the projection a flow without `[[projection]]` has.
pub const DEFAULT_PROJECTION: &str = "default";

/// One `[[projection]]`, as written, or the implicit [`default_projection`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionSection {
    /// `name`: unique among the flow's projections.
    pub name: String,
    /// `kind`: what of a result the projection observes; [`ProjectionKind::End`] by default.
    pub kind: ProjectionKind,
    /// `compare`: the cells an `end` projection compares, as written (the front end's cell
    /// names), nonempty and without repeats; `None`: every observable cell. Always `None` for
    /// another kind.
    pub compare: Option<Vec<String>>,
    /// The front end's keys of an `end` projection, as JSON (`views`, a function by cell;
    /// `observer`): through which functions of their values the cells are compared. Empty: the
    /// values as they are; and empty for another kind.
    pub front_end: serde_json::Map<String, serde_json::Value>,
    /// `channels`: the channels of the flow's `[observe]` the projection compares, as written,
    /// nonempty and without repeats: a `trace` projection's (required) or an `end` projection's
    /// besides its cells; `None`: no channel.
    pub channels: Option<Vec<String>>,
    /// `domain`: the cases the projection applies to ([`ProjectionDomain`]); `None`: every case
    /// ([`Self::holds`]).
    pub domain: Option<ProjectionDomain>,
    /// `relation`: what the observed values are judged against; [`Relation::Definition`] by
    /// default, [`Relation::Snapshot`] for a deterministic metric, [`Relation::Reported`] for a
    /// host-dependent one.
    pub relation: Relation,
    /// A `metric` projection's metric (`metric`, `direction`, `max_regression`,
    /// `host_dependent`); `None` for every other kind.
    pub metric: Option<MetricSection>,
    /// `run`: whether `kink-flow run` judges mutants under this projection by default (`true`
    /// when absent; `false` marks a `compare`-only projection without changing `compare` or
    /// baseline `record_cells`).
    pub run: bool,
}

/// A projection's `domain`: the programs some `include` pattern holds and no `exclude` pattern
/// holds, each a case pattern ([`super::Program`]'s `files` grammar) matched by the rule
/// [`ProjectionSection::holds`] states. Written as an array of patterns (its `include`) or as a table
/// `{ include, exclude, hits, excludes_hit }`; documents carry it as written ([`Self::value`]).
///
/// `hits` and `excludes_hit` are behavioral: ids of patterns of the flow's pattern list, the
/// list `query` reads by default (`crate::domain`). A program the glob part holds is in the
/// domain where, on the specification's baseline, some `hits` pattern hits (with `hits`) and no
/// `excludes_hit` pattern hits. Whether a pattern hits is a fact of the definition's runs of the
/// program, which no manifest states: each command that reads membership resolves it
/// ([`Self::resolved`], `crate::domain::resolve`), and a behavioral domain no command resolved
/// leaves every program it would decide undecided.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionDomain {
    /// `include` (the array itself in the array form): nonempty, each pattern matching some
    /// program of the flow; `None`: every case.
    pub include: Option<Vec<String>>,
    /// `exclude`: each pattern holding some program `include` holds; empty: none.
    pub exclude: Vec<String>,
    /// `hits`: ids of patterns of the flow's pattern list, one of which must hit on a program's
    /// baseline for the domain to hold it; empty: no such condition.
    pub hits: Vec<String>,
    /// `excludes_hit`: ids of patterns of the flow's pattern list, none of which may hit on a
    /// program's baseline for the domain to hold it; empty: none.
    pub excludes_hit: Vec<String>,
    /// Whether `domain` is written as a table (`{ include, exclude }`) rather than as an array.
    pub table: bool,
    /// The behavioral membership of each program the glob part holds, by program id, as the
    /// command resolved it (`crate::domain::resolve`); `None` until a command resolves it, and
    /// always `None` for a domain without `hits` or `excludes_hit`. Never decoded or written:
    /// it is computed by every command that reads it.
    pub resolved: Option<Arc<BTreeMap<String, Membership>>>,
    /// The floor of polls the chain runs that resolved [`Self::resolved`] were bounded under
    /// (`crate::domain::resolve`): `None` until a command resolves the domain. Never decoded or
    /// written, as `resolved`.
    pub resolved_floor: Option<DomainFloor>,
}

/// The floor `P_max` of the bound of polls of the chain runs a command asked to resolve the
/// behavioral domains (`crate::query`'s `ChainWork::derived`), and over what it was taken, as the
/// run document's `poll_floor` and `poll_floor_over` say of the mutants' bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DomainFloor {
    /// The floor; `None` where no program the query ran has baseline polls.
    pub poll_floor: Option<u64>,
    /// `corpus`, `selection` or `given` (`crate::search::PollFloor::over`).
    pub over: &'static str,
}

/// Whether a projection's domain holds a program ([`ProjectionSection::membership`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Membership {
    /// The domain holds the program.
    Held,
    /// The domain does not hold the program.
    Outside,
    /// Whether the domain holds the program is not decided: a pattern its membership depends on
    /// has no decided answer on the program's baseline (`crate::domain`).
    Undecided {
        /// Why, for a reader.
        detail: String,
        /// Where the answer that is not decided rests on a run the clock stopped: `baseline`
        /// (the program's baseline run) or `search` (the pattern's search on the program), as
        /// `query`'s rows name them; `None` for a fact of the definition and the corpus (a
        /// bound, an exclusion, an unknown answer).
        clock_stopped: Option<String>,
    },
}

impl Membership {
    /// Whether the membership is [`Self::Held`].
    #[must_use]
    pub const fn is_held(&self) -> bool {
        matches!(self, Self::Held)
    }

    /// Whether the membership is [`Self::Undecided`].
    #[must_use]
    pub const fn is_undecided(&self) -> bool {
        matches!(self, Self::Undecided { .. })
    }
}

/// The detail of a behavioral domain's membership no command resolved.
pub const UNRESOLVED_MEMBERSHIP: &str = "the membership of a domain with `hits` or `excludes_hit` \
     was not resolved by this command";

impl ProjectionDomain {
    /// The domain of the array form `patterns`: `{ include = patterns }`.
    #[must_use]
    pub const fn patterns(patterns: Vec<String>) -> Self {
        Self {
            include: Some(patterns),
            exclude: Vec::new(),
            hits: Vec::new(),
            excludes_hit: Vec::new(),
            table: false,
            resolved: None,
            resolved_floor: None,
        }
    }

    /// Whether the domain names patterns (`hits` or `excludes_hit`): its membership is then
    /// resolved by the command that reads it.
    #[must_use]
    pub fn is_behavioral(&self) -> bool {
        !self.hits.is_empty() || !self.excludes_hit.is_empty()
    }

    /// Whether the domain holds `program`, on the glob part, and on the resolved behavioral part
    /// where it has one ([`Membership`]): outside where the glob part does not hold it; held
    /// where it does and the domain names no pattern; otherwise as resolved, undecided where no
    /// command resolved it.
    #[must_use]
    pub fn membership(&self, program: &Program) -> Membership {
        if !self.holds(program) {
            return Membership::Outside;
        }
        if !self.is_behavioral() {
            return Membership::Held;
        }
        self.resolved
            .as_ref()
            .and_then(|resolved| resolved.get(&program.id).cloned())
            .unwrap_or_else(|| Membership::Undecided {
                detail: UNRESOLVED_MEMBERSHIP.to_owned(),
                clock_stopped: None,
            })
    }

    /// Whether the glob part of the domain holds `program`: some `include` pattern holds it
    /// (every program without `include`) and no `exclude` pattern does. `hits` and
    /// `excludes_hit` are not read ([`Self::membership`] reads them).
    #[must_use]
    pub fn holds(&self, program: &Program) -> bool {
        self.includes(program)
            && !self
                .exclude
                .iter()
                .any(|pattern| pattern_holds(pattern, program))
    }

    /// Whether some `include` pattern holds `program` (every program without `include`).
    fn includes(&self, program: &Program) -> bool {
        self.include.as_ref().is_none_or(|patterns| {
            patterns
                .iter()
                .any(|pattern| pattern_holds(pattern, program))
        })
    }

    /// The domain as written: the array of patterns, or the table with the keys written.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        if !self.table {
            return serde_json::json!(self.include.as_deref().unwrap_or_default());
        }
        let mut table = serde_json::Map::new();
        if let Some(include) = &self.include {
            table.insert("include".into(), serde_json::json!(include));
        }
        if !self.exclude.is_empty() {
            table.insert("exclude".into(), serde_json::json!(self.exclude));
        }
        if !self.hits.is_empty() {
            table.insert("hits".into(), serde_json::json!(self.hits));
        }
        if !self.excludes_hit.is_empty() {
            table.insert("excludes_hit".into(), serde_json::json!(self.excludes_hit));
        }
        serde_json::Value::Object(table)
    }

    /// The domain as a reason names it: its patterns, each in backticks, the array form as a
    /// list, a table by key (`include ...; exclude ...; hits ...; excludes_hit ...`).
    #[must_use]
    pub fn describe(&self) -> String {
        let list = |patterns: &[String]| {
            patterns
                .iter()
                .map(|pattern| format!("`{pattern}`"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        if !self.table {
            return list(self.include.as_deref().unwrap_or_default());
        }
        let mut parts = Vec::new();
        if let Some(include) = &self.include {
            parts.push(format!("include {}", list(include)));
        }
        if !self.exclude.is_empty() {
            parts.push(format!("exclude {}", list(&self.exclude)));
        }
        if !self.hits.is_empty() {
            parts.push(format!("hits {}", list(&self.hits)));
        }
        if !self.excludes_hit.is_empty() {
            parts.push(format!("excludes_hit {}", list(&self.excludes_hit)));
        }
        parts.join("; ")
    }
}

/// What a `metric` projection measures: one metric of an implementation's answer, or a count
/// of the definition's run on the case ([`MetricSource`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetricSection {
    /// `metric`: the name the answer's `metrics` states the value under; for a definition-sourced
    /// metric, the count's name ([`Count::name`]), which its baseline file's `metric` holds.
    pub name: String,
    /// `direction`: which way the value is better.
    pub direction: Direction,
    /// `max_regression`: the regression from the baseline beyond which a case is a finding;
    /// `None`: no metric decides an exit status.
    pub max_regression: Option<MaxRegression>,
    /// `host_dependent = true`: the value depends on the host (wall time, resident memory), so
    /// it is reported only: never cached, locked, compared with a baseline or gated.
    pub host_dependent: bool,
    /// `source`: whose run the value is a count of.
    pub source: MetricSource,
}

/// `source`: whose run a metric's value is a count of.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum MetricSource {
    /// `source = "implementation"` (the default): the metric an implementation's answer states
    /// (`metrics`, `kink-implementation/3`), by its name, `metric`.
    #[default]
    Implementation,
    /// `source = "definition"`: a count of the definition's run on the case, `count`.
    Definition(Count),
}

/// `count`: what a definition-sourced metric counts of the definition's run on a case
/// (`crate::metric::definition_value`). `count = "steps"` is refused at decoding
/// ([`STEPS_REFUSED`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Count {
    /// `count = { channel = NAME }`: the number of elements of the `[observe]` channel `NAME` in
    /// the run's record, after its stutter rule.
    Channel(String),
}

impl Count {
    /// The count's name, as its baseline file's `metric` holds it: `channel:NAME`.
    #[must_use]
    pub fn name(&self) -> String {
        let Self::Channel(channel) = self;
        format!("channel:{channel}")
    }

    /// The channel counted.
    #[must_use]
    pub fn channel(&self) -> &str {
        let Self::Channel(channel) = self;
        channel
    }

    /// The count as documents name it, as written: `{channel: NAME}`.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        serde_json::json!({"channel": self.channel()})
    }
}

/// Why `count = "steps"` is refused (feedback R4, the orchestrator's decision of 2026-11-21):
/// k-rust's state-set result merges equal final leaves reached at different depths into the
/// first one explored (k-rust-backend `merge_final_leaves`), so the depth kink reads of a run's
/// leaf can be the exploration order's choice among paths of different lengths, not a fact of
/// the definition.
pub const STEPS_REFUSED: &str = "a run's step count is not a fact of the definition: k-rust \
     merges equal final leaves reached at different depths into the first one explored, so the \
     steps kink could read depend on the order the paths are explored in; declare an \
     [observe] log or point channel that records what you want to count, and count its \
     elements with `count = { channel = NAME }`";

/// `direction`: which way a metric's value is better.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    /// `lower`: a smaller value is better (bytes allocated, instructions executed).
    Lower,
    /// `higher`: a larger value is better.
    Higher,
}

impl Direction {
    /// The direction as `direction` writes it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lower => "lower",
            Self::Higher => "higher",
        }
    }
}

/// `max_regression`: how far a value may move from its baseline in the worse direction before
/// the case is a finding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MaxRegression {
    /// `{ absolute = N }`: by at most `N`.
    Absolute(u64),
    /// `{ percent = P }`: by at most `P` percent of the baseline.
    Percent(u64),
}

impl MaxRegression {
    /// Whether a regression of `regression` from `baseline` exceeds the gate: `absolute`,
    /// `regression > N`; `percent`, `100 * regression > P * baseline`, in integers, so a
    /// baseline of 0 lets no regression through a percentage.
    #[must_use]
    pub fn exceeded(self, regression: u64, baseline: u64) -> bool {
        match self {
            Self::Absolute(limit) => regression > limit,
            Self::Percent(percent) => {
                u128::from(regression) * 100 > u128::from(percent) * u128::from(baseline)
            }
        }
    }

    /// The gate as documents name it: `{absolute: N}` or `{percent: P}`.
    #[must_use]
    pub fn value(self) -> serde_json::Value {
        match self {
            Self::Absolute(limit) => serde_json::json!({"absolute": limit}),
            Self::Percent(percent) => serde_json::json!({"percent": percent}),
        }
    }
}

/// What a projection's observed values are judged against.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Relation {
    /// No `relation`: each side's observed value against the definition's.
    #[default]
    Definition,
    /// `relation = "snapshot"`: an implementation's observed value against the value a user
    /// accepted for the case (`crate::snapshot`): under an `accepts` projection its whole answer
    /// to whether it accepts the case (`accepted`, `rejected` with its `message` and `refused`,
    /// `crashed`), under an `end` projection the end as the answer states it, under a `metric`
    /// projection the metric's value against its baseline.
    Snapshot,
    /// `relation = "peers"`: peer-to-peer comparison between implementations (`[[check]]`) with
    /// no specification side: reads nothing from the definition's baseline record, emits no
    /// spec-vs-impl verdict rows, and allows `compare`, `views`, and `observer` on `end`
    /// projections.
    Peers,
    /// A host-dependent metric ([`MetricSection::host_dependent`]): the value is judged against
    /// nothing, only reported. Never written: it follows from `host_dependent = true`.
    Reported,
}

/// What a projection observes of each side's result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProjectionKind {
    /// `end`: the end's cells (`compare`), through the functions `views` names, and any
    /// `channels` besides.
    End,
    /// `accepts`: whether the side accepts the case (`crate::compare`, acceptance views).
    Accepts,
    /// `trace`: the elements of `channels` of `[observe]`.
    Trace,
    /// `metric`: one metric an implementation's answer states ([`MetricSection`]).
    Metric,
}

impl ProjectionKind {
    /// The kind as `kind` writes it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::End => "end",
            Self::Accepts => "accepts",
            Self::Trace => "trace",
            Self::Metric => "metric",
        }
    }
}

/// One cell the result record keeps, with the first projection whose `compare` names it
/// ([`record_cells`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordCell {
    /// The cell, by the name the front end gave it (a K name once the front end bound it).
    pub cell: String,
    /// The projection that names it first, in the order written.
    pub projection: String,
}

impl ProjectionSection {
    /// Whether the projection compares cells through a function of their values (`views`) or in
    /// another definition (`observer`): only a front end that reads values resolves either.
    #[must_use]
    pub fn has_front_end_keys(&self) -> bool {
        !self.front_end.is_empty()
    }

    /// Whether every observable cell must be in the result record for this projection to be
    /// read from it (module documentation): never for a snapshot or peer projection, which no
    /// command reads from the definition's result record.
    #[must_use]
    pub const fn keeps_every_cell(&self) -> bool {
        if matches!(self.relation, Relation::Snapshot | Relation::Peers) {
            return false;
        }
        match self.kind {
            ProjectionKind::End => self.compare.is_none(),
            ProjectionKind::Accepts => true,
            ProjectionKind::Trace | ProjectionKind::Metric => false,
        }
    }

    /// Whether `program` is in the projection's domain: always without `domain`; otherwise
    /// where one of its `include` patterns (every program without one) and none of its `exclude`
    /// patterns matches the program's id or, for a case of a case document, the document's path
    /// as matched (`Program::case`), so a pattern written as a `[[program]]` entry's holds every
    /// program that entry gives, a document's named cases (`<document>#<name>`) included. The id
    /// of a `files` match or of a document's one case is the path the pattern matched, relative
    /// to the case root; a listed program's is its `id`.
    ///
    /// A domain with `hits` or `excludes_hit` holds a program only where its resolved
    /// membership is decided and held ([`Self::membership`]): an undecided one is not held.
    #[must_use]
    pub fn holds(&self, program: &Program) -> bool {
        self.membership(program).is_held()
    }

    /// Whether `program` is in the projection's domain ([`Membership`]): held without `domain`;
    /// otherwise [`ProjectionDomain::membership`].
    #[must_use]
    pub fn membership(&self, program: &Program) -> Membership {
        self.domain
            .as_ref()
            .map_or(Membership::Held, |domain| domain.membership(program))
    }

    /// Whether the projection's domain names patterns ([`ProjectionDomain::is_behavioral`]).
    #[must_use]
    pub fn is_behavioral(&self) -> bool {
        self.domain
            .as_ref()
            .is_some_and(ProjectionDomain::is_behavioral)
    }

    /// Whether the projection's relation is a snapshot ([`Relation::Snapshot`]).
    #[must_use]
    pub fn is_snapshot(&self) -> bool {
        self.relation == Relation::Snapshot
    }

    /// Whether the projection's relation compares peers only ([`Relation::Peers`]), with no
    /// specification side.
    #[must_use]
    pub fn is_peers(&self) -> bool {
        self.relation == Relation::Peers
    }

    /// What a definition-sourced metric projection counts of the definition's run; `None` for
    /// every other projection.
    #[must_use]
    pub fn definition_count(&self) -> Option<&Count> {
        match &self.metric.as_ref()?.source {
            MetricSource::Definition(count) => Some(count),
            MetricSource::Implementation => None,
        }
    }

    /// Whether the projection is a metric of the definition's run (`source = "definition"`):
    /// `run` judges mutants under it and `check` judges its values against their baselines.
    #[must_use]
    pub fn is_definition_metric(&self) -> bool {
        self.definition_count().is_some()
    }

    /// Whether `run` judges mutants under the projection when the flow does not name the
    /// projections it judges (`[run] projections` absent, [`super::FlowManifest::run_projections`]):
    /// a projection not marked `run = false` that is a definition-sourced metric, or neither a
    /// snapshot, a peers projection nor an implementation's metric (which `compare` alone judges).
    #[must_use]
    pub fn judged_by_run_by_default(&self) -> bool {
        self.run
            && (self.is_definition_metric()
                || (!self.is_snapshot() && !self.is_peers() && self.kind != ProjectionKind::Metric))
    }

    /// Whether the projection measures a metric that depends on the host, reported only.
    #[must_use]
    pub fn is_host_dependent(&self) -> bool {
        self.metric
            .as_ref()
            .is_some_and(|metric| metric.host_dependent)
    }

    /// The projection as documents name it: `{name, kind}` with the keys it has (`compare`,
    /// `views`, `observer`, `channels`, `domain`, `relation`; a metric projection's `metric`,
    /// `direction`, `max_regression` and, where true, `host_dependent`). A deterministic metric
    /// projection names `relation = "snapshot"` whether written or not. `domain` is as written
    /// ([`ProjectionDomain::value`]): an array of patterns, or a table `{include?, exclude?}`, so a
    /// domain written as an array gives the entry it gave before the table form.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = self.front_end.clone();
        if let Some(compare) = &self.compare {
            value.insert("compare".into(), serde_json::json!(compare));
        }
        if let Some(channels) = &self.channels {
            value.insert("channels".into(), serde_json::json!(channels));
        }
        if let Some(domain) = &self.domain {
            value.insert("domain".into(), domain.value());
        }
        if self.is_snapshot() {
            value.insert("relation".into(), serde_json::json!("snapshot"));
        } else if self.is_peers() {
            value.insert("relation".into(), serde_json::json!("peers"));
        }
        if let Some(metric) = &self.metric {
            match &metric.source {
                MetricSource::Implementation => {
                    value.insert("metric".into(), serde_json::json!(metric.name));
                }
                MetricSource::Definition(count) => {
                    value.insert("source".into(), serde_json::json!("definition"));
                    value.insert("count".into(), count.value());
                }
            }
            value.insert(
                "direction".into(),
                serde_json::json!(metric.direction.as_str()),
            );
            if let Some(max_regression) = metric.max_regression {
                value.insert("max_regression".into(), max_regression.value());
            }
            if metric.host_dependent {
                value.insert("host_dependent".into(), serde_json::json!(true));
            }
        }
        if !self.run {
            value.insert("run".into(), serde_json::json!(false));
        }
        value.insert("kind".into(), serde_json::json!(self.kind.as_str()));
        value.insert("name".into(), serde_json::json!(self.name));
        serde_json::Value::Object(value)
    }
}

/// The projection of a flow that declares none: every observable cell of the end, and every
/// channel of `observe` (none without it).
#[must_use]
pub fn default_projection(observe: Option<&ObserveSection>) -> ProjectionSection {
    ProjectionSection {
        name: DEFAULT_PROJECTION.to_owned(),
        kind: ProjectionKind::End,
        compare: None,
        front_end: serde_json::Map::new(),
        channels: observe.map(|observe| observe.channel_names().map(str::to_owned).collect()),
        domain: None,
        relation: Relation::Definition,
        metric: None,
        run: true,
    }
}

/// The cells the result record keeps for `declared` (module documentation): `None`, every
/// observable cell, when no projection is declared or one keeps every cell; otherwise the union
/// of the `end` projections' `compare`, in the order written, each cell once with the first
/// projection that names it (empty when every projection is a `trace` or a snapshot projection,
/// none of which reads a cell of the record).
#[must_use]
pub fn record_cells(declared: &[ProjectionSection]) -> Option<Vec<RecordCell>> {
    if declared.is_empty() || declared.iter().any(ProjectionSection::keeps_every_cell) {
        return None;
    }
    let mut cells = Vec::<RecordCell>::new();
    for projection in declared {
        if matches!(projection.relation, Relation::Snapshot | Relation::Peers) {
            continue;
        }
        for cell in projection.compare.iter().flatten() {
            if !cells.iter().any(|kept| &kept.cell == cell) {
                cells.push(RecordCell {
                    cell: cell.clone(),
                    projection: projection.name.clone(),
                });
            }
        }
    }
    Some(cells)
}

/// Whether the case pattern `pattern` holds `program` ([`ProjectionSection::holds`]); a pattern
/// that does not parse holds nothing (decoding refuses one).
fn pattern_holds(pattern: &str, program: &Program) -> bool {
    CasePattern::parse(pattern, "the corpus root").is_ok_and(|pattern| pattern.holds(program))
}

/// The `compare` of each declared `end` projection that has one, each cell with the projection,
/// in the order written: what admission checks of each projection where the result record does
/// not narrow to it (`crate::observed::result_projection`).
#[must_use]
pub fn compare_cells(declared: &[ProjectionSection]) -> Vec<Vec<RecordCell>> {
    declared
        .iter()
        .filter(|projection| !matches!(projection.relation, Relation::Snapshot | Relation::Peers))
        .filter_map(|projection| {
            projection.compare.as_ref().map(|cells| {
                cells
                    .iter()
                    .map(|cell| RecordCell {
                        cell: cell.clone(),
                        projection: projection.name.clone(),
                    })
                    .collect()
            })
        })
        .collect()
}

/// Every projection's `domain` selects by each of its patterns and holds some program of
/// `programs`, or the manifest is refused: an `include` pattern that matches no program
/// (`projection[i].domain[j]`, `projection[i].domain.include[j]` in the table form), as a
/// `[[program]]` pattern that matches nothing is; an `exclude` pattern that holds no program the
/// `include` patterns hold (`projection[i].domain.exclude[j]`), which removes nothing; and a
/// domain its excludes leave empty (`projection[i].domain.exclude`). A pattern that selects
/// nothing is a mistake, and a projection measured on no case measures nothing.
pub(super) fn domains_hold(
    projections: &[ProjectionSection],
    programs: &[Program],
) -> Result<(), ManifestError> {
    for (index, projection) in projections.iter().enumerate() {
        let Some(domain) = &projection.domain else {
            continue;
        };
        let at = |key: &str| {
            if domain.table {
                format!("projection[{index}].domain.{key}")
            } else {
                format!("projection[{index}].domain")
            }
        };
        for (position, pattern) in domain.include.iter().flatten().enumerate() {
            if !programs
                .iter()
                .any(|program| pattern_holds(pattern, program))
            {
                return Err(ManifestError::new(
                    format!("{}[{position}]", at("include")),
                    format!(
                        "pattern {pattern:?} matches no program of the flow (a program's id, or \
                         the path of the case document a case is in); a domain that holds no \
                         case measures nothing"
                    ),
                ));
            }
        }
        let included = programs
            .iter()
            .filter(|program| domain.includes(program))
            .collect::<Vec<_>>();
        for (position, pattern) in domain.exclude.iter().enumerate() {
            if !included
                .iter()
                .any(|program| pattern_holds(pattern, program))
            {
                return Err(ManifestError::new(
                    format!("{}[{position}]", at("exclude")),
                    format!(
                        "pattern {pattern:?} holds no program the domain includes, so it removes \
                         nothing; an exclude pattern that removes nothing is a mistake, as a \
                         pattern that matches nothing is"
                    ),
                ));
            }
        }
        if !domain.exclude.is_empty() && !programs.iter().any(|program| domain.holds(program)) {
            return Err(ManifestError::new(
                at("exclude"),
                "removes every program the domain includes; a domain that holds no case \
                 measures nothing",
            ));
        }
    }
    Ok(())
}

/// Every projection `run` judges whose static `domain` is declared must hold at least one
/// verification-scoped program whenever the flow has any verification-scoped program; otherwise
/// every case in its domain has `scope = "compare"`, leaving `run` nothing to judge under it.
pub(super) fn run_domains_hold(
    projections: &[ProjectionSection],
    run_projections: Option<&[String]>,
    programs: &[Program],
) -> Result<(), ManifestError> {
    let core: Vec<&Program> = programs
        .iter()
        .filter(|program| program.scope.includes_verification())
        .collect();
    if core.is_empty() {
        return Ok(());
    }
    for (index, projection) in projections.iter().enumerate() {
        let Some(domain) = &projection.domain else {
            continue;
        };
        let judged_by_run = match run_projections {
            None => projection.judged_by_run_by_default(),
            Some(names) => names.iter().any(|name| name == &projection.name),
        };
        if !judged_by_run {
            continue;
        }
        if !core.iter().any(|program| domain.holds(program)) {
            let fix = if run_projections.is_some() {
                format!(
                    "remove `{}` from `[run] projections` or include a verification-scoped program",
                    projection.name
                )
            } else {
                "add `run = false` to `[[projection]]` or include a verification-scoped program"
                    .to_owned()
            };
            return Err(ManifestError::new(
                format!("projection[{index}].domain"),
                format!(
                    "every program in `{}`'s domain has `scope = \"compare\"`, leaving no \
                     verification-scoped program for `run`: {fix}",
                    projection.name
                ),
            ));
        }
    }
    Ok(())
}

/// The keys of an `end` projection a front end reads ([`front_end_key`]).
const PROJECTION_FRONT_END_KEYS: [&str; 2] = ["views", "observer"];

/// `[[projection]]`: an array of tables, each name unique, each channel one of `observe`'s.
pub(super) fn projections(
    value: &Value,
    observe: Option<&ObserveSection>,
) -> Result<Vec<ProjectionSection>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new(
            "projection",
            "expected [[projection]] tables",
        ));
    };
    let mut projections = Vec::<ProjectionSection>::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("projection[{index}]");
        let projection = projection(entry, &prefix, observe)?;
        if let Some(first) = projections
            .iter()
            .position(|other| other.name == projection.name)
        {
            return Err(ManifestError::new(
                join(&prefix, "name"),
                format!(
                    "`{}` is declared twice (projection[{first}] declares it first)",
                    projection.name
                ),
            ));
        }
        projections.push(projection);
    }
    Ok(projections)
}

fn projection(
    value: &Value,
    prefix: &str,
    observe: Option<&ObserveSection>,
) -> Result<ProjectionSection, ManifestError> {
    let entry = table(value, prefix)?;
    known_keys(
        entry,
        prefix,
        &[
            "name",
            "kind",
            "compare",
            "views",
            "observer",
            "channels",
            "domain",
            "relation",
            "metric",
            "direction",
            "max_regression",
            "host_dependent",
            "source",
            "count",
            "run",
        ],
    )?;
    let name = required_string(entry, prefix, "name")?;
    if name.trim().is_empty() {
        return Err(ManifestError::new(join(prefix, "name"), "is blank"));
    }
    let kind = match entry.get("kind") {
        None => ProjectionKind::End,
        Some(Value::String(kind)) => match kind.as_str() {
            "end" => ProjectionKind::End,
            "accepts" => ProjectionKind::Accepts,
            "trace" => ProjectionKind::Trace,
            "metric" => ProjectionKind::Metric,
            other => return Err(no_kind(prefix, &format!("`{other}` is no kind"))),
        },
        Some(_) => return Err(no_kind(prefix, "expected a string")),
    };
    // The keys each kind observes by: an `end` projection its cells (and channels besides), a
    // `trace` projection its channels, an `accepts` projection nothing but acceptance.
    let allowed: &[&str] = match kind {
        ProjectionKind::End => &["compare", "views", "observer", "channels"],
        ProjectionKind::Accepts | ProjectionKind::Metric => &[],
        ProjectionKind::Trace => &["channels"],
    };
    if let Some(other) = ["compare", "views", "observer", "channels"]
        .into_iter()
        .find(|key| entry.contains_key(*key) && !allowed.contains(key))
    {
        return Err(ManifestError::new(
            join(prefix, other),
            match kind {
                ProjectionKind::Accepts => {
                    "an `accepts` projection compares whether each side accepts the case, and \
                     has no `compare`, `views`, `observer` or `channels`"
                }
                ProjectionKind::Metric => {
                    "a `metric` projection measures one metric an implementation's answer \
                     states (`metric`), and has no `compare`, `views`, `observer` or `channels`"
                }
                _ => {
                    "a `trace` projection compares the elements of its `channels`; `compare`, \
                     `views` and `observer` are an `end` projection's"
                }
            },
        ));
    }
    let compare = if entry.contains_key("compare") {
        let cells = names(entry, prefix, "compare", "cell names")?;
        if cells.is_empty() {
            return Err(ManifestError::new(
                join(prefix, "compare"),
                "names no cell: leave `compare` out to compare every observable cell",
            ));
        }
        Some(cells)
    } else {
        None
    };
    let mut front_end = serde_json::Map::new();
    for key in PROJECTION_FRONT_END_KEYS {
        if let Some(value) = front_end_key(entry, prefix, key)? {
            front_end.insert(key.into(), value);
        }
    }
    let channels = if entry.contains_key("channels") {
        let channels = names(entry, prefix, "channels", "channel names")?;
        channels_declared(&channels, prefix, observe)?;
        Some(channels)
    } else if kind == ProjectionKind::Trace {
        return Err(ManifestError::new(
            join(prefix, "channels"),
            "missing: a `trace` projection compares the channels of [observe] it names",
        ));
    } else {
        None
    };
    let domain = domain(entry, prefix)?;
    let metric = if kind == ProjectionKind::Metric {
        Some(metric(entry, prefix, observe)?)
    } else {
        if let Some(key) = [
            "metric",
            "direction",
            "max_regression",
            "host_dependent",
            "source",
            "count",
        ]
        .into_iter()
        .find(|key| entry.contains_key(*key))
        {
            return Err(ManifestError::new(
                join(prefix, key),
                "is a `metric` projection's key: declare `kind = \"metric\"`",
            ));
        }
        None
    };
    let relation = match &metric {
        Some(metric) => metric_relation(entry, prefix, metric)?,
        None => relation(entry, prefix, kind)?,
    };
    let runnable = metric
        .as_ref()
        .is_some_and(|metric| matches!(metric.source, MetricSource::Definition(_)))
        || (relation == Relation::Definition && kind != ProjectionKind::Metric);
    let run = match entry.get("run") {
        None => true,
        Some(_) if !runnable => {
            return Err(ManifestError::new(
                join(prefix, "run"),
                "`run` controls whether `kink-flow run` judges mutants under this projection; \
                 this projection is judged by `compare` only",
            ));
        }
        Some(Value::Boolean(value)) => *value,
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "run"),
                "expected a boolean: false excludes this projection from `run` while keeping it \
                 in `compare`",
            ));
        }
    };
    Ok(ProjectionSection {
        name,
        kind,
        compare,
        front_end,
        channels,
        domain,
        relation,
        metric,
        run,
    })
}

/// `domain` of `entry` (the projection at `prefix`): an array of case patterns (its `include`), or
/// a table of `include` and `exclude`, each an array of case patterns, at least one of the two
/// given; every array given is nonempty, without repeats, and each pattern parses. Whether each
/// pattern selects a program is decided once the programs are known ([`domains_hold`]).
fn domain(entry: &toml::Table, prefix: &str) -> Result<Option<ProjectionDomain>, ManifestError> {
    let key = join(prefix, "domain");
    match entry.get("domain") {
        None => Ok(None),
        Some(Value::Array(_)) => Ok(Some(ProjectionDomain::patterns(patterns(
            entry, prefix, "domain",
        )?))),
        Some(Value::Table(table)) => {
            known_keys(table, &key, &["include", "exclude", "hits", "excludes_hit"])?;
            if table.is_empty() {
                return Err(ManifestError::new(
                    key,
                    "names neither include, exclude, hits nor excludes_hit: leave `domain` out \
                     to apply the projection to every case",
                ));
            }
            let include = table
                .contains_key("include")
                .then(|| patterns(table, &key, "include"))
                .transpose()?;
            let exclude = table
                .contains_key("exclude")
                .then(|| patterns(table, &key, "exclude"))
                .transpose()?
                .unwrap_or_default();
            let hits = pattern_ids(table, &key, "hits")?;
            let excludes_hit = pattern_ids(table, &key, "excludes_hit")?;
            Ok(Some(ProjectionDomain {
                include,
                exclude,
                hits,
                excludes_hit,
                table: true,
                resolved: None,
                resolved_floor: None,
            }))
        }
        Some(_) => Err(ManifestError::new(
            key,
            "expected an array of case patterns, or a table `{ include = [...], exclude = [...] }`",
        )),
    }
}

/// The key `name` of a domain table (at `prefix`), `hits` or `excludes_hit`: absent, or a
/// nonempty array of pattern ids without repeats. Whether each id is a pattern of the flow's list
/// is checked by the command that reads membership (`crate::domain`), since the lists are read
/// only by the commands that ask patterns.
fn pattern_ids(
    section: &toml::Table,
    prefix: &str,
    name: &str,
) -> Result<Vec<String>, ManifestError> {
    if !section.contains_key(name) {
        return Ok(Vec::new());
    }
    let ids = names(section, prefix, name, "pattern ids")?;
    if ids.is_empty() {
        return Err(ManifestError::new(
            join(prefix, name),
            format!("names no pattern: leave `{name}` out"),
        ));
    }
    Ok(ids)
}

/// The key `name` of `section` (at `prefix`): a nonempty array of case patterns without repeats,
/// each parsing.
fn patterns(section: &toml::Table, prefix: &str, name: &str) -> Result<Vec<String>, ManifestError> {
    let key = join(prefix, name);
    let patterns = names(section, prefix, name, "case patterns")?;
    if patterns.is_empty() {
        return Err(ManifestError::new(
            key,
            if name == "exclude" {
                "names no case: leave `exclude` out to exclude none".to_owned()
            } else {
                format!("names no case: leave `{name}` out to apply the projection to every case")
            },
        ));
    }
    for (index, pattern) in patterns.iter().enumerate() {
        CasePattern::parse(pattern, "the corpus root")
            .map_err(|reason| ManifestError::new(format!("{key}[{index}]"), reason))?;
    }
    Ok(patterns)
}

/// A `metric` projection's own keys: `source` (`implementation`, the default, or `definition`);
/// for an implementation's metric `metric` (required, nonblank), for a definition's `count`
/// (required, [`count`]); `direction` (required), `max_regression` (exactly one of `absolute` and
/// `percent`, a non-negative integer) and `host_dependent` (a boolean, an implementation's metric
/// only); a host-dependent metric has no gate, since its value is a fact of the host.
fn metric(
    entry: &toml::Table,
    prefix: &str,
    observe: Option<&ObserveSection>,
) -> Result<MetricSection, ManifestError> {
    let source = match entry.get("source") {
        None => MetricSource::Implementation,
        Some(Value::String(source)) if source == "implementation" => MetricSource::Implementation,
        Some(Value::String(source)) if source == "definition" => {
            if entry.contains_key("metric") {
                return Err(ManifestError::new(
                    join(prefix, "metric"),
                    "a definition-sourced metric counts what `count` names of the definition's \
                     run; `metric` names a metric an implementation's answer states",
                ));
            }
            if entry.contains_key("host_dependent") {
                return Err(ManifestError::new(
                    join(prefix, "host_dependent"),
                    "a definition-sourced metric is a count of the definition's run on the case, \
                     a fact of the definition, never of the host",
                ));
            }
            MetricSource::Definition(count(entry, prefix, observe)?)
        }
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "source"),
                "expected `implementation` (a metric an implementation's answer states) or \
                 `definition` (a count of the definition's run, `count`)",
            ));
        }
    };
    let name = match &source {
        MetricSource::Definition(count) => count.name(),
        MetricSource::Implementation => {
            if entry.contains_key("count") {
                return Err(ManifestError::new(
                    join(prefix, "count"),
                    "is a definition-sourced metric's key: declare `source = \"definition\"`",
                ));
            }
            let name = required_string(entry, prefix, "metric")?;
            if name.trim().is_empty() {
                return Err(ManifestError::new(join(prefix, "metric"), "is blank"));
            }
            name
        }
    };
    let direction = match required_string(entry, prefix, "direction")?.as_str() {
        "lower" => Direction::Lower,
        "higher" => Direction::Higher,
        other => {
            return Err(ManifestError::new(
                join(prefix, "direction"),
                format!(
                    "`{other}` is no direction: `lower` (a smaller value is better) or `higher`"
                ),
            ));
        }
    };
    let host_dependent = match entry.get("host_dependent") {
        None => false,
        Some(Value::Boolean(host_dependent)) => *host_dependent,
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "host_dependent"),
                "expected a boolean",
            ));
        }
    };
    let max_regression = match entry.get("max_regression") {
        None => None,
        Some(_) if host_dependent => {
            return Err(ManifestError::new(
                join(prefix, "max_regression"),
                "a host-dependent metric is reported only: its value is a fact of the host, \
                 not of the build, so no regression of it is a finding",
            ));
        }
        Some(value) => Some(max_regression(value, &join(prefix, "max_regression"))?),
    };
    Ok(MetricSection {
        name,
        direction,
        max_regression,
        host_dependent,
        source,
    })
}

/// A definition-sourced metric's `count`: `{ channel = NAME }` with `NAME` a channel of
/// `observe`; `"steps"` is refused ([`STEPS_REFUSED`]).
fn count(
    entry: &toml::Table,
    prefix: &str,
    observe: Option<&ObserveSection>,
) -> Result<Count, ManifestError> {
    const SHAPE: &str = "expected `{ channel = NAME }`: the number of elements of an [observe] \
                         channel of the definition's run";
    let key = join(prefix, "count");
    match entry.get("count") {
        None => Err(ManifestError::new(
            key,
            "missing: a definition-sourced metric counts the elements of an [observe] channel of \
             the definition's run, `{ channel = NAME }`",
        )),
        Some(Value::String(count)) if count == "steps" => {
            Err(ManifestError::new(key, STEPS_REFUSED))
        }
        Some(Value::Table(table)) => {
            let mut entries = table.iter();
            let (Some((which, Value::String(channel))), None) = (entries.next(), entries.next())
            else {
                return Err(ManifestError::new(key, SHAPE));
            };
            if which != "channel" {
                return Err(ManifestError::new(key, SHAPE));
            }
            channels_declared(std::slice::from_ref(channel), prefix, observe)
                .map_err(|error| ManifestError::new(join(&key, "channel"), error.message))?;
            Ok(Count::Channel(channel.clone()))
        }
        Some(_) => Err(ManifestError::new(key, SHAPE)),
    }
}

/// `max_regression = { absolute = N }` or `{ percent = P }`.
fn max_regression(value: &Value, key: &str) -> Result<MaxRegression, ManifestError> {
    const SHAPE: &str = "expected `{ absolute = N }` (by at most N) or `{ percent = P }` (by at \
                         most P percent of the baseline), N and P non-negative integers";
    let Value::Table(gate) = value else {
        return Err(ManifestError::new(key, SHAPE));
    };
    let mut entries = gate.iter();
    let (Some((which, bound)), None) = (entries.next(), entries.next()) else {
        return Err(ManifestError::new(key, SHAPE));
    };
    let bound = match bound {
        Value::Integer(bound) => u64::try_from(*bound)
            .map_err(|_| ManifestError::new(join(key, which), "must not be negative"))?,
        _ => return Err(ManifestError::new(join(key, which), "expected an integer")),
    };
    match which.as_str() {
        "absolute" => Ok(MaxRegression::Absolute(bound)),
        "percent" => Ok(MaxRegression::Percent(bound)),
        _ => Err(ManifestError::new(join(key, which), SHAPE)),
    }
}

/// A metric projection's `relation`: a deterministic metric's is the snapshot of its baseline,
/// written or not; a host-dependent metric has none ([`Relation::Reported`]).
fn metric_relation(
    entry: &toml::Table,
    prefix: &str,
    metric: &MetricSection,
) -> Result<Relation, ManifestError> {
    let key = join(prefix, "relation");
    match entry.get("relation") {
        None if metric.host_dependent => Ok(Relation::Reported),
        None => Ok(Relation::Snapshot),
        Some(_) if metric.host_dependent => Err(ManifestError::new(
            key,
            "a host-dependent metric is reported only: it has no baseline to be judged against",
        )),
        Some(Value::String(relation)) if relation == "snapshot" => Ok(Relation::Snapshot),
        Some(_) => Err(ManifestError::new(
            key,
            "a `metric` projection's relation is `snapshot` (its value against the baseline a \
             user accepted), which it has without `relation`",
        )),
    }
}

/// `relation`: absent, `"snapshot"` on an `accepts` projection or on an `end` projection
/// that observes the end as the answer states it (no `compare`, `views`, `observer` or
/// `channels`), or `"peers"` on an `accepts` or `end` projection (no `channels`, allowing
/// `compare`, `views`, `observer` and `domain`) for pure peer-to-peer `[[check]]` comparisons
/// with no specification side.
fn relation(
    entry: &toml::Table,
    prefix: &str,
    kind: ProjectionKind,
) -> Result<Relation, ManifestError> {
    let key = join(prefix, "relation");
    let parsed = match entry.get("relation") {
        None => return Ok(Relation::Definition),
        Some(Value::String(relation)) if relation == "snapshot" => Relation::Snapshot,
        Some(Value::String(relation)) if relation == "peers" => Relation::Peers,
        Some(Value::String(relation)) => {
            return Err(ManifestError::new(
                key,
                format!(
                    "`{relation}` is no relation: `snapshot` (an implementation's value against \
                     the one accepted for the case) or `peers` (implementations compared with \
                     each other by `[[check]]` with no specification side); leave `relation` out \
                     to compare each side with the definition"
                ),
            ));
        }
        Some(_) => return Err(ManifestError::new(key, "expected a string")),
    };
    if parsed == Relation::Peers {
        if kind == ProjectionKind::Trace {
            return Err(ManifestError::new(
                key,
                "a `trace` projection has no `peers` relation: `[[check]]` compares `end` and \
                 `accepts` projections",
            ));
        }
        if entry.contains_key("channels") {
            return Err(ManifestError::new(
                join(prefix, "channels"),
                "a `peers` projection compares no trace channels: `[[check]]` compares `end` and \
                 `accepts` projections",
            ));
        }
        return Ok(Relation::Peers);
    }
    if kind == ProjectionKind::Trace {
        return Err(ManifestError::new(
            key,
            "a `trace` projection has no snapshot: its elements are compared by the front end at \
             equal indices, and no value of them is stored; a snapshot is an `accepts` \
             projection's (the implementation's answer: accepted, rejected, crashed) or an `end` \
             projection's (the end as \
             the answer states it)",
        ));
    }
    if let Some(other) = ["compare", "views", "observer", "channels"]
        .into_iter()
        .find(|other| entry.contains_key(*other))
    {
        return Err(ManifestError::new(
            join(prefix, other),
            "a snapshot of an end holds the end as the implementation's answer states it, every \
             cell it states: narrowing the cells or comparing functions of their values is the \
             front end's comparison with the definition, which states no value to store",
        ));
    }
    Ok(Relation::Snapshot)
}

fn no_kind(prefix: &str, what: &str) -> ManifestError {
    ManifestError::new(
        join(prefix, "kind"),
        format!("{what}: `end` (the default), `accepts`, `trace` or `metric`"),
    )
}

/// Every channel of `channels` is one of `observe`'s, and there is one.
fn channels_declared(
    channels: &[String],
    prefix: &str,
    observe: Option<&ObserveSection>,
) -> Result<(), ManifestError> {
    let key = join(prefix, "channels");
    if channels.is_empty() {
        return Err(ManifestError::new(
            key,
            "names no channel: a projection compares the channels of [observe] it names",
        ));
    }
    let Some(observe) = observe else {
        return Err(ManifestError::new(
            key,
            "names channels of [observe], and the flow declares none: declare [[observe.point]] \
             or [[observe.log]]",
        ));
    };
    let declared = observe.channel_names().collect::<Vec<_>>();
    if let Some((index, channel)) = channels
        .iter()
        .enumerate()
        .find(|(_, channel)| !declared.contains(&channel.as_str()))
    {
        return Err(ManifestError::new(
            format!("{key}[{index}]"),
            format!(
                "`{channel}` is no channel of [observe] (its channels: {})",
                declared
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program with `id`, a case of the document `case` where given.
    fn program(id: &str, case: Option<&str>) -> Program {
        Program {
            id: id.to_owned(),
            source: None,
            start_sort: None,
            variables: Vec::new(),
            inputs: toml::Table::new(),
            auxiliary: toml::Table::new(),
            case: case.map(str::to_owned),
            case_file: None,
            expect: None,
            expect_for: super::super::ExpectFor::default(),
            provenance: None,
            rejected: None,
            stop_count: None,
            scope: super::super::ProgramScope::All,
        }
    }

    fn strings(patterns: &[&str]) -> Vec<String> {
        patterns
            .iter()
            .map(|pattern| (*pattern).to_owned())
            .collect()
    }

    fn within(domain: &[&str]) -> ProjectionSection {
        ProjectionSection {
            domain: Some(ProjectionDomain::patterns(strings(domain))),
            ..default_projection(None)
        }
    }

    /// A projection whose domain is the table `{ include?, exclude }`.
    fn table(include: Option<&[&str]>, exclude: &[&str]) -> ProjectionSection {
        ProjectionSection {
            domain: Some(ProjectionDomain {
                include: include.map(strings),
                exclude: strings(exclude),
                table: true,
                ..ProjectionDomain::patterns(Vec::new())
            }),
            ..default_projection(None)
        }
    }

    /// A domain holds a program whose id one of its patterns matches, or whose case document's
    /// path it matches: a pattern written as a `[[program]] cases` entry holds that document's
    /// named cases; a pattern of a named case's id holds that case alone.
    #[test]
    fn a_domain_holds_the_programs_its_patterns_match() {
        let listed = program("sum", None);
        let file = program("cases/io/read.imp", None);
        let single = program("cases/static/bad.toml", Some("cases/static/bad.toml"));
        let named = program("cases/static/many.toml#b", Some("cases/static/many.toml"));
        let other = program("cases/static/many.toml#c", Some("cases/static/many.toml"));
        let every = default_projection(None);
        for program in [&listed, &file, &single, &named, &other] {
            assert!(every.holds(program), "{}", program.id);
        }
        let io = within(&["cases/io/**"]);
        assert_eq!(
            [&listed, &file, &single, &named].map(|program| io.holds(program)),
            [false, true, false, false]
        );
        let documents = within(&["cases/static/*.toml", "sum"]);
        assert_eq!(
            [&listed, &file, &single, &named, &other].map(|program| documents.holds(program)),
            [true, false, true, true, true]
        );
        let one = within(&["cases/static/*.toml#b"]);
        assert_eq!(
            [&single, &named, &other].map(|program| one.holds(program)),
            [false, true, false]
        );
    }

    #[test]
    fn a_domain_pattern_that_matches_no_program_is_refused() {
        let programs = [program("sum", None), program("cases/a.imp", None)];
        let projections = [within(&["sum"]), within(&["cases/*.imp", "cases/*.k"])];
        let error = domains_hold(&projections, &programs).unwrap_err();
        assert_eq!(error.key, "projection[1].domain[1]", "{error}");
        assert!(error.message.contains("\"cases/*.k\""), "{error}");
        assert_eq!(domains_hold(&projections[..1], &programs), Ok(()));
        assert_eq!(domains_hold(&[default_projection(None)], &[]), Ok(()));
    }

    /// A table domain holds what some `include` pattern holds (every program without
    /// `include`) and no `exclude` pattern holds, by the one matching rule: an exclude written as
    /// a document's path removes every case of it, one written as a named case's id that case.
    #[test]
    fn a_domain_table_excludes_what_its_exclude_patterns_hold() {
        let listed = program("sum", None);
        let file = program("cases/io/read.imp", None);
        let slow = program("cases/io/slow.imp", None);
        let named = program("cases/static/many.toml#b", Some("cases/static/many.toml"));
        let other = program("cases/static/many.toml#c", Some("cases/static/many.toml"));
        let all = [&listed, &file, &slow, &named, &other];
        let but_slow = table(Some(&["cases/**"]), &["cases/io/slow.imp"]);
        assert_eq!(
            all.map(|program| but_slow.holds(program)),
            [false, true, false, true, true]
        );
        let every_but = table(None, &["cases/static/many.toml", "sum"]);
        assert_eq!(
            all.map(|program| every_but.holds(program)),
            [false, true, true, false, false]
        );
        let one_case = table(None, &["cases/static/*.toml#c"]);
        assert_eq!(
            all.map(|program| one_case.holds(program)),
            [true, true, true, true, false]
        );
        // The array form is the table of its `include`, and documents carry each as written.
        let array = within(&["cases/**"]);
        let include = table(Some(&["cases/**"]), &[]);
        assert_eq!(
            all.map(|program| array.holds(program)),
            all.map(|program| include.holds(program))
        );
        assert_eq!(array.value()["domain"], serde_json::json!(["cases/**"]));
        assert_eq!(
            include.value()["domain"],
            serde_json::json!({"include": ["cases/**"]})
        );
        assert_eq!(
            but_slow.value()["domain"],
            serde_json::json!({"include": ["cases/**"], "exclude": ["cases/io/slow.imp"]})
        );
        assert_eq!(
            every_but.value()["domain"],
            serde_json::json!({"exclude": ["cases/static/many.toml", "sum"]})
        );
        assert_eq!(array.domain.as_ref().unwrap().describe(), "`cases/**`");
        assert_eq!(
            but_slow.domain.as_ref().unwrap().describe(),
            "include `cases/**`; exclude `cases/io/slow.imp`"
        );
    }

    /// An include pattern of a table that matches no program is refused at
    /// `domain.include[j]`; an exclude pattern that holds no program the include holds removes
    /// nothing and is refused at `domain.exclude[j]`; a domain its excludes leave empty is refused
    /// at `domain.exclude`.
    #[test]
    fn an_exclude_that_removes_nothing_or_everything_is_refused() {
        let programs = [
            program("sum", None),
            program("cases/a.imp", None),
            program("cases/b.imp", None),
        ];
        let refused = |projection: ProjectionSection| {
            domains_hold(&[default_projection(None), projection], &programs).unwrap_err()
        };
        let error = refused(table(Some(&["cases/*.imp", "cases/*.k"]), &["cases/a.imp"]));
        assert_eq!(error.key, "projection[1].domain.include[1]", "{error}");
        // `sum` is a program of the flow, but not one the domain includes.
        let error = refused(table(Some(&["cases/*.imp"]), &["cases/a.imp", "sum"]));
        assert_eq!(error.key, "projection[1].domain.exclude[1]", "{error}");
        assert!(error.message.contains("removes nothing"), "{error}");
        let error = refused(table(None, &["nothing"]));
        assert_eq!(error.key, "projection[1].domain.exclude[0]", "{error}");
        let error = refused(table(Some(&["cases/*.imp"]), &["cases/a.imp", "cases/b.*"]));
        assert_eq!(error.key, "projection[1].domain.exclude", "{error}");
        assert!(error.message.contains("removes every program"), "{error}");
        let error = refused(table(None, &["**"]));
        assert_eq!(error.key, "projection[1].domain.exclude", "{error}");
        // Overlapping excludes each remove something.
        assert_eq!(
            domains_hold(&[table(None, &["cases/*", "cases/a.imp"])], &programs),
            Ok(())
        );
    }
}
