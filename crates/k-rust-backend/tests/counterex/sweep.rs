//! ENDCHECK step 2a: every native control's recorded ends, read from its end.toml, against the
//! engine. Each row is a (control, end, assignment) with one verdict, as in [`super::validation`]:
//! FALSIFIED, QUIET, VACUOUS, NOT CHECKABLE or UNKNOWN (Z3 stopped at the per-query budget,
//! [`Budget::sweep`]: its resource limit, or the wall-clock backstop; the reason names which).
//!
//! The ends checked:
//! - `[default_end]` (and a strict `[[end]]` block carrying the earlier `defaults` shape) with
//!   `defaults = D`, a `finals` or `nomodel` end: under the decided defaults with D's readings
//!   (role `base`), and under every one-point variation of a registry point D does not fix (role
//!   `must-hold`);
//! - an `[[end]]` block that decides (`finals`, `nomodel`), its `readings` taken as its hypotheses:
//!   the same, except that the points the strict block's `open` names stand at their decided
//!   defaults there and are not varied (the block's document runs the points its readings do not
//!   name at their defaults);
//! - the strict block's `open = [ids]`: each id the engine has a field for is varied on the
//!   `[default_end]` (role `open`), positive evidence where a variation falsifies the default end;
//! - settled conventions (kk:t100/t406's laws, kk:t401/t399's injection conventions) are no
//!   readings and are never varied (KCore's ruling 7, 2026-12-05);
//! - a point is varied only where it can bear on the text ([`Text::bears`]).
//!
//! A registry row (open-points.toml `name`) or a block reading of an entry the engine has no field
//! for is recorded, not guessed: a decided default (or a pick of a decided policy) of such a row is
//! the engine's fixed treatment of it; any other value, in `defaults` or `readings`, is NOT
//! CHECKABLE (unmapped-reading).
//!
//! Run (an `#[ignore]`d research harness; its output is `$ENDCHECK_OUT`, default
//! target/endcheck-sweep.tsv):
//! `with-z3-static-5.3.3 cargo test -p k-rust-backend --no-default-features --features z3 --test
//! counterex -- --ignored --nocapture sweep`. `ENDCHECK_FILTER` (a substring of the directory
//! name), `ENDCHECK_STRIDE` (every k-th control) and `ENDCHECK_DEADLINE_SECS` (default 4800)
//! narrow or bound a run; past the deadline the workers stop and the summary is of the rows so far.
//! `ENDCHECK_WORKERS` sets the number of workers (default: available memory / 1.5 GiB, at most 16).
//! `ENDCHECK_RLIMIT` and `ENDCHECK_BACKSTOP_MS` override the per-search budget (recalibration;
//! [`Budget::sweep`]); the TSV's `rlimit` and `rlimit_max` columns are the rlimit Z3 consumed over
//! the row's checks and in its largest one (0 at a cache hit), and `ENDCHECK_TRACE_Z3` logs every
//! check's consumption and wall time.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::Write,
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};

use super::engine::{
    Answer, Budget, CtorMeaning, DvOutside, FunctionalMeaning, HooklessToken, InjectiveFunction,
    BytesNegativeStart, FloatRootInexact, InjectiveMeaning, MintDivZero, OverloadPick, OwiseBeside, PriorityForm, Reading,
    RuleBlocks, Surrogates, TermsFinite, Text, Theory, TotalMeaning, TwoPriorities, ValueCount, Verdict,
};
use z3::ast::Bool;

use k_rust_kore::kore::{
    ast::Pattern,
    parser::{parse_definition, parse_pattern},
};

pub(super) const BOUND: usize = 6;

pub(super) fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A registry point the engine has a [`Reading`] field for.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Point {
    Overload,
    Ctor,
    ValueCount,
    Functional,
    Injective,
    Finite,
    Token,
    DvOutside,
    Blocks,
    Total,
    InjectiveFunction,
    PriorityForm,
    TwoPriorities,
    OwiseRule,
    OwiseEq,
    Surrogates,
    BytesNegativeStart,
    MintDivZero,
    FloatRootInexact,
}

pub(super) const POINTS: [Point; 19] = [
    Point::Overload,
    Point::Ctor,
    Point::ValueCount,
    Point::Functional,
    Point::Injective,
    Point::Finite,
    Point::Token,
    Point::DvOutside,
    Point::Blocks,
    Point::Total,
    Point::InjectiveFunction,
    Point::PriorityForm,
    Point::TwoPriorities,
    Point::OwiseRule,
    Point::OwiseEq,
    Point::Surrogates,
    Point::BytesNegativeStart,
    Point::MintDivZero,
    Point::FloatRootInexact,
];

impl Point {
    /// The catalogue entry whose row the field is (the engine's `kk:` comments).
    pub(super) fn of_entry(entry: &str) -> Option<Point> {
        let entry = entry.split(['/', '#']).next().unwrap_or(entry);
        Some(match entry {
            "kk:t407-overload-uncovered" => Point::Overload,
            "kk:t396-ctor-attribute-alone" => Point::Ctor,
            "kk:t400-ctor-functional" => Point::ValueCount,
            "kk:t397-functional-attribute-alone" => Point::Functional,
            "kk:t493-injective-attribute-alone" => Point::Injective,
            "kk:t710-ctor-terms-finite" => Point::Finite,
            "kk:t440-hookless-token-dv" => Point::Token,
            "kk:t815-dv-outside-domain" => Point::DvOutside,
            "kk:t03-applied-rule-blocks" => Point::Blocks,
            "kk:t464-total-attribute-alone" => Point::Total,
            "kk:t801-injective-function-symbol" => Point::InjectiveFunction,
            "kk:t409-priority-not-numeral" => Point::PriorityForm,
            "kk:t410-two-priority-attributes" => Point::TwoPriorities,
            "kk:t424-rewrite-owise-beside-another-priority" => Point::OwiseRule,
            "kk:t425-eq-owise-beside-another-priority" => Point::OwiseEq,
            // t712's readings are t802's (same_as).
            "kk:t802-string-surrogate-characters" | "kk:t712-chrchar-surrogate" => {
                Point::Surrogates
            }
            "kk:t447-replaceat-memset-negative-start" => Point::BytesNegativeStart,
            "kk:t441-mint-division-by-zero" => Point::MintDivZero,
            "kk:t843-float-root-inexact" => Point::FloatRootInexact,
            _ => return None,
        })
    }

    pub(super) fn tag(self) -> &'static str {
        match self {
            Point::Overload => "t407",
            Point::Ctor => "t396",
            Point::ValueCount => "t400",
            Point::Functional => "t397",
            Point::Injective => "t493",
            Point::Finite => "t710",
            Point::Token => "t440",
            Point::DvOutside => "t815",
            Point::Blocks => "t03",
            Point::Total => "t464",
            Point::InjectiveFunction => "t801",
            Point::PriorityForm => "t409",
            Point::TwoPriorities => "t410",
            Point::OwiseRule => "t424",
            Point::OwiseEq => "t425",
            Point::Surrogates => "t802",
            Point::BytesNegativeStart => "t447",
            Point::MintDivZero => "t441",
            Point::FloatRootInexact => "t843",
        }
    }

    /// The entry's readings the engine encodes (t407's distinct and as-written are not, nor t801's
    /// rest), and a decided policy's own name where the engine computes the policy.
    pub(super) fn names(self) -> &'static [&'static str] {
        match self {
            Point::Overload => &[
                "meet-closed-family",
                "overload-equal",
                "overload-equal-covered-only",
            ],
            Point::Ctor => &[
                "stated-laws-only",
                "no-confusion",
                "constructors-for-sort",
                "constructors-unless-equated",
            ],
            Point::ValueCount => &["one-value", "at-least-one"],
            Point::Functional => &["functional-axiom", "stated-laws-only"],
            Point::Injective => &[
                "injectivity-unless-equated",
                "attribute-only",
                "injectivity-axiom",
                "unique-output",
            ],
            Point::Finite => &["generated", "one-step"],
            Point::Token => &[
                "distinct-elements",
                "every-string-one-element",
                "distinct-texts",
                "unconstrained",
            ],
            Point::DvOutside => &["no-sentence", "not-valid"],
            Point::Blocks => &["applied-blocks", "undefined-rhs-does-not-block"],
            Point::Total => &["at-least-one", "states-nothing"],
            Point::InjectiveFunction => &[
                "injectivity-unless-equated",
                "injective-word",
                "injective-gloss",
                "unique-output",
            ],
            Point::PriorityForm => &[
                "nonnegative-numeral-else-unstated",
                "as-integer",
                "unread-is-50",
                "unstated",
            ],
            Point::TwoPriorities => &["priority-smaller", "priority-larger"],
            Point::OwiseRule | Point::OwiseEq => {
                &["least-candidate", "priority-attribute", "priority-owise"]
            }
            Point::Surrogates => &["scalar-values-only", "surrogates-are-characters"],
            Point::BytesNegativeStart => &["no-value", "rest"],
            Point::MintDivZero => &["no-value", "rest", "some-value", "modulus-dividend"],
            Point::FloatRootInexact => &["nearest-even", "unnamed-or-none"],
        }
    }

    /// Sets the field to the named reading; false where the engine has no value for it. A
    /// decided policy's own name sets the field the engine computes the policy at.
    pub(super) fn apply(self, r: &mut Reading, name: &str) -> bool {
        match (self, name) {
            (Point::Overload, "meet-closed-family") => r.overload = OverloadPick::MeetClosedFamily,
            (Point::Overload, "overload-equal") => r.overload = OverloadPick::OverloadEqual,
            (Point::Overload, "overload-equal-covered-only") => {
                r.overload = OverloadPick::CoveredOnly
            }
            (Point::Ctor, "stated-laws-only") => r.ctor = CtorMeaning::StatedLawsOnly,
            (Point::Ctor, "no-confusion") => r.ctor = CtorMeaning::NoConfusion,
            (Point::Ctor, "constructors-for-sort") => r.ctor = CtorMeaning::ConstructorsForSort,
            (Point::Ctor, "constructors-unless-equated") => {
                r.ctor = CtorMeaning::ConstructorsUnlessEquated
            }
            (Point::ValueCount, "one-value") => r.value_count = ValueCount::OneValue,
            (Point::ValueCount, "at-least-one") => r.value_count = ValueCount::AtLeastOne,
            (Point::Functional, "functional-axiom") => {
                r.functional = FunctionalMeaning::FunctionalAxiom
            }
            (Point::Functional, "stated-laws-only") => {
                r.functional = FunctionalMeaning::StatedLawsOnly
            }
            (Point::Injective, "injectivity-unless-equated") => {
                r.injective = InjectiveMeaning::InjectivityUnlessEquated
            }
            (Point::Injective, "attribute-only") => r.injective = InjectiveMeaning::AttributeOnly,
            (Point::Injective, "injectivity-axiom") => {
                r.injective = InjectiveMeaning::InjectivityAxiom
            }
            (Point::Injective, "unique-output") => r.injective = InjectiveMeaning::UniqueOutput,
            (Point::Finite, "generated") => r.finite = TermsFinite::Generated,
            (Point::Finite, "one-step") => r.finite = TermsFinite::OneStep,
            (Point::Token, "distinct-elements") => r.token = HooklessToken::DistinctElements,
            (Point::Token, "every-string-one-element") => {
                r.token = HooklessToken::EveryStringOneElement
            }
            (Point::Token, "distinct-texts") => r.token = HooklessToken::DistinctTexts,
            (Point::Token, "unconstrained") => r.token = HooklessToken::Unconstrained,
            (Point::DvOutside, "no-sentence") => r.dv_outside = DvOutside::NoSentence,
            (Point::DvOutside, "not-valid") => r.dv_outside = DvOutside::NotValid,
            (Point::Blocks, "applied-blocks") => r.blocks = RuleBlocks::AppliedBlocks,
            (Point::Blocks, "undefined-rhs-does-not-block") => {
                r.blocks = RuleBlocks::UndefinedRhsDoesNotBlock
            }
            (Point::Total, "at-least-one") => r.total = TotalMeaning::AtLeastOne,
            (Point::Total, "states-nothing") => r.total = TotalMeaning::StatesNothing,
            (Point::InjectiveFunction, "injectivity-unless-equated") => {
                r.injective_function = InjectiveFunction::InjectivityUnlessEquated
            }
            (Point::InjectiveFunction, "injective-word") => {
                r.injective_function = InjectiveFunction::InjectiveWord
            }
            (Point::InjectiveFunction, "injective-gloss") => {
                r.injective_function = InjectiveFunction::InjectiveGloss
            }
            (Point::InjectiveFunction, "unique-output") => {
                r.injective_function = InjectiveFunction::UniqueOutput
            }
            (Point::PriorityForm, "nonnegative-numeral-else-unstated") => {
                r.priority_form = PriorityForm::Policy
            }
            (Point::PriorityForm, "as-integer") => r.priority_form = PriorityForm::AsInteger,
            (Point::PriorityForm, "unread-is-50") => r.priority_form = PriorityForm::UnreadIs50,
            (Point::PriorityForm, "unstated") => r.priority_form = PriorityForm::Unstated,
            (Point::TwoPriorities, "priority-smaller") => r.two_priorities = TwoPriorities::Smaller,
            (Point::TwoPriorities, "priority-larger") => r.two_priorities = TwoPriorities::Larger,
            (Point::Surrogates, "scalar-values-only") => r.surrogates = Surrogates::ScalarValuesOnly,
            (Point::Surrogates, "surrogates-are-characters") => {
                r.surrogates = Surrogates::SurrogatesAreCharacters
            }
            (Point::BytesNegativeStart, "no-value") => {
                r.bytes_negative_start = BytesNegativeStart::NoValue
            }
            (Point::BytesNegativeStart, "rest") => r.bytes_negative_start = BytesNegativeStart::Rest,
            (Point::MintDivZero, "no-value") => r.mint_div_zero = MintDivZero::NoValue,
            (Point::FloatRootInexact, "nearest-even") => {
                r.float_root_inexact = FloatRootInexact::NearestEven
            }
            (Point::FloatRootInexact, "unnamed-or-none") => {
                r.float_root_inexact = FloatRootInexact::UnnamedOrNone
            }
            (Point::MintDivZero, "rest") => r.mint_div_zero = MintDivZero::Rest,
            (Point::MintDivZero, "some-value") => r.mint_div_zero = MintDivZero::SomeValue,
            (Point::MintDivZero, "modulus-dividend") => {
                r.mint_div_zero = MintDivZero::ModulusDividend
            }
            (Point::OwiseRule | Point::OwiseEq, n) => {
                let v = match n {
                    "least-candidate" => OwiseBeside::Least,
                    "priority-attribute" => OwiseBeside::Attribute,
                    "priority-owise" => OwiseBeside::Owise,
                    _ => return false,
                };
                if self == Point::OwiseRule {
                    r.owise_rule = v
                } else {
                    r.owise_eq = v
                }
            }
            _ => return false,
        }
        true
    }

    /// The one-point variations of `base` at this point.
    fn variations(self, base: &Reading) -> Vec<Reading> {
        self.names()
            .iter()
            .filter_map(|n| {
                let mut r = *base;
                self.apply(&mut r, n);
                (r != *base).then_some(r)
            })
            .collect()
    }
}

/// KCore's registry: row name to (entry, decided default or policy name).
pub(super) struct Registry {
    /// Row name to (entry, decided default or policy, the decided values: the default, or the
    /// policy's name and its picks).
    pub(super) rows: BTreeMap<String, (String, Option<String>, Vec<String>)>,
    /// Entry (with `/point` where the row has one) to the decided default.
    defaults: BTreeMap<String, String>,
    /// Entry (with `/point` where the row has one) to the decided values: the default, or the
    /// policy's name and its picks.
    pub(super) decided: BTreeMap<String, Vec<String>>,
}

impl Registry {
    pub(super) fn load() -> Registry {
        let source = std::fs::read_to_string(root().join("kcore/open-points.toml"))
            .expect("open-points.toml");
        let table: toml::Table = source.parse().expect("open-points.toml parses");
        let mut rows = BTreeMap::new();
        let mut defaults = BTreeMap::new();
        let mut decided_by_key = BTreeMap::new();
        for p in table["parameter"].as_array().expect("parameter rows") {
            let s = |k: &str| p.get(k).and_then(|v| v.as_str()).map(String::from);
            let entry = s("entry").expect("entry");
            let decided = s("status").as_deref() == Some("decided");
            let default = if decided {
                s("default").or_else(|| s("policy"))
            } else {
                None
            };
            let key = match s("point") {
                Some(pt) => format!("{entry}/{pt}"),
                None => entry.clone(),
            };
            if let Some(d) = &default {
                defaults.insert(key.clone(), d.clone());
            }
            let mut decided_values: Vec<String> = default.iter().cloned().collect();
            if decided {
                decided_values.extend(p.get("picks").map(strings).unwrap_or_default());
            }
            if decided {
                decided_by_key.insert(key, decided_values.clone());
            }
            rows.insert(s("name").expect("name"), (entry, default, decided_values));
        }
        Registry {
            rows,
            defaults,
            decided: decided_by_key,
        }
    }
}

/// An end as end.toml writes it.
#[derive(Clone)]
enum EndSrc {
    NoModel,
    Finals(Vec<String>),
}

/// A decided end and the assignment it is taken under.
struct Decided {
    label: String,
    src: EndSrc,
    /// The base assignment, or why the engine cannot take it.
    base: Result<Reading, String>,
    fixed: BTreeSet<Point>,
    /// For a `[default_end]`: the strict block's open ids and their points.
    open: Vec<(String, Option<Point>)>,
    unmapped: Vec<String>,
}

/// A control's end.toml read into decided ends, open-evidence requests and skipped ends.
struct Spec {
    module: String,
    module_absent: bool,
    decided: Vec<Decided>,
    skipped: Vec<String>,
    /// Open ids that get no evidence run, with why.
    open_notes: Vec<(String, String)>,
}

fn strings(v: &toml::Value) -> Vec<String> {
    match v {
        toml::Value::String(s) => vec![s.clone()],
        toml::Value::Array(a) => a
            .iter()
            .filter_map(|x| x.as_str().map(String::from))
            .collect(),
        _ => vec![],
    }
}

const END_KEYS: [&str; 7] = [
    "finals",
    "open",
    "nomodel",
    "refused",
    "unsupported",
    "unwritable",
    "undetermined",
];

fn end_key(block: &toml::Table) -> Option<&'static str> {
    END_KEYS.into_iter().find(|k| block.contains_key(*k))
}

/// Applies `defaults` (registry row names) and `readings` (hypothesis ids) to the decided
/// defaults.
fn assignment(
    registry: &Registry,
    defaults: Option<&toml::Table>,
    readings: &[String],
) -> (Result<Reading, String>, BTreeSet<Point>, Vec<String>) {
    let mut r = Reading::DECIDED;
    let mut fixed = BTreeSet::new();
    let mut unmapped = vec![];
    for (name, value) in defaults.into_iter().flatten() {
        let value = value.as_str().unwrap_or_default();
        let point = registry
            .rows
            .get(name)
            .and_then(|(entry, _, _)| Point::of_entry(entry));
        match point {
            Some(p) if p.apply(&mut r, value) => {
                fixed.insert(p);
            }
            Some(p) => {
                return (
                    Err(format!(
                        "reading not encoded: {name} = {value} ({})",
                        p.tag()
                    )),
                    fixed,
                    unmapped,
                );
            }
            // A row the engine has no field for: its decided value is the engine's fixed
            // treatment; another value is a reading the engine does not encode.
            None if registry
                .rows
                .get(name)
                .is_some_and(|(_, _, decided)| decided.iter().any(|d| d == value)) =>
            {
                unmapped.push(format!("{name}={value}"))
            }
            None => {
                return (
                    Err(format!("unmapped-reading: {name} = {value}")),
                    fixed,
                    unmapped,
                );
            }
        }
    }
    for id in readings {
        let (entry, reading) = id.split_once('#').unwrap_or((id, ""));
        match Point::of_entry(entry) {
            Some(p) if p.apply(&mut r, reading) => {
                fixed.insert(p);
            }
            Some(_) => {
                return (Err(format!("reading not encoded: {id}")), fixed, unmapped);
            }
            None if registry.defaults.get(entry).map(String::as_str) == Some(reading) => {
                unmapped.push(id.clone())
            }
            None => {
                return (Err(format!("unmapped-reading: {id}")), fixed, unmapped);
            }
        }
    }
    (Ok(r), fixed, unmapped)
}

fn read_spec(source: &str, registry: &Registry) -> Result<Spec, String> {
    let table: toml::Table = source.parse().map_err(|e| format!("end.toml: {e}"))?;
    let module = table
        .get("module")
        .and_then(|v| v.as_str())
        .ok_or("end.toml: no module")?
        .to_string();
    let module_absent = table
        .get("module_absent")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let mut spec = Spec {
        module,
        module_absent,
        decided: vec![],
        skipped: vec![],
        open_notes: vec![],
    };
    let empty = vec![];
    let blocks = table
        .get("end")
        .and_then(|v| v.as_array())
        .unwrap_or(&empty);
    let mut strict_open: Vec<String> = vec![];
    // The entries of `spec.decided` that are blocks with readings.
    let mut reading_blocks: Vec<usize> = vec![];
    for (i, block) in blocks.iter().enumerate() {
        let Some(block) = block.as_table() else {
            continue;
        };
        let readings = block.get("readings").map(strings).unwrap_or_default();
        let Some(key) = end_key(block) else {
            spec.skipped.push("no end key".into());
            continue;
        };
        if key == "open" && readings.is_empty() {
            strict_open = strings(&block[key]);
            continue;
        }
        let src = match key {
            "nomodel" => EndSrc::NoModel,
            "finals" => EndSrc::Finals(strings(&block[key])),
            other => {
                spec.skipped.push(other.into());
                continue;
            }
        };
        let defaults = block.get("defaults").and_then(|v| v.as_table());
        let (base, fixed, unmapped) = assignment(registry, defaults, &readings);
        let mut label = format!("end[{i}]:{key}");
        if defaults.is_some() {
            label.push_str("+defaults");
        }
        if !readings.is_empty() {
            label.push_str(&format!(" readings={}", readings.join(",")));
            reading_blocks.push(spec.decided.len());
        }
        spec.decided.push(Decided {
            label,
            src,
            base,
            fixed,
            open: vec![],
            unmapped,
        });
    }
    // A block with readings is the end of its document's run, and that run takes every decided
    // point its readings do not name at the registry's decided default (KDEFAULTS, README.md
    // "$READINGS"; the controls' arguments: "the other points at their decided defaults"). The
    // points the strict block leaves open are the ones the control's blocks part the end on, so
    // at a reading block they stand at their defaults and are not varied as must-hold: a variation
    // there is another block's assignment (or no block's), not a fact the block states.
    let held: BTreeSet<Point> = strict_open
        .iter()
        .filter_map(|id| Point::of_entry(id))
        .collect();
    for &i in &reading_blocks {
        spec.decided[i].fixed.extend(held.iter().copied());
    }
    let default_end = table.get("default_end").and_then(|v| v.as_table());
    let mut default_decided = false;
    if let Some(block) = default_end {
        match end_key(block) {
            Some(key @ ("finals" | "nomodel")) => {
                let src = if key == "nomodel" {
                    EndSrc::NoModel
                } else {
                    EndSrc::Finals(strings(&block[key]))
                };
                let defaults = block.get("defaults").and_then(|v| v.as_table());
                let readings = block.get("readings").map(strings).unwrap_or_default();
                let (base, fixed, unmapped) = assignment(registry, defaults, &readings);
                let open = strict_open
                    .iter()
                    .map(|id| (id.clone(), Point::of_entry(id)))
                    .collect::<Vec<_>>();
                for (id, p) in &open {
                    if p.is_none() {
                        spec.open_notes.push((id.clone(), "unmapped".into()));
                    }
                }
                spec.decided.push(Decided {
                    label: format!("default_end:{key}"),
                    src,
                    base,
                    fixed,
                    open,
                    unmapped,
                });
                default_decided = true;
            }
            Some(other) => spec.skipped.push(format!("default_end:{other}")),
            None => spec.skipped.push("default_end:no end key".into()),
        }
    }
    if !default_decided {
        let why = if default_end.is_some() {
            "default end undecided"
        } else {
            "no default end"
        };
        for id in &strict_open {
            spec.open_notes.push((id.clone(), why.into()));
        }
    }
    Ok(spec)
}

#[derive(Clone)]
struct Row {
    control: String,
    end: String,
    role: &'static str,
    point: String,
    assignment: String,
    verdict: &'static str,
    detail: String,
    model: Option<String>,
    unmapped: String,
    encode_ms: u128,
    solve_ms: u128,
    /// Z3's rlimit consumption: over the row's checks, and its largest check.
    rlimit: (u64, u64),
}

pub(super) fn carriers(model: &str) -> String {
    model
        .lines()
        .take_while(|l| *l != "encoded:")
        .filter(|l| !l.starts_with(' '))
        .filter_map(|l| l.strip_suffix(" elements"))
        .map(|l| l.replacen(": ", "=", 1))
        .collect::<Vec<_>>()
        .join(",")
}

/// Verdicts already searched, keyed by the encoded theory's conjunction and the query (both
/// structurally, in the thread's Z3 context): equal keys are the same search. One per thread and
/// per control.
pub(super) type Cache = HashMap<(Bool, Bool), (&'static str, String, Option<String>)>;

/// One verdict: (verdict, carriers or reason, model, encode ms, solve ms, rlimit consumed by Z3
/// over the row's checks and by its largest one).
pub(super) type Checked = (&'static str, String, Option<String>, u128, u128, (u64, u64));

/// One verdict ([`Checked`]). Each search stops at [`Budget::sweep`].
pub(super) fn check(
    text: &Text,
    start: &Pattern,
    answer: &Answer,
    reading: Reading,
    cache: Option<&mut Cache>,
) -> Checked {
    let t0 = Instant::now();
    let budget = Budget::sweep();
    let mut extra = vec![start];
    if let Answer::Finals(f) = answer {
        extra.extend(f.iter());
    }
    let theory = match Theory::new(text, reading, BOUND, &extra) {
        Ok(t) => t,
        Err(e) => {
            let finals_form = matches!(answer, Answer::Finals(f) if !f.is_empty())
                && Theory::new(text, reading, BOUND, &[start]).is_ok();
            let why = if finals_form && !e.contains("NOT CHECKABLE") {
                format!("finals-form: {e}")
            } else {
                e
            };
            return ("NOT CHECKABLE", why, None, t0.elapsed().as_millis(), 0, (0, 0));
        }
    };
    let query = match theory.negation(start, answer) {
        Ok(q) => q,
        Err(e) => {
            return (
                "NOT CHECKABLE",
                if e.contains("NOT CHECKABLE") {
                    e
                } else {
                    format!("finals-form: {e}")
                },
                None,
                t0.elapsed().as_millis(),
                0,
                theory.rlimit_spent(),
            );
        }
    };
    let encode = t0.elapsed().as_millis();
    let key = cache.as_ref().map(|_| (theory.encoded(), query.clone()));
    if let (Some(cache), Some(key)) = (cache.as_ref(), key.as_ref())
        && let Some(hit) = cache.get(key)
    {
        return (hit.0, hit.1.clone(), hit.2.clone(), encode, 0, (0, 0));
    }
    let t1 = Instant::now();
    // KCore's R4: a Z3 unknown where a theory quantifier may stand is NOT CHECKABLE.
    let theoryful = text.has_theory_sort();
    let unknown = |phase: &str, w: String| {
        if theoryful {
            ("NOT CHECKABLE", format!("theory: Z3 unknown ({phase}): {w}"), None)
        } else {
            ("UNKNOWN", format!("{phase}: {w}"), None)
        }
    };
    // The full theory has no model: a value end is VALUE-ON-NO-MODEL only if the theory stays
    // unsat with the injectivity laws of symbols with a theory-sorted argument left out (KCore's
    // R3); a model of that relaxed theory only is an infinite image, NOT CHECKABLE. A text
    // without a theory sort keeps VACUOUS (no model up to the bound, information only).
    // KCore (2026-12-05, on A4's sweep): VALUE-ON-NO-MODEL is a claim that the text has no model,
    // so it needs a cause no bound makes (a value law false as a closed sentence, `contradicted`).
    // Without one, finite sorts' injectivity can outgrow the bound (c1063, c1064, c1615): that is
    // VACUOUS, information only.
    let on_no_model = |n: usize| {
        if theory.contradicted {
            ("VALUE-ON-NO-MODEL", cause(&theory, n), None)
        } else {
            (
                "VACUOUS",
                format!("no model up to {n} even without injectivity at theory arguments; cause not isolated, so the bound's effect is not excluded"),
                None,
            )
        }
    };
    let no_model = |n: usize| {
        if !theoryful {
            return ("VACUOUS", format!("no model up to {n}"), None);
        }
        match theory.search_with(&Bool::from_bool(true), budget, false) {
            Verdict::NoModelUpTo(_) if matches!(answer, Answer::NoModel) => (
                "VACUOUS",
                format!("no model up to {n}, injectivity at theory arguments left out"),
                None,
            ),
            Verdict::NoModelUpTo(_) => on_no_model(n),
            Verdict::Model(_) => (
                "NOT CHECKABLE",
                "theory: infinite image (a model only without the injectivity laws of symbols with a theory-sorted argument)".to_string(),
                None,
            ),
            Verdict::Unknown(w) => unknown("relaxed", w),
        }
    };
    let out = match theory.search(&query, budget) {
        // KCore's R4: chr beyond 0x2FFFF is uninterpreted, so a falsifier may rest on it.
        Verdict::Model(_) if text.has_chr() => (
            "NOT CHECKABLE",
            "theory: a falsifier where STRING.chr beyond 0x2FFFF is uninterpreted".to_string(),
            None,
        ),
        // BYTES.int2bytes's bytes are uninterpreted (its length alone is stated).
        Verdict::Model(_) if text.has_hook("BYTES.int2bytes") => (
            "NOT CHECKABLE",
            "theory: a falsifier where BYTES.int2bytes's bytes are uninterpreted".to_string(),
            None,
        ),
        // /sMInt and %sMInt at a negative operand are uninterpreted (t441's "not ruled here").
        Verdict::Model(_) if text.has_hook("MINT.sdiv") || text.has_hook("MINT.srem") => (
            "NOT CHECKABLE",
            "theory: a falsifier where MINT.sdiv/srem at a negative operand are uninterpreted".to_string(),
            None,
        ),
        // A FLOAT hook applied where the encoder leaves it uninterpreted (a weakening).
        Verdict::Model(_) if !theory.weakened.borrow().is_empty() => (
            "NOT CHECKABLE",
            format!(
                "theory: a falsifier where {:?} are applied at arguments the encoding leaves uninterpreted",
                theory.weakened.borrow()
            ),
            None,
        ),
        Verdict::Model(m) => ("FALSIFIED", carriers(&m), Some(m)),
        Verdict::Unknown(w) => unknown("falsifier", w),
        Verdict::NoModelUpTo(n) if matches!(answer, Answer::NoModel) => no_model(n),
        // With a theory sort, the relaxed theory first: where it has no model neither has the
        // full theory (it states more), so its search decides both.
        Verdict::NoModelUpTo(n) if theoryful => {
            match theory.search_with(&Bool::from_bool(true), budget, false) {
                Verdict::NoModelUpTo(_) => on_no_model(n),
                Verdict::Unknown(w) => unknown("relaxed", w),
                Verdict::Model(_) => match theory.search(&Bool::from_bool(true), budget) {
                    Verdict::Model(m) => ("QUIET", carriers(&m), None),
                    Verdict::NoModelUpTo(_) => no_model(n),
                    Verdict::Unknown(w) => unknown("vacuity", w),
                },
            }
        }
        Verdict::NoModelUpTo(n) => match theory.search(&Bool::from_bool(true), budget) {
            Verdict::Model(m) => ("QUIET", carriers(&m), None),
            Verdict::NoModelUpTo(_) => no_model(n),
            Verdict::Unknown(w) => unknown("vacuity", w),
        },
    };
    if let (Some(cache), Some(key)) = (cache, key) {
        cache.insert(key, out.clone());
    }
    (out.0, out.1, out.2, encode, t1.elapsed().as_millis(), theory.rlimit_spent())
}

/// Why the theory has no model, where a hooked operation's value law alone contradicts its hook:
/// the law gives a value at every argument and a settled row gives none at the witness named.
pub(super) fn cause(theory: &Theory, n: usize) -> String {
    if theory.value_laws.is_empty() {
        return format!("cause not isolated (no model up to {n} without injectivity at theory arguments)");
    }
    let laws: Vec<String> = theory
        .value_laws
        .iter()
        .map(|(sym, hook, why)| {
            let at = match hook.as_str() {
                "STRING.chr" => "-1 (kk:t174-chr-off-range, settled: no value off the code points)",
                "BYTES.get" | "BYTES.update" | "BYTES.substr" => {
                    "an index off the valid ones (domains.md:2104-2105, 2115, 2136-2139: #False/#Bottom)"
                }
                "BYTES.replaceAt" => {
                    "a run ending past dest (domains.md:2146-2147: #False), or a negative start (row bytes-negative-start, no-value)"
                }
                "MINT.sdiv" | "MINT.srem" | "MINT.udiv" | "MINT.urem" => {
                    "a zero divisor (row mint-division-by-zero, no-value)"
                }
                _ => "a zero divisor (kk:t31, settled: no value)",
            };
            format!("{why} gives {sym} ({hook}) a value at every argument; the hook has none at {at}")
        })
        .collect();
    format!("cause: {}", laws.join("; "))
}

/// The NOT CHECKABLE reason category of an engine or load message.
pub(super) fn category(msg: &str) -> String {
    let c = if msg.contains("rewrite-form") {
        "rewrite-form"
    } else if msg.contains("t409:") {
        "t409 open number"
    } else if msg.contains("t03 undefined-rhs") {
        "t03 App' open"
    } else if msg.contains("t12:") {
        "t12 sibling sorts"
    } else if msg.starts_with("unmapped-reading") {
        "unmapped-reading"
    } else if msg.starts_with("finals-form") {
        "finals-form"
    } else if msg.starts_with("parse") {
        "parse error"
    } else if msg.contains("encoding size:") {
        "encoding size"
    } else if msg.contains("infinite image") {
        "theory: infinite image"
    } else if msg.contains("Z3 unknown") {
        "theory: Z3 unknown"
    } else if msg.contains("STRING.chr beyond") {
        "theory: chr beyond 0x2FFFF"
    } else if msg.contains("int2bytes's bytes") {
        "theory: int2bytes bytes"
    } else if msg.contains("the encoding leaves uninterpreted") {
        "theory: FLOAT hook uninterpreted"
    } else if msg.contains("sdiv/srem at a negative operand") {
        "theory: signed MInt division at a negative operand"
    } else if msg.contains("theory:") {
        "theory: form"
    } else if msg.contains("unencoded hook") {
        "unencoded hook"
    } else if msg.contains("into a hooked sort") {
        "constructor into a hooked sort"
    } else if msg.contains("hooked sort") || msg.contains("hooked symbol") {
        "hooked sort or symbol"
    } else if msg.contains("subsort chain") {
        "subsort chain"
    } else if msg.starts_with("alias ") {
        "alias"
    } else if msg.contains("set variable") {
        "set variable"
    } else if msg.contains("t440 distinct-elements") {
        "t440 distinct-elements"
    } else if msg.contains("t815 not-valid") {
        "t815 not-valid"
    } else if msg.contains("anywhere{}()") {
        "anywhere+constructor"
    } else if msg.contains("stated-laws-only") {
        "stated-laws-only no-value form"
    } else if msg.starts_with("reading not encoded") {
        "reading not encoded"
    } else {
        return format!("other: {}", msg.chars().take(90).collect::<String>());
    };
    c.to_string()
}

struct Loaded {
    spec: Spec,
    text: Text,
    start: Pattern,
}

fn load(dir: &str, registry: &Registry) -> Result<Loaded, String> {
    let base = root().join("krs/semantics/kore/native/controls").join(dir);
    let end =
        std::fs::read_to_string(base.join("end.toml")).map_err(|_| "no end.toml".to_string())?;
    let spec = read_spec(&end, registry)?;
    if spec.module_absent {
        return Err("module_absent (refused end, skipped)".into());
    }
    let source = std::fs::read_to_string(base.join(format!("{dir}.kore")))
        .map_err(|e| format!("other: read text: {e}"))?;
    let definition = parse_definition(&source).map_err(|e| format!("parse: {e:?}"))?;
    let text = Text::load(&definition, &spec.module)?;
    let start = std::fs::read_to_string(base.join("start.kore"))
        .map_err(|e| format!("other: read start: {e}"))?;
    let start = parse_pattern(start.trim()).map_err(|e| format!("parse: start: {e:?}"))?;
    Ok(Loaded { spec, text, start })
}

fn answer_of(src: &EndSrc) -> Result<Answer, String> {
    Ok(match src {
        EndSrc::NoModel => Answer::NoModel,
        EndSrc::Finals(f) => Answer::Finals(
            f.iter()
                .map(|p| parse_pattern(p.trim()))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("finals-form: parse: {e:?}"))?,
        ),
    })
}

struct TaskResult {
    dir: String,
    phase: u8,
    load: Option<String>,
    rows: Vec<Row>,
    skipped: Vec<String>,
    open_notes: Vec<(String, String)>,
    unmapped: Vec<String>,
    ms: u128,
}

/// Phase 1: the base row of every decided end; phase 2: the variations.
fn run_task(dir: &str, phase: u8, registry: &Registry) -> TaskResult {
    let t0 = Instant::now();
    let mut out = TaskResult {
        dir: dir.to_string(),
        phase,
        load: None,
        rows: vec![],
        skipped: vec![],
        open_notes: vec![],
        unmapped: vec![],
        ms: 0,
    };
    let loaded = match load(dir, registry) {
        Ok(l) => l,
        Err(e) => {
            out.load = Some(e);
            return out;
        }
    };
    if phase == 1 {
        out.skipped = loaded.spec.skipped.clone();
        out.open_notes = loaded.spec.open_notes.clone();
    }
    for d in &loaded.spec.decided {
        let unmapped = d.unmapped.join(",");
        if phase == 1 {
            out.unmapped.extend(d.unmapped.iter().cloned());
        }
        let mut push =
            |role: &'static str,
             point: String,
             reading: Option<Reading>,
             result: Checked| {
                out.rows.push(Row {
                    control: dir.to_string(),
                    end: d.label.clone(),
                    role,
                    point,
                    assignment: reading.map(|r| r.label()).unwrap_or_default(),
                    verdict: result.0,
                    detail: result.1,
                    model: result.2,
                    unmapped: unmapped.clone(),
                    encode_ms: result.3,
                    solve_ms: result.4,
                    rlimit: result.5,
                })
            };
        let base = match &d.base {
            Ok(b) => *b,
            Err(e) => {
                if phase == 1 {
                    push(
                        "base",
                        "-".into(),
                        None,
                        ("NOT CHECKABLE", e.clone(), None, 0, 0, (0, 0)),
                    );
                    for (id, _) in &d.open {
                        out.open_notes
                            .push((id.clone(), "base reading not encoded".into()));
                    }
                }
                continue;
            }
        };
        let answer = match answer_of(&d.src) {
            Ok(a) => a,
            Err(e) => {
                if phase == 1 {
                    push(
                        "base",
                        "-".into(),
                        Some(base),
                        ("NOT CHECKABLE", e, None, 0, 0, (0, 0)),
                    );
                }
                continue;
            }
        };
        if phase == 1 {
            let r = check(&loaded.text, &loaded.start, &answer, base, None);
            push("base", "-".into(), Some(base), r);
            continue;
        }
        for p in POINTS {
            let open: Vec<&String> = d
                .open
                .iter()
                .filter(|(_, q)| *q == Some(p))
                .map(|(id, _)| id)
                .collect();
            if open.is_empty() && !loaded.text.bears(p.tag()) {
                continue;
            }
            let (role, point) = if let Some(id) = open.first() {
                ("open", (*id).clone())
            } else if d.fixed.contains(&p) {
                continue;
            } else {
                ("must-hold", p.tag().to_string())
            };
            for v in p.variations(&base) {
                let r = check(&loaded.text, &loaded.start, &answer, v, None);
                push(role, point.clone(), Some(v), r);
            }
        }
    }
    out.ms = t0.elapsed().as_millis();
    out
}

pub(super) fn workers() -> usize {
    if let Some(n) = std::env::var("ENDCHECK_WORKERS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
    {
        return n.max(1);
    }
    let kib = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|m| {
            m.lines()
                .find(|l| l.starts_with("MemAvailable:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse::<u64>().ok())
        })
        .unwrap_or(0);
    ((kib / (1536 * 1024)) as usize).clamp(1, 16)
}

pub(super) fn tsv(s: &str) -> String {
    s.replace(['\t', '\n'], " ")
}

/// A reading block's document runs the points its readings do not name at their decided
/// defaults, so the points the strict block leaves open are held there (not varied as must-hold),
/// in whichever order the blocks are written; default_end still varies them as open evidence.
#[test]
fn reading_blocks_hold_the_strict_open_points() {
    let registry = Registry::load();
    let src = r#"
module = "M"
argument = "a"

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ['Lbld{}()']

[[end]]
open = ["kk:t400-ctor-functional", "kk:t843-float-root-inexact"]

[default_end]
defaults = { constructor-term-value-count = "one-value" }
finals = ['Lbld{}()']
"#;
    let spec = read_spec(src, &registry).expect("spec");
    let block = spec
        .decided
        .iter()
        .find(|d| d.label.contains("readings="))
        .expect("the reading block");
    assert!(block.fixed.contains(&Point::Blocks));
    assert!(block.fixed.contains(&Point::ValueCount));
    assert!(block.fixed.contains(&Point::FloatRootInexact));
    assert!(!block.fixed.contains(&Point::Ctor));
    let default = spec
        .decided
        .iter()
        .find(|d| d.label.starts_with("default_end"))
        .expect("default_end");
    assert!(!default.fixed.contains(&Point::FloatRootInexact));
    assert_eq!(default.open.len(), 2);
}

#[test]
#[ignore = "research harness: ENDCHECK step 2a sweep"]
fn sweep() {
    let started = Instant::now();
    let deadline = Duration::from_secs(
        std::env::var("ENDCHECK_DEADLINE_SECS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(4800),
    );
    let filter = std::env::var("ENDCHECK_FILTER").unwrap_or_default();
    let stride: usize = std::env::var("ENDCHECK_STRIDE")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1)
        .max(1);
    let out_path = std::env::var("ENDCHECK_OUT")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            PathBuf::from(
                std::env::var("CARGO_TARGET_DIR")
                    .unwrap_or_else(|_| root().join("target").display().to_string()),
            )
            .join("endcheck-sweep.tsv")
        });
    let controls = root().join("krs/semantics/kore/native/controls");
    let mut dirs: Vec<String> = std::fs::read_dir(&controls)
        .expect("controls")
        .filter_map(|e| e.ok())
        .filter(|e| e.path().is_dir())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|d| d.contains(&filter))
        .collect();
    dirs.sort();
    let dirs: Vec<String> = dirs.into_iter().step_by(stride).collect();
    let registry = Arc::new(Registry::load());
    let tasks: Arc<Vec<(String, u8)>> = Arc::new(
        [1u8, 2]
            .iter()
            .flat_map(|&ph| dirs.iter().map(move |d| (d.clone(), ph)))
            .collect(),
    );
    let n_workers = workers();
    eprintln!(
        "sweep: {} controls, {} tasks, {n_workers} workers, deadline {}s, out {}",
        dirs.len(),
        tasks.len(),
        deadline.as_secs(),
        out_path.display()
    );
    let next = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<TaskResult>();
    for _ in 0..n_workers {
        let (tasks, next, stop, tx, registry) = (
            tasks.clone(),
            next.clone(),
            stop.clone(),
            tx.clone(),
            registry.clone(),
        );
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= tasks.len() || stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let (dir, phase) = &tasks[i];
                    // ENDCHECK_TRACE: each task's start and end, to name the one a fatal abort
                    // (an allocation failure) leaves unfinished.
                    let trace = std::env::var("ENDCHECK_TRACE").is_ok();
                    let t0 = Instant::now();
                    if trace {
                        eprintln!("task start {i} {dir} phase {phase}");
                    }
                    // A Z3 context of the task's own: its searches start from the same state
                    // whichever tasks the worker ran before, so their rlimit consumption, and
                    // the verdicts it stops, do not depend on the scheduling. The panic is caught
                    // inside, so the worker's own context is restored.
                    let result = z3::with_z3_config(&z3::Config::new(), || {
                        catch_unwind(AssertUnwindSafe(|| run_task(dir, *phase, &registry)))
                            .map_err(|e| {
                                e.downcast_ref::<String>()
                                    .cloned()
                                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                                    .unwrap_or_default()
                            })
                    })
                    .unwrap_or_else(|msg| TaskResult {
                        dir: dir.clone(),
                        phase: *phase,
                        load: (*phase == 1).then(|| format!("other: panic: {msg}")),
                        rows: vec![],
                        skipped: vec![],
                        open_notes: vec![],
                        unmapped: vec![],
                        ms: 0,
                    });
                    if trace {
                        eprintln!("task end {i} {dir} phase {phase} {} ms", t0.elapsed().as_millis());
                    }
                    if tx.send(result).is_err() {
                        break;
                    }
                }
            })
            .expect("worker");
    }
    drop(tx);
    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent).expect("output directory");
    }
    let mut file = std::fs::File::create(&out_path).expect("TSV");
    writeln!(
        file,
        "control\tend\trole\tpoint\tassignment\tverdict\tcarriers_or_reason\tunmapped\tencode_ms\tsolve_ms\trlimit\trlimit_max"
    )
    .unwrap();
    let mut results: Vec<TaskResult> = vec![];
    let mut partial = false;
    loop {
        let left = deadline.saturating_sub(started.elapsed());
        if left.is_zero() {
            partial = true;
            stop.store(true, Ordering::SeqCst);
            break;
        }
        match rx.recv_timeout(left) {
            Ok(r) => {
                for row in &r.rows {
                    writeln!(
                        file,
                        "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                        row.control,
                        tsv(&row.end),
                        row.role,
                        row.point,
                        row.assignment,
                        row.verdict,
                        tsv(&row.detail),
                        row.unmapped,
                        row.encode_ms,
                        row.solve_ms,
                        row.rlimit.0,
                        row.rlimit.1
                    )
                    .unwrap();
                }
                if r.phase == 1 && r.load.is_some() {
                    writeln!(
                        file,
                        "{}\t-\tload\t-\t-\tNOT CHECKABLE\t{}\t\t0\t0\t0\t0",
                        r.dir,
                        tsv(r.load.as_deref().unwrap_or_default())
                    )
                    .unwrap();
                }
                file.flush().unwrap();
                results.push(r);
                if results.len() % 100 == 0 {
                    eprintln!(
                        "sweep: {}/{} tasks, {}s",
                        results.len(),
                        tasks.len(),
                        started.elapsed().as_secs()
                    );
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                partial = true;
                stop.store(true, Ordering::SeqCst);
                break;
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    let models_path = out_path.with_extension("models.txt");
    summary(&results, &dirs, partial, &out_path, &models_path, started);
}

fn summary(
    results: &[TaskResult],
    dirs: &[String],
    partial: bool,
    out_path: &std::path::Path,
    models_path: &std::path::Path,
    started: Instant,
) {
    let p = |s: String| println!("{s}");
    p(format!(
        "\n==== ENDCHECK sweep summary ({} controls, {} tasks done{}, {}s) ====",
        dirs.len(),
        results.len(),
        if partial { ", PARTIAL: deadline" } else { "" },
        started.elapsed().as_secs()
    ));
    let rows: Vec<&Row> = results.iter().flat_map(|r| r.rows.iter()).collect();
    // Control status from phase 1.
    let mut status: BTreeMap<String, String> = BTreeMap::new();
    for r in results.iter().filter(|r| r.phase == 1) {
        let s = match &r.load {
            Some(e) if e == "no end.toml" => "no end.toml".to_string(),
            Some(e) if e.starts_with("module_absent") => "module_absent (skipped)".to_string(),
            Some(e) => format!("NOT CHECKABLE: {}", category(e)),
            None => {
                let base: Vec<&Row> = r.rows.iter().filter(|x| x.role == "base").collect();
                if base.is_empty() {
                    "no decided end".to_string()
                } else if let Some(nc) = base
                    .iter()
                    .all(|x| x.verdict == "NOT CHECKABLE")
                    .then(|| &base[0].detail)
                {
                    format!("NOT CHECKABLE: {}", category(nc))
                } else {
                    "checkable".to_string()
                }
            }
        };
        status.insert(r.dir.clone(), s);
    }
    let mut by_status: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (d, s) in &status {
        by_status.entry(s).or_default().push(d);
    }
    p(format!(
        "controls: {} read in phase 1; checkable {}",
        status.len(),
        by_status.get("checkable").map_or(0, |v| v.len())
    ));
    for (s, ds) in &by_status {
        p(format!(
            "  {:5}  {s}  e.g. {}",
            ds.len(),
            ds.iter().take(3).cloned().collect::<Vec<_>>().join(", ")
        ));
    }
    // Skipped ends and unmapped rows.
    let mut skipped: BTreeMap<&str, usize> = BTreeMap::new();
    let mut unmapped: BTreeMap<&str, usize> = BTreeMap::new();
    for r in results.iter().filter(|r| r.phase == 1) {
        for s in &r.skipped {
            *skipped.entry(s).or_default() += 1;
        }
        for u in &r.unmapped {
            *unmapped.entry(u).or_default() += 1;
        }
    }
    p(format!("skipped ends (of loaded controls): {skipped:?}"));
    p(format!(
        "unmapped defaults or readings (engine's fixed treatment taken): {unmapped:?}"
    ));
    // NOT CHECKABLE per row.
    let mut nc_rows: BTreeMap<(&str, String), usize> = BTreeMap::new();
    for r in rows.iter().filter(|r| r.verdict == "NOT CHECKABLE") {
        *nc_rows.entry((r.role, category(&r.detail))).or_default() += 1;
    }
    p("NOT CHECKABLE rows of loaded controls (role, reason): ".into());
    for ((role, c), n) in &nc_rows {
        p(format!("  {n:6}  {role}  {c}"));
    }
    // Verdicts per role.
    let mut counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for r in &rows {
        *counts.entry((r.role, r.verdict)).or_default() += 1;
    }
    p("verdicts (role, verdict):".into());
    for ((role, v), n) in &counts {
        p(format!("  {n:6}  {role:9}  {v}"));
    }
    // FALSIFIED rows on a decided or default end.
    let mut models = std::fs::File::create(models_path).expect("models file");
    let mut groups: BTreeMap<(&str, String), Vec<&Row>> = BTreeMap::new();
    for r in rows
        .iter()
        .filter(|r| {
            matches!(r.verdict, "FALSIFIED" | "VALUE-ON-NO-MODEL")
                && matches!(r.role, "base" | "must-hold")
        })
    {
        groups
            .entry((r.role, r.assignment.clone()))
            .or_default()
            .push(r);
    }
    p(format!(
        "FALSIFIED and VALUE-ON-NO-MODEL on decided/default ends (base, must-hold), by assignment; models of all in {}:",
        models_path.display()
    ));
    for ((role, assignment), rs) in &groups {
        p(format!("--- {role} [{assignment}]: {} rows", rs.len()));
        for (i, r) in rs.iter().enumerate() {
            p(format!(
                "  {} | {} | {} | {} | carriers {} | unmapped [{}]",
                r.verdict, r.control, r.end, r.assignment, r.detail, r.unmapped
            ));
            let model = r.model.as_deref().unwrap_or_default();
            writeln!(
                models,
                "==== {} | {} | {role} | {} | {}\n{model}",
                r.control, r.end, r.assignment, r.detail
            )
            .unwrap();
            if i < 3 {
                for l in model.lines() {
                    p(format!("      {l}"));
                }
            }
        }
    }
    // Open evidence, of controls whose base no row falsifies (a falsified base makes every
    // variation's verdict about another end than the recorded one).
    let base_falsified: BTreeSet<&str> = rows
        .iter()
        .filter(|r| r.role == "base" && r.verdict == "FALSIFIED")
        .map(|r| r.control.as_str())
        .collect();
    p(format!(
        "open evidence leaves out {} controls whose base is FALSIFIED",
        base_falsified.len()
    ));
    let mut open: BTreeMap<(String, String, String), Vec<&Row>> = BTreeMap::new();
    for r in rows
        .iter()
        .filter(|r| r.role == "open" && !base_falsified.contains(r.control.as_str()))
    {
        open.entry((r.control.clone(), r.end.clone(), r.point.clone()))
            .or_default()
            .push(r);
    }
    let mut evidence: BTreeMap<(String, &str), Vec<String>> = BTreeMap::new();
    for ((control, _, id), rs) in &open {
        let v: Vec<&str> = rs.iter().map(|r| r.verdict).collect();
        let outcome = if v.contains(&"FALSIFIED") {
            "yes"
        } else if v.contains(&"UNKNOWN") {
            "UNKNOWN"
        } else if v.iter().all(|x| *x == "NOT CHECKABLE") {
            "NOT CHECKABLE"
        } else if v.iter().all(|x| matches!(*x, "VACUOUS" | "NOT CHECKABLE")) {
            "VACUOUS"
        } else {
            "no"
        };
        evidence
            .entry((id.clone(), outcome))
            .or_default()
            .push(control.clone());
    }
    for r in results
        .iter()
        .filter(|r| r.phase == 1 && !base_falsified.contains(r.dir.as_str()))
    {
        for (id, why) in &r.open_notes {
            let why: &str = match why.as_str() {
                "unmapped" => "unmapped",
                "no default end" => "no default end",
                _ => "default end undecided",
            };
            evidence
                .entry((id.clone(), why))
                .or_default()
                .push(r.dir.clone());
        }
    }
    let mut per_id: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    for ((id, outcome), cs) in &evidence {
        *per_id.entry(id).or_default().entry(outcome).or_default() += cs.len();
    }
    p("open-id evidence (id: outcome counts):".into());
    for (id, m) in &per_id {
        p(format!("  {id}: {m:?}"));
    }
    p("open ids with no falsifier (QUIET or VACUOUS under every variation of the id; information):".into());
    for ((id, outcome), cs) in &evidence {
        if *outcome == "no" {
            p(format!("  {id} ({}): {}", cs.len(), cs.join(", ")));
        }
    }
    // Unknowns and timing.
    let unknown: Vec<&&Row> = rows.iter().filter(|r| r.verdict == "UNKNOWN").collect();
    p(format!("UNKNOWN rows: {}", unknown.len()));
    for r in unknown.iter().take(20) {
        p(format!(
            "  {} | {} | {} | {} | {}",
            r.control, r.end, r.role, r.assignment, r.detail
        ));
    }
    let max_enc = rows.iter().map(|r| r.encode_ms).max().unwrap_or(0);
    let max_solve = rows.iter().map(|r| r.solve_ms).max().unwrap_or(0);
    let max_rlimit = rows.iter().map(|r| r.rlimit.1).max().unwrap_or(0);
    let mut slow: Vec<&TaskResult> = results.iter().collect();
    slow.sort_by_key(|r| std::cmp::Reverse(r.ms));
    p(format!(
        "rows {}; max encode {max_enc} ms, max solve {max_solve} ms, largest check {max_rlimit} rlimit ({:?}); slowest tasks: {}",
        rows.len(),
        Budget::sweep(),
        slow.iter()
            .take(5)
            .map(|r| format!("{}#{} {}ms", r.dir, r.phase, r.ms))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    if partial {
        let done: BTreeSet<(&str, u8)> =
            results.iter().map(|r| (r.dir.as_str(), r.phase)).collect();
        let missing2 = dirs
            .iter()
            .filter(|d| !done.contains(&(d.as_str(), 2)))
            .count();
        let missing1 = dirs
            .iter()
            .filter(|d| !done.contains(&(d.as_str(), 1)))
            .count();
        p(format!(
            "PARTIAL: phase 1 missing {missing1}, phase 2 missing {missing2} controls"
        ));
    }
    p(format!("TSV: {}", out_path.display()));
}
