//! Totality and sort fuzzing of hook entries declared defined on every argument (HM-51).
//!
//! An entry declared [`Definedness::OnEveryArgument`] lets k-rust treat an application of its
//! symbol as defined wherever the application's arguments are, whether or not the K symbol is
//! declared `total` (the declaration reads the entry). That is an obligation on the provider
//! which no registration can check: on every ground, well-sorted argument the provider must give
//! a value of the entry's result kind, or a chosen value whose class is defined in every model
//! (the `Definedness` documentation). It is stronger than `KCore`'s `ParamsTotal`, which covers
//! only the symbols the text declares `total`. [`check_totality`] backs it with evidence: it
//! evaluates every such entry of a provider, native or module (anything implementing
//! [`HookProvider`]), on generated arguments, and reports each outcome that breaks the
//! obligation. "No defect found" is evidence, never a proof.
//!
//! # The arguments
//!
//! The obligation is about ground arguments, so the fuzzer gives the provider exactly the
//! readings the host produces for ground, well-sorted arguments (the table of [`Reading`]):
//! - at a `Sort(s)` parameter, a `Value` of `s`;
//! - at a `Constructor(r)` parameter, either the constructor's application to literal fields of
//!   the requirement's field sorts (`Value(Constructed { requirement: r, .. })`, the reading of
//!   an identified requirement), or `Mismatch`, the reading of any other ground term of the
//!   sort. As the host does (its protocol, step 4), a top-level `Mismatch` is not given to the
//!   provider: the outcome is the entry's declared [`mismatch`](Entry::mismatch) outcome, which
//!   is judged like any other ([`OutcomeSource::DeclaredMismatch`]);
//! - at a `List(k)` parameter, a complete `List` reading whose elements are read at `k`; a
//!   `Mismatch` element does reach the provider, which reads the list in order.
//!
//! `Opaque` is never generated: it is the reading of a term whose value the host cannot see (a
//! variable, a function application, a requirement the definition does not resolve uniquely).
//! Such a term has a value in every model, but the provider cannot know it, so
//! [`Outcome::NotApplicable`] is the protocol's correct answer there and says nothing about
//! definedness.
//!
//! Values reach the edges of their sorts. Each entry first runs a deterministic edge pass (empty
//! and long byte strings, one longer than 64 KiB; zero, ±1, integers around 2^64 and 2^256 of
//! both signs; empty, control, non-ASCII and long strings; all-zero and extreme constructor
//! fields; empty and long lists), then [`TotalityConfig::random_cases`] cases drawn from a
//! `ChaCha20` stream seeded from [`TotalityConfig::seed`], the provider's name, the entry's index
//! and its name, so a report is a function of the provider and the configuration.
//!
//! # The defects
//!
//! Each outcome is judged against the entry ([`DefectClass`]):
//! - [`Outcome::Failed`] (a panic of a native provider is caught and read as one, as a module
//!   runtime reads a trap);
//! - [`Outcome::NotApplicable`] on ground readings;
//! - [`Outcome::Undefined`], stated or undescribed;
//! - [`Outcome::Chosen`] of a class that has `\bottom` among its models: the obligation admits
//!   only a chosen value whose class is defined in every model, and the only class,
//!   [`ChosenClass::OutsideDomain`], has `\bottom` among its models;
//! - an ill-sorted outcome, as [`Entry::check_outcome`] judges it (the host judges a module's
//!   outcomes with the same check).
//!
//! A [`Stopped`] result is no outcome and no defect: it is reported apart ([`Stop`]), with the
//! cause the fuzzer's poll recorded (its per-call bound, [`TotalityConfig::poll_bound`], or a
//! module runtime's exhaustion).
//!
//! Entries declared [`Definedness::Partial`] are skipped: they claim nothing.

use std::fmt;

use k_rust_hooks::num_bigint::{BigInt, Sign};
use k_rust_hooks::{BuiltinSort, RequirementIndex};
use k_rust_hooks::{
    ChosenClass, Definedness, Entry, EntryDefect, EntryIndex, Exhausted, HookProvider, Kind,
    ListReading, ManifestError, Outcome, Reading, StopPoll, Stopped, Value,
};
use rand::{Rng as _, SeedableRng as _};
use rand_chacha::ChaCha20Rng;

/// The length of the long byte string of the edge pass: one byte past 64 KiB, so a provider that
/// works in 64 KiB chunks (k-rust's digests) crosses a chunk boundary.
pub const LONG_BYTES: usize = 64 * 1024 + 1;

/// The length, in characters, of the long string of the edge pass.
const LONG_STRING: usize = 4096;

/// What a run of [`check_totality`] does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TotalityConfig {
    /// The seed of every entry's stream.
    pub seed: u64,
    /// The seeded cases per entry, after the edge pass.
    pub random_cases: usize,
    /// The most polls one evaluation may make before the fuzzer's poll stops it; `None` never
    /// stops. A stop is reported apart, never as a defect.
    pub poll_bound: Option<u64>,
    /// The most 32-bit words of a generated `Int`'s magnitude.
    pub max_int_words: usize,
    /// The most bytes of a generated `Bytes` value of the seeded cases.
    pub max_bytes: usize,
    /// The most characters of a generated `String` value of the seeded cases.
    pub max_string: usize,
    /// The most elements of a generated list.
    pub max_list: usize,
    /// The most defects, and the most stops, recorded per entry; every one is counted.
    pub max_recorded: usize,
}

impl Default for TotalityConfig {
    fn default() -> Self {
        Self {
            seed: 0,
            random_cases: 256,
            poll_bound: None,
            max_int_words: 10,
            max_bytes: 96,
            max_string: 48,
            max_list: 6,
            max_recorded: 8,
        }
    }
}

/// Where a judged outcome came from.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OutcomeSource {
    /// The provider's [`HookProvider::evaluate`].
    Provider,
    /// A top-level argument read `Mismatch`, so the outcome is the entry's declared
    /// [`mismatch`](Entry::mismatch) outcome, which the host applies without calling the
    /// provider.
    DeclaredMismatch,
    /// The provider panicked; the outcome is the [`Outcome::Failed`] the panic stands for.
    Panic,
}

/// Why an outcome breaks the entry's declaration of definedness on every argument.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DefectClass {
    /// The evaluation failed.
    Failed,
    /// The provider gave no outcome on ground readings.
    NotApplicable,
    /// The application is `\bottom`.
    Undefined,
    /// A chosen value whose class has `\bottom` among its models.
    ChosenAdmitsBottom(ChosenClass),
    /// The outcome is not of the entry's result kind, or otherwise does not fit the entry
    /// ([`Entry::check_outcome`]'s defect).
    IllSorted(EntryDefect),
}

/// An outcome that breaks the entry's declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Defect {
    /// The entry.
    pub entry: EntryIndex,
    /// The entry's name.
    pub name: String,
    /// The readings of the arguments, one per parameter.
    pub arguments: Vec<Reading>,
    /// Where the outcome came from.
    pub source: OutcomeSource,
    /// The outcome.
    pub outcome: Outcome,
    /// Every way the outcome breaks the declaration, at least one.
    pub classes: Vec<DefectClass>,
}

/// Why an evaluation stopped.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StopCause {
    /// The fuzzer's poll reached [`TotalityConfig::poll_bound`].
    PollBound,
    /// A module runtime exhausted a resource ([`StopPoll::exhausted`]).
    Exhausted(Exhausted),
    /// The provider returned [`Stopped`] although its poll raised no stop, which the interface
    /// forbids ([`Stopped`] is returned only from a poll's stop or a runtime's exhaustion).
    Unraised,
}

/// An evaluation that stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Stop {
    /// The entry.
    pub entry: EntryIndex,
    /// The entry's name.
    pub name: String,
    /// The readings of the arguments, one per parameter.
    pub arguments: Vec<Reading>,
    /// Why it stopped.
    pub cause: StopCause,
}

/// What was found about one entry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EntryReport {
    /// The entry.
    pub entry: EntryIndex,
    /// The entry's name.
    pub name: String,
    /// Whether the entry was fuzzed: it is declared defined on every argument.
    pub fuzzed: bool,
    /// The cases run.
    pub cases: usize,
    /// The defective cases, every one counted.
    pub defect_count: usize,
    /// The first [`TotalityConfig::max_recorded`] defects.
    pub defects: Vec<Defect>,
    /// The stopped cases, every one counted.
    pub stop_count: usize,
    /// The first [`TotalityConfig::max_recorded`] stops.
    pub stops: Vec<Stop>,
}

/// What [`check_totality`] found about a provider.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TotalityReport {
    /// The provider's name ([`k_rust_hooks::Manifest::provider`]).
    pub provider: String,
    /// The configuration's seed.
    pub seed: u64,
    /// One report per entry, in the manifest's order.
    pub entries: Vec<EntryReport>,
}

impl TotalityReport {
    /// Every recorded defect, entry by entry.
    pub fn defects(&self) -> impl Iterator<Item = &Defect> {
        self.entries.iter().flat_map(|entry| &entry.defects)
    }

    /// Every recorded stop, entry by entry.
    pub fn stops(&self) -> impl Iterator<Item = &Stop> {
        self.entries.iter().flat_map(|entry| &entry.stops)
    }

    /// The entries skipped because they are declared partial.
    pub fn skipped(&self) -> impl Iterator<Item = &EntryReport> {
        self.entries.iter().filter(|entry| !entry.fuzzed)
    }

    /// The entries fuzzed.
    pub fn fuzzed(&self) -> impl Iterator<Item = &EntryReport> {
        self.entries.iter().filter(|entry| entry.fuzzed)
    }

    /// Whether no case was defective. Stops do not count: a stopped case gave no outcome.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.entries.iter().all(|entry| entry.defect_count == 0)
    }

    /// The report of the entry named `name` (its name, not an alias).
    #[must_use]
    pub fn entry(&self, name: &str) -> Option<&EntryReport> {
        self.entries.iter().find(|entry| entry.name == name)
    }
}

/// Fuzzes every entry of `provider` declared [`Definedness::OnEveryArgument`] (module
/// documentation).
///
/// # Errors
///
/// The provider's manifest's first defect ([`k_rust_hooks::Manifest::validate`]): a provider no
/// table would register is not fuzzed.
pub fn check_totality(
    provider: &dyn HookProvider,
    config: &TotalityConfig,
) -> Result<TotalityReport, ManifestError> {
    let manifest = provider.manifest();
    manifest.validate()?;
    let entries = manifest
        .entries
        .iter()
        .enumerate()
        .map(|(index, entry)| {
            fuzz_entry(
                provider,
                &manifest.provider,
                EntryIndex(index),
                entry,
                config,
            )
        })
        .collect();
    Ok(TotalityReport {
        provider: manifest.provider.clone(),
        seed: config.seed,
        entries,
    })
}

fn fuzz_entry(
    provider: &dyn HookProvider,
    provider_name: &str,
    index: EntryIndex,
    entry: &Entry,
    config: &TotalityConfig,
) -> EntryReport {
    let mut report = EntryReport {
        entry: index,
        name: entry.name.clone(),
        fuzzed: entry.definedness == Definedness::OnEveryArgument,
        cases: 0,
        defect_count: 0,
        defects: Vec::new(),
        stop_count: 0,
        stops: Vec::new(),
    };
    if !report.fuzzed {
        return report;
    }
    let mut generator = Generator::new(entry, config, provider_name, index);
    let edge_cases = generator.edge_case_count();
    for case in 0..edge_cases + config.random_cases {
        let arguments = if case < edge_cases {
            generator.edge_arguments(case)
        } else {
            generator.random_arguments()
        };
        run_case(provider, index, entry, arguments, config, &mut report);
    }
    report
}

/// Evaluates one case as the host would and records what breaks the declaration.
fn run_case(
    provider: &dyn HookProvider,
    index: EntryIndex,
    entry: &Entry,
    arguments: Vec<Reading>,
    config: &TotalityConfig,
    report: &mut EntryReport,
) {
    report.cases += 1;
    let (source, outcome) = if arguments.contains(&Reading::Mismatch) {
        match &entry.mismatch {
            Some(outcome) => (OutcomeSource::DeclaredMismatch, outcome.clone()),
            // A valid manifest declares a mismatch outcome wherever a parameter is a
            // constructor, the only top-level kind generated as `Mismatch`.
            None => unreachable!("a validated entry with a constructor parameter has one"),
        }
    } else {
        let mut poll = CasePoll::new(config.poll_bound);
        match crate::crash::catch(|| provider.evaluate(index, &arguments, &mut poll)) {
            Ok(Ok(outcome)) => (OutcomeSource::Provider, outcome),
            Ok(Err(_stopped)) => {
                report.stop_count += 1;
                if report.stops.len() < config.max_recorded {
                    report.stops.push(Stop {
                        entry: index,
                        name: entry.name.clone(),
                        arguments,
                        cause: poll.cause.unwrap_or(StopCause::Unraised),
                    });
                }
                return;
            }
            Err(panic) => (
                OutcomeSource::Panic,
                Outcome::Failed(match panic.location {
                    Some(location) => format!("panicked at {location}: {}", panic.message),
                    None => format!("panicked: {}", panic.message),
                }),
            ),
        }
    };
    let classes = judge(entry, &outcome);
    if classes.is_empty() {
        return;
    }
    report.defect_count += 1;
    if report.defects.len() < config.max_recorded {
        report.defects.push(Defect {
            entry: index,
            name: entry.name.clone(),
            arguments,
            source,
            outcome,
            classes,
        });
    }
}

/// Every way `outcome` breaks `entry`'s declaration of definedness on every argument.
#[must_use]
pub fn judge(entry: &Entry, outcome: &Outcome) -> Vec<DefectClass> {
    let mut classes = Vec::new();
    match outcome {
        Outcome::Value(_) => {}
        Outcome::Failed(_) => classes.push(DefectClass::Failed),
        Outcome::NotApplicable => classes.push(DefectClass::NotApplicable),
        Outcome::Undefined(_) => classes.push(DefectClass::Undefined),
        Outcome::Chosen { class, .. } => {
            if !defined_in_every_model(*class) {
                classes.push(DefectClass::ChosenAdmitsBottom(*class));
            }
        }
    }
    if let Err(defect) = entry.check_outcome(outcome) {
        classes.push(DefectClass::IllSorted(defect));
    }
    classes
}

/// Whether every model of `class` is defined, so that a chosen value of it is a value in every
/// model. No wildcard: a new class must be judged here before this compiles.
fn defined_in_every_model(class: ChosenClass) -> bool {
    match class {
        // `\bottom` and every value of the result sort are models.
        ChosenClass::OutsideDomain => false,
    }
}

/// The fuzzer's poll for one evaluation: it stops at the bound, and records the cause of every
/// stop it raises or a runtime reports.
struct CasePoll {
    bound: Option<u64>,
    polls: u64,
    cause: Option<StopCause>,
}

impl CasePoll {
    fn new(bound: Option<u64>) -> Self {
        Self {
            bound,
            polls: 0,
            cause: None,
        }
    }
}

impl StopPoll for CasePoll {
    fn check(&mut self) -> Result<(), Stopped> {
        if self.bound.is_some_and(|bound| self.polls >= bound) {
            self.cause = Some(StopCause::PollBound);
            return Err(Stopped::raised());
        }
        self.polls += 1;
        Ok(())
    }

    fn exhausted(&mut self, resource: Exhausted) -> Stopped {
        self.cause = Some(StopCause::Exhausted(resource));
        Stopped::raised()
    }
}

/// The argument generator of one entry.
struct Generator<'a> {
    entry: &'a Entry,
    config: &'a TotalityConfig,
    rng: ChaCha20Rng,
}

impl<'a> Generator<'a> {
    fn new(
        entry: &'a Entry,
        config: &'a TotalityConfig,
        provider: &str,
        index: EntryIndex,
    ) -> Self {
        let purpose = format!("hook-totality/{provider}/{}/{}", index.0, entry.name);
        Self {
            entry,
            config,
            rng: ChaCha20Rng::from_seed(crate::engine::derive_seed(config.seed, &purpose)),
        }
    }

    /// The edge pass's length: the most edges any parameter has, so each parameter's edges all
    /// appear.
    fn edge_case_count(&self) -> usize {
        self.entry
            .parameters
            .iter()
            .map(|kind| self.edge_count(kind))
            .max()
            .unwrap_or(1)
    }

    /// The edge case `case`: each parameter takes its edge `case` modulo its edge count.
    fn edge_arguments(&self, case: usize) -> Vec<Reading> {
        self.entry
            .parameters
            .iter()
            .map(|kind| self.edge(kind, case))
            .collect()
    }

    fn random_arguments(&mut self) -> Vec<Reading> {
        let entry = self.entry;
        entry
            .parameters
            .iter()
            .map(|kind| self.random_reading(kind))
            .collect()
    }

    fn fields(&self, requirement: RequirementIndex) -> &'a [BuiltinSort] {
        &self.entry.requirements[requirement.0].fields
    }

    fn edge_count(&self, kind: &Kind) -> usize {
        match kind {
            Kind::Sort(sort) => edge_count_of(*sort),
            // Every field at its edge, then `Mismatch`.
            Kind::Constructor(requirement) => {
                self.fields(*requirement)
                    .iter()
                    .map(|sort| edge_count_of(*sort))
                    .max()
                    .unwrap_or(1)
                    + 1
            }
            // The empty list, one list per edge of the element, then a list of every edge.
            Kind::List(element) => self.edge_count(element) + 2,
        }
    }

    fn edge(&self, kind: &Kind, case: usize) -> Reading {
        let case = case % self.edge_count(kind);
        match kind {
            Kind::Sort(sort) => Reading::Value(edge_value(*sort, case)),
            Kind::Constructor(requirement) => {
                let fields = self.fields(*requirement);
                if case + 1 == self.edge_count(kind) {
                    Reading::Mismatch
                } else {
                    Reading::Value(Value::Constructed {
                        requirement: *requirement,
                        fields: fields.iter().map(|sort| edge_value(*sort, case)).collect(),
                    })
                }
            }
            Kind::List(element) => {
                let edges = self.edge_count(element);
                let elements = match case {
                    0 => Vec::new(),
                    case if case <= edges => vec![self.edge(element, case - 1)],
                    _ => (0..edges).map(|case| self.edge(element, case)).collect(),
                };
                Reading::List(ListReading {
                    elements,
                    complete: true,
                })
            }
        }
    }

    fn random_reading(&mut self, kind: &Kind) -> Reading {
        match kind {
            Kind::Sort(sort) => Reading::Value(self.random_value(*sort)),
            Kind::Constructor(requirement) => {
                if self.rng.random_ratio(1, 8) {
                    Reading::Mismatch
                } else {
                    let fields = self.fields(*requirement);
                    Reading::Value(Value::Constructed {
                        requirement: *requirement,
                        fields: fields.iter().map(|sort| self.random_value(*sort)).collect(),
                    })
                }
            }
            Kind::List(element) => {
                let length = self.rng.random_range(0..=self.config.max_list);
                Reading::List(ListReading {
                    elements: (0..length).map(|_| self.random_reading(element)).collect(),
                    complete: true,
                })
            }
        }
    }

    fn random_value(&mut self, sort: BuiltinSort) -> Value {
        // A quarter of the draws take an edge (bar the long ones, which the edge pass runs).
        if sort != BuiltinSort::Bool && self.rng.random_ratio(1, 4) {
            let edges = short_edge_count(sort);
            return edge_value(sort, self.rng.random_range(0..edges));
        }
        match sort {
            BuiltinSort::Bool => Value::Bool(self.rng.random()),
            BuiltinSort::Int => Value::Int(self.random_int()),
            BuiltinSort::Bytes => {
                let length = self.rng.random_range(0..=self.config.max_bytes);
                let mut bytes = vec![0; length];
                self.rng.fill(bytes.as_mut_slice());
                Value::Bytes(bytes)
            }
            BuiltinSort::String => {
                let length = self.rng.random_range(0..=self.config.max_string);
                Value::String((0..length).map(|_| self.random_char()).collect())
            }
        }
    }

    fn random_int(&mut self) -> BigInt {
        let magnitude = if self.rng.random_ratio(1, 3) {
            BigInt::from(self.rng.random_range(0_u32..=16))
        } else {
            let words = self.rng.random_range(1..=self.config.max_int_words.max(1));
            BigInt::new(Sign::Plus, (0..words).map(|_| self.rng.random()).collect())
        };
        if self.rng.random() {
            -magnitude
        } else {
            magnitude
        }
    }

    /// A character from one of five bands: printable ASCII, control characters, two-byte,
    /// three-byte (no surrogates) and four-byte UTF-8.
    fn random_char(&mut self) -> char {
        let code = match self.rng.random_range(0..5) {
            0 => self.rng.random_range(0x20..0x7f),
            1 => self.rng.random_range(0..0x20),
            2 => self.rng.random_range(0x80..0x800),
            3 => self.rng.random_range(0xe000..0x1_0000),
            _ => self.rng.random_range(0x1_0000..=0x10_ffff),
        };
        char::from_u32(code).unwrap_or(char::REPLACEMENT_CHARACTER)
    }
}

/// The number of edges of `sort` ([`edge_value`]).
fn edge_count_of(sort: BuiltinSort) -> usize {
    match sort {
        BuiltinSort::Bool => 2,
        BuiltinSort::Int => 10,
        BuiltinSort::Bytes => 7,
        BuiltinSort::String => 6,
    }
}

/// The edges of `sort` the seeded cases may take: all but the long last one of `Bytes` and
/// `String`, which the edge pass runs.
fn short_edge_count(sort: BuiltinSort) -> usize {
    match sort {
        BuiltinSort::Bytes | BuiltinSort::String => edge_count_of(sort) - 1,
        BuiltinSort::Bool | BuiltinSort::Int => edge_count_of(sort),
    }
}

/// The edge `case` of `sort`, modulo the number of its edges; the long ones come last.
fn edge_value(sort: BuiltinSort, case: usize) -> Value {
    let case = case % edge_count_of(sort);
    match sort {
        BuiltinSort::Bool => Value::Bool(case == 1),
        BuiltinSort::Int => {
            let power = |bits: usize| BigInt::from(1) << bits;
            Value::Int(match case {
                0 => BigInt::from(0),
                1 => BigInt::from(1),
                2 => BigInt::from(-1),
                3 => power(32),
                4 => power(64) - 1,
                5 => power(64),
                6 => -power(64),
                7 => power(256) - 1,
                8 => power(256),
                _ => -power(256) - 1,
            })
        }
        BuiltinSort::Bytes => Value::Bytes(match case {
            0 => Vec::new(),
            1 => vec![0],
            2 => vec![0xff],
            3 => vec![0; 32],
            4 => vec![0xff; 33],
            5 => (0..=255).collect(),
            _ => (0..=250_u8).cycle().take(LONG_BYTES).collect(),
        }),
        BuiltinSort::String => Value::String(match case {
            0 => String::new(),
            1 => "0".to_owned(),
            2 => "\0".to_owned(),
            3 => "\u{e9}\u{7f}\u{80}\u{ffff}".to_owned(),
            4 => "\u{10ffff}".to_owned(),
            _ => "a".repeat(LONG_STRING),
        }),
    }
}

impl fmt::Display for Defect {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}(", self.name)?;
        for (position, argument) in self.arguments.iter().enumerate() {
            if position > 0 {
                formatter.write_str(", ")?;
            }
            write_reading(formatter, argument)?;
        }
        write!(
            formatter,
            ") gives {:?} ({:?}): {:?}",
            self.outcome, self.source, self.classes
        )
    }
}

impl fmt::Display for TotalityReport {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            formatter,
            "provider {} (seed {}): {} entries fuzzed, {} skipped as partial",
            self.provider,
            self.seed,
            self.fuzzed().count(),
            self.skipped().count()
        )?;
        for entry in self.fuzzed() {
            writeln!(
                formatter,
                "  {}: {} cases, {} defects, {} stops",
                entry.name, entry.cases, entry.defect_count, entry.stop_count
            )?;
            for defect in &entry.defects {
                writeln!(formatter, "    {defect}")?;
            }
            for stop in &entry.stops {
                writeln!(formatter, "    stopped: {:?}", stop.cause)?;
            }
        }
        Ok(())
    }
}

/// A reading, with long byte strings and strings abbreviated.
fn write_reading(formatter: &mut fmt::Formatter<'_>, reading: &Reading) -> fmt::Result {
    match reading {
        Reading::Value(value) => write_value(formatter, value),
        Reading::Mismatch => formatter.write_str("Mismatch"),
        Reading::Opaque => formatter.write_str("Opaque"),
        Reading::List(list) => {
            formatter.write_str("[")?;
            for (position, element) in list.elements.iter().enumerate() {
                if position > 0 {
                    formatter.write_str(", ")?;
                }
                write_reading(formatter, element)?;
            }
            formatter.write_str(if list.complete { "]" } else { ", ..]" })
        }
    }
}

fn write_value(formatter: &mut fmt::Formatter<'_>, value: &Value) -> fmt::Result {
    const SHOWN: usize = 16;
    match value {
        Value::Bytes(bytes) if bytes.len() > SHOWN => {
            formatter.write_str("Bytes(0x")?;
            for byte in &bytes[..SHOWN] {
                write!(formatter, "{byte:02x}")?;
            }
            write!(formatter, "… {} bytes)", bytes.len())
        }
        Value::String(text) if text.chars().count() > SHOWN => {
            let shown: String = text.chars().take(SHOWN).collect();
            write!(
                formatter,
                "String({shown:?}… {} chars)",
                text.chars().count()
            )
        }
        Value::Constructed {
            requirement,
            fields,
        } => {
            write!(formatter, "#{}(", requirement.0)?;
            for (position, field) in fields.iter().enumerate() {
                if position > 0 {
                    formatter.write_str(", ")?;
                }
                write_value(formatter, field)?;
            }
            formatter.write_str(")")
        }
        Value::List(elements) => {
            formatter.write_str("[")?;
            for (position, element) in elements.iter().enumerate() {
                if position > 0 {
                    formatter.write_str(", ")?;
                }
                write_value(formatter, element)?;
            }
            formatter.write_str("]")
        }
        other => write!(formatter, "{other:?}"),
    }
}

#[cfg(test)]
#[expect(
    clippy::unnecessary_wraps,
    reason = "The toy evaluators have the provider signature, which returns a Result."
)]
mod tests {
    use k_rust_hooks::{
        Alternative, ConstructorRequirement, Evaluator, FnEntry, FnProvider, Manifest,
        Undefinedness,
    };

    use super::*;

    fn sort(sort: BuiltinSort) -> Kind {
        Kind::Sort(sort)
    }

    fn point() -> Kind {
        Kind::Constructor(RequirementIndex(0))
    }

    fn pair() -> ConstructorRequirement {
        ConstructorRequirement::new("Pair", [BuiltinSort::Int, BuiltinSort::Int])
    }

    /// An entry `TOY.<local>` from `parameters` to `result`, declared defined on every argument.
    fn everywhere(local: &str, parameters: Vec<Kind>, result: Kind) -> Entry {
        Entry::new(format!("TOY.{local}"), parameters, result)
            .definedness(Definedness::OnEveryArgument)
    }

    /// `TOY.<local>`: `Bytes` to `String`, defined on every argument, evaluated by `evaluate`.
    fn digest_like(local: &str, evaluate: Evaluator) -> FnEntry {
        FnEntry::new(
            everywhere(
                local,
                vec![sort(BuiltinSort::Bytes)],
                sort(BuiltinSort::String),
            ),
            evaluate,
        )
    }

    fn some_string() -> Outcome {
        Outcome::Value(Value::String("a".to_owned()))
    }

    fn bytes(readings: &[Reading]) -> &[u8] {
        match readings {
            [Reading::Value(Value::Bytes(bytes))] => bytes,
            _ => panic!("the fuzzer gives one Bytes value at a Bytes parameter"),
        }
    }

    fn int(readings: &[Reading]) -> &BigInt {
        match readings {
            [Reading::Value(Value::Int(value))] => value,
            _ => panic!("the fuzzer gives one Int value at an Int parameter"),
        }
    }

    fn list(readings: &[Reading]) -> &ListReading {
        match readings {
            [Reading::List(list)] => list,
            _ => panic!("the fuzzer gives a List reading at a List parameter"),
        }
    }

    fn failed(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Failed("toy failure".to_owned()))
    }

    fn not_applicable(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::NotApplicable)
    }

    fn stated(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Undefined(Undefinedness::Stated))
    }

    fn undescribed(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Undefined(Undefinedness::Undescribed {
            alternatives: vec![Alternative::Argument(0)],
        }))
    }

    fn chosen(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Chosen {
            value: Value::String(String::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: Vec::new(),
        })
    }

    fn ill_sorted(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Value(Value::Int(BigInt::from(0))))
    }

    fn panics(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        panic!("toy panic")
    }

    fn undefined_on_empty(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(if bytes(readings).is_empty() {
            Outcome::Undefined(Undefinedness::Stated)
        } else {
            some_string()
        })
    }

    fn fails_on_long(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(if bytes(readings).len() > 64 * 1024 {
            Outcome::Failed("too long".to_owned())
        } else {
            some_string()
        })
    }

    fn fails_on_negative(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        let value = int(readings);
        Ok(if value.sign() == Sign::Minus {
            Outcome::Failed("negative".to_owned())
        } else {
            Outcome::Value(Value::Int(value.clone()))
        })
    }

    fn fails_on_wide(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        let value = int(readings);
        Ok(if value.bits() > 64 {
            Outcome::Failed("wider than 64 bits".to_owned())
        } else {
            Outcome::Value(Value::Int(value.clone()))
        })
    }

    /// `true` on a pair; a failure on a top-level `Mismatch`, which the host never passes.
    fn never_sees_mismatch(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(match readings {
            [Reading::Value(Value::Constructed { .. })] => Outcome::Value(Value::Bool(true)),
            _ => Outcome::Failed("a reading the host never passes".to_owned()),
        })
    }

    fn fails_on_negative_field(
        readings: &[Reading],
        _: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        let [Reading::Value(Value::Constructed { fields, .. })] = readings else {
            return Ok(Outcome::Failed(
                "a reading the host never passes".to_owned(),
            ));
        };
        let negative = fields
            .iter()
            .any(|field| matches!(field, Value::Int(value) if value.sign() == Sign::Minus));
        Ok(if negative {
            Outcome::Failed("negative field".to_owned())
        } else {
            Outcome::Value(Value::Bool(true))
        })
    }

    fn fails_on_mismatch_element(
        readings: &[Reading],
        _: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        Ok(if list(readings).elements.contains(&Reading::Mismatch) {
            Outcome::Failed("a mismatching element".to_owned())
        } else {
            Outcome::Value(Value::Bool(true))
        })
    }

    fn fails_on_long_list(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(if list(readings).elements.len() > 3 {
            Outcome::Failed("more than three elements".to_owned())
        } else {
            Outcome::Value(Value::Bool(true))
        })
    }

    fn polls_once(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        poll.check()?;
        Ok(some_string())
    }

    fn out_of_fuel(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Err(poll.exhausted(Exhausted::Fuel))
    }

    fn stops_unraised(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Err(Stopped::raised())
    }

    /// One toy entry per defect class, each tripping exactly that class on every case.
    fn defective_entries() -> Vec<FnEntry> {
        vec![
            digest_like("failed", failed),
            digest_like("not_applicable", not_applicable),
            digest_like("stated", stated),
            FnEntry::new(
                everywhere(
                    "undescribed",
                    vec![sort(BuiltinSort::Bytes)],
                    sort(BuiltinSort::String),
                )
                .chosen(ChosenClass::OutsideDomain),
                undescribed,
            ),
            FnEntry::new(
                everywhere(
                    "chosen",
                    vec![sort(BuiltinSort::Bytes)],
                    sort(BuiltinSort::String),
                )
                .chosen(ChosenClass::OutsideDomain),
                chosen,
            ),
            digest_like("ill_sorted", ill_sorted),
            digest_like("panics", panics),
        ]
    }

    /// Toy entries defective only at some edge of their parameters' sorts, and two clean ones.
    fn edge_entries() -> Vec<FnEntry> {
        let int_to_int = |local: &str, evaluate: Evaluator| {
            FnEntry::new(
                everywhere(local, vec![sort(BuiltinSort::Int)], sort(BuiltinSort::Int)),
                evaluate,
            )
        };
        let on_pair = |local: &str, evaluate: Evaluator| {
            FnEntry::new(
                everywhere(local, vec![point()], sort(BuiltinSort::Bool))
                    .requirement(pair())
                    .on_mismatch(Outcome::Value(Value::Bool(false))),
                evaluate,
            )
        };
        let on_list = |local: &str, element: Kind, evaluate: Evaluator| {
            let entry = everywhere(
                local,
                vec![Kind::List(Box::new(element))],
                sort(BuiltinSort::Bool),
            );
            FnEntry::new(entry.requirement(pair()), evaluate)
        };
        vec![
            digest_like("undefined_on_empty", undefined_on_empty),
            digest_like("fails_on_long", fails_on_long),
            int_to_int("fails_on_negative", fails_on_negative),
            int_to_int("fails_on_wide", fails_on_wide),
            on_pair("never_sees_mismatch", never_sees_mismatch),
            on_pair("fails_on_negative_field", fails_on_negative_field),
            on_list(
                "fails_on_mismatch_element",
                point(),
                fails_on_mismatch_element,
            ),
            on_list(
                "fails_on_long_list",
                sort(BuiltinSort::Int),
                fails_on_long_list,
            ),
            FnEntry::new(
                Entry::new(
                    "TOY.partial",
                    vec![sort(BuiltinSort::Bytes)],
                    sort(BuiltinSort::String),
                ),
                failed,
            ),
        ]
    }

    fn toy(entries: Vec<FnEntry>) -> FnProvider {
        FnProvider::new("toy", ["TOY"], entries).expect("the toy entries form a valid manifest")
    }

    fn check(provider: &dyn HookProvider, config: &TotalityConfig) -> TotalityReport {
        check_totality(provider, config).expect("a valid manifest")
    }

    fn entry<'a>(report: &'a TotalityReport, local: &str) -> &'a EntryReport {
        let name = format!("TOY.{local}");
        report
            .entry(&name)
            .unwrap_or_else(|| panic!("the report has {name}"))
    }

    #[test]
    fn the_krypto_provider_shows_no_defect_and_its_partial_entries_are_skipped() {
        let provider = k_rust_hooks_krypto::provider();
        let config = TotalityConfig::default();
        let report = check(&provider, &config);
        assert!(report.is_clean(), "{report}");
        assert_eq!(report.stops().count(), 0, "{report}");
        let mut skipped: Vec<&str> = report.skipped().map(|entry| entry.name.as_str()).collect();
        skipped.sort_unstable();
        assert_eq!(
            skipped,
            [
                "KRYPTO.bn128add",
                "KRYPTO.bn128ate",
                "KRYPTO.bn128mul",
                "KRYPTO.ecdsaPubKey",
                "KRYPTO.ecdsaRecover",
            ]
        );
        assert!(report.skipped().all(|entry| entry.cases == 0));
        let fuzzed: Vec<&EntryReport> = report.fuzzed().collect();
        assert_eq!(fuzzed.len(), 10, "{report}");
        assert!(
            fuzzed.iter().all(|entry| entry.cases > config.random_cases),
            "{report}"
        );
    }

    #[test]
    fn each_defect_class_is_reported_with_its_entry_arguments_and_outcome() {
        let report = check(&toy(defective_entries()), &TotalityConfig::default());
        let expected = [
            ("failed", DefectClass::Failed),
            ("not_applicable", DefectClass::NotApplicable),
            ("stated", DefectClass::Undefined),
            ("undescribed", DefectClass::Undefined),
            (
                "chosen",
                DefectClass::ChosenAdmitsBottom(ChosenClass::OutsideDomain),
            ),
            (
                "ill_sorted",
                DefectClass::IllSorted(EntryDefect::ValueOfAnotherKind),
            ),
            ("panics", DefectClass::Failed),
        ];
        for (local, class) in expected {
            let entry = entry(&report, local);
            assert!(entry.fuzzed, "{report}");
            assert_eq!(entry.defect_count, entry.cases, "{report}");
            assert_eq!(entry.defects.len(), TotalityConfig::default().max_recorded);
            for defect in &entry.defects {
                assert_eq!(defect.name, format!("TOY.{local}"));
                assert_eq!(defect.entry, entry.entry);
                assert_eq!(defect.classes, std::slice::from_ref(&class), "{defect}");
                assert_eq!(defect.arguments.len(), 1);
            }
        }
        let panic = &entry(&report, "panics").defects[0];
        assert_eq!(panic.source, OutcomeSource::Panic);
        assert!(
            matches!(&panic.outcome, Outcome::Failed(message) if message.contains("toy panic")),
            "{panic}"
        );
        assert_eq!(
            entry(&report, "failed").defects[0].source,
            OutcomeSource::Provider
        );
        assert_eq!(
            entry(&report, "failed").defects[0].outcome,
            Outcome::Failed("toy failure".to_owned())
        );
    }

    #[test]
    fn the_generator_reaches_the_edges_of_each_sort() {
        let report = check(&toy(edge_entries()), &TotalityConfig::default());
        let found = |local: &str, at: &dyn Fn(&Reading) -> bool| {
            let entry = entry(&report, local);
            assert!(entry.defect_count > 0, "{report}");
            assert!(entry.defect_count < entry.cases, "{report}");
            assert!(
                entry.defects.iter().all(|defect| at(&defect.arguments[0])),
                "{report}"
            );
        };
        found("undefined_on_empty", &|reading| {
            *reading == Reading::Value(Value::Bytes(Vec::new()))
        });
        found(
            "fails_on_long",
            &|reading| matches!(reading, Reading::Value(Value::Bytes(bytes)) if bytes.len() == LONG_BYTES),
        );
        found(
            "fails_on_negative",
            &|reading| matches!(reading, Reading::Value(Value::Int(value)) if value.sign() == Sign::Minus),
        );
        found(
            "fails_on_wide",
            &|reading| matches!(reading, Reading::Value(Value::Int(value)) if value.bits() > 64),
        );
        found("fails_on_negative_field", &|reading| {
            matches!(reading, Reading::Value(Value::Constructed { .. }))
        });
        found(
            "fails_on_mismatch_element",
            &|reading| matches!(reading, Reading::List(list) if list.elements.contains(&Reading::Mismatch)),
        );
        found(
            "fails_on_long_list",
            &|reading| matches!(reading, Reading::List(list) if list.elements.len() > 3),
        );
    }

    #[test]
    fn a_top_level_mismatch_takes_the_declared_outcome_and_partial_entries_are_skipped() {
        let report = check(&toy(edge_entries()), &TotalityConfig::default());
        let clean = entry(&report, "never_sees_mismatch");
        assert!(
            clean.fuzzed && clean.cases > 0 && clean.defect_count == 0,
            "{report}"
        );
        let partial = entry(&report, "partial");
        assert!(!partial.fuzzed && partial.cases == 0 && partial.defect_count == 0);
    }

    #[test]
    fn a_declared_mismatch_outcome_is_judged_as_the_host_applies_it() {
        let entry = everywhere("pair", vec![point()], sort(BuiltinSort::Bool))
            .requirement(pair())
            .on_mismatch(Outcome::Value(Value::Bool(false)));
        let mut report = EntryReport {
            entry: EntryIndex(0),
            name: entry.name.clone(),
            fuzzed: true,
            cases: 0,
            defect_count: 0,
            defects: Vec::new(),
            stop_count: 0,
            stops: Vec::new(),
        };
        let provider = toy(vec![FnEntry::new(entry.clone(), failed)]);
        let config = TotalityConfig::default();
        run_case(
            &provider,
            EntryIndex(0),
            &entry,
            vec![Reading::Mismatch],
            &config,
            &mut report,
        );
        assert_eq!((report.cases, report.defect_count), (1, 0));
        // A mismatch outcome that is not of the result kind is judged like the provider's.
        let wrong = Entry {
            mismatch: Some(Outcome::Value(Value::Int(BigInt::from(0)))),
            ..entry
        };
        run_case(
            &provider,
            EntryIndex(0),
            &wrong,
            vec![Reading::Mismatch],
            &config,
            &mut report,
        );
        assert_eq!(report.defect_count, 1);
        assert_eq!(report.defects[0].source, OutcomeSource::DeclaredMismatch);
        assert_eq!(
            report.defects[0].classes,
            [DefectClass::IllSorted(EntryDefect::ValueOfAnotherKind)]
        );
    }

    #[test]
    fn stops_are_reported_apart_with_their_cause() {
        let provider = toy(vec![
            digest_like("polls_once", polls_once),
            digest_like("out_of_fuel", out_of_fuel),
            digest_like("stops_unraised", stops_unraised),
        ]);
        let bounded = TotalityConfig {
            poll_bound: Some(0),
            ..TotalityConfig::default()
        };
        let report = check(&provider, &bounded);
        assert!(report.is_clean(), "{report}");
        for (local, cause) in [
            ("polls_once", StopCause::PollBound),
            ("out_of_fuel", StopCause::Exhausted(Exhausted::Fuel)),
            ("stops_unraised", StopCause::Unraised),
        ] {
            let entry = entry(&report, local);
            assert_eq!(entry.stop_count, entry.cases, "{report}");
            assert!(
                entry.stops.iter().all(|stop| stop.cause == cause),
                "{report}"
            );
        }
        let unbounded = check(&provider, &TotalityConfig::default());
        assert_eq!(entry(&unbounded, "polls_once").stop_count, 0, "{unbounded}");
    }

    #[test]
    fn a_report_is_a_function_of_the_provider_and_the_configuration() {
        let provider = toy(defective_entries());
        let config = TotalityConfig {
            seed: 7,
            ..TotalityConfig::default()
        };
        assert_eq!(check(&provider, &config), check(&provider, &config));
        let entry = &provider.manifest().entries[0];
        let draws = |seed: u64| {
            let config = TotalityConfig {
                seed,
                ..TotalityConfig::default()
            };
            let mut generator = Generator::new(entry, &config, "toy", EntryIndex(0));
            (0..4)
                .map(|_| generator.random_arguments())
                .collect::<Vec<_>>()
        };
        assert_eq!(draws(1), draws(1));
        assert_ne!(draws(1), draws(2));
    }

    fn has_opaque(reading: &Reading) -> bool {
        match reading {
            Reading::Opaque => true,
            Reading::List(list) => list.elements.iter().any(has_opaque),
            Reading::Value(_) | Reading::Mismatch => false,
        }
    }

    #[test]
    fn every_generated_reading_is_one_the_host_produces_for_a_ground_argument() {
        let krypto = k_rust_hooks_krypto::provider();
        let toys = toy(edge_entries());
        let config = TotalityConfig::default();
        let manifests = [krypto.manifest(), toys.manifest()];
        for (index, entry) in manifests.iter().flat_map(|m| m.entries.iter().enumerate()) {
            let mut generator = Generator::new(entry, &config, "conformance", EntryIndex(index));
            let mut cases: Vec<Vec<Reading>> = (0..generator.edge_case_count())
                .map(|case| generator.edge_arguments(case))
                .collect();
            cases.extend((0..64).map(|_| generator.random_arguments()));
            for arguments in &cases {
                assert_eq!(arguments.len(), entry.arity());
                for (reading, kind) in arguments.iter().zip(&entry.parameters) {
                    assert!(
                        reading.conforms(kind, &entry.requirements),
                        "{}: {reading:?} at {kind:?}",
                        entry.name
                    );
                    assert!(!has_opaque(reading), "{}: {reading:?}", entry.name);
                }
            }
        }
    }

    /// A provider whose manifest no table registers.
    struct Unregistrable(Manifest);

    impl HookProvider for Unregistrable {
        fn manifest(&self) -> &Manifest {
            &self.0
        }

        fn evaluate(
            &self,
            _: EntryIndex,
            _: &[Reading],
            _: &mut dyn StopPoll,
        ) -> Result<Outcome, Stopped> {
            Ok(Outcome::NotApplicable)
        }
    }

    #[test]
    fn a_provider_with_an_invalid_manifest_is_not_fuzzed() {
        let provider = Unregistrable(Manifest {
            provider: "unregistrable".to_owned(),
            namespaces: vec!["TOY".to_owned()],
            entries: vec![
                everywhere("pair", vec![point()], sort(BuiltinSort::Bool)).requirement(pair()),
            ],
        });
        assert_eq!(
            check_totality(&provider, &TotalityConfig::default()),
            Err(ManifestError::Entry {
                name: "TOY.pair".to_owned(),
                defect: EntryDefect::MissingMismatchOutcome,
            })
        );
    }

    #[test]
    fn a_chosen_value_judged_ill_sorted_carries_both_classes() {
        let entry = everywhere(
            "chosen",
            vec![sort(BuiltinSort::Bytes)],
            sort(BuiltinSort::String),
        );
        let outcome = Outcome::Chosen {
            value: Value::String(String::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: Vec::new(),
        };
        assert_eq!(
            judge(&entry, &outcome),
            [
                DefectClass::ChosenAdmitsBottom(ChosenClass::OutsideDomain),
                DefectClass::IllSorted(EntryDefect::UndeclaredClass(ChosenClass::OutsideDomain)),
            ]
        );
        assert!(judge(&entry, &some_string()).is_empty());
    }
}
