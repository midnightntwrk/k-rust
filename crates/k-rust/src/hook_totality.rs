//! Definedness evidence about hook providers: the judgement of an outcome against the claim that
//! an application has a value (HM-51), the deterministic edge values of the builtin sorts, and
//! [`check_params_total`], the evidence for the totality a definition's text adds beyond its
//! hook table's manifests (HM-51b).
//!
//! The judgement and the edge values are `k-rust-fuzz`'s totality fuzzer's (`hook_totality`
//! there, which re-exports them): they live here so that `krust check-hook-laws`, which cannot
//! depend on `k-rust-fuzz` (that crate depends on this one), judges outcomes by the same rule.
//! The fuzzer's seeded cases stay there, with its random-number generator.
//!
//! # `ParamsTotal` at a `total` symbol over a partial entry
//!
//! A symbol the text declares `total` (or `functional`) states that every application of it to
//! ground, well-sorted arguments has a value. When the symbol is hooked to an entry a table
//! serves, that value is the provider's, so the declaration is an obligation on the provider:
//! `ParamsTotal` at the symbol. An entry declared [`Definedness::OnEveryArgument`] claims at
//! least as much by itself, of every argument and with no definition, and the fuzzer checks it
//! entry by entry. An entry declared [`Definedness::Partial`] claims nothing, yet binding accepts
//! it at a `total` symbol (the backend withholds an outcome that would contradict `total`): the
//! obligation is then owed beyond what the manifest declares, and only a definition says where.
//! [`check_params_total`] samples it.
//!
//! # The arguments
//!
//! The obligation ranges over the ground terms of the symbol's argument sorts in the definition,
//! and what the provider sees of such a term is the host's reading of it at the entry's
//! parameter kind ([`HookHost::read`](k_rust_backend::hook_table::HookHost::read)). So each
//! argument's candidates are ground terms of its declared sort, each read by the host as an
//! application of the symbol would be:
//!
//! - the values the equation checker generates for the sort
//!   ([`hook_laws::generated_values`]): the edge values of a builtin sort's domain, and
//!   applications of the sort's free constructors to generated arguments, two deep;
//! - at a `Sort(b)` parameter whose argument sort has `b`'s domain, the edge values of `b`
//!   ([`edge_value`]) as domain values of that sort;
//! - at a `Constructor(r)` parameter, when the definition identifies the requirement's
//!   constructor ([`Resolution::Identified`]) and it builds the argument's sort, that constructor
//!   applied to the fields' edge values, every field at its `i`-th edge, as the fuzzer builds
//!   constructed readings.
//!
//! A constructor requirement is thus respected as the host respects it: the identified
//! constructor's application reads as the constructed value, another constructor's as
//! [`Reading::Mismatch`] (so a mismatch occurs only when the generator reached a ground term the
//! requirement does not describe), and nothing reads as constructed where the requirement is not
//! identified. A candidate whose reading is (or holds) [`Reading::Opaque`] is dropped: the
//! provider cannot see its value, and [`Outcome::NotApplicable`] is the correct answer there.
//! Candidates with equal readings are one candidate. An argument left with none (its sort has
//! no generated value, or none is read as a value of the parameter's kind, such as a sort that
//! disagrees with the entry's) leaves the symbol not sampled, with that reason; so does a
//! symbol with sort parameters, or one whose arity is not the entry's. A `List` parameter's sort
//! is a collection, for which no value is generated.
//!
//! The assignments of candidates to arguments are the equation checker's
//! ([`hook_laws::assignment_indices`]): every one when there are at most
//! [`LawCheckOptions::max_assignments`], else the diagonal, then a seeded sample.
//!
//! # The judgement
//!
//! Each assignment is evaluated as the host evaluates it: a top-level mismatch takes the entry's
//! declared mismatch outcome without calling the provider; otherwise the provider evaluates the
//! readings, a panic read as a failure. The outcome is judged by [`judge`], the fuzzer's rule:
//! a failure, no outcome on visible readings, `\bottom` (stated or undescribed), a chosen value
//! whose class has `\bottom` among its models, and an ill-sorted outcome each break the claim
//! that the application has a value, and the assignment is a counterexample to `ParamsTotal` at
//! the symbol. An evaluation the module runtime stops ([`StopPoll::exhausted`]), or that returns
//! a stop no poll raised, gives no outcome: it is counted apart, never as a counterexample. A
//! stop the run raises (a cancellation, a deadline) ends the check without a report.
//!
//! "No counterexample" is evidence about the instances sampled, never a proof.

use std::{fmt, panic::AssertUnwindSafe, sync::Arc};

use k_rust_backend::{
    definition::BackendDefinition,
    hook_laws::{self, LawCheckOptions},
    hook_table::Resolution,
    stop::{self, Stop, Stoppable},
    term::{DomainKind, FunctionType, Sort, Symbol, SymbolType, Term},
};
use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{
    BuiltinSort, ChosenClass, Definedness, Entry, EntryDefect, EntryIndex, Exhausted, Kind,
    Outcome, Reading, Served, StopPoll, Stopped, Value,
};
use k_rust_kore::names::BuiltinSort as KoreBuiltinSort;

/// The length of the long byte string of the edge values: one byte past 64 KiB, so a provider
/// that works in 64 KiB chunks (k-rust's digests) crosses a chunk boundary.
pub const LONG_BYTES: usize = 64 * 1024 + 1;

/// The length, in characters, of the long string of the edge values.
const LONG_STRING: usize = 4096;

/// Where a judged outcome came from.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OutcomeSource {
    /// The provider's [`HookProvider::evaluate`](k_rust_hooks::HookProvider::evaluate).
    Provider,
    /// A top-level argument read `Mismatch`, so the outcome is the entry's declared
    /// [`mismatch`](Entry::mismatch) outcome, which the host applies without calling the
    /// provider.
    DeclaredMismatch,
    /// The provider panicked; the outcome is the [`Outcome::Failed`] the panic stands for.
    Panic,
}

/// Why an outcome breaks the claim that the application has a value.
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

/// An outcome that breaks the claim that the application has a value.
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
    /// Every way the outcome breaks the claim, at least one.
    pub classes: Vec<DefectClass>,
}

/// Every way `outcome` breaks the claim that an application of `entry` has a value: the
/// declaration of definedness on every argument, or `ParamsTotal` at a `total` symbol.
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

/// The number of edges of `sort` ([`edge_value`]).
#[must_use]
pub fn edge_count_of(sort: BuiltinSort) -> usize {
    match sort {
        BuiltinSort::Bool => 2,
        BuiltinSort::Int => 10,
        BuiltinSort::Bytes => 7,
        BuiltinSort::String => 6,
    }
}

/// The edges of `sort` a seeded draw may take: all but the long last one of `Bytes` and
/// `String`, which an edge pass runs.
#[must_use]
pub fn short_edge_count(sort: BuiltinSort) -> usize {
    match sort {
        BuiltinSort::Bytes | BuiltinSort::String => edge_count_of(sort) - 1,
        BuiltinSort::Bool | BuiltinSort::Int => edge_count_of(sort),
    }
}

/// The edge `case` of `sort`, modulo the number of its edges; the long ones come last: empty and
/// long byte strings (one longer than 64 KiB), zero, ±1, integers around 2^64 and 2^256 of both
/// signs, empty, control, non-ASCII and long strings.
#[must_use]
pub fn edge_value(sort: BuiltinSort, case: usize) -> Value {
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

// --- ParamsTotal at total symbols over partial entries ---

/// What [`check_params_total`] found at each symbol the text declares `total` whose served entry
/// is declared [`Definedness::Partial`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParamsTotalReport {
    /// The options it ran with.
    pub options: LawCheckOptions,
    /// One finding per such symbol, in the order of the definition's symbol names.
    pub symbols: Vec<TotalSymbolEvidence>,
}

impl ParamsTotalReport {
    /// Whether some symbol has a counterexample.
    #[must_use]
    pub fn refuted(&self) -> bool {
        self.symbols.iter().any(|symbol| {
            matches!(&symbol.verdict, TotalSymbolVerdict::Sampled(sampling) if sampling.refuted > 0)
        })
    }
}

/// What was found at one symbol.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TotalSymbolEvidence {
    /// The symbol.
    pub symbol: Arc<Symbol>,
    /// Its hook, as its declaration names it (a name or an alias).
    pub hook: String,
    /// The name of the entry serving it.
    pub entry: String,
    /// The provider serving it.
    pub provider: String,
    /// Whether it was sampled, and what the sampling found.
    pub verdict: TotalSymbolVerdict,
}

/// Whether a symbol was sampled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TotalSymbolVerdict {
    /// It was not: why.
    NotSampled(NotSampled),
    /// It was: what the instances gave.
    Sampled(TotalitySampling),
}

/// Why a symbol was not sampled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NotSampled {
    /// The symbol has sort parameters.
    SortParameters,
    /// The symbol's arity is not the entry's: the host answers every application with a
    /// wrong-arity failure, which no generated argument changes.
    Arity {
        /// The symbol's argument count.
        arguments: usize,
        /// The entry's parameter count.
        parameters: usize,
    },
    /// No value is generated for the argument's sort.
    UngeneratedSort {
        /// The argument's position, from 0.
        argument: usize,
        /// Its sort.
        sort: Sort,
    },
    /// Values are generated for the argument's sort, but the host reads none of them as a value
    /// of the entry's parameter kind (each reads `Opaque`).
    NeverRead {
        /// The argument's position, from 0.
        argument: usize,
        /// Its sort.
        sort: Sort,
    },
}

/// What the instances at one symbol gave.
///
/// `tried = defined + refuted + stopped`. Only `defined` is evidence: "no counterexample in
/// `defined` instances", never a proof.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TotalitySampling {
    /// The assignments tried.
    pub tried: usize,
    /// Whether they were every assignment of the candidates.
    pub exhaustive: bool,
    /// The instances whose outcome is a value in every model.
    pub defined: usize,
    /// The instances whose outcome breaks `ParamsTotal`.
    pub refuted: usize,
    /// The first [`LawCheckOptions::max_counterexamples`] of them.
    pub counterexamples: Vec<Defect>,
    /// The instances the module runtime stopped, or that returned a stop no poll raised: no
    /// outcome, so no judgement.
    pub stopped: usize,
}

/// Samples `ParamsTotal` at every symbol of `definition` the text declares `total` whose served
/// entry is declared [`Definedness::Partial`] (see the module documentation). An entry declared
/// [`Definedness::OnEveryArgument`] is not this check's: it claims more by itself, per entry.
///
/// # Errors
///
/// A stop the run raised during a provider's evaluation (a cancellation, a deadline): the report
/// would be partial, so none is given.
pub fn check_params_total(
    definition: &BackendDefinition,
    options: &LawCheckOptions,
) -> Stoppable<ParamsTotalReport> {
    let provided = hook_laws::provided_hooks(definition);
    let mut symbols = Vec::new();
    for symbol in definition.symbols().values() {
        if symbol.attributes.symbol_type != SymbolType::Function(FunctionType::Total) {
            continue;
        }
        let Some(hook) = symbol.attributes.hook.as_deref() else {
            continue;
        };
        // A provided hook: one the table serves, outside the host namespaces.
        let Some(provider) = provided.get(hook) else {
            continue;
        };
        let Some(served) = definition.hook_table().lookup(hook) else {
            continue;
        };
        if served.entry().definedness != Definedness::Partial {
            continue;
        }
        let verdict = sample_symbol(definition, symbol, served, options)?;
        symbols.push(TotalSymbolEvidence {
            symbol: Arc::clone(symbol),
            hook: hook.to_owned(),
            entry: served.entry().name.clone(),
            provider: provider.clone(),
            verdict,
        });
    }
    Ok(ParamsTotalReport {
        options: *options,
        symbols,
    })
}

/// The instances of `ParamsTotal` at `symbol`, served by `served`.
fn sample_symbol(
    definition: &BackendDefinition,
    symbol: &Symbol,
    served: Served<'_>,
    options: &LawCheckOptions,
) -> Stoppable<TotalSymbolVerdict> {
    let entry = served.entry();
    if !symbol.sort_variables.is_empty() {
        return Ok(TotalSymbolVerdict::NotSampled(NotSampled::SortParameters));
    }
    if symbol.argument_sorts.len() != entry.arity() {
        return Ok(TotalSymbolVerdict::NotSampled(NotSampled::Arity {
            arguments: symbol.argument_sorts.len(),
            parameters: entry.arity(),
        }));
    }
    let mut domains: Vec<Vec<Reading>> = Vec::with_capacity(entry.arity());
    for (argument, (sort, kind)) in symbol
        .argument_sorts
        .iter()
        .zip(&entry.parameters)
        .enumerate()
    {
        let mut candidates: Vec<Term> = hook_laws::generated_values(definition, *sort)
            .map(|values| values.to_vec())
            .unwrap_or_default();
        candidates.extend(edge_terms(definition, entry, *sort, kind));
        if candidates.is_empty() {
            return Ok(TotalSymbolVerdict::NotSampled(
                NotSampled::UngeneratedSort {
                    argument,
                    sort: *sort,
                },
            ));
        }
        let mut readings: Vec<Reading> = Vec::new();
        for candidate in &candidates {
            let reading = definition
                .hook_host()
                .read(kind, &entry.requirements, candidate);
            if !has_opaque(&reading) && !readings.contains(&reading) {
                readings.push(reading);
            }
        }
        if readings.is_empty() {
            return Ok(TotalSymbolVerdict::NotSampled(NotSampled::NeverRead {
                argument,
                sort: *sort,
            }));
        }
        domains.push(readings);
    }
    let lengths: Vec<usize> = domains.iter().map(Vec::len).collect();
    let (assignments, exhaustive) =
        hook_laws::assignment_indices(&lengths, options.max_assignments, options.seed);
    let mut sampling = TotalitySampling {
        exhaustive,
        ..TotalitySampling::default()
    };
    for indices in assignments {
        sampling.tried += 1;
        let arguments: Vec<Reading> = indices
            .iter()
            .zip(&domains)
            .map(|(index, domain)| domain[*index].clone())
            .collect();
        let Some((source, outcome)) = evaluate(served, &arguments)? else {
            sampling.stopped += 1;
            continue;
        };
        let classes = judge(entry, &outcome);
        if classes.is_empty() {
            sampling.defined += 1;
            continue;
        }
        sampling.refuted += 1;
        if sampling.counterexamples.len() < options.max_counterexamples {
            sampling.counterexamples.push(Defect {
                entry: served.index(),
                name: entry.name.clone(),
                arguments,
                source,
                outcome,
                classes,
            });
        }
    }
    Ok(TotalSymbolVerdict::Sampled(sampling))
}

/// The ground terms of `sort` built from the edge values at a parameter of `kind` of `entry`
/// (see the module documentation); none where the sort does not carry them.
fn edge_terms(definition: &BackendDefinition, entry: &Entry, sort: Sort, kind: &Kind) -> Vec<Term> {
    match kind {
        Kind::Sort(builtin) if definition.domain_kind(&sort) == Some(domain_kind(*builtin)) => {
            let cases = edge_count_of(*builtin);
            (0..cases)
                .filter_map(|case| value_term(definition, sort, &edge_value(*builtin, case)))
                .collect()
        }
        Kind::Constructor(index) => {
            let Some(requirement) = entry.requirements.get(index.0) else {
                return Vec::new();
            };
            let Resolution::Identified(constructor) =
                definition.hook_host().resolution(requirement)
            else {
                return Vec::new();
            };
            if constructor.result_sort != sort {
                return Vec::new();
            }
            let cases = requirement
                .fields
                .iter()
                .map(|field| edge_count_of(*field))
                .max()
                .unwrap_or(1);
            (0..cases)
                .filter_map(|case| {
                    let fields = requirement
                        .fields
                        .iter()
                        .zip(&constructor.argument_sorts)
                        .map(|(field, field_sort)| {
                            value_term(definition, *field_sort, &edge_value(*field, case))
                        })
                        .collect::<Option<Vec<Term>>>()?;
                    Some(Term::application(
                        Arc::clone(constructor),
                        Vec::<Sort>::new(),
                        fields,
                    ))
                })
                .collect()
        }
        Kind::Sort(_) | Kind::List(_) => Vec::new(),
    }
}

/// The domain of `builtin`'s values.
fn domain_kind(builtin: BuiltinSort) -> DomainKind {
    match builtin {
        BuiltinSort::Int => DomainKind::Int,
        BuiltinSort::Bool => DomainKind::Bool,
        BuiltinSort::Bytes => DomainKind::Bytes,
        BuiltinSort::String => DomainKind::String,
    }
}

/// The domain value of `sort` that `value` names, `None` when the definition refuses it there
/// (as the equation checker builds its edge values: at a sort other than the builtin `Bytes` a
/// byte string's payload is the UTF-8 of one code point per byte).
fn value_term(definition: &BackendDefinition, sort: Sort, value: &Value) -> Option<Term> {
    match value {
        Value::Int(value) => definition.domain_value(sort, value.to_string()).ok(),
        Value::Bool(value) => definition
            .domain_value(sort, if *value { "true" } else { "false" })
            .ok(),
        Value::String(text) => definition.domain_value(sort, text.as_str()).ok(),
        Value::Bytes(bytes) if sort.is_builtin(KoreBuiltinSort::Bytes) => {
            Some(Term::bytes(bytes.as_slice()))
        }
        Value::Bytes(bytes) => definition
            .domain_value(
                sort,
                bytes
                    .iter()
                    .map(|byte| char::from(*byte))
                    .collect::<String>(),
            )
            .ok(),
        Value::Constructed { .. } | Value::List(_) => None,
    }
}

fn has_opaque(reading: &Reading) -> bool {
    match reading {
        Reading::Opaque => true,
        Reading::List(list) => list.elements.iter().any(has_opaque),
        Reading::Value(_) | Reading::Mismatch => false,
    }
}

/// The outcome of `served` on `readings` as the host computes it (a top-level mismatch takes the
/// declared outcome; a panic is a failure), with where it came from; `None` when the evaluation
/// gave no outcome (the module runtime's exhaustion, or a stop no poll raised).
fn evaluate(
    served: Served<'_>,
    readings: &[Reading],
) -> Stoppable<Option<(OutcomeSource, Outcome)>> {
    let entry = served.entry();
    if readings.contains(&Reading::Mismatch) {
        // A validated entry declares one exactly when a parameter is a requirement, the only
        // kind that reads `Mismatch` at the top level; the host fails without one.
        let outcome = entry.mismatch.clone().unwrap_or_else(|| {
            Outcome::Failed("a mismatching argument, and no declared mismatch outcome".into())
        });
        return Ok(Some((OutcomeSource::DeclaredMismatch, outcome)));
    }
    let mut poll = SamplePoll::default();
    let returned =
        std::panic::catch_unwind(AssertUnwindSafe(|| served.evaluate(readings, &mut poll)));
    if let Some(stop) = poll.stop {
        return Err(stop);
    }
    Ok(match returned {
        Ok(Ok(outcome)) => Some((OutcomeSource::Provider, outcome)),
        Ok(Err(_stopped)) => None,
        Err(panic) => Some((
            OutcomeSource::Panic,
            Outcome::Failed(format!(
                "panicked: {}",
                panic
                    .downcast_ref::<&str>()
                    .copied()
                    .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
                    .unwrap_or("(no message)")
            )),
        )),
    })
}

/// The poll of one sampled evaluation: [`check`](StopPoll::check) is the run's
/// ([`stop::check`]), whose stop ends the check; an exhaustion is recorded and stops only the
/// evaluation.
#[derive(Default)]
struct SamplePoll {
    stop: Option<Stop>,
    exhausted: Option<Exhausted>,
}

impl StopPoll for SamplePoll {
    fn check(&mut self) -> Result<(), Stopped> {
        if self.stop.is_some() || self.exhausted.is_some() {
            return Err(Stopped::raised());
        }
        match stop::check() {
            Ok(()) => Ok(()),
            Err(stop) => {
                self.stop = Some(stop);
                Err(Stopped::raised())
            }
        }
    }

    fn exhausted(&mut self, resource: Exhausted) -> Stopped {
        self.exhausted.get_or_insert(resource);
        Stopped::raised()
    }
}
