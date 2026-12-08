//! The host side of the hook table ([`k_rust_hooks`]): how this backend evaluates an application
//! of a hook a provider serves.
//!
//! A [`BackendDefinition`](crate::definition::BackendDefinition) holds a [`HookHost`]: the
//! definition's [`HookTable`] with each constructor requirement of its entries resolved against
//! the definition's symbols when the definition is loaded. Binding (`HookHost::bind`) refuses a
//! definition that declares an overload on a symbol the table serves: the provider's function
//! is arbitrary, and an overload states a law of it. The builtin dispatch
//! (`builtin::evaluate_hook_with_context`) hands every application to `evaluate` after its
//! interruption point and before its own match, and `evaluate` follows the protocol of
//! `k_rust_hooks`' crate docs ("The host's protocol"):
//!
//! 1. a name no entry gives is left to the dispatch, unless its namespace is one the table serves,
//!    where it is the backend's unimplemented hook (`UnsupportedHookReason::NotImplemented`);
//! 2. an argument count other than the entry's arity is `BuiltinError::WrongArity`, under the
//!    name as called;
//! 3. each argument is read at its parameter's kind ([`HookHost::read`]) by the rules of
//!    [`Reading`];
//! 4. a top-level [`Reading::Mismatch`] takes the entry's declared mismatch outcome, without
//!    calling the provider;
//! 5. otherwise the provider evaluates the readings, polling through a `HostPoll`, which is
//!    `crate::stop::check`, and whose `exhausted` is the stop
//!    [`StopCause::HookExhausted`](crate::stop::StopCause::HookExhausted) of the module
//!    runtime's limit;
//! 6. the outcome becomes the backend's result (`HookHost::serve`); a `Chosen` outcome is
//!    sampled there, where the evaluator returns, on every route; an `Undescribed` one carries its
//!    alternatives out (`Provided`) to the composition (`builtin::evaluate_composed`), which
//!    samples them only where the outcome is taken. A failure (`Outcome::Failed`, a panic, a stop
//!    no poll raised, an outcome the entry does not admit) is the builtin failure
//!    [`BuiltinError::HookFailed`], never `\bottom` and never an unsupported hook.
//!
//! A host namespace (`BOOL`, `INT`, the collections, ...) is never served by a table: a registry
//! hook's meaning is the semantics', which a provider is no model of. [`new_table`] reserves
//! them, and `evaluate` does not consult a table for them however the table was built.
//!
//! The default table, which [`BackendDefinition::internalize`](crate::definition::BackendDefinition::internalize)
//! loads every definition with, is `crate::default_hooks`': `KRYPTO`'s provider, which serves
//! `KRYPTO`, `HASH` and `SECP256K1`, under the default-on feature `krypto`, and nothing without
//! it. The context-free evaluations (`builtin::evaluate`, `builtin::evaluate_hook`), which have no
//! definition, consult the default table with every requirement unidentified (`context_free`).

use std::{
    collections::BTreeMap,
    panic::AssertUnwindSafe,
    sync::{Arc, LazyLock},
};

use k_rust_hooks::{
    Alternative, BuiltinSort, ConstructorRequirement, Entry, Exhausted, HookTable, Kind,
    ListReading, Outcome, Reading, RequirementIndex, Served, StopPoll, Stopped, Value,
};
use k_rust_kore::{kore::string::LiteralEncoding, names::BuiltinSort as KoreBuiltinSort};

use crate::{
    builtin::{
        BuiltinError, BuiltinResult, ChosenClass, HookResult, Undefinedness, UnsupportedHookReason,
        payload_encoding, read_bool, read_int, reads_as_builtin,
    },
    choice_sampling,
    definition::{DefinitionError, OverloadGraph},
    stop::Stop,
    term::{
        DomainKind, HeadRole, Sort, SortNode, Symbol, Term, TermKind,
        names::{HookName, HookNamespace},
    },
};

/// The namespaces whose hooks the backend evaluates itself: a table built by [`new_table`]
/// refuses a provider serving one of them.
pub const HOST_NAMESPACES: [&str; 14] = [
    "BOOL",
    "BYTES",
    "FLOAT",
    "INT",
    "IO",
    "JSON",
    "KEQUAL",
    "LIST",
    "MAP",
    "MINT",
    "RANGEMAP",
    "SET",
    "STRING",
    "SUBSTITUTION",
];

/// An empty table that refuses a provider serving one of the [`HOST_NAMESPACES`]: the table to
/// register a definition's providers in before
/// [`BackendDefinition::internalize_with_hook_table`](crate::definition::BackendDefinition::internalize_with_hook_table).
#[must_use]
pub fn new_table() -> HookTable {
    HookTable::with_reserved_namespaces(HOST_NAMESPACES)
}

/// The default table, built once.
static DEFAULT_TABLE: LazyLock<HookTable> = LazyLock::new(crate::default_hooks::default_table);

/// The default table resolved for no definition: every requirement unidentified.
static CONTEXT_FREE: LazyLock<HookHost> =
    LazyLock::new(|| HookHost::unresolved(DEFAULT_TABLE.clone()));

/// The table every definition is loaded with unless one is given (`crate::default_hooks`):
/// `KRYPTO`'s provider under the feature `krypto`, empty without it.
#[must_use]
pub fn default_table() -> HookTable {
    DEFAULT_TABLE.clone()
}

/// Every name the default table serves, aliases included, in order.
pub fn default_table_names() -> impl Iterator<Item = &'static str> {
    DEFAULT_TABLE.names()
}

/// Every namespace the default table serves, in order.
pub fn default_table_namespaces() -> impl Iterator<Item = &'static str> {
    DEFAULT_TABLE.namespaces()
}

/// The host of the context-free evaluations: the default table, every requirement unidentified.
pub(crate) fn context_free() -> &'static HookHost {
    &CONTEXT_FREE
}

/// Whether `hook` lies in one of the backend's own namespaces.
fn is_host_hook(hook: &str) -> bool {
    HookName::parse(hook)
        .is_some_and(|name| !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other))
}

/// Which constructor of a definition a [`ConstructorRequirement`] names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Resolution {
    /// Exactly one constructor has the requirement's shape.
    Identified(Arc<Symbol>),
    /// No constructor has the shape, so no term of the definition is written with it.
    Undeclared,
    /// Several constructors have the shape, or no definition is at hand: an application of a
    /// constructor with the shape may be the required one or not.
    Unidentified,
}

/// A definition's hook table with its requirements resolved.
#[derive(Clone, Debug)]
pub struct HookHost {
    table: HookTable,
    /// Each requirement some entry states, resolved; a requirement absent here is unidentified
    /// (the context-free host resolves none).
    resolutions: BTreeMap<ConstructorRequirement, Resolution>,
}

impl HookHost {
    /// Whether `self` and `other` share the exact same hook providers and resolved constructor
    /// requirements (used by incremental confluence caching).
    #[must_use]
    pub(crate) fn same_as(&self, other: &Self) -> bool {
        self.table.same_providers(&other.table) && self.resolutions == other.resolutions
    }
}

// A provider holds no state an evaluation reads or writes (`HookProvider`), and a definition's
// table and resolutions are not changed after it is built, so a panic during an evaluation leaves
// nothing half-updated for a later reader: the host is as unwind-safe as the definition was
// without it.
impl std::panic::UnwindSafe for HookHost {}
impl std::panic::RefUnwindSafe for HookHost {}

/// What a provided hook's outcome gives the composition beyond its [`BuiltinResult`]: set for
/// every outcome that is a value or a `\bottom`, so that the class of a served application's
/// value is always the one its outcome carries, never one read from its name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Provided {
    /// The class the outcome carries ([`Outcome::chosen_class`]), in the backend's terms, one its
    /// entry declares (`declared_class`); `None` for a value or `\bottom` the description
    /// determines. The composition marks the taken value by it, or withholds it on a proof route
    /// (`builtin::chosen_value`, `HookOutcome::Served`).
    pub(crate) class: Option<ChosenClass>,
    /// An `Undescribed` outcome's alternatives as terms, which the composition may take instead
    /// of `\bottom` under a sampling seed ([`undescribed_alternative`]).
    pub(crate) undescribed: Vec<Term>,
}

/// Whether `symbol` has `requirement`'s shape: a free constructor without sort parameters whose
/// result sort is the requirement's sort (`G1Point`, Kore `SortG1Point`) and whose argument sorts
/// are the requirement's builtin field sorts, in order. Its name plays no part: it depends on how
/// the definition was compiled.
fn has_shape(requirement: &ConstructorRequirement, symbol: &Symbol) -> bool {
    symbol.attributes.head_role() == HeadRole::FreeConstructor
        && symbol.sort_variables.is_empty()
        && matches!(symbol.result_sort.node(), SortNode::Application { name, arguments }
            if arguments.is_empty()
                && name.as_ref().strip_prefix("Sort") == Some(requirement.sort.as_str()))
        && symbol.argument_sorts.len() == requirement.fields.len()
        && symbol
            .argument_sorts
            .iter()
            .zip(&requirement.fields)
            .all(|(sort, field)| sort.is_builtin(kore_sort(*field)))
}

fn kore_sort(sort: BuiltinSort) -> KoreBuiltinSort {
    match sort {
        BuiltinSort::Int => KoreBuiltinSort::Int,
        BuiltinSort::Bool => KoreBuiltinSort::Bool,
        BuiltinSort::Bytes => KoreBuiltinSort::Bytes,
        BuiltinSort::String => KoreBuiltinSort::String,
    }
}

/// `requirement` resolved among `symbols`.
fn resolve<'a>(
    requirement: &ConstructorRequirement,
    symbols: impl Iterator<Item = &'a Arc<Symbol>>,
) -> Resolution {
    let mut candidates = symbols.filter(|symbol| has_shape(requirement, symbol));
    match (candidates.next(), candidates.next()) {
        (Some(symbol), None) => Resolution::Identified(Arc::clone(symbol)),
        (None, _) => Resolution::Undeclared,
        (Some(_), Some(_)) => Resolution::Unidentified,
    }
}

static UNIDENTIFIED: Resolution = Resolution::Unidentified;

// --- binding: a definition's declarations against the table that serves its hooks ---

/// An attribute of a symbol's declaration that states a law of the symbol's function, which
/// binding refuses on a symbol a table serves.
///
/// A provider's function is arbitrary: the table states its signature and its outcomes, never a
/// law relating its values at different arguments. Each of these attributes makes the backend
/// assume such a law of a served symbol:
/// - an overload (`symbol-overload` or `overload` axiom, either side): an application of an
///   overloaded symbol can carry the simplifier's normal-form certificate
///   (`confluence::certified_root`), by which apartness and structural distinctness separate two
///   applications with different arguments, which is sound only when they have different values.
///
/// `injective` is not among them: the one way kk:t493's default states is read only at a
/// symbol with no hook (`SymbolAttributes::one_way_rests_on_injective_attribute`), and at a
/// function without `anywhere` kk:t493 does not reach it and krust reads nothing from it, so a
/// served symbol declaring it binds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LawAttribute {
    Overload,
}

impl LawAttribute {
    fn name(self) -> &'static str {
        match self {
            Self::Overload => "overload",
        }
    }

    fn assumption(self) -> &'static str {
        match self {
            Self::Overload => {
                "its applications carry the normal-form certificate by which apartness separates \
                 them, assuming different arguments give different values"
            }
        }
    }
}

/// The hook of `symbol` and the provider serving it, when `table` serves it: the evaluation of
/// its applications reaches the provider (`evaluate`), never the backend's own match.
fn served_by<'a>(table: &'a HookTable, symbol: &'a Symbol) -> Option<(&'a str, &'a str)> {
    let hook = symbol.attributes.hook.as_deref()?;
    if is_host_hook(hook) {
        return None;
    }
    let served = table.lookup(hook)?;
    Some((hook, served.provider().manifest().provider.as_str()))
}

/// The attributes of `symbol`'s declaration that state a law of its function
/// ([`LawAttribute`]), in `overloads`, the definition's overload order.
fn law_attributes(symbol: &Symbol, overloads: &OverloadGraph) -> Vec<LawAttribute> {
    [overloads
        .is_overloaded(&symbol.name)
        .then_some(LawAttribute::Overload)]
    .into_iter()
    .flatten()
    .collect()
}

/// The refusal of each symbol among `symbols` that `table` serves and whose declaration states a
/// law of its function, one line per symbol and attribute, naming the symbol, the hook, the
/// provider and the attribute.
fn law_refusals<'a>(
    table: &HookTable,
    symbols: impl Iterator<Item = &'a Arc<Symbol>>,
    overloads: &OverloadGraph,
) -> Vec<String> {
    symbols
        .filter_map(|symbol| Some((symbol, served_by(table, symbol)?)))
        .flat_map(|(symbol, (hook, provider))| {
            law_attributes(symbol, overloads)
                .into_iter()
                .map(move |attribute| {
                    format!(
                        "symbol {} is served by hook {hook} (provider {provider}) and declares \
                         `{}`: {}, which a provider's function need not satisfy",
                        symbol.name,
                        attribute.name(),
                        attribute.assumption()
                    )
                })
        })
        .collect()
}

impl HookHost {
    /// [`Self::resolve`] for a definition being loaded, refusing it when a symbol `table`
    /// serves declares a law of its function ([`LawAttribute`]): the definition would make the
    /// backend assume what the provider does not state. The load's binding
    /// (`BackendDefinition::internalize_canonical`, once the overload graph is built).
    pub(crate) fn bind<'a>(
        table: HookTable,
        symbols: impl Iterator<Item = &'a Arc<Symbol>> + Clone,
        overloads: &OverloadGraph,
    ) -> Result<Self, DefinitionError> {
        let refusals = law_refusals(&table, symbols.clone(), overloads);
        if !refusals.is_empty() {
            return Err(DefinitionError::MalformedAttribute(refusals.join("; ")));
        }
        Ok(Self::resolve(table, symbols))
    }
}

impl HookHost {
    /// `table` with every requirement of its entries resolved among a definition's `symbols`
    /// (each requirement once, however many entries state it).
    pub(crate) fn resolve<'a>(
        table: HookTable,
        symbols: impl Iterator<Item = &'a Arc<Symbol>> + Clone,
    ) -> Self {
        let mut resolutions = BTreeMap::new();
        for provider in table.providers() {
            for requirement in provider
                .manifest()
                .entries
                .iter()
                .flat_map(|entry| &entry.requirements)
            {
                if !resolutions.contains_key(requirement) {
                    resolutions.insert(requirement.clone(), resolve(requirement, symbols.clone()));
                }
            }
        }
        Self { table, resolutions }
    }

    /// `table` for no definition: every requirement unidentified.
    pub(crate) fn unresolved(table: HookTable) -> Self {
        Self {
            table,
            resolutions: BTreeMap::new(),
        }
    }

    /// The table.
    #[must_use]
    pub fn table(&self) -> &HookTable {
        &self.table
    }

    /// How `requirement` resolves here; unidentified for one no entry of the table states.
    #[must_use]
    pub fn resolution(&self, requirement: &ConstructorRequirement) -> &Resolution {
        self.resolutions.get(requirement).unwrap_or(&UNIDENTIFIED)
    }

    /// The reading of `argument` at a parameter of `kind`, requirement indices read in
    /// `requirements` (the entry's), by the rules [`Reading`] states.
    #[must_use]
    pub fn read(
        &self,
        kind: &Kind,
        requirements: &[ConstructorRequirement],
        argument: &Term,
    ) -> Reading {
        match kind {
            Kind::Sort(sort) => read_sort(*sort, argument).map_or(Reading::Opaque, Reading::Value),
            Kind::Constructor(index) => match requirements.get(index.0) {
                Some(requirement) => self.read_constructor(*index, requirement, argument),
                // A validated entry names only its own requirements.
                None => Reading::Opaque,
            },
            Kind::List(element) => match without_injections(argument).kind() {
                TermKind::List { heads, rest, .. } => {
                    let tails = rest.as_ref().map(|(_, tails)| tails);
                    Reading::List(ListReading {
                        // A list's elements are of its element sort (`KItem` for K's `List`), so
                        // each is read through the injection into it.
                        elements: heads
                            .iter()
                            .chain(tails.into_iter().flatten())
                            .map(|item| self.read(element, requirements, without_injections(item)))
                            .collect(),
                        complete: rest.is_none(),
                    })
                }
                _ => Reading::Opaque,
            },
        }
    }

    /// The reading of `argument` at the requirement `requirement` (index `index`).
    #[deny(clippy::wildcard_enum_match_arm)]
    fn read_constructor(
        &self,
        index: RequirementIndex,
        requirement: &ConstructorRequirement,
        argument: &Term,
    ) -> Reading {
        let (symbol, arguments) = match without_injections(argument).kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => (symbol, arguments),
            TermKind::Variable(_) | TermKind::And(..) => return Reading::Opaque,
            // Constructors are free: a domain value or a collection is no constructor's
            // application in any model.
            TermKind::DomainValue { .. }
            | TermKind::Injection { .. }
            | TermKind::Map { .. }
            | TermKind::List { .. }
            | TermKind::Set { .. } => return Reading::Mismatch,
        };
        // Only a free constructor's application is read as written; any other root may denote
        // the required application or not, by equations or evaluation the reader does not run.
        match symbol.attributes.head_role() {
            HeadRole::FreeConstructor => {}
            HeadRole::EquationHead
            | HeadRole::Function { .. }
            | HeadRole::Uninterpreted
            | HeadRole::Plain
            | HeadRole::Residual => return Reading::Opaque,
        }
        match self.resolution(requirement) {
            Resolution::Identified(constructor) if symbol.name == constructor.name => {}
            // Another constructor never denotes the required one's application.
            Resolution::Identified(_) | Resolution::Undeclared => return Reading::Mismatch,
            Resolution::Unidentified if has_shape(requirement, symbol) => return Reading::Opaque,
            Resolution::Unidentified => return Reading::Mismatch,
        }
        if arguments.len() != requirement.fields.len() {
            return Reading::Mismatch;
        }
        let mut fields = Vec::with_capacity(arguments.len());
        for (field, argument) in requirement.fields.iter().zip(arguments) {
            let Some(value) = read_sort(*field, argument) else {
                return Reading::Opaque;
            };
            fields.push(value);
        }
        Reading::Value(Value::Constructed {
            requirement: index,
            fields,
        })
    }

    /// The application of `served` (called `hook`) to `arguments`: protocol steps 2 to 6.
    fn serve(
        &self,
        hook: &str,
        served: Served<'_>,
        arguments: &[Term],
        provided: &mut Option<Provided>,
    ) -> HookResult<BuiltinResult> {
        let entry = served.entry();
        if arguments.len() != entry.arity() {
            return Err(BuiltinError::WrongArity {
                hook: hook.into(),
                expected: entry.arity(),
                actual: arguments.len(),
            }
            .into());
        }
        let readings: Vec<Reading> = entry
            .parameters
            .iter()
            .zip(arguments)
            .map(|(kind, argument)| self.read(kind, &entry.requirements, argument))
            .collect();
        let outcome = if readings.contains(&Reading::Mismatch) {
            // A validated entry declares one exactly when a parameter is a requirement, the only
            // kind that reads `Mismatch` at the top level.
            entry.mismatch.clone().unwrap_or_else(|| {
                Outcome::Failed("a mismatching argument, and no declared mismatch outcome".into())
            })
        } else {
            call(served, &readings)?
        };
        self.outcome_result(hook, served, arguments, outcome, provided)
    }

    /// The backend's result of `outcome`, the outcome of `served` (called `hook`) on
    /// `arguments`; a `Chosen` value sampled under the seed, an `Undescribed` one's alternatives
    /// left in `provided`. Every value and `\bottom` leaves its class in `provided`: the class a
    /// `Chosen` or `Undescribed` outcome carries, which its entry must declare, and none for a
    /// `Value` or a `Stated` `\bottom`.
    fn outcome_result(
        &self,
        hook: &str,
        served: Served<'_>,
        arguments: &[Term],
        outcome: Outcome,
        provided: &mut Option<Provided>,
    ) -> HookResult<BuiltinResult> {
        let entry = served.entry();
        let determined = || Provided {
            class: None,
            undescribed: Vec::new(),
        };
        let result = match outcome {
            Outcome::Value(value) => self.result_term(entry, &value).map(|value| {
                *provided = Some(determined());
                BuiltinResult::Value(value)
            }),
            Outcome::Undefined(k_rust_hooks::Undefinedness::Stated) => {
                *provided = Some(determined());
                Ok(BuiltinResult::Bottom(Undefinedness::Stated))
            }
            Outcome::Undefined(k_rust_hooks::Undefinedness::Undescribed { alternatives }) => {
                declared_class(entry, k_rust_hooks::ChosenClass::OutsideDomain).and_then(|class| {
                    let undescribed = self.alternative_terms(entry, arguments, &alternatives)?;
                    *provided = Some(Provided {
                        class: Some(class),
                        undescribed,
                    });
                    Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
                })
            }
            Outcome::Chosen {
                value,
                class,
                alternatives,
            } => declared_class(entry, class).and_then(|class| {
                let value = self.result_term(entry, &value)?;
                let mut alternatives = self.alternative_terms(entry, arguments, &alternatives)?;
                let pick = choice_sampling::seed().map_or(0, |seed| {
                    choice_sampling::taken(class);
                    chosen_pick(seed, alternatives.len())
                });
                let value = match pick.checked_sub(1) {
                    Some(alternative) => alternatives.swap_remove(alternative),
                    None => value,
                };
                *provided = Some(Provided {
                    class: Some(class),
                    undescribed: Vec::new(),
                });
                Ok(BuiltinResult::Value(value))
            }),
            Outcome::NotApplicable => Ok(BuiltinResult::NotApplicable),
            Outcome::Failed(message) => Err(message),
        };
        result.map_err(|detail| failure(hook, served, detail).into())
    }

    /// The term of `value`, an outcome's value at `entry`'s result kind.
    fn result_term(&self, entry: &Entry, value: &Value) -> Result<Term, String> {
        if !value.conforms(&entry.result, &entry.requirements) {
            return Err(format!(
                "it gave {value:?}, which is not of the entry's result kind {:?}",
                entry.result
            ));
        }
        self.value_term(entry, value)
    }

    /// The term of `value`, requirement indices read in `entry`'s requirements.
    fn value_term(&self, entry: &Entry, value: &Value) -> Result<Term, String> {
        Ok(match value {
            Value::Int(value) => Term::int(value.clone()),
            Value::Bool(value) => Term::bool(*value),
            Value::Bytes(value) => Term::bytes(value.as_slice()),
            Value::String(value) => Term::string(value),
            Value::Constructed {
                requirement,
                fields,
            } => {
                let shape = entry.requirements.get(requirement.0).ok_or_else(|| {
                    format!("it gave a value of no requirement {}", requirement.0)
                })?;
                let Resolution::Identified(constructor) = self.resolution(shape) else {
                    return Err(format!(
                        "it gave a value of {shape:?}, which the definition identifies no \
                         constructor of"
                    ));
                };
                let fields = fields
                    .iter()
                    .map(|field| self.value_term(entry, field))
                    .collect::<Result<Vec<_>, _>>()?;
                Term::application(Arc::clone(constructor), Vec::<Sort>::new(), fields)
            }
            Value::List(_) => {
                return Err("it gave a List value, which this backend does not build".into());
            }
        })
    }

    /// The terms of an outcome's `alternatives` on `arguments`.
    fn alternative_terms(
        &self,
        entry: &Entry,
        arguments: &[Term],
        alternatives: &[Alternative],
    ) -> Result<Vec<Term>, String> {
        alternatives
            .iter()
            .map(|alternative| match alternative {
                Alternative::Value(value) => self.result_term(entry, value),
                Alternative::Argument(index) => arguments
                    .get(*index)
                    .cloned()
                    .ok_or_else(|| format!("it named argument {index}, which is not one")),
            })
            .collect()
    }
}

/// The application of `hook` to `arguments` by `host`'s table, `None` when the table leaves it
/// to the dispatch's own match (protocol step 1); `provided` receives what the composition reads
/// of a provided outcome ([`Provided`]).
pub(crate) fn evaluate(
    host: &HookHost,
    hook: &str,
    arguments: &[Term],
    provided: &mut Option<Provided>,
) -> Option<HookResult<BuiltinResult>> {
    if host.table.is_empty() || is_host_hook(hook) {
        return None;
    }
    let Some(served) = host.table.lookup(hook) else {
        return host
            .table
            .serves_namespace_of(hook)
            .then_some(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented,
            )));
    };
    Some(host.serve(hook, served, arguments, provided))
}

/// The name of the entry of `host`'s table that serves `hook` (a name or an alias), where
/// [`evaluate`] hands its applications to that entry's provider; `None` where it leaves them to
/// the dispatch or answers without an entry (a served namespace's unimplemented hook).
pub(crate) fn served_entry_name<'a>(host: &'a HookHost, hook: &str) -> Option<&'a str> {
    if host.table.is_empty() || is_host_hook(hook) {
        return None;
    }
    host.table
        .lookup(hook)
        .map(|served| served.entry().name.as_str())
}

/// The provider's evaluation of `served` on `readings`: its outcome (a panic, and a stop
/// returned that no poll raised, are failures), or the stop its poll holds, which wins over
/// whatever the provider returned: one a [`check`](StopPoll::check) raised, or the module
/// runtime's exhaustion ([`StopCause::HookExhausted`](crate::stop::StopCause::HookExhausted)).
fn call(served: Served<'_>, readings: &[Reading]) -> Result<Outcome, Stop> {
    let mut poll = HostPoll::new(&served.provider().manifest().provider);
    let returned =
        std::panic::catch_unwind(AssertUnwindSafe(|| served.evaluate(readings, &mut poll)));
    if let Some(stop) = poll.stop {
        return Err(stop);
    }
    Ok(match returned {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(_stopped)) => Outcome::Failed("it returned a stop that no poll raised".into()),
        Err(panic) => Outcome::Failed(format!(
            "it panicked: {}",
            panic
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("(no message)")
        )),
    })
}

/// The host's [`StopPoll`] for one evaluation by the provider named `provider`:
/// [`check`](StopPoll::check) is `crate::stop::check`, and
/// [`exhausted`](StopPoll::exhausted) mints the stop of the module runtime's exhaustion
/// ([`StopCause::HookExhausted`](crate::stop::StopCause::HookExhausted)). The first stop either
/// raises is kept, to be returned when the provider does; once one is kept, every later poll
/// and report is that stop, so no second stop is minted for the same evaluation.
#[derive(Debug)]
pub(crate) struct HostPoll<'a> {
    provider: &'a str,
    stop: Option<Stop>,
}

impl<'a> HostPoll<'a> {
    pub(crate) const fn new(provider: &'a str) -> Self {
        Self {
            provider,
            stop: None,
        }
    }
}

impl StopPoll for HostPoll<'_> {
    fn check(&mut self) -> Result<(), Stopped> {
        // Once stopped, the evaluation stays stopped, without another poll of the run.
        if self.stop.is_some() {
            return Err(Stopped::raised());
        }
        match crate::stop::check() {
            Ok(()) => Ok(()),
            Err(stop) => {
                self.stop = Some(stop);
                Err(Stopped::raised())
            }
        }
    }

    fn exhausted(&mut self, resource: Exhausted) -> Stopped {
        if self.stop.is_none() {
            self.stop = Some(Stop::hook_exhausted(self.provider, resource));
        }
        Stopped::raised()
    }
}

/// A hook failure of `served`, called `hook` ([`BuiltinError::HookFailed`]): never `\bottom`,
/// which would be a claim about the hook's meaning, and no fact about the arguments, but a defect
/// of the provider (or of the host's reading of it) that leaves the application without a
/// result, which every route reports as the failure it is.
fn failure(hook: &str, served: Served<'_>, message: String) -> BuiltinError {
    BuiltinError::HookFailed {
        hook: hook.into(),
        provider: served.provider().manifest().provider.clone(),
        message,
    }
}

/// The backend's class of `class`, which `entry` must declare among its outcomes' classes. The
/// interface's classes are closed (`k_rust_hooks::ChosenClass`), so a new one fails to compile
/// here until the backend maps it.
fn declared_class(entry: &Entry, class: k_rust_hooks::ChosenClass) -> Result<ChosenClass, String> {
    if !entry.chosen_classes.contains(&class) {
        return Err(format!(
            "it gave an outcome of class {}, which the entry does not declare",
            class.name()
        ));
    }
    match class {
        k_rust_hooks::ChosenClass::OutsideDomain => Ok(ChosenClass::OutsideDomain),
    }
}

/// Which of a `Chosen` outcome's value (0) and its `alternatives` (1 on) the seed takes: with one
/// alternative, by the seed's first bit (`choice_sampling::bit`).
fn chosen_pick(seed: u64, alternatives: usize) -> usize {
    choice_sampling::item(seed, alternatives + 1)
}

/// The alternative of an `Undescribed` outcome the seed offers in place of `\bottom` (the
/// composition takes it when `choice_sampling::defines` says so), `None` when there is none.
pub(crate) fn undescribed_alternative(seed: u64, alternatives: &[Term]) -> Option<&Term> {
    (!alternatives.is_empty())
        .then(|| &alternatives[choice_sampling::item(seed, alternatives.len())])
}

fn without_injections(mut term: &Term) -> &Term {
    while let TermKind::Injection { term: inner, .. } = term.kind() {
        term = inner;
    }
    term
}

/// The value of `term` at the builtin sort `sort`: a domain value of a sort of that builtin's
/// domain as written (no injection is looked through), whose text is one of the sort's values.
///
/// A sort's elements are its hook's (kk:t405-hook-attribute D), so a sort the definition under
/// evaluation hooks with the builtin's domain under another name (`SortS` hooked
/// `STRING.String`, `SortY` hooked `BYTES.Bytes`) is read as the builtin, as the builtin hooks'
/// own readers read it ([`reads_as_builtin`]; [`read_int`] and [`read_bool`] for `Int` and
/// `Bool`). A byte string's payload is stored in the encoding of its sort's name
/// ([`payload_encoding`]): its octets at `SortBytes`, the UTF-8 of one code point per octet at
/// any other name, so each code point is read back as the octet of its value.
fn read_sort(sort: BuiltinSort, term: &Term) -> Option<Value> {
    match sort {
        BuiltinSort::Int => read_int(term).map(Value::Int),
        BuiltinSort::Bool => read_bool(term).map(Value::Bool),
        BuiltinSort::Bytes | BuiltinSort::String => {
            let TermKind::DomainValue {
                sort: value_sort,
                value,
            } = term.kind()
            else {
                return None;
            };
            let kind = match sort {
                BuiltinSort::Bytes => DomainKind::Bytes,
                _ => DomainKind::String,
            };
            if !reads_as_builtin(value_sort, kore_sort(sort), kind) {
                return None;
            }
            match sort {
                BuiltinSort::Bytes => match payload_encoding(value_sort) {
                    LiteralEncoding::Bytes => Some(Value::Bytes(value.as_bytes().to_vec())),
                    LiteralEncoding::Utf8 => value
                        .as_utf8()
                        .ok()?
                        .chars()
                        .map(|code_point| u8::try_from(u32::from(code_point)).ok())
                        .collect::<Option<Vec<u8>>>()
                        .map(Value::Bytes),
                },
                _ => value.as_utf8().ok().map(|text| Value::String(text.into())),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use k_rust_hooks::{
        ChosenClass as HookClass, FnEntry, FnProvider, HookProvider, TableError,
        Undefinedness as HookUndefinedness,
    };
    use k_rust_kore::kore::parser::parse_definition;
    use num_bigint::BigInt;

    use super::*;
    use crate::{
        definition::BackendDefinition,
        stop::{CancellationToken, StopCause, Unwind},
        term::{
            CollectionSymbols, FunctionType, ListDefinition, Name, SymbolAttributes, SymbolType,
            Variable,
        },
    };

    const INT: Kind = Kind::Sort(BuiltinSort::Int);
    const BOOL: Kind = Kind::Sort(BuiltinSort::Bool);
    const STRING: Kind = Kind::Sort(BuiltinSort::String);
    const POINT: Kind = Kind::Constructor(RequirementIndex(0));

    fn g1() -> ConstructorRequirement {
        ConstructorRequirement::new("G1Point", [BuiltinSort::Int, BuiltinSort::Int])
    }

    fn int(value: i64) -> Value {
        Value::Int(BigInt::from(value))
    }

    fn undescribed_outcome(alternatives: Vec<Alternative>) -> Outcome {
        Outcome::Undefined(HookUndefinedness::Undescribed { alternatives })
    }

    // The toy provider's evaluators, one per outcome and stop path.

    fn successor(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(match readings {
            [Reading::Value(Value::Int(value))] => Outcome::Value(Value::Int(value + 1)),
            _ => Outcome::NotApplicable,
        })
    }

    fn stated(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Undefined(HookUndefinedness::Stated))
    }

    fn undescribed(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(undescribed_outcome(vec![
            Alternative::Argument(0),
            Alternative::Value(int(7)),
        ]))
    }

    fn chosen(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Chosen {
            value: Value::String(String::new()),
            class: HookClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::String("00".into()))],
        })
    }

    fn failed(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Failed("a broken invariant".into()))
    }

    fn panics(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        panic!("a panicking invariant")
    }

    fn polls(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        poll.check()?;
        Ok(Outcome::Value(Value::Bool(true)))
    }

    fn ignores_its_stop(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        let _ignored = poll.check();
        Ok(Outcome::Value(Value::Bool(true)))
    }

    fn exhausts(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Err(poll.exhausted(Exhausted::Fuel))
    }

    /// A runtime that reports its stack exhausted, is told by its poll that it is stopped, reports
    /// its fuel exhausted too, and returns a value all the same.
    fn exhausts_and_carries_on(_: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        let _first = poll.exhausted(Exhausted::Stack);
        assert!(
            poll.check().is_err(),
            "an exhausted evaluation stays stopped"
        );
        let _second = poll.exhausted(Exhausted::Fuel);
        Ok(Outcome::Value(Value::Bool(true)))
    }

    fn gives_a_list(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Value(Value::List(vec![int(1)])))
    }

    fn names_no_argument(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(undescribed_outcome(vec![Alternative::Argument(3)]))
    }

    fn unraised(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Err(Stopped::raised())
    }

    fn echo_point(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(match readings {
            [Reading::Value(point @ Value::Constructed { .. })] => Outcome::Value(point.clone()),
            _ => Outcome::NotApplicable,
        })
    }

    fn origin(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Value(Value::Constructed {
            requirement: RequirementIndex(0),
            fields: vec![int(0), int(0)],
        }))
    }

    fn sum(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        let [Reading::List(list)] = readings else {
            return Ok(Outcome::NotApplicable);
        };
        let Some(values) = list.values() else {
            return Ok(Outcome::NotApplicable);
        };
        let mut total = BigInt::ZERO;
        for value in values {
            let Value::Int(value) = value else {
                return Ok(Outcome::Failed("a list element of another sort".into()));
            };
            total += value;
        }
        Ok(Outcome::Value(Value::Int(total)))
    }

    fn of_another_kind(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(Outcome::Value(Value::Bool(true)))
    }

    fn provider() -> Arc<dyn HookProvider> {
        let point = |name: &str| Entry::new(name, vec![POINT], POINT).requirement(g1());
        Arc::new(
            FnProvider::new(
                "toy",
                ["TOY", "ALIAS"],
                [
                    FnEntry::new(
                        Entry::new("TOY.successor", vec![INT], INT).alias("ALIAS.successor"),
                        successor,
                    ),
                    FnEntry::new(Entry::new("TOY.stated", vec![], INT), stated),
                    FnEntry::new(
                        Entry::new("TOY.undescribed", vec![INT], INT)
                            .chosen(HookClass::OutsideDomain),
                        undescribed,
                    ),
                    FnEntry::new(
                        Entry::new("TOY.chosen", vec![], STRING).chosen(HookClass::OutsideDomain),
                        chosen,
                    ),
                    FnEntry::new(Entry::new("TOY.undeclared", vec![], STRING), chosen),
                    FnEntry::new(Entry::new("TOY.failed", vec![], BOOL), failed),
                    FnEntry::new(Entry::new("TOY.panics", vec![], BOOL), panics),
                    FnEntry::new(Entry::new("TOY.polls", vec![], BOOL), polls),
                    FnEntry::new(Entry::new("TOY.ignores", vec![], BOOL), ignores_its_stop),
                    FnEntry::new(Entry::new("TOY.exhausts", vec![], BOOL), exhausts),
                    FnEntry::new(
                        Entry::new("TOY.exhaustsAndCarriesOn", vec![], BOOL),
                        exhausts_and_carries_on,
                    ),
                    FnEntry::new(
                        Entry::new("TOY.list", vec![], Kind::List(Box::new(INT))),
                        gives_a_list,
                    ),
                    FnEntry::new(
                        Entry::new("TOY.namesNoArgument", vec![INT], INT)
                            .chosen(HookClass::OutsideDomain),
                        names_no_argument,
                    ),
                    FnEntry::new(Entry::new("TOY.unraised", vec![], BOOL), unraised),
                    FnEntry::new(
                        point("TOY.point")
                            .on_mismatch(undescribed_outcome(vec![Alternative::Argument(0)]))
                            .chosen(HookClass::OutsideDomain),
                        echo_point,
                    ),
                    FnEntry::new(
                        Entry::new("TOY.origin", vec![], POINT).requirement(g1()),
                        origin,
                    ),
                    FnEntry::new(
                        Entry::new("TOY.sum", vec![Kind::List(Box::new(INT))], INT),
                        sum,
                    ),
                    FnEntry::new(Entry::new("TOY.anotherKind", vec![], INT), of_another_kind),
                ],
            )
            .expect("the toy manifest is valid"),
        )
    }

    fn table() -> HookTable {
        let mut table = new_table();
        table
            .register(provider())
            .expect("the toy provider registers");
        table
    }

    /// The toy table resolved among `symbols`.
    fn host(symbols: &[Arc<Symbol>]) -> HookHost {
        HookHost::resolve(table(), symbols.iter())
    }

    /// What a value or `\bottom` the description determines leaves the composition.
    fn determined() -> Provided {
        Provided {
            class: None,
            undescribed: Vec::new(),
        }
    }

    fn run(
        host: &HookHost,
        hook: &str,
        arguments: &[Term],
    ) -> (HookResult<BuiltinResult>, Option<Provided>) {
        let mut provided = None;
        let result =
            evaluate(host, hook, arguments, &mut provided).expect("the toy table serves the name");
        (result, provided)
    }

    fn result(host: &HookHost, hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
        run(host, hook, arguments).0
    }

    /// The message of a hook failure of the toy provider, which must be the result: a failure,
    /// never a `\bottom` or an unsupported hook, naming the hook as called and the provider.
    fn failure_detail(result: HookResult<BuiltinResult>) -> String {
        match result {
            Err(Unwind::Fail(failure)) => match *failure {
                BuiltinError::HookFailed {
                    hook,
                    provider,
                    message,
                } => {
                    assert!(hook.starts_with("TOY."), "{hook}");
                    assert_eq!(provider, "toy");
                    message
                }
                other => panic!("expected a hook failure, got {other:?}"),
            },
            other => panic!("expected a hook failure, got {other:?}"),
        }
    }

    fn toy_exhausted(resource: Exhausted) -> StopCause {
        StopCause::HookExhausted {
            provider: "toy".into(),
            resource,
        }
    }

    fn stop_cause(result: HookResult<BuiltinResult>) -> StopCause {
        match result {
            Err(Unwind::Stop(stop)) => stop.into_cause(),
            other => panic!("expected a stop, got {other:?}"),
        }
    }

    fn g1_symbol(name: &str) -> Arc<Symbol> {
        Arc::new(Symbol::constructor(
            name,
            vec![Sort::simple("SortInt"), Sort::simple("SortInt")],
            Sort::simple("SortG1Point"),
        ))
    }

    fn other_constructor() -> Arc<Symbol> {
        Arc::new(Symbol::constructor(
            "Lblpair",
            vec![Sort::simple("SortInt"), Sort::simple("SortInt")],
            Sort::simple("SortPair"),
        ))
    }

    fn function_symbol() -> Arc<Symbol> {
        let mut symbol = Symbol::constructor("Lblf", Vec::new(), Sort::simple("SortG1Point"));
        symbol
            .attributes
            .set_symbol_type(SymbolType::Function(FunctionType::Partial));
        Arc::new(symbol)
    }

    fn application(symbol: &Arc<Symbol>, arguments: Vec<Term>) -> Term {
        Term::application(Arc::clone(symbol), Vec::<Sort>::new(), arguments)
    }

    fn point(symbol: &Arc<Symbol>, x: i64, y: i64) -> Term {
        application(symbol, vec![Term::int(x), Term::int(y)])
    }

    fn variable(name: &str, sort: &str) -> Term {
        Term::variable(Variable::new(name, Sort::simple(sort)))
    }

    fn list_definition() -> Arc<ListDefinition> {
        Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "Lbl'Stop'List".into(),
                element: "LblListItem".into(),
                concat: "Lbl'Unds'List'Unds'".into(),
            },
            element_sort: Sort::simple("SortKItem"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        })
    }

    fn item(term: Term) -> Term {
        let sort = term.sort();
        Term::injection(sort, Sort::simple("SortKItem"), term)
    }

    fn constructed(x: i64, y: i64) -> Reading {
        Reading::Value(Value::Constructed {
            requirement: RequirementIndex(0),
            fields: vec![int(x), int(y)],
        })
    }

    #[test]
    fn the_default_table_serves_krypto_and_the_host_namespaces_are_reserved() {
        // The backend's tests build it with the feature `krypto` (its dev-dependency on itself).
        let mut namespaces: Vec<&str> = default_table_namespaces().collect();
        namespaces.sort_unstable();
        assert_eq!(namespaces, ["HASH", "KRYPTO", "SECP256K1"]);
        assert!(default_table().names().eq(default_table_names()));
        assert!(context_free().table().names().eq(default_table_names()));
        for namespace in HOST_NAMESPACES {
            assert!(is_host_hook(&format!("{namespace}.op")), "{namespace}");
            let intruder = FnProvider::new(
                "intruder",
                [namespace],
                [FnEntry::new(
                    Entry::new(format!("{namespace}.op"), vec![], INT),
                    stated,
                )],
            )
            .expect("a valid manifest");
            assert!(matches!(
                new_table().register(Arc::new(intruder)),
                Err(TableError::ReservedNamespace { .. })
            ));
        }
        for hook in [
            "KRYPTO.sha256",
            "HASH.keccak256",
            "SECP256K1.ecdsaRecover",
            "TOY.op",
        ] {
            assert!(!is_host_hook(hook), "{hook}");
        }
    }

    #[test]
    fn the_table_leaves_to_the_dispatch_what_it_does_not_serve() {
        let mut provided = None;
        // An empty table serves nothing.
        let empty = HookHost::unresolved(new_table());
        assert!(evaluate(&empty, "KRYPTO.sha256", &[], &mut provided).is_none());
        // A name outside every namespace the table serves.
        assert!(evaluate(&host(&[]), "OTHER.op", &[], &mut provided).is_none());
        // A table built without the reservation is still never consulted for a host namespace.
        let mut unreserved = HookTable::new();
        unreserved
            .register(Arc::new(
                FnProvider::new(
                    "intruder",
                    ["INT"],
                    [FnEntry::new(
                        Entry::new("INT.add", vec![INT, INT], INT),
                        stated,
                    )],
                )
                .expect("a valid manifest"),
            ))
            .expect("an unreserved table accepts it");
        let unreserved = HookHost::unresolved(unreserved);
        assert!(
            evaluate(
                &unreserved,
                "INT.add",
                &[Term::int(1), Term::int(2)],
                &mut provided
            )
            .is_none()
        );
        assert_eq!(provided, None);
    }

    #[test]
    fn a_name_of_a_served_namespace_that_no_entry_gives_is_unimplemented() {
        assert_eq!(
            result(&host(&[]), "TOY.missing", &[]),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented
            ))
        );
    }

    #[test]
    fn an_arity_error_names_the_hook_as_called() {
        for hook in ["TOY.successor", "ALIAS.successor"] {
            assert_eq!(
                result(&host(&[]), hook, &[]),
                Err(Unwind::Fail(Box::new(BuiltinError::WrongArity {
                    hook: hook.into(),
                    expected: 1,
                    actual: 0,
                })))
            );
        }
    }

    #[test]
    fn a_value_outcome_is_its_term_and_an_opaque_argument_leaves_the_call() {
        let host = host(&[]);
        for hook in ["TOY.successor", "ALIAS.successor"] {
            assert_eq!(
                run(&host, hook, &[Term::int(41)]),
                (Ok(BuiltinResult::Value(Term::int(42))), Some(determined()))
            );
        }
        for opaque in [
            variable("N", "SortInt"),
            Term::string("41"),
            item(Term::int(41)),
        ] {
            assert_eq!(
                result(&host, "TOY.successor", std::slice::from_ref(&opaque)),
                Ok(BuiltinResult::NotApplicable),
                "{opaque:?}"
            );
        }
    }

    #[test]
    fn a_stated_bottom_is_the_backends_stated_bottom() {
        assert_eq!(
            run(&host(&[]), "TOY.stated", &[]),
            (
                Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
                Some(determined())
            )
        );
    }

    #[test]
    fn an_undescribed_bottom_carries_its_class_and_alternatives() {
        let argument = variable("N", "SortInt");
        assert_eq!(
            run(
                &host(&[]),
                "TOY.undescribed",
                std::slice::from_ref(&argument)
            ),
            (
                Ok(BuiltinResult::Bottom(Undefinedness::Undescribed)),
                Some(Provided {
                    class: Some(ChosenClass::OutsideDomain),
                    undescribed: vec![argument, Term::int(7)],
                })
            )
        );
    }

    #[test]
    fn a_chosen_value_without_a_seed_is_the_providers_pick_with_its_class() {
        assert_eq!(
            run(&host(&[]), "TOY.chosen", &[]),
            (
                Ok(BuiltinResult::Value(Term::string(""))),
                Some(Provided {
                    class: Some(ChosenClass::OutsideDomain),
                    undescribed: Vec::new(),
                })
            )
        );
    }

    #[test]
    fn the_seed_picks_among_the_chosen_value_and_its_alternatives() {
        for seed in 0..16 {
            assert_eq!(chosen_pick(seed, 0), 0);
            assert_eq!(
                chosen_pick(seed, 1),
                usize::from(choice_sampling::bit(seed))
            );
            assert!(chosen_pick(seed, 3) <= 3);
            assert_eq!(undescribed_alternative(seed, &[]), None);
            assert_eq!(
                undescribed_alternative(seed, &[Term::int(1)]),
                Some(&Term::int(1))
            );
        }
    }

    #[test]
    fn an_outcome_the_entry_does_not_admit_is_a_hook_failure() {
        let host = host(&[]);
        let detail = failure_detail(result(&host, "TOY.undeclared", &[]));
        assert!(detail.contains("does not declare"), "{detail}");
        let detail = failure_detail(result(&host, "TOY.anotherKind", &[]));
        assert!(detail.contains("result kind"), "{detail}");
        // A constructed result where the definition identifies no constructor of its shape.
        for host in [HookHost::unresolved(table()), host] {
            let detail = failure_detail(result(&host, "TOY.origin", &[]));
            assert!(detail.contains("identifies no constructor"), "{detail}");
        }
    }

    #[test]
    fn a_failed_or_panicking_provider_is_a_hook_failure_never_a_bottom() {
        let host = host(&[]);
        let detail = failure_detail(result(&host, "TOY.failed", &[]));
        // The provider is checked by `failure_detail`; the message is the provider's own.
        assert!(detail.contains("a broken invariant"), "{detail}");
        let detail = failure_detail(result(&host, "TOY.panics", &[]));
        assert!(detail.contains("a panicking invariant"), "{detail}");
    }

    #[test]
    fn the_provider_polls_the_runs_stop() {
        let host = host(&[]);
        assert_eq!(
            result(&host, "TOY.polls", &[]),
            Ok(BuiltinResult::Value(Term::bool(true)))
        );
        let token = CancellationToken::new();
        token.cancel();
        for hook in ["TOY.polls", "TOY.ignores"] {
            assert_eq!(
                stop_cause(token.scope(|| result(&host, hook, &[]))),
                StopCause::Cancelled,
                "{hook}"
            );
        }
    }

    #[test]
    fn an_exhausted_runtime_is_a_stop_with_its_provider_and_resource() {
        let host = host(&[]);
        let cause = stop_cause(result(&host, "TOY.exhausts", &[]));
        assert_eq!(cause, toy_exhausted(Exhausted::Fuel));
        assert_eq!(cause.scope(), crate::stop::StopScope::Step);
        assert_eq!(
            cause.to_string(),
            "hook module exhausted: the runtime of toy exhausted its fuel"
        );
        // The first exhaustion is the stop, whatever the provider reports or returns after it.
        assert_eq!(
            stop_cause(result(&host, "TOY.exhaustsAndCarriesOn", &[])),
            toy_exhausted(Exhausted::Stack)
        );
        // A stop the run raised first is the one returned; an exhaustion after it mints none.
        let token = CancellationToken::new();
        token.cancel();
        let mut poll = HostPoll::new("toy");
        token.scope(|| assert!(poll.check().is_err()));
        let _ignored = poll.exhausted(Exhausted::Memory);
        let kept = poll.stop.take().expect("the poll keeps the run's stop");
        assert_eq!(kept.into_cause(), StopCause::Cancelled);
        let mut poll = HostPoll::new("toy");
        let _stopped = poll.exhausted(Exhausted::Memory);
        assert!(poll.check().is_err());
        let _again = poll.exhausted(Exhausted::Time);
        let kept = poll.stop.take().expect("the poll keeps the exhaustion");
        assert_eq!(kept.into_cause(), toy_exhausted(Exhausted::Memory));
        for (resource, words) in [
            (Exhausted::Memory, "memory cap"),
            (Exhausted::Time, "time limit"),
            (Exhausted::Stack, "engine's call stack"),
        ] {
            assert!(
                toy_exhausted(resource).to_string().ends_with(words),
                "{resource:?}"
            );
        }
    }

    #[test]
    fn an_unraised_stop_a_list_value_and_a_missing_argument_are_hook_failures() {
        let host = host(&[]);
        let detail = failure_detail(result(&host, "TOY.unraised", &[]));
        assert!(detail.contains("no poll raised"), "{detail}");
        let detail = failure_detail(result(&host, "TOY.list", &[]));
        assert!(detail.contains("List value"), "{detail}");
        let detail = failure_detail(result(&host, "TOY.namesNoArgument", &[Term::int(0)]));
        assert!(detail.contains("argument 3"), "{detail}");
    }

    /// Through the composition, on a loaded definition: a hook failure is the simplification's
    /// failure, on ground and on symbolic arguments alike (an unsupported hook would leave a
    /// symbolic application unevaluated), and an exhausted runtime is the simplification's stop.
    #[test]
    fn a_hook_failure_fails_a_simplification_and_an_exhaustion_stops_it() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol Lblfailed{}() : SortBool{} [function{}(), hook{}("TOY.failed")]
                hooked-symbol Lblexhausts{}() : SortBool{} [function{}(), hook{}("TOY.exhausts")]
                hooked-symbol LblnamesNoArgument{}(SortInt{}) : SortInt{}
                    [function{}(), hook{}("TOY.namesNoArgument")]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        let simplified = |source: &str| {
            let pattern =
                k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses");
            let term = definition
                .internalize_term(&pattern, &[])
                .expect("the term internalizes");
            crate::simplify::simplify(&definition, &term, Default::default())
        };
        for source in [
            "Lblfailed{}()",
            r#"LblnamesNoArgument{}(\dv{SortInt{}}("0"))"#,
            "LblnamesNoArgument{}(X:SortInt{})",
        ] {
            match simplified(source) {
                Ok(Err(crate::simplify::SimplificationError::Builtin(
                    BuiltinError::HookFailed { provider, .. },
                ))) => assert_eq!(provider, "toy"),
                other => panic!("{source}: expected a hook failure, got {other:?}"),
            }
        }
        match simplified("Lblexhausts{}()") {
            Err(stop) => assert_eq!(stop.into_cause(), toy_exhausted(Exhausted::Fuel)),
            Ok(other) => panic!("expected a stop, got {other:?}"),
        }
    }

    /// A step whose successor writes the constructor `done` around an application whose hook
    /// exhausts its fuel: the normalization that would settle the successor for t400's count
    /// (`step::successor_introduced_count`) meets a limit of its own work, not an answer, so the
    /// step is taken without the count, and the successor's own normalization meets the
    /// exhaustion at depth 1 and stops there, in both reading modes. The step's state is not
    /// the stopped one, and no reading of `constructor-term-value-count` is recorded, the count
    /// not being asked.
    #[test]
    fn a_hook_exhaustion_in_the_successor_count_stops_the_successor_not_the_step() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol st{}() : SortS{} [constructor{}()]
                symbol done{}(SortBool{}) : SortS{} [constructor{}()]
                hooked-symbol Lblexhausts{}() : SortBool{}
                    [function{}(), total{}(), hook{}("TOY.exhausts")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(st{}(), \top{SortS{}}()),
                    \and{SortS{}}(done{}(Lblexhausts{}()), \top{SortS{}}())
                ) []
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        let term = |source: &str| {
            let pattern =
                k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses");
            definition
                .internalize_term(&pattern, &[])
                .expect("the term internalizes")
        };
        for mode in [
            crate::open_point::ReadingMode::Default,
            crate::open_point::ReadingMode::Strict,
        ] {
            let result = crate::rewrite::execute(
                &definition,
                crate::rewrite::Pattern {
                    term: term("st{}()"),
                    constraints: Vec::new(),
                },
                crate::rewrite::ExecutionOptions {
                    reading_mode: mode,
                    ..crate::rewrite::ExecutionOptions::default()
                },
            );
            let [leaf] = result.leaves.as_slice() else {
                panic!("{mode:?}: one leaf, got {:#?}", result.leaves);
            };
            assert_eq!(
                leaf.halt_reason,
                crate::rewrite::HaltReason::Stopped(toy_exhausted(Exhausted::Fuel)),
                "{mode:?}"
            );
            assert_eq!(leaf.depth, 1, "{mode:?}");
            assert_eq!(
                leaf.pattern.term,
                term("done{}(Lblexhausts{}())"),
                "{mode:?}"
            );
            assert!(
                leaf.readings()
                    .iter()
                    .all(|reading| reading.parameter != "constructor-term-value-count"),
                "{mode:?}: {:?}",
                leaf.readings()
            );
        }
    }

    /// The record of provided hooks (`crate::provided_hooks`) through the composition, on a
    /// loaded definition: each exit of an application the table serves is recorded by its entry's
    /// name (an alias's too), a value, a stated `\bottom`, a failure and a stop included; an
    /// application left as written, and an open outcome the composition withholds in a proof with
    /// the definedness its declaration gives (`defined` equal to `total`), are not; an execution,
    /// which takes the open outcome, records it. A name no table serves is never recorded.
    #[test]
    fn the_composition_records_every_served_exit_but_an_unevaluated_one() {
        use crate::{
            evaluation::{EvaluationMode, with_evaluation},
            provided_hooks::{ProvidedHooks, Scope},
        };
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-symbol Lblsucc{}(SortInt{}) : SortInt{}
                    [function{}(), hook{}("ALIAS.successor")]
                hooked-symbol Lblstated{}() : SortInt{} [function{}(), hook{}("TOY.stated")]
                hooked-symbol Lblfailed{}() : SortBool{} [function{}(), hook{}("TOY.failed")]
                hooked-symbol Lblexhausts{}() : SortBool{} [function{}(), hook{}("TOY.exhausts")]
                hooked-symbol Lblundescribed{}(SortInt{}) : SortInt{}
                    [function{}(), hook{}("TOY.undescribed")]
                hooked-symbol LbltotalUndescribed{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("TOY.undescribed")]
                hooked-symbol Lblchosen{}() : SortString{} [function{}(), hook{}("TOY.chosen")]
                hooked-symbol Lblplus{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add")]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        let term = |source: &str| {
            let pattern =
                k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses");
            definition
                .internalize_term(&pattern, &[])
                .expect("the term internalizes")
        };
        let recorded = |source: &str, mode: EvaluationMode| {
            let term = term(source);
            with_evaluation(mode, || {
                let scope = Scope::open();
                // A stop is published, as its drop check requires.
                if let Err(stop) = crate::builtin::evaluate_in_definition(&term, &definition) {
                    let _cause = stop.into_cause();
                }
                scope.evaluated()
            })
        };
        let one = r#"\dv{SortInt{}}("1")"#;
        let names = |names: &[&str]| -> ProvidedHooks {
            names.iter().map(|name| (*name).to_owned()).collect()
        };
        for (source, expected) in [
            (format!("Lblsucc{{}}({one})"), names(&["TOY.successor"])),
            ("Lblstated{}()".to_owned(), names(&["TOY.stated"])),
            ("Lblfailed{}()".to_owned(), names(&["TOY.failed"])),
            ("Lblexhausts{}()".to_owned(), names(&["TOY.exhausts"])),
            ("Lblsucc{}(X:SortInt{})".to_owned(), names(&[])),
            (format!("Lblundescribed{{}}({one})"), names(&[])),
            (format!("LbltotalUndescribed{{}}({one})"), names(&[])),
            ("Lblchosen{}()".to_owned(), names(&[])),
            (format!("Lblplus{{}}({one}, {one})"), names(&[])),
        ] {
            assert_eq!(
                recorded(&source, EvaluationMode::Proof),
                expected,
                "{source}"
            );
        }
        for (source, expected) in [
            (
                format!("Lblundescribed{{}}({one})"),
                names(&["TOY.undescribed"]),
            ),
            (format!("LbltotalUndescribed{{}}({one})"), names(&[])),
            ("Lblchosen{}()".to_owned(), names(&["TOY.chosen"])),
        ] {
            assert_eq!(
                recorded(&source, EvaluationMode::Execution),
                expected,
                "{source}"
            );
        }
    }

    /// `TOY.undescribed` answers an undescribed `\bottom` whatever it reads, an opaque argument
    /// included. At a symbol declared `total` the composition leaves that application
    /// unevaluated on every route (`builtin::evaluate_composed`): over a ground argument it is
    /// defined, and over a residual one, an application of a partial function nothing
    /// evaluates, its definedness is unknown, since application is pointwise and the argument
    /// may denote nothing, which the declaration does not decide. Either way the result is what
    /// the declaration states at those arguments, so the provided hook is not recorded
    /// (`provided_hooks::records`). Only the argument differs between the case and its contrast.
    /// Moved: over the residual argument it was `defined: true`.
    #[test]
    fn a_total_undescribed_outcome_over_a_residual_argument_leaves_its_definedness_unknown() {
        use crate::{
            evaluation::{EvaluationMode, with_evaluation},
            provided_hooks::{ProvidedHooks, Scope},
        };
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol LbltotalUndescribed{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("TOY.undescribed")]
                symbol Lblpartial{}(SortInt{}) : SortInt{} [function{}()]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        let term = |source: &str| {
            let pattern =
                k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses");
            definition
                .internalize_term(&pattern, &[])
                .expect("the term internalizes")
        };
        let one = r#"\dv{SortInt{}}("1")"#;
        let residual = format!("Lblpartial{{}}({one})");
        assert!(!term(&residual).attributes().ceil_free());
        for (argument, defined) in [(one.to_owned(), true), (residual, false)] {
            let application = term(&format!("LbltotalUndescribed{{}}({argument})"));
            for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
                let (result, recorded) = with_evaluation(mode, || {
                    let scope = Scope::open();
                    let result = crate::builtin::evaluate_in_definition(&application, &definition)
                        .expect("evaluation should not stop")
                        .expect("evaluation should not fail");
                    (result, scope.evaluated())
                });
                assert!(
                    matches!(
                        &result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            defined: left,
                            detail,
                            point: None,
                            ..
                        }) if *left == defined && detail.contains("declared total")
                    ),
                    "{argument}, {mode:?}: {result:?}"
                );
                assert_eq!(recorded, ProvidedHooks::new(), "{argument}, {mode:?}");
            }
        }
    }

    #[test]
    fn requirements_resolve_by_shape_not_by_name() {
        let point = g1_symbol("Lblanything");
        let identified = host(&[Arc::clone(&point), other_constructor(), function_symbol()]);
        assert_eq!(
            identified.resolution(&g1()),
            &Resolution::Identified(Arc::clone(&point))
        );
        assert_eq!(
            host(&[other_constructor()]).resolution(&g1()),
            &Resolution::Undeclared
        );
        assert_eq!(
            host(&[g1_symbol("Lbla"), g1_symbol("Lblb")]).resolution(&g1()),
            &Resolution::Unidentified
        );
        assert_eq!(
            HookHost::unresolved(table()).resolution(&g1()),
            &Resolution::Unidentified
        );
        // The field sorts are part of the shape.
        let mixed = Arc::new(Symbol::constructor(
            "Lblmixed",
            vec![Sort::simple("SortInt"), Sort::simple("SortBool")],
            Sort::simple("SortG1Point"),
        ));
        assert!(!has_shape(&g1(), &mixed));
        assert!(!has_shape(&g1(), &function_symbol()));
        assert!(has_shape(&g1(), &point));
    }

    #[test]
    fn a_constructor_argument_reads_as_value_mismatch_or_opaque() {
        let point_symbol = g1_symbol("Lblg1Point");
        let other = other_constructor();
        let read = |host: &HookHost, term: &Term| host.read(&POINT, &[g1()], term);

        let identified = host(&[Arc::clone(&point_symbol), Arc::clone(&other)]);
        assert_eq!(
            read(&identified, &point(&point_symbol, 1, 2)),
            constructed(1, 2)
        );
        assert_eq!(
            read(&identified, &item(point(&point_symbol, 1, 2))),
            constructed(1, 2)
        );
        assert_eq!(
            read(
                &identified,
                &application(&point_symbol, vec![Term::int(1), variable("Y", "SortInt")])
            ),
            Reading::Opaque
        );
        let opaque = [
            variable("P", "SortG1Point"),
            Term::and(variable("P", "SortG1Point"), point(&point_symbol, 1, 2)),
            application(&function_symbol(), Vec::new()),
        ];
        for term in &opaque {
            assert_eq!(read(&identified, term), Reading::Opaque, "{term:?}");
        }
        let mismatching = [
            point(&other, 1, 2),
            Term::int(3),
            Term::list(list_definition(), Vec::new(), None),
        ];
        for term in &mismatching {
            assert_eq!(read(&identified, term), Reading::Mismatch, "{term:?}");
        }

        // Undeclared: no term is written with the required constructor.
        let undeclared = host(&[Arc::clone(&other)]);
        assert_eq!(
            read(&undeclared, &point(&point_symbol, 1, 2)),
            Reading::Mismatch
        );

        // Unidentified, by several constructors or by no definition: a shaped application may
        // be the required one; another constructor's is not.
        let second = g1_symbol("Lblsecond");
        for unidentified in [
            host(&[Arc::clone(&point_symbol), Arc::clone(&second)]),
            HookHost::unresolved(table()),
        ] {
            assert_eq!(
                read(&unidentified, &point(&point_symbol, 1, 2)),
                Reading::Opaque
            );
            assert_eq!(read(&unidentified, &point(&second, 1, 2)), Reading::Opaque);
            assert_eq!(read(&unidentified, &point(&other, 1, 2)), Reading::Mismatch);
            for term in &opaque {
                assert_eq!(read(&unidentified, term), Reading::Opaque, "{term:?}");
            }
        }
    }

    #[test]
    fn a_mismatch_takes_the_declared_outcome_before_an_opaque_reading() {
        let point_symbol = g1_symbol("Lblg1Point");
        let other = other_constructor();
        let host = host(&[Arc::clone(&point_symbol), Arc::clone(&other)]);
        // A point is read and the result built with the identified constructor.
        assert_eq!(
            run(&host, "TOY.point", &[point(&point_symbol, 1, 2)]),
            (
                Ok(BuiltinResult::Value(point(&point_symbol, 1, 2))),
                Some(determined())
            )
        );
        // A non-point: the declared undescribed `\bottom`, its alternative the argument as
        // received, without the provider (which would give `NotApplicable`).
        let non_point = point(&other, 1, 2);
        assert_eq!(
            run(&host, "TOY.point", std::slice::from_ref(&non_point)),
            (
                Ok(BuiltinResult::Bottom(Undefinedness::Undescribed)),
                Some(Provided {
                    class: Some(ChosenClass::OutsideDomain),
                    undescribed: vec![non_point],
                })
            )
        );
        // An opaque point is the provider's: here no outcome.
        assert_eq!(
            result(&host, "TOY.point", &[variable("P", "SortG1Point")]),
            Ok(BuiltinResult::NotApplicable)
        );
        // Context-free, every point is opaque.
        assert_eq!(
            result(
                &HookHost::unresolved(table()),
                "TOY.point",
                &[point(&point_symbol, 1, 2)]
            ),
            Ok(BuiltinResult::NotApplicable)
        );
    }

    #[test]
    fn a_list_argument_reads_element_wise() {
        let host = host(&[]);
        let list_kind = Kind::List(Box::new(INT));
        let complete = Term::list(
            list_definition(),
            vec![item(Term::int(1)), item(Term::int(2))],
            None,
        );
        assert_eq!(
            host.read(&list_kind, &[], &complete),
            Reading::List(ListReading {
                elements: vec![Reading::Value(int(1)), Reading::Value(int(2))],
                complete: true,
            })
        );
        let incomplete = Term::list(
            list_definition(),
            vec![item(Term::int(1))],
            Some((
                variable("REST", "SortList"),
                vec![item(variable("N", "SortInt"))],
            )),
        );
        assert_eq!(
            host.read(&list_kind, &[], &incomplete),
            Reading::List(ListReading {
                elements: vec![Reading::Value(int(1)), Reading::Opaque],
                complete: false,
            })
        );
        assert_eq!(
            host.read(&list_kind, &[], &variable("L", "SortList")),
            Reading::Opaque
        );
        assert_eq!(
            result(&host, "TOY.sum", &[complete]),
            Ok(BuiltinResult::Value(Term::int(3)))
        );
        assert_eq!(
            result(&host, "TOY.sum", &[incomplete]),
            Ok(BuiltinResult::NotApplicable)
        );
        // A list of points reads each element at the requirement.
        let point_symbol = g1_symbol("Lblg1Point");
        let host = HookHost::resolve(table(), [Arc::clone(&point_symbol)].iter());
        let points = Term::list(
            list_definition(),
            vec![item(point(&point_symbol, 1, 2)), Term::int(3)],
            None,
        );
        assert_eq!(
            host.read(&Kind::List(Box::new(POINT)), &[g1()], &points),
            Reading::List(ListReading {
                elements: vec![constructed(1, 2), Reading::Mismatch],
                complete: true,
            })
        );
    }

    #[test]
    fn a_builtin_argument_reads_as_written() {
        let host = host(&[]);
        let cases = [
            (BOOL, Term::bool(true), Reading::Value(Value::Bool(true))),
            (
                Kind::Sort(BuiltinSort::Bytes),
                Term::bytes(b"ab".as_slice()),
                Reading::Value(Value::Bytes(b"ab".to_vec())),
            ),
            (
                STRING,
                Term::string("ab"),
                Reading::Value(Value::String("ab".into())),
            ),
            (INT, Term::int(-5), Reading::Value(int(-5))),
            (STRING, Term::bytes(b"ab".as_slice()), Reading::Opaque),
            (
                Kind::Sort(BuiltinSort::Bytes),
                Term::string("ab"),
                Reading::Opaque,
            ),
            (BOOL, item(Term::bool(true)), Reading::Opaque),
        ];
        for (kind, term, reading) in cases {
            assert_eq!(host.read(&kind, &[], &term), reading, "{kind:?} {term:?}");
        }
    }

    /// A sort's elements are its hook's, whatever its name (kk:t405-hook-attribute D): under
    /// the definition's sorts, as a hook evaluation reads them, a String parameter reads a
    /// domain value of `SortS` and of `SortS2`, two sorts hooked `STRING.String`, and a Bytes
    /// parameter one of `SortY` and `SortY2`, two sorts hooked `BYTES.Bytes`, each code point
    /// the octet of its value (`\xe9` is the one octet 0xe9, though its payload there is two
    /// bytes of UTF-8), as at `SortBytes`. A token sort's text is no String, and a String no
    /// byte string. Outside the definition's sorts only the builtin's name is read.
    #[test]
    fn a_string_or_bytes_argument_reads_at_every_sort_hooked_with_its_domain() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortT{} [hasDomainValues{}()]
                hooked-sort SortS{} [hook{}("STRING.String")]
                hooked-sort SortS2{} [hook{}("STRING.String")]
                hooked-sort SortY{} [hook{}("BYTES.Bytes")]
                hooked-sort SortY2{} [hook{}("BYTES.Bytes")]
                hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        let term = |source: &str| {
            let pattern =
                k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses");
            definition
                .internalize_term(&pattern, &[])
                .expect("the term internalizes")
        };
        let host = definition.hook_host();
        let bytes = Kind::Sort(BuiltinSort::Bytes);
        let octets = Reading::Value(Value::Bytes(vec![0xe9, b'a']));
        let text = Reading::Value(Value::String("ab".into()));
        let cases = [
            (STRING, r#"\dv{SortS{}}("ab")"#, text.clone()),
            (STRING, r#"\dv{SortS2{}}("ab")"#, text.clone()),
            (STRING, r#"\dv{SortT{}}("ab")"#, Reading::Opaque),
            (STRING, r#"\dv{SortY{}}("ab")"#, Reading::Opaque),
            (bytes.clone(), r#"\dv{SortY{}}("\xe9a")"#, octets.clone()),
            (bytes.clone(), r#"\dv{SortY2{}}("\xe9a")"#, octets.clone()),
            (
                bytes.clone(),
                r#"\dv{SortBytes{}}("\xe9a")"#,
                octets.clone(),
            ),
            (bytes.clone(), r#"\dv{SortS{}}("ab")"#, Reading::Opaque),
        ];
        {
            let _sorts = crate::builtin::HookSorts::enter(Some(definition.sort_table()));
            for (kind, source, reading) in &cases {
                assert_eq!(host.read(kind, &[], &term(source)), *reading, "{source}");
            }
        }
        assert_eq!(
            host.read(&STRING, &[], &term(r#"\dv{SortS{}}("ab")"#)),
            Reading::Opaque
        );
        assert_eq!(
            host.read(&bytes, &[], &term(r#"\dv{SortBytes{}}("\xe9a")"#)),
            octets
        );
    }

    #[test]
    fn a_definition_loaded_with_a_table_resolves_it_and_names_what_it_serves() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortG1Point{} []
                symbol Lblg1Point{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}(), functional{}()]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition = BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads");
        assert!(matches!(
            definition.hook_host().resolution(&g1()),
            Resolution::Identified(symbol) if symbol.name.as_ref() == "Lblg1Point"
        ));
        assert!(
            definition
                .served_hook_names()
                .eq(table().names().collect::<Vec<_>>())
        );
        assert!(
            definition
                .served_hook_names()
                .any(|name| name == "ALIAS.successor")
        );
        let default = BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture loads");
        assert!(default.hook_table().names().eq(default_table_names()));
        assert!(default.served_hook_names().eq(default_table_names()));
    }

    /// A function symbol `name` from `Int` to `Int` hooked to `hook`, declared `injective` when
    /// `injective` holds.
    fn hooked_function(name: &str, hook: &str, injective: bool) -> Arc<Symbol> {
        let mut symbol =
            Symbol::constructor(name, vec![Sort::simple("SortInt")], Sort::simple("SortInt"));
        symbol.attributes = SymbolAttributes::constructor()
            .with_declared_function(true)
            .with_injective(injective);
        symbol
            .attributes
            .set_symbol_type(SymbolType::Function(FunctionType::Partial));
        symbol.attributes.hook = Some(Name::from(hook));
        Arc::new(symbol)
    }

    /// The message of a binding refusal, which must be the result.
    fn refusal(bound: Result<HookHost, DefinitionError>) -> String {
        match bound {
            Err(DefinitionError::MalformedAttribute(message)) => message,
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    /// `injective` on a served symbol states no law the backend reads (krust reads nothing from
    /// it at a function without `anywhere`, which kk:t493 does not reach), so binding accepts
    /// it, served or not, aliased or not.
    #[test]
    fn binding_accepts_injective_on_a_served_symbol() {
        let overloads = OverloadGraph::default();
        for symbol in [
            hooked_function("Lblsucc", "TOY.successor", true),
            hooked_function("Lblalias", "ALIAS.successor", true),
            hooked_function("Lblsucc", "TOY.successor", false),
            hooked_function("Lblother", "OTHER.successor", true),
            hooked_function("Lbladd", "INT.add", true),
        ] {
            let name = symbol.name.clone();
            assert!(
                HookHost::bind(table(), [symbol.clone()].iter(), &overloads).is_ok(),
                "{name}"
            );
            assert!(
                HookHost::bind(new_table(), [symbol].iter(), &overloads).is_ok(),
                "{name}"
            );
        }
    }

    #[test]
    fn binding_refuses_an_overload_of_a_served_symbol() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortGas{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                hooked-symbol Lblsucc{}(SortInt{}) : SortInt{}
                    [function{}(), hook{}("TOY.successor")]
                symbol LblgasSucc{}(SortGas{}) : SortGas{} [function{}()]
                axiom{R} \exists{R}(Val:SortGas{},
                    \equals{SortGas{}, R}(Val:SortGas{},
                        inj{SortInt{}, SortGas{}}(From:SortInt{})))
                    [subsort{SortInt{}, SortGas{}}()]
                axiom{}
                    \equals{SortGas{}, SortGas{}}(
                        LblgasSucc{}(inj{SortInt{}, SortGas{}}(K:SortInt{})),
                        inj{SortInt{}, SortGas{}}(Lblsucc{}(K:SortInt{}))
                    )
                    [symbol-overload{}(LblgasSucc{}(), Lblsucc{}())]
            endmodule []"#,
        )
        .expect("the fixture parses");
        // Loaded with a table that serves nothing, which binds whatever the definition declares.
        let definition =
            BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", new_table())
                .expect("the fixture loads with an empty table");
        let overloads = definition.overloads();
        assert!(overloads.is_overloaded(&Name::from("Lblsucc")));
        let symbols = definition.symbols().values();
        let message = refusal(HookHost::bind(table(), symbols.clone(), overloads));
        for part in ["Lblsucc", "TOY.successor", "toy", "`overload`"] {
            assert!(message.contains(part), "{part}: {message}");
        }
        // The greater is overloaded too but not served.
        assert!(!message.contains("LblgasSucc"), "{message}");
        assert!(HookHost::bind(new_table(), symbols, overloads).is_ok());
        // The load binds the same way: under the serving table the definition is refused.
        match BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table()) {
            Err(DefinitionError::MalformedAttribute(message)) => {
                for part in ["Lblsucc", "TOY.successor", "`overload`"] {
                    assert!(message.contains(part), "{part}: {message}");
                }
            }
            Err(other) => panic!("expected the load to refuse the overload, got {other:?}"),
            Ok(_) => panic!("expected the load to refuse the overload"),
        }
    }

    #[test]
    fn a_definition_without_law_attributes_on_served_symbols_binds() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol Lblsucc{}(SortInt{}) : SortInt{}
                    [function{}(), hook{}("TOY.successor")]
                sort SortK{} []
                symbol Lblc{}(SortInt{}) : SortK{} [constructor{}(), functional{}(), injective{}()]
            endmodule []"#,
        )
        .expect("the fixture parses");
        let definition =
            BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", new_table())
                .expect("the fixture loads with an empty table");
        let host = HookHost::bind(
            table(),
            definition.symbols().values(),
            definition.overloads(),
        )
        .expect("no served symbol states a law");
        assert!(host.table().names().eq(table().names().collect::<Vec<_>>()));
    }
}
