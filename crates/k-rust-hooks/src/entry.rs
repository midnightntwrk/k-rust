//! Entries: what a provider declares about each hook it serves.

use std::collections::BTreeSet;
use std::fmt;

use crate::outcome::{Alternative, ChosenClass, Outcome, Undefinedness};
use crate::value::{BuiltinSort, Kind, RequirementIndex, Value};

/// A constructor shape an entry reads or builds, such as `G1Point ::= "(" Int "," Int ")"`.
///
/// The host resolves it against each definition when the definition is loaded: the free
/// constructor with no sort parameters whose result sort is the sort named [`sort`](Self::sort)
/// and whose argument sorts are the builtin sorts [`fields`](Self::fields), in order. A
/// definition may declare exactly one such constructor (*identified*), none (*undeclared*) or
/// several (*unidentified*); an evaluation without a definition has every requirement
/// unidentified. The constructor's Kore name plays no part, since it depends on how the
/// definition was compiled (a `symbol` attribute or a generated label). The resolution decides
/// the readings ([`Reading`](crate::Reading)), and a result [`Value::Constructed`] is built with
/// the identified constructor.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ConstructorRequirement {
    /// The result sort's name as K declares it (`G1Point`; Kore `SortG1Point`).
    pub sort: String,
    /// The constructor's argument sorts, in order.
    pub fields: Vec<BuiltinSort>,
}

impl ConstructorRequirement {
    /// The requirement of a constructor of `sort` with `fields`.
    pub fn new(sort: impl Into<String>, fields: impl IntoIterator<Item = BuiltinSort>) -> Self {
        Self {
            sort: sort.into(),
            fields: fields.into_iter().collect(),
        }
    }
}

/// Whether an entry's description gives it a value on every argument of its signature.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Definedness {
    /// The description gives every argument of the entry's parameter kinds a value, so the
    /// application is defined wherever its arguments are, symbolic ones included, although its
    /// symbol is not declared `total`.
    ///
    /// The host reads this of an application only when the applied symbol's declaration agrees
    /// with the entry: at each `Sort` parameter the declared argument sort is of that builtin
    /// sort, and the declared result sort is of the entry's result sort. A `Constructor`
    /// parameter is not checked: every term there is the constructor's application or not, and
    /// both have a value (the entry's [`mismatch`](Entry::mismatch) outcome is a
    /// [`Value`](Outcome::Value), which registration checks). A symbol declared at another
    /// signature is not refused; it only loses the claim.
    ///
    /// The provider must give a value (or a chosen value whose class is defined in every model)
    /// on every argument of the signature; this is an obligation on the provider, which the
    /// table cannot check.
    OnEveryArgument,
    /// The description leaves some arguments without a value, or leaves open whether they have
    /// one.
    Partial,
}

/// One hook a provider serves.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Entry {
    /// The hook name, `NAMESPACE.local` (`KRYPTO.keccak256`).
    pub name: String,
    /// Other names of the same function (`HASH.keccak256`), each in a namespace the provider
    /// serves.
    pub aliases: Vec<String>,
    /// The constructor shapes the parameters and the result refer to, by index.
    pub requirements: Vec<ConstructorRequirement>,
    /// The parameters, in order; their number is the arity.
    pub parameters: Vec<Kind>,
    /// The result.
    pub result: Kind,
    /// Definedness by signature.
    pub definedness: Definedness,
    /// The outcome of an application one of whose arguments reads
    /// [`Mismatch`](crate::Reading::Mismatch) at the top level. The host applies it without
    /// calling the provider, before an `Opaque` argument can leave the call unevaluated: the
    /// mismatch decides the outcome whatever the other arguments are. Required exactly when a
    /// parameter is a `Constructor` (a `List` parameter reads `Opaque`, never `Mismatch`, at the
    /// top level, so it neither requires nor admits one). A `Mismatch` inside a list reading is
    /// the provider's to decide, since it reads the list in order.
    pub mismatch: Option<Outcome>,
    /// The classes the entry's outcomes may carry ([`Outcome::chosen_class`]); empty for an
    /// entry whose description fixes every outcome.
    pub chosen_classes: Vec<ChosenClass>,
}

impl Entry {
    /// An entry named `name`, with no aliases, requirements or chosen classes, partial, and no
    /// mismatch outcome.
    pub fn new(name: impl Into<String>, parameters: Vec<Kind>, result: Kind) -> Self {
        Self {
            name: name.into(),
            aliases: Vec::new(),
            requirements: Vec::new(),
            parameters,
            result,
            definedness: Definedness::Partial,
            mismatch: None,
            chosen_classes: Vec::new(),
        }
    }

    /// The entry with `alias` among its names.
    #[must_use]
    pub fn alias(mut self, alias: impl Into<String>) -> Self {
        self.aliases.push(alias.into());
        self
    }

    /// The entry with `requirement` as its next requirement.
    #[must_use]
    pub fn requirement(mut self, requirement: ConstructorRequirement) -> Self {
        self.requirements.push(requirement);
        self
    }

    /// The entry with `definedness`.
    #[must_use]
    pub fn definedness(mut self, definedness: Definedness) -> Self {
        self.definedness = definedness;
        self
    }

    /// The entry with `outcome` on a top-level mismatch.
    #[must_use]
    pub fn on_mismatch(mut self, outcome: Outcome) -> Self {
        self.mismatch = Some(outcome);
        self
    }

    /// The entry with `class` among the classes its outcomes may carry.
    #[must_use]
    pub fn chosen(mut self, class: ChosenClass) -> Self {
        self.chosen_classes.push(class);
        self
    }

    /// The number of parameters.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.parameters.len()
    }

    /// The entry's name, then its aliases.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        std::iter::once(self.name.as_str()).chain(self.aliases.iter().map(String::as_str))
    }

    /// Checks the entry on its own and against the namespaces its provider serves.
    ///
    /// # Errors
    ///
    /// The first defect found, as a [`ManifestError`].
    pub fn validate<'a>(
        &self,
        namespaces: impl IntoIterator<Item = &'a str> + Clone,
    ) -> Result<(), ManifestError> {
        for name in self.names() {
            let served = namespace_of(name).is_some_and(|namespace| {
                namespaces
                    .clone()
                    .into_iter()
                    .any(|served| served == namespace)
            });
            if !served {
                return Err(ManifestError::NameOutsideNamespaces { name: name.into() });
            }
        }
        let error = |defect: EntryDefect| ManifestError::Entry {
            name: self.name.clone(),
            defect,
        };
        let count = self.requirements.len();
        let kinds = self.parameters.iter().chain(std::iter::once(&self.result));
        if let Some(index) = kinds
            .filter_map(|kind| unknown_requirement(kind, count))
            .next()
        {
            return Err(error(EntryDefect::UnknownRequirement(index)));
        }
        let constructor_parameter = self
            .parameters
            .iter()
            .any(|kind| matches!(kind, Kind::Constructor(_)));
        match (&self.mismatch, constructor_parameter) {
            (None, true) => return Err(error(EntryDefect::MissingMismatchOutcome)),
            (Some(_), false) => return Err(error(EntryDefect::UnusedMismatchOutcome)),
            (None, false) => {}
            (Some(outcome), true) => {
                self.check_outcome(outcome).map_err(error)?;
                if self.definedness == Definedness::OnEveryArgument
                    && !matches!(outcome, Outcome::Value(_))
                {
                    return Err(error(EntryDefect::MismatchContradictsDefinedness));
                }
            }
        }
        Ok(())
    }

    /// Checks an outcome against the entry: its values are of the result kind, its argument
    /// alternatives name parameters, and its class is declared. Registration checks the declared
    /// mismatch outcome with it; a host checks a module's outcomes with it, so both routes judge
    /// an outcome alike (a host also checks what the entry cannot know, such as a constructed
    /// value at a requirement its definition leaves unidentified).
    ///
    /// # Errors
    ///
    /// The first defect found.
    pub fn check_outcome(&self, outcome: &Outcome) -> Result<(), EntryDefect> {
        let of_result = |value: &Value| {
            if value.conforms(&self.result, &self.requirements) {
                Ok(())
            } else {
                Err(EntryDefect::ValueOfAnotherKind)
            }
        };
        if let Some(class) = outcome.chosen_class()
            && !self.chosen_classes.contains(&class)
        {
            return Err(EntryDefect::UndeclaredClass(class));
        }
        for alternative in outcome.alternatives() {
            match alternative {
                Alternative::Value(value) => of_result(value)?,
                Alternative::Argument(index) if *index >= self.arity() => {
                    return Err(EntryDefect::ArgumentOutOfRange(*index));
                }
                Alternative::Argument(_) => {}
            }
        }
        match outcome {
            Outcome::Value(value) | Outcome::Chosen { value, .. } => of_result(value),
            Outcome::Undefined(Undefinedness::Stated | Undefinedness::Undescribed { .. })
            | Outcome::NotApplicable
            | Outcome::Failed(_) => Ok(()),
        }
    }
}

/// The namespace of a hook name `NAMESPACE.local`, when both parts are nonempty.
#[must_use]
pub fn namespace_of(name: &str) -> Option<&str> {
    let (namespace, local) = name.split_once('.')?;
    (!namespace.is_empty() && !local.is_empty()).then_some(namespace)
}

fn unknown_requirement(kind: &Kind, count: usize) -> Option<RequirementIndex> {
    match kind {
        Kind::Sort(_) => None,
        Kind::Constructor(index) => (index.0 >= count).then_some(*index),
        Kind::List(element) => unknown_requirement(element, count),
    }
}

/// What a provider declares as a whole.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Manifest {
    /// The provider's name, for diagnostics and reports (`k-rust-hooks-krypto`).
    pub provider: String,
    /// The namespaces it serves; every entry name and alias lies in one of them.
    pub namespaces: Vec<String>,
    /// Its entries; an entry's position is its [`EntryIndex`](crate::EntryIndex).
    pub entries: Vec<Entry>,
}

impl Manifest {
    /// Checks every entry, and that no name or alias is given twice.
    ///
    /// # Errors
    ///
    /// The first defect found.
    pub fn validate(&self) -> Result<(), ManifestError> {
        if let Some(namespace) = self
            .namespaces
            .iter()
            .find(|namespace| namespace.is_empty() || namespace.contains('.'))
        {
            return Err(ManifestError::MalformedNamespace(namespace.clone()));
        }
        let mut names = BTreeSet::new();
        for entry in &self.entries {
            entry.validate(self.namespaces.iter().map(String::as_str))?;
            for name in entry.names() {
                if !names.insert(name) {
                    return Err(ManifestError::DuplicateName(name.into()));
                }
            }
        }
        Ok(())
    }
}

/// A defect of a manifest.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ManifestError {
    /// A namespace is empty or contains a `.`.
    MalformedNamespace(String),
    /// A name or alias is not `NAMESPACE.local` in a namespace the provider serves.
    NameOutsideNamespaces {
        /// The name.
        name: String,
    },
    /// Two entries, or one entry twice, give this name.
    DuplicateName(String),
    /// An entry is malformed.
    Entry {
        /// The entry's name.
        name: String,
        /// What is wrong with it.
        defect: EntryDefect,
    },
}

/// What is wrong with an entry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryDefect {
    /// A kind refers to a requirement the entry does not state.
    UnknownRequirement(RequirementIndex),
    /// A parameter is a constructor requirement and the entry declares no mismatch outcome.
    MissingMismatchOutcome,
    /// No parameter is a constructor requirement, so no argument can mismatch at the top level.
    UnusedMismatchOutcome,
    /// The entry is defined on every argument, and its mismatch outcome is not a value.
    MismatchContradictsDefinedness,
    /// A declared outcome's value is not of the entry's result kind.
    ValueOfAnotherKind,
    /// A declared outcome's argument alternative is not a parameter's index.
    ArgumentOutOfRange(usize),
    /// A declared outcome carries a class the entry does not list.
    UndeclaredClass(ChosenClass),
}

impl fmt::Display for ManifestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MalformedNamespace(namespace) => {
                write!(formatter, "malformed namespace `{namespace}`")
            }
            Self::NameOutsideNamespaces { name } => write!(
                formatter,
                "`{name}` is not a name in a namespace the provider serves"
            ),
            Self::DuplicateName(name) => write!(formatter, "`{name}` is given twice"),
            Self::Entry { name, defect } => write!(formatter, "entry `{name}`: {defect:?}"),
        }
    }
}

impl std::error::Error for ManifestError {}
