//! The hook table: the providers one definition is evaluated with.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use crate::entry::{Entry, ManifestError, namespace_of};
use crate::outcome::Outcome;
use crate::provider::{EntryIndex, HookProvider, StopPoll, Stopped};
use crate::value::Reading;

/// A set of providers, each name served by at most one entry of one of them.
///
/// A table belongs to one definition (never to the process), so that definitions with
/// different providers coexist. Registration is all or nothing: a provider whose manifest is
/// malformed, that serves a reserved namespace, or that gives a name another registered
/// provider gives, is refused and the table is unchanged.
#[derive(Clone, Default)]
pub struct HookTable {
    providers: Vec<Arc<dyn HookProvider>>,
    /// Every name and alias, to its provider (index in `providers`) and entry.
    names: BTreeMap<String, (usize, EntryIndex)>,
    /// Every namespace a registered provider serves.
    namespaces: BTreeSet<String>,
    /// Namespaces no provider may serve (the host's own: its builtins, the semantics' registry).
    reserved: BTreeSet<String>,
}

impl HookTable {
    /// An empty table that reserves no namespace.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// An empty table that refuses a provider serving any of `namespaces`.
    pub fn with_reserved_namespaces(
        namespaces: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        Self {
            reserved: namespaces.into_iter().map(Into::into).collect(),
            ..Self::default()
        }
    }

    /// Whether `self` and `other` hold the exact same registered provider instances, entries,
    /// namespaces, and reserved namespaces.
    #[must_use]
    pub fn same_providers(&self, other: &Self) -> bool {
        self.providers.len() == other.providers.len()
            && self
                .providers
                .iter()
                .zip(&other.providers)
                .all(|(a, b)| Arc::ptr_eq(a, b))
            && self.names == other.names
            && self.namespaces == other.namespaces
            && self.reserved == other.reserved
    }

    /// Adds `provider`.
    ///
    /// # Errors
    ///
    /// A malformed manifest, a reserved namespace, or a name another provider already serves.
    pub fn register(&mut self, provider: Arc<dyn HookProvider>) -> Result<(), TableError> {
        let manifest = provider.manifest();
        manifest.validate().map_err(|error| TableError::Manifest {
            provider: manifest.provider.clone(),
            error,
        })?;
        if let Some(namespace) = manifest
            .namespaces
            .iter()
            .find(|namespace| self.reserved.contains(*namespace))
        {
            return Err(TableError::ReservedNamespace {
                provider: manifest.provider.clone(),
                namespace: namespace.clone(),
            });
        }
        for name in manifest.entries.iter().flat_map(Entry::names) {
            if let Some((existing, _)) = self.names.get(name) {
                return Err(TableError::NameCollision {
                    name: name.into(),
                    registered: self.providers[*existing].manifest().provider.clone(),
                    refused: manifest.provider.clone(),
                });
            }
        }
        let position = self.providers.len();
        for (index, entry) in manifest.entries.iter().enumerate() {
            for name in entry.names() {
                self.names
                    .insert(name.into(), (position, EntryIndex(index)));
            }
        }
        self.namespaces.extend(manifest.namespaces.iter().cloned());
        self.providers.push(provider);
        Ok(())
    }

    /// The entry serving `name` (a name or an alias), if any.
    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<Served<'_>> {
        let (position, index) = *self.names.get(name)?;
        let provider = &self.providers[position];
        Some(Served {
            provider,
            index,
            entry: &provider.manifest().entries[index.0],
        })
    }

    /// Whether a registered provider serves `namespace`. A name of a served namespace that no
    /// entry gives is the host's to treat (k-rust: an unimplemented hook).
    #[must_use]
    pub fn serves_namespace(&self, namespace: &str) -> bool {
        self.namespaces.contains(namespace)
    }

    /// Whether a registered provider serves the namespace of `name`.
    #[must_use]
    pub fn serves_namespace_of(&self, name: &str) -> bool {
        namespace_of(name).is_some_and(|namespace| self.serves_namespace(namespace))
    }

    /// Every name the table serves, aliases included, in order.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.names.keys().map(String::as_str)
    }

    /// Every namespace the table serves, in order.
    pub fn namespaces(&self) -> impl Iterator<Item = &str> {
        self.namespaces.iter().map(String::as_str)
    }

    /// The registered providers, in registration order.
    pub fn providers(&self) -> impl Iterator<Item = &Arc<dyn HookProvider>> {
        self.providers.iter()
    }

    /// Whether no provider is registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.providers.is_empty()
    }
}

impl fmt::Debug for HookTable {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HookTable")
            .field(
                "providers",
                &self
                    .providers
                    .iter()
                    .map(|provider| provider.manifest().provider.as_str())
                    .collect::<Vec<_>>(),
            )
            .field("names", &self.names.len())
            .field("reserved", &self.reserved)
            .finish()
    }
}

/// An entry a table serves a name with.
#[derive(Clone, Copy)]
pub struct Served<'a> {
    provider: &'a Arc<dyn HookProvider>,
    index: EntryIndex,
    entry: &'a Entry,
}

impl<'a> Served<'a> {
    /// The entry.
    #[must_use]
    pub fn entry(&self) -> &'a Entry {
        self.entry
    }

    /// The entry's index in its provider.
    #[must_use]
    pub fn index(&self) -> EntryIndex {
        self.index
    }

    /// The provider.
    #[must_use]
    pub fn provider(&self) -> &'a Arc<dyn HookProvider> {
        self.provider
    }

    /// The provider's evaluation of the entry ([`HookProvider::evaluate`]).
    ///
    /// # Errors
    ///
    /// [`Stopped`] when `poll` stopped it.
    pub fn evaluate(
        &self,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        self.provider.evaluate(self.index, readings, poll)
    }
}

impl fmt::Debug for Served<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Served")
            .field("provider", &self.provider.manifest().provider)
            .field("index", &self.index)
            .field("entry", &self.entry.name)
            .finish()
    }
}

/// Why a table refused a provider.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TableError {
    /// The provider's manifest is malformed.
    Manifest {
        /// The provider.
        provider: String,
        /// The defect.
        error: ManifestError,
    },
    /// The provider serves a namespace the table reserves.
    ReservedNamespace {
        /// The provider.
        provider: String,
        /// The namespace.
        namespace: String,
    },
    /// The provider gives a name a registered provider serves.
    NameCollision {
        /// The name (or alias).
        name: String,
        /// The provider that serves it.
        registered: String,
        /// The provider refused.
        refused: String,
    },
}

impl fmt::Display for TableError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Manifest { provider, error } => write!(formatter, "{provider}: {error}"),
            Self::ReservedNamespace {
                provider,
                namespace,
            } => write!(
                formatter,
                "{provider} serves the namespace {namespace}, which the host reserves"
            ),
            Self::NameCollision {
                name,
                registered,
                refused,
            } => write!(
                formatter,
                "{refused} serves {name}, which {registered} already serves"
            ),
        }
    }
}

impl std::error::Error for TableError {}
