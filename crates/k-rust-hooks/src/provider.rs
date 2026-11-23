//! The provider trait, the stop channel, and a provider over a list of functions.

use std::fmt;

use crate::entry::{Entry, Manifest, ManifestError};
use crate::outcome::Outcome;
use crate::value::Reading;

/// The index of an entry in its provider's [`Manifest::entries`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EntryIndex(pub usize);

/// Evidence that an evaluation stopped (an interrupt, a deadline, a run's poll bound, a wasm
/// module's fuel). It carries no cause: the host that raised it keeps the cause, in its
/// [`StopPoll`] or its module runtime, and reads it back when the provider returns this.
///
/// A provider returns it only from a [`StopPoll::check`] it made (with `?`), or, for a module
/// runtime, when the runtime ran out of fuel; never on its own account.
#[derive(Debug, Eq, PartialEq)]
#[must_use = "propagate a stop with `?`"]
pub struct Stopped {
    _private: (),
}

impl Stopped {
    /// A stop the caller has raised and recorded the cause of.
    pub fn raised() -> Self {
        Self { _private: () }
    }
}

/// The host's cooperative interruption point.
///
/// A provider whose work is not bounded by a constant polls it at the head of each unit of
/// work (k-rust: each 64 KiB chunk of a digest, each element of a pairing's lists). The host
/// counts polls toward a run's poll bound, so where and how often a provider polls is part of
/// its observable behaviour: a provider that replaces an existing evaluator polls exactly
/// where that evaluator did. A wasm module cannot poll (it imports nothing); its runtime's fuel
/// is its stop.
pub trait StopPoll {
    /// `Ok` to go on; `Err` when the evaluation must stop.
    ///
    /// # Errors
    ///
    /// [`Stopped`] when the host has raised a stop.
    fn check(&mut self) -> Result<(), Stopped>;

    /// Records that a module runtime exhausted `resource` during the evaluation, and gives the
    /// [`Stopped`] to return. A runtime that meters a module (wasm fuel, a memory cap) reports
    /// through here, so the host keeps the cause of every stop, as it does for the stops its own
    /// [`check`](Self::check) raises. Native providers never call it.
    fn exhausted(&mut self, resource: Exhausted) -> Stopped;
}

/// A resource a module runtime meters, whose exhaustion stops an evaluation (a resource limit,
/// not a value: the host reports it as a stop, never as an outcome).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Exhausted {
    /// The runtime's fuel (instruction budget).
    Fuel,
    /// The module's memory cap.
    Memory,
    /// A wall-clock limit enforced outside the module (the browser's backstop).
    Time,
    /// The engine's call stack. Its depth is a property of the engine, not of the module, so a
    /// stack overflow is a resource limit like fuel, not a failure of the hook.
    Stack,
}

/// A poll that never stops, for evaluations outside any run (tests, tools).
#[derive(Clone, Copy, Debug, Default)]
pub struct NeverStop;

impl StopPoll for NeverStop {
    fn check(&mut self) -> Result<(), Stopped> {
        Ok(())
    }

    fn exhausted(&mut self, _resource: Exhausted) -> Stopped {
        Stopped::raised()
    }
}

/// A source of hook functions: native Rust linked into the host, or a module a loader serves.
///
/// A provider is a function of its readings: it holds no state an evaluation reads or writes
/// (beyond what [`StopPoll`] does), so the same readings give the same outcome on every host.
pub trait HookProvider: Send + Sync {
    /// What it serves. The table validates it at registration, and it must not change after.
    fn manifest(&self) -> &Manifest;

    /// The outcome of the entry at `entry` on `readings`, one per parameter, each of the form
    /// [`Reading`] states for the parameter's kind.
    ///
    /// The host calls it only with as many readings as the entry has parameters (an arity
    /// mismatch is the host's error) and with no top-level [`Reading::Mismatch`] (the host
    /// applies the entry's [`mismatch`](Entry::mismatch) outcome instead). Readings may be
    /// `Opaque`; the provider decides whether the others decide the outcome anyway.
    ///
    /// # Errors
    ///
    /// [`Stopped`] when a [`StopPoll::check`] stopped it.
    fn evaluate(
        &self,
        entry: EntryIndex,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped>;
}

/// An entry's evaluation function in a [`FnProvider`].
pub type Evaluator = fn(&[Reading], &mut dyn StopPoll) -> Result<Outcome, Stopped>;

/// An entry with the function that evaluates it.
#[derive(Clone, Debug)]
pub struct FnEntry {
    /// The entry.
    pub entry: Entry,
    /// Its evaluation.
    pub evaluate: Evaluator,
}

impl FnEntry {
    /// `entry`, evaluated by `evaluate`.
    pub fn new(entry: Entry, evaluate: Evaluator) -> Self {
        Self { entry, evaluate }
    }
}

/// A provider assembled from entries and their functions.
#[derive(Clone)]
pub struct FnProvider {
    manifest: Manifest,
    evaluators: Vec<Evaluator>,
}

impl FnProvider {
    /// The provider `provider` serving `namespaces` with `entries`, in order.
    ///
    /// # Errors
    ///
    /// The manifest's first defect ([`Manifest::validate`]).
    pub fn new(
        provider: impl Into<String>,
        namespaces: impl IntoIterator<Item = impl Into<String>>,
        entries: impl IntoIterator<Item = FnEntry>,
    ) -> Result<Self, ManifestError> {
        let (entries, evaluators) = entries
            .into_iter()
            .map(|FnEntry { entry, evaluate }| (entry, evaluate))
            .unzip();
        let manifest = Manifest {
            provider: provider.into(),
            namespaces: namespaces.into_iter().map(Into::into).collect(),
            entries,
        };
        manifest.validate()?;
        Ok(Self {
            manifest,
            evaluators,
        })
    }
}

impl fmt::Debug for FnProvider {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FnProvider")
            .field("manifest", &self.manifest)
            .finish_non_exhaustive()
    }
}

impl HookProvider for FnProvider {
    fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    fn evaluate(
        &self,
        entry: EntryIndex,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        match self.evaluators.get(entry.0) {
            Some(evaluate) => evaluate(readings, poll),
            None => Ok(Outcome::Failed(format!(
                "{}: no entry at index {}",
                self.manifest.provider, entry.0
            ))),
        }
    }
}
