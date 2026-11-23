//! The hook table interface of k-rust.
//!
//! KCore splits hooked symbols in two. A *registry* hook (Bool, Int, the collections, parts of
//! Float, String and Bytes) has its meaning in the semantics, and k-rust's own evaluators must
//! agree with it. Every other hooked symbol is a *parameter*: its meaning is a partial function
//! `H` from the symbol and ground argument values to a ground value, and soundness holds for
//! every `H` that meets the package's obligations. A provider is such an `H`, restricted to the
//! names it serves. This crate is the interface between a provider and the host that evaluates
//! with it; it depends on nothing in k-rust, so a provider builds natively or as a wasm module
//! without the backend.
//!
//! - A provider ([`HookProvider`]) declares a [`Manifest`]: the namespaces it serves and its
//!   [`Entry`]s, each with its names (aliases included), its parameter and result [`Kind`]s
//!   (builtin sorts, constructor requirements, lists), its definedness by signature, its outcome
//!   on a mismatching argument, and the chosen classes its outcomes may carry.
//! - A [`ConstructorRequirement`] names a constructor shape (`G1Point(Int, Int)`); the host
//!   resolves it against each definition, so the provider never sees the definition and
//!   exchanges constructor values by requirement index ([`Value::Constructed`]).
//! - The host reads each argument at its parameter's kind as a [`Reading`]: a value, a definite
//!   mismatch, or opaque; a list element-wise ([`ListReading`]).
//! - The provider gives an [`Outcome`]: a value, `\bottom` ([`Undefinedness`]), a chosen value
//!   with the alternatives other models give, no outcome on these readings, or a failure. A stop
//!   is a separate channel ([`Stopped`], polled through [`StopPoll`]).
//! - A [`HookTable`] holds one definition's providers and refuses a name two of them give.
//!
//! # The host's protocol
//!
//! For an application of a hook `name` to `arguments`, the host:
//! 1. looks `name` up ([`HookTable::lookup`]); a name no entry gives, in a namespace the table
//!    serves ([`HookTable::serves_namespace_of`]), is the host's unimplemented hook;
//! 2. refuses an argument count other than the entry's [`arity`](Entry::arity) with its own
//!    arity error, naming `name` as called (an alias stays an alias);
//! 3. reads each argument at its parameter's kind ([`Reading`] states the forms);
//! 4. when a top-level reading is [`Reading::Mismatch`], takes the entry's
//!    [`mismatch`](Entry::mismatch) outcome without calling the provider;
//! 5. otherwise calls [`HookProvider::evaluate`] with the readings and its [`StopPoll`];
//! 6. maps the outcome to its own results:
//!    - a [`Value::Constructed`] result is built with the requirement's identified constructor
//!      (a provider gives one only from `Value` readings, which exist only where the requirement
//!      is identified; a result at an unresolved requirement is a failure);
//!    - [`Outcome::Chosen`]: under a sampling seed the host counts the class as taken and picks
//!      among `value` and `alternatives` (with one alternative, by the seed's first bit), where
//!      the evaluator returns, on every route; then an execution marks the value and a proof
//!      withholds it, by `class`;
//!    - [`Undefinedness::Undescribed`]: `\bottom` of class `outside-domain`; at a symbol
//!      declared `total`, a defined application of unknown value; under a sampling seed, and
//!      only where the outcome is taken (not on a proof route, not at a `total` symbol), the
//!      host counts the class as taken when `alternatives` is nonempty and, when the seed's
//!      second bit says so, takes an alternative ([`Alternative::Argument`] is the argument term
//!      as received) if it is a value of the application's sort;
//!    - [`Outcome::Failed`] is a hook failure of the run, never `\bottom`;
//! 7. reads a [`Stopped`] back as the stop its poll raised, or the exhaustion a module runtime
//!    reported through [`StopPoll::exhausted`].
//!
//! [`krypto_mapping`] maps every behaviour of k-rust's KRYPTO evaluator at `fa837730b` onto this
//! protocol: the evidence that the interface expresses it exactly.

pub mod entry;
pub mod krypto_mapping;
pub mod outcome;
pub mod provider;
pub mod table;
pub mod value;

pub use entry::{
    ConstructorRequirement, Definedness, Entry, EntryDefect, Manifest, ManifestError, namespace_of,
};
pub use outcome::{Alternative, ChosenClass, Outcome, Undefinedness};
pub use provider::{
    EntryIndex, Evaluator, Exhausted, FnEntry, FnProvider, HookProvider, NeverStop, StopPoll,
    Stopped,
};
pub use table::{HookTable, Served, TableError};
pub use value::{BuiltinSort, Kind, ListReading, Reading, RequirementIndex, Value};

/// The integer type of [`Value::Int`], re-exported so that a provider names the host's.
pub use num_bigint;
/// Conversions on [`num_bigint::BigInt`] (`ToPrimitive`), re-exported for providers.
pub use num_traits;

#[cfg(test)]
mod tests;
