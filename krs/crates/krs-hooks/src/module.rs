//! The module side of `#[k::hook_fn]`: what the wrapper krs generates over a hooks crate
//! assembles into the module's one provider.
//!
//! A hook module exports one `manifest` and one `evaluate` over one provider, and a wasm module
//! has no start function, so a hook function cannot register itself: the wrapper lists the
//! entries. Under `--cfg krs_hook_module` every `#[k::hook_fn]` marker implements
//! [`HookModuleFn`], and the wrapper is a `cdylib` over the hooks crate of the form
//!
//! ```ignore
//! fn provider() -> ::krs_hooks::module::k_rust_hooks::FnProvider {
//!     ::krs_hooks::module::provider(
//!         "my_hooks",
//!         "MYHOOKS",
//!         [
//!             <::my_hooks::f as ::krs_hooks::module::HookModuleFn>::fn_entry,
//!             <::my_hooks::codec::g as ::krs_hooks::module::HookModuleFn>::fn_entry,
//!         ],
//!     )
//! }
//!
//! ::krs_hooks::module::k_rust_hooks_guest::export_hook_module!(provider);
//! ```
//!
//! naming each entry by its descriptor's `rust_path` and the namespace by the package's
//! metadata. The guest glue builds the provider in every call, so the manifest is rebuilt each
//! time from the module's code alone.
//!
//! The conversions from this crate's mirror types onto k-rust-hooks' ([`entry`]) are compiled
//! natively under `cfg(test)` too, where the mirror-drift test exercises them.

use k_rust_hooks::{
    ConstructorRequirement, Definedness, Entry, FnEntry, FnProvider, Kind, ListReading, Outcome,
    Reading, RequirementIndex, StopPoll, Stopped, Undefinedness, Value,
};
use num_bigint::BigInt;

use crate::{Alternative, BuiltinSort, ChosenClass, HookOutcome, HookSignature};

#[cfg(not(krs_hook_module))]
pub use ::k_rust_hooks;
#[cfg(not(krs_hook_module))]
use k_rust_hooks::num_bigint;
/// The guest glue (the module's exports), re-exported so the wrapper names the instance the
/// adapters are built against.
#[cfg(krs_hook_module)]
pub use k_rust_hooks_guest;
/// The hook interface the adapters speak.
#[cfg(krs_hook_module)]
pub use k_rust_hooks_guest::k_rust_hooks;
#[cfg(krs_hook_module)]
use k_rust_hooks_guest::k_rust_hooks::num_bigint;

/// A `#[k::hook_fn]` marker in a module build: its entry and its evaluator.
///
/// `#[k::hook_fn]` implements it; it is not implemented by hand.
pub trait HookModuleFn {
    /// The entry's local name, the function's.
    const NAME: &'static str;

    /// The entry's signature, the one its native [`HookFn`](crate::HookFn) entry gives.
    fn signature() -> HookSignature;

    /// Evaluates the function on the host's readings of its arguments: reads each at its
    /// parameter's type, calls the function, and gives its result as an outcome.
    ///
    /// An `Opaque` argument (or a list with an unseen part) gives [`Outcome::NotApplicable`]: the
    /// function needs every argument's value. A reading of another kind than the parameter's,
    /// or another number of readings than parameters, gives [`Outcome::Failed`]; the guest
    /// glue refuses both before it calls a provider. A panic in the function is a trap.
    ///
    /// # Errors
    ///
    /// Never: nothing in a module raises a stop. The signature is k-rust-hooks' `Evaluator`.
    fn evaluate(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped>;

    /// The entry, named `namespace.NAME`, with its evaluator: one entry of the module's
    /// provider.
    #[must_use]
    fn fn_entry(namespace: &str) -> FnEntry {
        FnEntry::new(
            entry(namespace, Self::NAME, &Self::signature()),
            Self::evaluate,
        )
    }
}

/// The provider named `provider` serving `namespace` with `entries`, which the module's
/// `manifest` and `evaluate` exports build in every call; each of `entries` is a marker's
/// [`HookModuleFn::fn_entry`].
///
/// # Panics
///
/// If the manifest is invalid (two entries of one name, a malformed namespace): in a module a
/// trap at `manifest`, so the host refuses the module.
#[must_use]
pub fn provider(
    provider: &str,
    namespace: &str,
    entries: impl IntoIterator<Item = impl Fn(&str) -> FnEntry>,
) -> FnProvider {
    let entries = entries.into_iter().map(|entry| entry(namespace));
    match FnProvider::new(provider, [namespace], entries) {
        Ok(provider) => provider,
        Err(error) => panic!("{provider}: {error}"),
    }
}

/// The interface entry `namespace.name` of `signature`.
///
/// A descriptor carries no aliases and no outcome on a mismatching argument: an entry of a
/// hooks crate has neither (no constructor parameters until hook functions read constructors).
#[must_use]
pub fn entry(namespace: &str, name: &str, signature: &HookSignature) -> Entry {
    let HookSignature {
        requirements,
        parameters,
        result,
        definedness,
        chosen_classes,
    } = signature;
    Entry {
        name: format!("{namespace}.{name}"),
        aliases: Vec::new(),
        requirements: requirements.iter().map(requirement).collect(),
        parameters: parameters.iter().map(kind).collect(),
        result: kind(result),
        definedness: self::definedness(*definedness),
        mismatch: None,
        chosen_classes: chosen_classes.iter().copied().map(chosen_class).collect(),
    }
}

/// k-rust-hooks' builtin sort of a mirror sort.
#[must_use]
pub const fn sort(sort: BuiltinSort) -> k_rust_hooks::BuiltinSort {
    match sort {
        BuiltinSort::Int => k_rust_hooks::BuiltinSort::Int,
        BuiltinSort::Bool => k_rust_hooks::BuiltinSort::Bool,
        BuiltinSort::Bytes => k_rust_hooks::BuiltinSort::Bytes,
        BuiltinSort::String => k_rust_hooks::BuiltinSort::String,
    }
}

/// k-rust-hooks' kind of a mirror kind.
#[must_use]
pub fn kind(kind: &crate::Kind) -> Kind {
    match kind {
        crate::Kind::Sort(builtin) => Kind::Sort(sort(*builtin)),
        crate::Kind::Constructor(crate::RequirementIndex(index)) => {
            Kind::Constructor(RequirementIndex(*index))
        }
        crate::Kind::List(element) => Kind::List(Box::new(self::kind(element))),
    }
}

/// k-rust-hooks' constructor requirement of a mirror requirement.
#[must_use]
pub fn requirement(requirement: &crate::ConstructorRequirement) -> ConstructorRequirement {
    let crate::ConstructorRequirement { sort, fields } = requirement;
    ConstructorRequirement {
        sort: (*sort).to_owned(),
        fields: fields.iter().copied().map(self::sort).collect(),
    }
}

/// k-rust-hooks' definedness of a mirror definedness.
#[must_use]
pub const fn definedness(definedness: crate::Definedness) -> Definedness {
    match definedness {
        crate::Definedness::OnEveryArgument => Definedness::OnEveryArgument,
        crate::Definedness::Partial => Definedness::Partial,
    }
}

/// k-rust-hooks' chosen class of a mirror class.
#[must_use]
pub const fn chosen_class(class: ChosenClass) -> k_rust_hooks::ChosenClass {
    match class {
        ChosenClass::OutsideDomain => k_rust_hooks::ChosenClass::OutsideDomain,
    }
}

// What the expansion of `#[k::hook_fn]` calls; not an API.

/// Why a reading gives no argument of a parameter's type.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unread {
    /// The argument's value is unknown here: the application has no outcome on it.
    Opaque,
    /// The reading is of another kind than the parameter's.
    OtherKind,
}

/// A parameter type of a hook function, read from the host's reading of its argument.
#[doc(hidden)]
pub trait FromReading<'a>: Sized {
    /// The argument, borrowed from `reading` or copied out of it.
    ///
    /// # Errors
    ///
    /// Why `reading` gives none.
    fn from_reading(reading: &'a Reading) -> Result<Self, Unread>;
}

fn value(reading: &Reading) -> Result<&Value, Unread> {
    match reading {
        Reading::Value(value) => Ok(value),
        Reading::Opaque => Err(Unread::Opaque),
        Reading::Mismatch | Reading::List(_) => Err(Unread::OtherKind),
    }
}

impl<'a> FromReading<'a> for &'a BigInt {
    fn from_reading(reading: &'a Reading) -> Result<Self, Unread> {
        match value(reading)? {
            Value::Int(integer) => Ok(integer),
            _ => Err(Unread::OtherKind),
        }
    }
}

impl FromReading<'_> for BigInt {
    fn from_reading(reading: &Reading) -> Result<Self, Unread> {
        <&BigInt>::from_reading(reading).cloned()
    }
}

impl FromReading<'_> for bool {
    fn from_reading(reading: &Reading) -> Result<Self, Unread> {
        match value(reading)? {
            Value::Bool(boolean) => Ok(*boolean),
            _ => Err(Unread::OtherKind),
        }
    }
}

impl<'a> FromReading<'a> for &'a [u8] {
    fn from_reading(reading: &'a Reading) -> Result<Self, Unread> {
        match value(reading)? {
            Value::Bytes(bytes) => Ok(bytes),
            _ => Err(Unread::OtherKind),
        }
    }
}

impl FromReading<'_> for Vec<u8> {
    fn from_reading(reading: &Reading) -> Result<Self, Unread> {
        <&[u8]>::from_reading(reading).map(<[u8]>::to_vec)
    }
}

impl<'a> FromReading<'a> for &'a str {
    fn from_reading(reading: &'a Reading) -> Result<Self, Unread> {
        match value(reading)? {
            Value::String(string) => Ok(string),
            _ => Err(Unread::OtherKind),
        }
    }
}

impl FromReading<'_> for String {
    fn from_reading(reading: &Reading) -> Result<Self, Unread> {
        <&str>::from_reading(reading).map(str::to_owned)
    }
}

/// A list, element-wise: a list with an unseen part, or an `Opaque` element, has no argument.
///
/// `Vec<u8>` is `Bytes`, not a list: `u8` is no parameter type, so the two impls do not overlap.
impl<'a, T: FromReading<'a>> FromReading<'a> for Vec<T> {
    fn from_reading(reading: &'a Reading) -> Result<Self, Unread> {
        match reading {
            Reading::List(ListReading { elements, complete }) => {
                if !complete {
                    return Err(Unread::Opaque);
                }
                elements.iter().map(T::from_reading).collect()
            }
            Reading::Opaque => Err(Unread::Opaque),
            Reading::Value(_) | Reading::Mismatch => Err(Unread::OtherKind),
        }
    }
}

/// A result type of a hook function, given to the host as a value.
#[doc(hidden)]
pub trait IntoValue {
    /// The value.
    fn into_value(self) -> Value;
}

impl IntoValue for BigInt {
    fn into_value(self) -> Value {
        Value::Int(self)
    }
}

impl IntoValue for bool {
    fn into_value(self) -> Value {
        Value::Bool(self)
    }
}

impl IntoValue for Vec<u8> {
    fn into_value(self) -> Value {
        Value::Bytes(self)
    }
}

impl IntoValue for String {
    fn into_value(self) -> Value {
        Value::String(self)
    }
}

/// A list of values (`Vec<u8>` is `Bytes`: `u8` is no result type).
impl<T: IntoValue> IntoValue for Vec<T> {
    fn into_value(self) -> Value {
        Value::List(self.into_iter().map(IntoValue::into_value).collect())
    }
}

/// The argument at `position` of the entry `name`, read at its parameter's type.
///
/// # Errors
///
/// The outcome when the reading gives no argument: [`Outcome::NotApplicable`] when it is
/// opaque, [`Outcome::Failed`] when it is of another kind.
#[doc(hidden)]
pub fn read<'a, T: FromReading<'a>>(
    name: &str,
    position: usize,
    reading: &'a Reading,
) -> Result<T, Outcome> {
    T::from_reading(reading).map_err(|unread| match unread {
        Unread::Opaque => Outcome::NotApplicable,
        // No reading is formatted: the `Debug` of an `Int` formats a `BigInt` in decimal.
        Unread::OtherKind => Outcome::Failed(format!(
            "{name}: argument {position} is not a reading of its parameter's kind"
        )),
    })
}

/// The failure of a call with `given` readings of an entry of `arity` parameters.
#[doc(hidden)]
#[must_use]
pub fn arity(name: &str, arity: usize, given: usize) -> Outcome {
    Outcome::Failed(format!("{name}: {given} readings for {arity} parameters"))
}

/// The outcome `body` gives either way.
#[doc(hidden)]
pub fn evaluate(body: impl FnOnce() -> Result<Outcome, Outcome>) -> Outcome {
    body().unwrap_or_else(|outcome| outcome)
}

/// The outcome of a function `-> T`: its value.
#[doc(hidden)]
pub fn defined<T: IntoValue>(result: T) -> Outcome {
    Outcome::Value(result.into_value())
}

/// The outcome of a function `-> Option<T>`: its value, or `\bottom` in every model.
#[doc(hidden)]
pub fn partial<T: IntoValue>(result: Option<T>) -> Outcome {
    match result {
        Some(result) => Outcome::Value(result.into_value()),
        None => Outcome::Undefined(Undefinedness::Stated),
    }
}

/// The outcome of a function `-> HookOutcome<T>` of the entry `name` of `arity` parameters.
///
/// An alternative naming an argument past the last is a failure: no model gives it.
#[doc(hidden)]
pub fn chosen<T: IntoValue>(name: &str, arity: usize, result: HookOutcome<T>) -> Outcome {
    let alternatives = |alternatives: Vec<Alternative<T>>| {
        alternatives
            .into_iter()
            .map(|alternative| match alternative {
                Alternative::Value(value) => {
                    Ok(k_rust_hooks::Alternative::Value(value.into_value()))
                }
                Alternative::Argument(index) if index < arity => {
                    Ok(k_rust_hooks::Alternative::Argument(index))
                }
                Alternative::Argument(index) => Err(Outcome::Failed(format!(
                    "{name}: an alternative names argument {index} of {arity}"
                ))),
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let outcome = match result {
        HookOutcome::Value(value) => Ok(Outcome::Value(value.into_value())),
        HookOutcome::Undefined => Ok(Outcome::Undefined(Undefinedness::Stated)),
        HookOutcome::Chosen {
            value,
            class,
            alternatives: others,
        } => alternatives(others).map(|alternatives| Outcome::Chosen {
            value: value.into_value(),
            class: chosen_class(class),
            alternatives,
        }),
        HookOutcome::Undescribed {
            alternatives: others,
        } => alternatives(others)
            .map(|alternatives| Outcome::Undefined(Undefinedness::Undescribed { alternatives })),
    };
    outcome.unwrap_or_else(|failure| failure)
}

#[cfg(test)]
mod tests;
