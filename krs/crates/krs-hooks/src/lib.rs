//! The facade a KRS hooks crate depends on.
//!
//! A package names a hooks crate in its `[package.metadata.krs]`. Each function of that crate
//! marked `#[k::hook_fn]` is an *entry*: a parameter hook the package's productions name by
//! path (`hook = my_hooks::f`). The attribute gives the function's marker type of the same
//! name an implementation of [`HookFn`], whose [`entry`](HookFn::entry) describes the entry.
//!
//! A production's expansion evaluates `<my_hooks::f as ::k::__private::HookFn>::entry()` in its
//! descriptor factory, so rustc resolves the path: a typo, a function without `#[k::hook_fn]`,
//! or a private item is a Rust error at the production. The collector reads the [`HookEntry`]
//! from the factory and carries it into the descriptor bundle.
//!
//! [`HookSignature`] states the entry's signature in the terms of k-rust's hook interface
//! (`k-rust-hooks`: its `Kind`, `ConstructorRequirement`, `Definedness` and `ChosenClass`), in
//! types of this crate's own, so that neither this crate nor the collector depends on that
//! crate's value types. What the interface's entry holds beyond its signature (aliases, the
//! outcome on a mismatching argument) belongs to the module that serves the entry, not to the
//! descriptor.
//!
//! A hooks crate is also built alone for wasm, as the module that serves its entries, and the
//! descriptor machinery (`krs-ir`, `serde_json`) must not reach that build. This crate's library
//! depends only on the proc-macro crate that implements [`hook_fn`], which runs on the host and
//! is not linked. Built with `--cfg krs_hook_module` (the wrapper krs generates over a hooks
//! crate sets it), it also depends on `k-rust-hooks-guest`, and [`module`] holds what that
//! wrapper assembles into the module's one provider.
//!
//! # Writing a hook function
//!
//! A hooks crate depends on this crate under the name `k` (`k = { package = "krs-hooks", .. }`)
//! and marks each entry `#[k::hook_fn]`:
//!
//! ```ignore
//! use num_bigint::BigInt;
//!
//! /// The `n`th byte of `bytes`; none past its end.
//! #[k::hook_fn]
//! pub fn byte_at(bytes: &[u8], n: &BigInt) -> Option<BigInt> {
//!     let index = usize::try_from(n).ok()?;
//!     bytes.get(index).map(|byte| BigInt::from(*byte))
//! }
//! ```
//!
//! The entry's local name is the function's name (`byte_at`, served as `NS.byte_at` where `NS`
//! is the namespace the declaring package's metadata gives its hooks crate). Its signature comes
//! from the Rust types, which the attribute reads as written:
//!
//! | Rust type | kind |
//! |---|---|
//! | `BigInt` (any path ending in `BigInt`: num-bigint's, which k-rust-hooks re-exports) | `Int` |
//! | `bool` | `Bool` |
//! | `Vec<u8>` | `Bytes` |
//! | `String` | `String` |
//! | `Vec<T>`, for `T` any other type of this table | `List` of `T`'s kind |
//! | `&BigInt`, `&[u8]`, `&str` (parameters only, also as `Vec` elements) | `Int`, `Bytes`, `String` |
//!
//! Fixed-width integers are not `Int`: K's `Int` is unbounded, and a function of an `i64` would
//! have no value on most arguments of its signature. The result is one of:
//!
//! - `T`: the entry is defined on every argument ([`Definedness::OnEveryArgument`]); the value is
//!   the application's;
//! - `Option<T>`: the entry is [`Partial`](Definedness::Partial); `None` is `\bottom` in every
//!   model (k-rust-hooks' `Undefined(Stated)`);
//! - [`HookOutcome<T>`]: the entry is partial and may carry every [`ChosenClass`]: an outcome the
//!   description leaves open.
//!
//! The function must be `pub` and reachable from its crate's root at the path
//! `module_path!()` gives it (a `pub mod` chain, not a private module), since the module's
//! wrapper names it there. A function that is not `pub`, is generic, `async`, `unsafe`, has an
//! ABI or a receiver, or has another type is refused at expansion. The attribute reads types by
//! their spelling, so a type alias is refused, and a path ending in `BigInt` that is not
//! num-bigint's builds natively but fails the module build.
//!
//! The module build takes the `BigInt` of k-rust-hooks' num-bigint, so a hooks crate depends on
//! a num-bigint semver-compatible with it (0.4). Nothing in a hook function may format or parse
//! a `BigInt` in decimal (`Display`, `Debug`, `to_string`, `parse`): num-bigint does that in
//! `f64`, which the module rules refuse.

/// Marks a hooks crate's function as an entry; see the [crate documentation](crate).
///
/// It emits the function unchanged, a braced marker struct of the same name (in the type
/// namespace, so `use my_hooks::f` brings both), and, by the build:
/// - natively, an implementation of [`HookFn`] for the marker, whose [`entry`](HookFn::entry)
///   a production's `hook = my_hooks::f` reads;
/// - under `--cfg krs_hook_module`, an implementation of [`module::HookModuleFn`] for the
///   marker: the entry's manifest entry and the evaluator that reads the arguments, calls the
///   function and gives its outcome.
pub use krs_macros::hook_fn;

#[cfg(any(krs_hook_module, test))]
pub mod module;

/// The marker type of a hooks crate's `#[k::hook_fn]` function, which names its entry.
///
/// `#[k::hook_fn]` implements it; it is not implemented by hand.
pub trait HookFn {
    /// The entry the function is.
    fn entry() -> HookEntry;
}

/// A hooks crate's entry, as the collector reads it from a production's factory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HookEntry {
    /// The hook's local name, after its namespace (`f` of `MYHOOKS.f`); the namespace is the
    /// declaring package's, from its metadata.
    pub name: &'static str,
    /// The signature, from the function's Rust types.
    pub signature: HookSignature,
    /// The Cargo package of the hooks crate.
    pub package: HookPackage,
    /// The function's path from its crate root, `concat!(module_path!(), "::f")`; its first
    /// segment is the hooks crate's name. A module built over the hooks crate names the
    /// function by it, whatever path the production wrote.
    pub rust_path: &'static str,
}

/// The Cargo package that defines an entry, from its build environment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HookPackage {
    /// `env!("CARGO_PKG_NAME")`.
    pub name: &'static str,
    /// `env!("CARGO_PKG_VERSION")`.
    pub version: &'static str,
    /// `env!("CARGO_MANIFEST_DIR")`: absolute and build-local, used only to join the package
    /// to Cargo metadata in the collector process; it never reaches the bundle.
    pub manifest_dir: &'static str,
}

/// An entry's signature: k-rust-hooks' entry signature (its requirements, parameter and result
/// kinds, definedness and chosen classes).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HookSignature {
    /// The constructor shapes the parameters and the result refer to, by index.
    pub requirements: Vec<ConstructorRequirement>,
    /// The parameters, in order; their number is the arity.
    pub parameters: Vec<Kind>,
    /// The result.
    pub result: Kind,
    /// Definedness by signature: `-> T` is defined on every argument, `-> Option<T>` partial.
    pub definedness: Definedness,
    /// The classes of implementation-chosen values the entry's outcomes may carry; empty for an
    /// entry whose description fixes every outcome.
    pub chosen_classes: Vec<ChosenClass>,
}

/// A builtin domain sort an entry's parameter, result or constructor field may have.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum BuiltinSort {
    /// K's `Int`.
    Int,
    /// K's `Bool`.
    Bool,
    /// K's `Bytes`.
    Bytes,
    /// K's `String`.
    String,
}

/// The index of a constructor requirement in its signature's
/// [`requirements`](HookSignature::requirements).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RequirementIndex(pub usize);

/// What a parameter or the result of an entry is.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Kind {
    /// A value of a builtin domain sort.
    Sort(BuiltinSort),
    /// A term written with the constructor the requirement names.
    Constructor(RequirementIndex),
    /// A K `List` whose elements are of the inner kind.
    List(Box<Kind>),
}

/// A constructor shape an entry reads or builds: the free constructor of the sort named
/// [`sort`](Self::sort) whose argument sorts are [`fields`](Self::fields), in order.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ConstructorRequirement {
    /// The result sort's name as K declares it (`G1Point`).
    pub sort: &'static str,
    /// The constructor's argument sorts, in order.
    pub fields: Vec<BuiltinSort>,
}

/// Whether an entry's description gives it a value on every argument of its signature.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Definedness {
    /// Every argument of the entry's parameter kinds has a value.
    OnEveryArgument,
    /// Some arguments have no value, or the description leaves open whether they have one.
    Partial,
}

/// A class of values the definition leaves to the implementation, which an outcome may carry.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ChosenClass {
    /// `\bottom` and every value of the result sort are models of the outcome.
    OutsideDomain,
}

impl HookEntry {
    /// Checks what the entry's types cannot: a nonempty local name without a `.` (the namespace
    /// is the declaring package's), and every constructor index of the parameters and the
    /// result within the requirements.
    ///
    /// `#[k::hook_fn]` writes only valid entries; the decoder of a production's hook slot checks
    /// it, since [`HookFn`] can also be implemented by hand.
    ///
    /// # Errors
    ///
    /// The first defect found.
    pub fn validate(&self) -> Result<(), HookEntryDefect> {
        if self.name.is_empty() {
            return Err(HookEntryDefect::EmptyName);
        }
        if self.name.contains('.') {
            return Err(HookEntryDefect::QualifiedName);
        }
        let signature = &self.signature;
        let count = signature.requirements.len();
        signature
            .parameters
            .iter()
            .chain(std::iter::once(&signature.result))
            .find_map(|kind| unknown_requirement(kind, count))
            .map_or(Ok(()), |index| {
                Err(HookEntryDefect::UnknownRequirement(index))
            })
    }
}

fn unknown_requirement(kind: &Kind, count: usize) -> Option<RequirementIndex> {
    match kind {
        Kind::Sort(_) => None,
        Kind::Constructor(index) => (index.0 >= count).then_some(*index),
        Kind::List(element) => unknown_requirement(element, count),
    }
}

/// Why a [`HookEntry`] is not an entry ([`HookEntry::validate`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HookEntryDefect {
    /// The local name is empty.
    EmptyName,
    /// The local name contains a `.`: it is qualified, where the namespace is the package's.
    QualifiedName,
    /// A parameter or the result names a requirement the signature does not have.
    UnknownRequirement(RequirementIndex),
}

impl std::fmt::Display for HookEntryDefect {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyName => formatter.write_str("the entry's name is empty"),
            Self::QualifiedName => formatter.write_str(
                "the entry's name contains `.`; it is the local name, after the namespace",
            ),
            Self::UnknownRequirement(index) => write!(
                formatter,
                "constructor requirement {} is outside the signature's requirements",
                index.0
            ),
        }
    }
}

impl std::error::Error for HookEntryDefect {}

/// The result of a hook function whose outcome its description may leave open.
///
/// A hook function returning `HookOutcome<T>` is a partial entry that may carry every
/// [`ChosenClass`]. `T` is a result type of the [crate documentation](crate)'s table.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum HookOutcome<T> {
    /// The application's value, in every model.
    Value(T),
    /// `\bottom` in every model: the description states the undefinedness, or characterises
    /// the value so that nothing satisfies it on these arguments.
    Undefined,
    /// A value the definition leaves to the implementation: `value` is this function's pick,
    /// of class `class`; each of `alternatives` is another model's. An execution takes `value`
    /// and marks it; a proof withholds it.
    Chosen {
        /// This function's pick.
        value: T,
        /// Why it is open.
        class: ChosenClass,
        /// Other models' values, which the host may take instead under a sampling seed.
        alternatives: Vec<Alternative<T>>,
    },
    /// `\bottom` is one model's answer, beside every value of the result sort: the description
    /// covers only some arguments and says nothing of these (class
    /// [`ChosenClass::OutsideDomain`]).
    Undescribed {
        /// Values some other model gives, which the host may take instead of `\bottom`; empty
        /// when the arguments give none.
        alternatives: Vec<Alternative<T>>,
    },
}

/// Another outcome some model gives an application whose outcome the description leaves open.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Alternative<T> {
    /// This value.
    Value(T),
    /// The application's argument at this index (from 0), as the host received it.
    Argument(usize),
}

/// What `#[k::hook_fn]`'s expansion names; not an API.
#[doc(hidden)]
pub mod __private {
    /// Expands to the `native` tokens, or under `--cfg krs_hook_module` to the `module` tokens.
    ///
    /// The cfg is evaluated here, in krs-hooks, which declares it, so a hooks crate needs no
    /// `check-cfg` of its own.
    pub use crate::__krs_hook_fn_select as select;
}

#[cfg(not(krs_hook_module))]
#[doc(hidden)]
#[macro_export]
macro_rules! __krs_hook_fn_select {
    (native { $($native:tt)* } module { $($module:tt)* }) => {
        $($native)*
    };
}

#[cfg(krs_hook_module)]
#[doc(hidden)]
#[macro_export]
macro_rules! __krs_hook_fn_select {
    (native { $($native:tt)* } module { $($module:tt)* }) => {
        $($module)*
    };
}
