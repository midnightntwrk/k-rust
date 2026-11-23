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
//! This crate depends on nothing: a hooks crate is also built alone for wasm as the module that
//! serves its entries, and the descriptor machinery (`krs-ir`, `serde_json`) must not reach
//! that build.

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
