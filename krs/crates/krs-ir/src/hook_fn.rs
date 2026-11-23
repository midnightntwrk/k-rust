//! A production's reference to a hooks crate's `#[k::hook_fn]` function, across the transport
//! stages, and a package's hooks settings.
//!
//! `hook = my_hooks::f` on a production names a function of the package's hooks crate. The
//! expansion puts `<my_hooks::f as ::k::__private::HookFn>::entry()` in the factory's hook slot
//! table, so rustc resolves the path, and the wire names the slot ([`WireHookReference`]). The
//! factory evaluates the slot into a [`HostHookReference`] carrying the entry's descriptor; the
//! collector checks that the entry is the declaring package's hooks crate's and gives it the
//! package's hook namespace ([`DescriptorHookReference`]).
//!
//! The signature ([`HookFunctionSignature`]) is k-rust's hook interface's entry signature: its
//! constructor requirements, parameter and result kinds, definedness and chosen classes.

use serde::{Deserialize, Serialize};

use crate::{BuiltinSort, HostPackageKey, ProvenanceKey};

/// Index into a factory's static table of hook entries.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(transparent)]
pub struct HookSlot(pub usize);

/// A hook function as the macro writes it: a slot of the factory's hook table.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireHookReference {
    /// Hook-selector provenance.
    pub key: ProvenanceKey,
    /// The slot whose expression is the function's entry.
    pub slot: HookSlot,
    /// The path as the production wrote it, possibly through a `use` or a rename.
    pub authored_path: String,
}

/// A hook function as the collector process reads it from the factory.
///
/// Its package key is build-local, so it is never serialized.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HostHookReference {
    /// Hook-selector provenance.
    pub key: ProvenanceKey,
    /// The Cargo package that defines the function.
    pub package: HostPackageKey,
    /// The function's path from its crate root (`my_hooks::f`).
    pub rust_path: String,
    /// The hook's local name, after the namespace.
    pub name: String,
    /// The entry's signature.
    pub signature: HookFunctionSignature,
    /// The path as the production wrote it.
    pub authored_path: String,
}

/// A hook function as the descriptor bundle carries it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DescriptorHookReference {
    /// Hook-selector provenance.
    pub key: ProvenanceKey,
    /// The Cargo package that defines the function: the declaring package's hooks crate.
    pub package: HookPackageName,
    /// The function's path from its crate root (`my_hooks::f`), which a module built over the
    /// hooks crate names.
    pub rust_path: String,
    /// The hook namespace, the declaring package's ([`HooksSettings::namespace`]).
    pub namespace: String,
    /// The hook's local name: the hook is `namespace.name`.
    pub name: String,
    /// The entry's signature.
    pub signature: HookFunctionSignature,
}

/// The Cargo name and version of a hooks crate's package.
///
/// A hooks crate contributes no K namespace of its own, so it is not a [`crate::PackageId`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HookPackageName {
    /// Cargo's package name.
    pub cargo_name: String,
    /// The locked package version.
    pub cargo_version: String,
}

/// A hook entry's signature, in the terms of k-rust's hook interface.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HookFunctionSignature {
    /// The constructor shapes the parameters and the result refer to, by index.
    pub requirements: Vec<HookConstructorRequirement>,
    /// The parameters, in order; their number is the arity.
    pub parameters: Vec<HookKind>,
    /// The result.
    pub result: HookKind,
    /// Definedness by signature.
    pub definedness: HookDefinedness,
    /// The classes of implementation-chosen values the entry's outcomes may carry.
    pub chosen_classes: Vec<HookChosenClass>,
}

/// A builtin domain sort of a hook entry's parameter, result or constructor field.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HookSort {
    /// K's `Int`.
    Int,
    /// K's `Bool`.
    Bool,
    /// K's `Bytes`.
    Bytes,
    /// K's `String`.
    String,
}

impl HookSort {
    /// The KRS builtin sort.
    #[must_use]
    pub const fn builtin_sort(self) -> BuiltinSort {
        match self {
            Self::Int => BuiltinSort::Int,
            Self::Bool => BuiltinSort::Bool,
            Self::Bytes => BuiltinSort::Bytes,
            Self::String => BuiltinSort::String,
        }
    }
}

/// What a hook entry's parameter or result is.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HookKind {
    /// A value of a builtin domain sort.
    Sort(HookSort),
    /// A term written with the constructor of the requirement at this index of
    /// [`HookFunctionSignature::requirements`].
    Constructor(usize),
    /// A K `List` whose elements are of the inner kind.
    List(Box<HookKind>),
}

/// A constructor shape a hook entry reads or builds.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HookConstructorRequirement {
    /// The result sort's name as K declares it.
    pub sort: String,
    /// The constructor's argument sorts, in order.
    pub fields: Vec<HookSort>,
}

impl std::fmt::Display for HookConstructorRequirement {
    /// The constructor's shape, its sort name and its field sorts: `G1Point(Int, Int)`.
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}(", self.sort)?;
        for (position, field) in self.fields.iter().enumerate() {
            if position > 0 {
                formatter.write_str(", ")?;
            }
            formatter.write_str(field.builtin_sort().k_name())?;
        }
        formatter.write_str(")")
    }
}

/// Whether a hook entry has a value on every argument of its signature.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HookDefinedness {
    /// Every argument of the parameter kinds has a value (`-> T`).
    OnEveryArgument,
    /// Some arguments may have none (`-> Option<T>`).
    Partial,
}

/// A class of implementation-chosen values a hook entry's outcome may carry.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HookChosenClass {
    /// `\bottom` and every value of the result sort are models of the outcome.
    OutsideDomain,
}

/// A package's hooks crate (`[package.metadata.krs] hooks = { crate = .., namespace = .. }`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HooksSettings {
    /// The crate name by which the package's library depends on its hooks crate.
    pub crate_name: String,
    /// The hook namespace of the package's entries (`MYHOOKS`).
    pub namespace: String,
}

#[cfg(test)]
mod tests {
    use super::{HookConstructorRequirement, HookSort};

    #[test]
    fn constructor_requirement_displays_are_stable() {
        let requirement = |sort: &str, fields: Vec<HookSort>| HookConstructorRequirement {
            sort: sort.to_owned(),
            fields,
        };
        assert_eq!(
            requirement("G1Point", vec![HookSort::Int; 2]).to_string(),
            "G1Point(Int, Int)"
        );
        assert_eq!(
            requirement("G2Point", vec![HookSort::Int; 4]).to_string(),
            "G2Point(Int, Int, Int, Int)"
        );
        assert_eq!(
            requirement(
                "Pair",
                vec![HookSort::Bool, HookSort::Bytes, HookSort::String]
            )
            .to_string(),
            "Pair(Bool, Bytes, String)"
        );
        assert_eq!(requirement("Unit", vec![]).to_string(), "Unit()");
    }
}
