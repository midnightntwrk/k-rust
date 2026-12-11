//! Declarative builtin and hook catalogs for the pinned K frontend.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::{
    HookChosenClass, HookConstructorRequirement, HookDefinedness, HookFunctionSignature, HookKind,
    HookSort,
};

/// A sort constraint in a hook's declared-point signature.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HookSortConstraint {
    /// An exact builtin sort.
    Builtin(BuiltinSort),
    /// Any definition-declared algebraic sort.
    Declared,
    /// The production's result sort.
    Result,
}

/// Production signature for a hook: the sorts its production must have.
///
/// The constructors a hook reads or builds are its entry's requirements
/// ([`HookEntrySpec::requirements`]), which the IR validation checks against the definition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HookSignature {
    /// A fixed signature consisting entirely of builtin sorts.
    Builtin {
        /// Exact builtin result sort.
        result_sort: BuiltinSort,
        /// Ordered builtin argument sorts.
        argument_sorts: &'static [BuiltinSort],
    },
    /// A signature involving a definition-declared point sort.
    DeclaredPoint {
        /// Constraint on the production's result sort.
        result_sort: HookSortConstraint,
        /// Ordered constraints on the nonterminal argument sorts.
        argument_sorts: &'static [HookSortConstraint],
    },
}

impl HookSignature {
    /// Returns the fixed builtin signature, if present.
    #[must_use]
    pub const fn builtin_signature(self) -> Option<(BuiltinSort, &'static [BuiltinSort])> {
        match self {
            Self::Builtin {
                result_sort,
                argument_sorts,
            } => Some((result_sort, argument_sorts)),
            Self::DeclaredPoint { .. } => None,
        }
    }
}

/// The provider whose entries the hook catalog names: k-rust's `KRYPTO`, `HASH` and
/// `SECP256K1` hooks (`crates/k-rust-hooks-krypto`, its `PROVIDER`).
pub const HOOK_CATALOG_PROVIDER: &str = "k-rust-hooks-krypto";

/// A parameter or result kind of a catalogued hook's entry: [`HookKind`] in a form a constant
/// can hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HookEntryKind {
    /// A value of a builtin domain sort.
    Sort(HookSort),
    /// A term written with the constructor of the requirement at this index of
    /// [`HookEntrySpec::requirements`].
    Constructor(usize),
    /// A K `List` whose elements are of the inner kind.
    List(&'static HookEntryKind),
}

impl HookEntryKind {
    /// The kind in the terms of a hook signature.
    #[must_use]
    pub fn hook_kind(self) -> HookKind {
        match self {
            Self::Sort(sort) => HookKind::Sort(sort),
            Self::Constructor(index) => HookKind::Constructor(index),
            Self::List(element) => HookKind::List(Box::new(element.hook_kind())),
        }
    }
}

/// A constructor shape a catalogued hook's entry reads or builds: [`HookConstructorRequirement`]
/// in a form a constant can hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HookEntryRequirement {
    /// The result sort's name as K declares it (`G1Point`).
    pub sort: &'static str,
    /// The constructor's argument sorts, in order.
    pub fields: &'static [HookSort],
}

/// The entry of [`HOOK_CATALOG_PROVIDER`] that a catalogued hook names: its names and its
/// signature in the terms of k-rust's hook interface, as the provider declares them.
///
/// The rows are written out, so that the catalog stays constant and `krs-ir` keeps a dependency
/// closure without the provider's crypto crates (`krs-ir` is in every KRS package's
/// proc-macro and collector graph and in the browser pack). `tests/hook_registry_sync.rs`
/// checks every row against the provider's manifest, so a row that differs from its entry
/// fails there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HookEntrySpec {
    /// The entry's name, `NAMESPACE.local`: the hook KRS emits.
    pub name: &'static str,
    /// The entry's other names, in the provider's order.
    pub aliases: &'static [&'static str],
    /// The constructor shapes the parameters and the result refer to, by index.
    pub requirements: &'static [HookEntryRequirement],
    /// The parameters, in order; their number is the arity.
    pub parameters: &'static [HookEntryKind],
    /// The result.
    pub result: HookEntryKind,
    /// Definedness by signature.
    pub definedness: HookDefinedness,
    /// The classes of implementation-chosen values the entry's outcomes may carry.
    pub chosen_classes: &'static [HookChosenClass],
}

impl HookEntrySpec {
    /// The entry's name, then its aliases.
    pub fn names(&self) -> impl Iterator<Item = &'static str> {
        std::iter::once(self.name).chain(self.aliases.iter().copied())
    }

    /// The number of parameters.
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.parameters.len()
    }

    /// The entry's signature, as a project hook's descriptor carries one.
    #[must_use]
    pub fn signature(&self) -> HookFunctionSignature {
        HookFunctionSignature {
            requirements: self
                .requirements
                .iter()
                .map(|requirement| HookConstructorRequirement {
                    sort: requirement.sort.to_owned(),
                    fields: requirement.fields.to_vec(),
                })
                .collect(),
            parameters: self
                .parameters
                .iter()
                .map(|kind| kind.hook_kind())
                .collect(),
            result: self.result.hook_kind(),
            definedness: self.definedness,
            chosen_classes: self.chosen_classes.to_vec(),
        }
    }
}

/// Per-hook facts shared by the Rust facade and pinned K adapters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HookOperationSpec {
    /// Rust module in an authored hook path.
    pub rust_module: &'static str,
    /// Rust hook name within the module.
    pub rust_name: &'static str,
    /// Exact native frontend hook spelling: the entry's name ([`HookEntrySpec::name`]).
    pub k_hook: &'static str,
    /// The provider's entry the hook names.
    pub entry: HookEntrySpec,
    /// Production signature and backend constructor constraints.
    pub signature: HookSignature,
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_hook_operation_catalog {
    ($callback:path) => {
        $callback! {
            /// Raw 32-byte Keccak-256 digest (`KRYPTO.keccak256raw`).
            KryptoKeccak256Raw {
                rust_module: krypto,
                rust_name: keccak256_raw,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.keccak256raw",
                    aliases: &[],
                    requirements: &[],
                    parameters: &[$crate::HookEntryKind::Sort($crate::HookSort::Bytes)],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                    definedness: $crate::HookDefinedness::OnEveryArgument,
                    chosen_classes: &[],
                },
                signature: $crate::HookSignature::Builtin {
                    result_sort: $crate::BuiltinSort::Bytes,
                    argument_sorts: &[$crate::BuiltinSort::Bytes],
                }
            }
            /// Raw 32-byte SHA-256 digest (`KRYPTO.sha256raw`).
            KryptoSha256Raw {
                rust_module: krypto,
                rust_name: sha256_raw,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.sha256raw",
                    aliases: &[],
                    requirements: &[],
                    parameters: &[$crate::HookEntryKind::Sort($crate::HookSort::Bytes)],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                    definedness: $crate::HookDefinedness::OnEveryArgument,
                    chosen_classes: &[],
                },
                signature: $crate::HookSignature::Builtin {
                    result_sort: $crate::BuiltinSort::Bytes,
                    argument_sorts: &[$crate::BuiltinSort::Bytes],
                }
            }
            /// Raw 20-byte RIPEMD-160 digest (`KRYPTO.ripemd160raw`).
            KryptoRipemd160Raw {
                rust_module: krypto,
                rust_name: ripemd160_raw,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.ripemd160raw",
                    aliases: &[],
                    requirements: &[],
                    parameters: &[$crate::HookEntryKind::Sort($crate::HookSort::Bytes)],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                    definedness: $crate::HookDefinedness::OnEveryArgument,
                    chosen_classes: &[],
                },
                signature: $crate::HookSignature::Builtin {
                    result_sort: $crate::BuiltinSort::Bytes,
                    argument_sorts: &[$crate::BuiltinSort::Bytes],
                }
            }
            /// Recover 64-byte secp256k1 public-key coordinates (`KRYPTO.ecdsaRecover`).
            KryptoEcdsaRecover {
                rust_module: krypto,
                rust_name: ecdsa_recover,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.ecdsaRecover",
                    aliases: &["SECP256K1.ecdsaRecover"],
                    requirements: &[],
                    parameters: &[
                        $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                        $crate::HookEntryKind::Sort($crate::HookSort::Int),
                        $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                        $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                    ],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bytes),
                    definedness: $crate::HookDefinedness::Partial,
                    chosen_classes: &[$crate::HookChosenClass::OutsideDomain],
                },
                signature: $crate::HookSignature::Builtin {
                    result_sort: $crate::BuiltinSort::Bytes,
                    argument_sorts: &[$crate::BuiltinSort::Bytes, $crate::BuiltinSort::Int, $crate::BuiltinSort::Bytes, $crate::BuiltinSort::Bytes],
                }
            }
            /// Validate a concrete G1 point of the plugin's BN128 curve (`KRYPTO.bn128valid`).
            /// The curve is `alt_bn128` of EIP-196 and EIP-197, as amendment AM-3 of k-rust's
            /// `docs/amendments.md` reads `plugin/krypto.md`, so the BN128 values on points are
            /// determined; a sum, product or pairing of a non-point, which the plugin does not
            /// describe, is open, and k-rust marks the run there.
            KryptoBn128Valid {
                rust_module: krypto,
                rust_name: bn128_valid,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.bn128valid",
                    aliases: &[],
                    requirements: &[
                        $crate::HookEntryRequirement {
                            sort: "G1Point",
                            fields: &[$crate::HookSort::Int, $crate::HookSort::Int],
                        },
                    ],
                    parameters: &[$crate::HookEntryKind::Constructor(0)],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bool),
                    definedness: $crate::HookDefinedness::OnEveryArgument,
                    chosen_classes: &[],
                },
                signature: $crate::HookSignature::DeclaredPoint {
                    result_sort: $crate::HookSortConstraint::Builtin($crate::BuiltinSort::Bool),
                    argument_sorts: &[$crate::HookSortConstraint::Declared],
                }
            }
            /// Add two concrete G1 points of the plugin's BN128 curve (`KRYPTO.bn128add`).
            KryptoBn128Add {
                rust_module: krypto,
                rust_name: bn128_add,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.bn128add",
                    aliases: &[],
                    requirements: &[
                        $crate::HookEntryRequirement {
                            sort: "G1Point",
                            fields: &[$crate::HookSort::Int, $crate::HookSort::Int],
                        },
                    ],
                    parameters: &[
                        $crate::HookEntryKind::Constructor(0),
                        $crate::HookEntryKind::Constructor(0),
                    ],
                    result: $crate::HookEntryKind::Constructor(0),
                    definedness: $crate::HookDefinedness::Partial,
                    chosen_classes: &[$crate::HookChosenClass::OutsideDomain],
                },
                signature: $crate::HookSignature::DeclaredPoint {
                    result_sort: $crate::HookSortConstraint::Declared,
                    argument_sorts: &[$crate::HookSortConstraint::Result, $crate::HookSortConstraint::Result],
                }
            }
            /// Multiply a concrete G1 point of the plugin's BN128 curve by an integer
            /// (`KRYPTO.bn128mul`).
            KryptoBn128Mul {
                rust_module: krypto,
                rust_name: bn128_mul,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.bn128mul",
                    aliases: &[],
                    requirements: &[
                        $crate::HookEntryRequirement {
                            sort: "G1Point",
                            fields: &[$crate::HookSort::Int, $crate::HookSort::Int],
                        },
                    ],
                    parameters: &[
                        $crate::HookEntryKind::Constructor(0),
                        $crate::HookEntryKind::Sort($crate::HookSort::Int),
                    ],
                    result: $crate::HookEntryKind::Constructor(0),
                    definedness: $crate::HookDefinedness::Partial,
                    chosen_classes: &[$crate::HookChosenClass::OutsideDomain],
                },
                signature: $crate::HookSignature::DeclaredPoint {
                    result_sort: $crate::HookSortConstraint::Declared,
                    argument_sorts: &[$crate::HookSortConstraint::Result, $crate::HookSortConstraint::Builtin($crate::BuiltinSort::Int)],
                }
            }
            /// Validate a concrete G2 point of the plugin's BN128 curve and its subgroup membership
            /// (`KRYPTO.bn128g2valid`).
            KryptoBn128G2Valid {
                rust_module: krypto,
                rust_name: bn128_g2_valid,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.bn128g2valid",
                    aliases: &[],
                    requirements: &[
                        $crate::HookEntryRequirement {
                            sort: "G2Point",
                            fields: &[
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                            ],
                        },
                    ],
                    parameters: &[$crate::HookEntryKind::Constructor(0)],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bool),
                    definedness: $crate::HookDefinedness::OnEveryArgument,
                    chosen_classes: &[],
                },
                signature: $crate::HookSignature::DeclaredPoint {
                    result_sort: $crate::HookSortConstraint::Builtin($crate::BuiltinSort::Bool),
                    argument_sorts: &[$crate::HookSortConstraint::Declared],
                }
            }
            /// Test whether a pairing product of the plugin's BN128 curve is the target-group identity
            /// (`KRYPTO.bn128ate`).
            KryptoBn128Ate {
                rust_module: krypto,
                rust_name: bn128_ate,
                entry: $crate::HookEntrySpec {
                    name: "KRYPTO.bn128ate",
                    aliases: &[],
                    requirements: &[
                        $crate::HookEntryRequirement {
                            sort: "G1Point",
                            fields: &[$crate::HookSort::Int, $crate::HookSort::Int],
                        },
                        $crate::HookEntryRequirement {
                            sort: "G2Point",
                            fields: &[
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                                $crate::HookSort::Int,
                            ],
                        },
                    ],
                    parameters: &[
                        $crate::HookEntryKind::List(&$crate::HookEntryKind::Constructor(0)),
                        $crate::HookEntryKind::List(&$crate::HookEntryKind::Constructor(1)),
                    ],
                    result: $crate::HookEntryKind::Sort($crate::HookSort::Bool),
                    definedness: $crate::HookDefinedness::Partial,
                    chosen_classes: &[$crate::HookChosenClass::OutsideDomain],
                },
                signature: $crate::HookSignature::Builtin {
                    result_sort: $crate::BuiltinSort::Bool,
                    argument_sorts: &[$crate::BuiltinSort::List, $crate::BuiltinSort::List],
                }
            }
        }
    };
}

macro_rules! define_hook_operations {
    ($( $(#[$meta:meta])* $variant:ident {
        rust_module: $module:ident,
        rust_name: $name:ident,
        entry: $entry:expr,
        signature: $signature:expr
    })*) => {
        /// Exact backend hook identities selected by qualified KRS semantics.
        ///
        /// Authored Rust, descriptors, and IR carry only these closed identities;
        /// the native hook spelling is the `k_hook` field of [`HookOperationSpec`].
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum HookOperation {
            $($(#[$meta])* $variant,)*
        }

        impl HookOperation {
            /// Complete hook catalog in stable semantic order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned hook specification.
            #[must_use]
            pub const fn spec(self) -> &'static HookOperationSpec {
                match self {
                    $(Self::$variant => {
                        const ENTRY: HookEntrySpec = $entry;
                        const SPEC: HookOperationSpec = HookOperationSpec {
                            rust_module: stringify!($module),
                            rust_name: stringify!($name),
                            k_hook: ENTRY.name,
                            entry: ENTRY,
                            signature: $signature,
                        };
                        &SPEC
                    },)*
                }
            }

            /// Fixed builtin signature, when the hook does not operate on a
            /// definition-declared algebraic sort.
            #[must_use]
            pub const fn builtin_signature(self) -> Option<(BuiltinSort, &'static [BuiltinSort])> {
                self.spec().signature.builtin_signature()
            }
        }
    };
}

__krs_hook_operation_catalog!(define_hook_operations);

/// Per-sort facts shared by the Rust facade and pinned K adapters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BuiltinSortSpec {
    /// Rust marker name under `k::builtin`.
    pub marker_name: &'static str,
    /// Sort name in K source.
    pub k_name: &'static str,
    /// K module supplying the sort and its operations.
    pub k_module: Option<&'static str>,
    /// K module imported by the printer when no operation of this sort is used.
    pub k_syntax_module: Option<&'static str>,
    /// K module that declares the sort's program syntax (its tokens) without
    /// its operations, imported by a package's `<NS>-SYNTAX` module. `None`
    /// for a sort with a K module but no `-SYNTAX` variant (Map, List, Set in
    /// K 7.1.337): a program-syntax production cannot mention such a sort.
    /// Int reads `INT-SYNTAX` here; an `int-literals = "unsigned"` package
    /// selects `UNSIGNED-INT-SYNTAX` instead (see [`IntLiterals`]).
    pub k_program_syntax_module: Option<&'static str>,
}

impl BuiltinSortSpec {
    /// Whether a program-syntax module can mention this sort: K supplies it
    /// without a module (`K`) or through a `-SYNTAX` module.
    #[must_use]
    pub const fn has_program_syntax(&self) -> bool {
        self.k_module.is_none() || self.k_program_syntax_module.is_some()
    }
}

/// How strictly a package treats raw K escapes (`package.metadata.krs.profile`,
/// overridable with `krs --profile`).
#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum RawKProfile {
    /// Quoted hooks and `raw_k!` are allowed with `allow-raw-k = true`, and
    /// each use warns.
    #[default]
    Standard,
    /// Quoted hooks and `raw_k!` are errors even with `allow-raw-k = true`.
    Strict,
}

impl RawKProfile {
    /// Returns the Cargo metadata and command-line spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Standard => "standard",
            Self::Strict => "strict",
        }
    }

    /// Parses the Cargo metadata and command-line spelling.
    #[must_use]
    pub fn from_metadata(value: &str) -> Option<Self> {
        match value {
            "standard" => Some(Self::Standard),
            "strict" => Some(Self::Strict),
            _ => None,
        }
    }
}

/// Which K module supplies a package's program-syntax integer literals
/// (`package.metadata.krs.int-literals`).
#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum IntLiterals {
    /// `INT-SYNTAX`: programs may write signed literals such as `-1`.
    #[default]
    Signed,
    /// `UNSIGNED-INT-SYNTAX`: `-1` in a program is a unary minus applied to `1`.
    Unsigned,
}

impl IntLiterals {
    /// Returns the Cargo metadata spelling (`"signed"` or `"unsigned"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Signed => "signed",
            Self::Unsigned => "unsigned",
        }
    }

    /// Parses the Cargo metadata spelling.
    #[must_use]
    pub fn from_metadata(value: &str) -> Option<Self> {
        match value {
            "signed" => Some(Self::Signed),
            "unsigned" => Some(Self::Unsigned),
            _ => None,
        }
    }

    /// Returns the program-syntax module of a builtin sort under this setting.
    #[must_use]
    pub const fn program_syntax_module(self, sort: BuiltinSort) -> Option<&'static str> {
        match (sort, self) {
            (BuiltinSort::Int, Self::Unsigned) => Some("UNSIGNED-INT-SYNTAX"),
            _ => sort.spec().k_program_syntax_module,
        }
    }
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_builtin_sort_catalog {
    ($callback:path) => {
        $callback! {
            /// Sort of an ordered K computation sequence (`K` in source K).
            KSequence {
                marker_name: KSequence,
                k_name: "K",
                k_module: None,
                k_syntax_module: None,
                k_program_syntax_module: None
            }
            /// Arbitrary-precision integer domain from pinned module `INT`.
            Int {
                marker_name: Int,
                k_name: "Int",
                k_module: Some("INT"),
                k_syntax_module: Some("INT-SYNTAX"),
                k_program_syntax_module: Some("INT-SYNTAX")
            }
            /// Boolean domain from pinned module `BOOL`.
            Bool {
                marker_name: Bool,
                k_name: "Bool",
                k_module: Some("BOOL"),
                k_syntax_module: Some("BOOL-SYNTAX"),
                k_program_syntax_module: Some("BOOL-SYNTAX")
            }
            /// Finite map collection from pinned module `MAP`.
            Map {
                marker_name: Map,
                k_name: "Map",
                k_module: Some("MAP"),
                k_syntax_module: Some("MAP"),
                k_program_syntax_module: None
            }
            /// Identifier token domain from pinned module `ID-SYNTAX`.
            Id {
                marker_name: Id,
                k_name: "Id",
                k_module: Some("ID-SYNTAX"),
                k_syntax_module: Some("ID-SYNTAX"),
                k_program_syntax_module: Some("ID-SYNTAX")
            }
            /// Byte-string domain from pinned module `BYTES`.
            Bytes {
                marker_name: Bytes,
                k_name: "Bytes",
                k_module: Some("BYTES"),
                k_syntax_module: Some("BYTES"),
                k_program_syntax_module: Some("BYTES-SYNTAX")
            }
            /// Latin-1 string domain from pinned module `STRING`; its tokens come
            /// from `STRING-SYNTAX`.
            String {
                marker_name: String,
                k_name: "String",
                k_module: Some("STRING"),
                k_syntax_module: Some("STRING-SYNTAX"),
                k_program_syntax_module: Some("STRING-SYNTAX")
            }
            /// Associative finite sequence domain from pinned module `LIST`.
            List {
                marker_name: List,
                k_name: "List",
                k_module: Some("LIST"),
                k_syntax_module: Some("LIST"),
                k_program_syntax_module: None
            }
            /// Associative, commutative finite set domain from pinned module `SET`.
            Set {
                marker_name: Set,
                k_name: "Set",
                k_module: Some("SET"),
                k_syntax_module: Some("SET"),
                k_program_syntax_module: None
            }
            /// Byte order of `Int2Bytes`/`Bytes2Int` from pinned module `BYTES`
            /// (declared in `BYTES-HOOKED`, which has no `-SYNTAX` variant).
            Endianness {
                marker_name: Endianness,
                k_name: "Endianness",
                k_module: Some("BYTES"),
                k_syntax_module: Some("BYTES"),
                k_program_syntax_module: None
            }
            /// Integer interpretation of `Int2Bytes`/`Bytes2Int` from pinned module
            /// `BYTES` (declared in `BYTES-HOOKED`).
            Signedness {
                marker_name: Signedness,
                k_name: "Signedness",
                k_module: Some("BYTES"),
                k_syntax_module: Some("BYTES"),
                k_program_syntax_module: None
            }
            /// Floating-point domain from pinned module `FLOAT`; every value
            /// carries its precision and exponent range, and its tokens come
            /// from `FLOAT-SYNTAX`.
            Float {
                marker_name: Float,
                k_name: "Float",
                k_module: Some("FLOAT"),
                k_syntax_module: Some("FLOAT-SYNTAX"),
                k_program_syntax_module: Some("FLOAT-SYNTAX")
            }
        }
    };
}

macro_rules! define_builtin_sorts {
    ($( $(#[$meta:meta])* $variant:ident {
        marker_name: $marker:ident,
        k_name: $name:literal,
        k_module: $module:expr,
        k_syntax_module: $syntax_module:expr,
        k_program_syntax_module: $program_syntax_module:expr
    })*) => {
        /// Frontend-neutral identities for K sorts supplied by the K language rather
        /// than declared as generated KRS symbols.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum BuiltinSort {
            $($(#[$meta])* $variant,)*
        }

        impl BuiltinSort {
            /// Complete IR catalog in stable semantic order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned sort specification.
            #[must_use]
            pub const fn spec(self) -> &'static BuiltinSortSpec {
                match self {
                    $(Self::$variant => {
                        const SPEC: BuiltinSortSpec = BuiltinSortSpec {
                            marker_name: stringify!($marker),
                            k_name: $name,
                            k_module: $module,
                            k_syntax_module: $syntax_module,
                            k_program_syntax_module: $program_syntax_module,
                        };
                        &SPEC
                    },)*
                }
            }

            /// Name of the Rust marker type `k::builtin::<name>` that denotes this sort.
            #[must_use]
            pub const fn marker_name(self) -> &'static str {
                self.spec().marker_name
            }

            /// Name of this sort in K source.
            #[must_use]
            pub const fn k_name(self) -> &'static str {
                self.spec().k_name
            }
        }
    };
}

__krs_builtin_sort_catalog!(define_builtin_sorts);

/// K application spelling and argument-rendering convention.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuiltinOperationNotation {
    /// Literal pieces interleaved with arguments rendered as builtin operands.
    /// There must be one more piece than the operation's argument count.
    Mixfix {
        /// Literal text before, between, and after the arguments.
        pieces: &'static [&'static str],
    },
    /// A comma-separated call whose arguments use ordinary term rendering.
    Call {
        /// Function name before the parenthesized arguments.
        name: &'static str,
    },
}

/// The sort of one argument or of the result of a builtin operation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum OperationSort {
    /// Exactly this builtin sort (or, for an argument, any of its subsorts).
    Builtin(BuiltinSort),
    /// K's top sort `K`: an argument of any sort, as in `K "==K" K`.
    K,
    /// The instance of a sort-parametric operation, as in
    /// `{S} S ::= "#if" Bool "#then" S "#else" S "#fi"`. Every `Parameter`
    /// position of one application has the same instance, which is the
    /// application's result sort when the result is `Parameter`.
    Parameter,
}

impl OperationSort {
    /// Returns the fixed builtin sort, or `None` for `K` and `Parameter`.
    #[must_use]
    pub const fn builtin(self) -> Option<BuiltinSort> {
        match self {
            Self::Builtin(sort) => Some(sort),
            Self::K | Self::Parameter => None,
        }
    }
}

/// Per-operation facts shared by the Rust facade and pinned K adapters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BuiltinOperationSpec {
    /// Rust module under `k::builtin`.
    pub rust_module: &'static str,
    /// Rust marker name within the builtin module.
    pub rust_name: &'static str,
    /// Human-readable operation description.
    pub description: &'static str,
    /// Exact native frontend K label.
    pub k_label: &'static str,
    /// The production's `hook(..)` in the pinned prelude, or `None` for a
    /// production the prelude defines by equations or as a constructor.
    pub k_hook: Option<&'static str>,
    /// K module a definition imports to use the operation.
    pub k_module: &'static str,
    /// Application spelling used by the K printer.
    pub k_notation: BuiltinOperationNotation,
    /// Ordered argument sorts; their count defines the arity.
    pub argument_sorts: &'static [OperationSort],
    /// Result sort.
    pub result_sort: OperationSort,
    /// Whether the operation is a K function that may root a simplifier lemma.
    pub functional: bool,
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_operation_sort {
    (K) => {
        $crate::OperationSort::K
    };
    (Parameter) => {
        $crate::OperationSort::Parameter
    };
    ($sort:ident) => {
        $crate::OperationSort::Builtin($crate::BuiltinSort::$sort)
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_builtin_operation_catalog {
    ($callback:path) => {
        $callback! {
            /// `_+Int_` (`INT.add`).
            IntAdd {
                rust_module: int,
                rust_name: add,
                description: "integer addition",
                k_label: "_+Int_",
                k_hook: Some("INT.add"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " +Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_-Int_` (`INT.sub`).
            IntSub {
                rust_module: int,
                rust_name: sub,
                description: "integer subtraction",
                k_label: "_-Int_",
                k_hook: Some("INT.sub"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " -Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_*Int_` (`INT.mul`).
            IntMul {
                rust_module: int,
                rust_name: mul,
                description: "integer multiplication",
                k_label: "_*Int_",
                k_hook: Some("INT.mul"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " *Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_/Int_`, truncating division (`INT.tdiv`).
            IntTDiv {
                rust_module: int,
                rust_name: div,
                description: "integer truncating division",
                k_label: "_/Int_",
                k_hook: Some("INT.tdiv"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " /Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_modInt_`, Euclidean remainder (`INT.emod`), named after `i64::rem_euclid`.
            IntMod {
                rust_module: int,
                rust_name: rem_euclid,
                description: "integer Euclidean remainder",
                k_label: "_modInt_",
                k_hook: Some("INT.emod"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " modInt ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_^%Int__`, modular exponentiation (`INT.powmod`).
            IntPowMod {
                rust_module: int,
                rust_name: pow_mod,
                description: "integer modular exponentiation",
                k_label: "_^%Int__",
                k_hook: Some("INT.powmod"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ^%Int ", " ", ""] },
                argument_sorts: [Int, Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `log2Int`, integer base-two logarithm (`INT.log2`).
            IntLog2 {
                rust_module: int,
                rust_name: log2,
                description: "integer base-two logarithm",
                k_label: "log2Int(_)_INT-COMMON_Int_Int",
                k_hook: Some("INT.log2"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "log2Int" },
                argument_sorts: [Int],
                result_sort: Int,
                functional: true
            }
            /// `_>>Int_`, arithmetic right shift (`INT.shr`).
            IntShiftRight {
                rust_module: int,
                rust_name: shift_right,
                description: "integer right shift",
                k_label: "_>>Int_",
                k_hook: Some("INT.shr"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >>Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_<<Int_`, left shift (`INT.shl`).
            IntShiftLeft {
                rust_module: int,
                rust_name: shift_left,
                description: "integer left shift",
                k_label: "_<<Int_",
                k_hook: Some("INT.shl"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <<Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_&Int_`, two's-complement bitwise conjunction (`INT.and`).
            IntBitAnd {
                rust_module: int,
                rust_name: bit_and,
                description: "integer bitwise conjunction",
                k_label: "_&Int_",
                k_hook: Some("INT.and"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " &Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_xorInt_`, two's-complement bitwise exclusive disjunction (`INT.xor`).
            IntBitXor {
                rust_module: int,
                rust_name: bit_xor,
                description: "integer bitwise exclusive disjunction",
                k_label: "_xorInt_",
                k_hook: Some("INT.xor"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " xorInt ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_|Int_`, two's-complement bitwise inclusive disjunction (`INT.or`).
            IntBitOr {
                rust_module: int,
                rust_name: bit_or,
                description: "integer bitwise inclusive disjunction",
                k_label: "_|Int_",
                k_hook: Some("INT.or"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " |Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_>=Int_`.
            IntGreaterEqual {
                rust_module: int,
                rust_name: ge,
                description: "integer greater-than-or-equal comparison",
                k_label: "_>=Int_",
                k_hook: Some("INT.ge"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >=Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `_>Int_`.
            IntGreater {
                rust_module: int,
                rust_name: gt,
                description: "integer greater-than comparison",
                k_label: "_>Int_",
                k_hook: Some("INT.gt"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `_<=Int_`.
            IntLessEqual {
                rust_module: int,
                rust_name: le,
                description: "integer less-than-or-equal comparison",
                k_label: "_<=Int_",
                k_hook: Some("INT.le"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <=Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `_<Int_`.
            IntLess {
                rust_module: int,
                rust_name: lt,
                description: "integer less-than comparison",
                k_label: "_<Int_",
                k_hook: Some("INT.lt"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `_==Int_`.
            IntEqual {
                rust_module: int,
                rust_name: eq,
                description: "integer equality",
                k_label: "_==Int_",
                k_hook: Some("INT.eq"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ==Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `_=/=Int_`.
            IntNotEqual {
                rust_module: int,
                rust_name: ne,
                description: "integer inequality",
                k_label: "_=/=Int_",
                k_hook: Some("INT.ne"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " =/=Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `notBool_`.
            BoolNot {
                rust_module: bool,
                rust_name: not,
                description: "Boolean negation",
                k_label: "notBool_",
                k_hook: Some("BOOL.not"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["notBool ", ""] },
                argument_sorts: [Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_==Bool_`.
            BoolEqual {
                rust_module: bool,
                rust_name: eq,
                description: "Boolean equality",
                k_label: "_==Bool_",
                k_hook: Some("BOOL.eq"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ==Bool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_=/=Bool_`.
            BoolNotEqual {
                rust_module: bool,
                rust_name: ne,
                description: "Boolean inequality",
                k_label: "_=/=Bool_",
                k_hook: Some("BOOL.ne"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " =/=Bool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_andBool_`.
            BoolAnd {
                rust_module: bool,
                rust_name: and,
                description: "Boolean conjunction",
                k_label: "_andBool_",
                k_hook: Some("BOOL.and"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " andBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_orBool_`.
            BoolOr {
                rust_module: bool,
                rust_name: or,
                description: "Boolean disjunction",
                k_label: "_orBool_",
                k_hook: Some("BOOL.or"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " orBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `lengthBytes` (`BYTES.length`).
            BytesLength {
                rust_module: bytes,
                rust_name: length,
                description: "byte-string length",
                k_label: "lengthBytes(_)_BYTES-HOOKED_Int_Bytes",
                k_hook: Some("BYTES.length"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "lengthBytes" },
                argument_sorts: [Bytes],
                result_sort: Int,
                functional: true
            }
            /// Byte lookup (`BYTES.get`).
            BytesGet {
                rust_module: bytes,
                rust_name: get,
                description: "byte lookup",
                k_label: "_[_]_BYTES-HOOKED_Int_Bytes_Int",
                k_hook: Some("BYTES.get"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " [ ", " ]"] },
                argument_sorts: [Bytes, Int],
                result_sort: Int,
                functional: true
            }
            /// `.Bytes` (`BYTES.empty`).
            BytesEmpty {
                rust_module: bytes,
                rust_name: empty,
                description: "empty byte string",
                k_label: ".Bytes_BYTES-HOOKED_Bytes",
                k_hook: Some("BYTES.empty"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &[".Bytes"] },
                argument_sorts: [],
                result_sort: Bytes,
                functional: true
            }
            /// Byte update (`BYTES.update`).
            BytesUpdate {
                rust_module: bytes,
                rust_name: update,
                description: "byte update",
                k_label: "_[_<-_]_BYTES-HOOKED_Bytes_Bytes_Int_Int",
                k_hook: Some("BYTES.update"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " [ ", " <- ", " ]"] },
                argument_sorts: [Bytes, Int, Int],
                result_sort: Bytes,
                functional: true
            }
            /// Right padding (`BYTES.padRight`).
            BytesPadRight {
                rust_module: bytes,
                rust_name: pad_right,
                description: "byte-string right padding",
                k_label: "padRightBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_Int_Int",
                k_hook: Some("BYTES.padRight"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "padRightBytes" },
                argument_sorts: [Bytes, Int, Int],
                result_sort: Bytes,
                functional: true
            }
            /// Half-open byte substring extraction (`BYTES.substr`).
            BytesSubstring {
                rust_module: bytes,
                rust_name: substr,
                description: "byte substring",
                k_label: "substrBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_Int_Int",
                k_hook: Some("BYTES.substr"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "substrBytes" },
                argument_sorts: [Bytes, Int, Int],
                result_sort: Bytes,
                functional: true
            }
            /// `_%Int_`, truncating remainder (`INT.tmod`), the remainder of `/Int`.
            IntTMod {
                rust_module: int,
                rust_name: rem,
                description: "integer truncating remainder",
                k_label: "_%Int_",
                k_hook: Some("INT.tmod"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " %Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_divInt_`, Euclidean quotient (`INT.ediv`), named after `i64::div_euclid`.
            IntEDiv {
                rust_module: int,
                rust_name: div_euclid,
                description: "integer Euclidean quotient",
                k_label: "_divInt_",
                k_hook: Some("INT.ediv"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " divInt ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_^Int_`, exponentiation (`INT.pow`).
            IntPow {
                rust_module: int,
                rust_name: pow,
                description: "integer exponentiation",
                k_label: "_^Int_",
                k_hook: Some("INT.pow"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ^Int ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `~Int_`, two's-complement bitwise complement (`INT.not`).
            IntBitNot {
                rust_module: int,
                rust_name: bit_not,
                description: "integer bitwise complement",
                k_label: "~Int_",
                k_hook: Some("INT.not"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["~Int ", ""] },
                argument_sorts: [Int],
                result_sort: Int,
                functional: true
            }
            /// `minInt`, minimum (`INT.min`).
            IntMin {
                rust_module: int,
                rust_name: min,
                description: "integer minimum",
                k_label: "minInt(_,_)_INT-COMMON_Int_Int_Int",
                k_hook: Some("INT.min"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "minInt" },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `maxInt`, maximum (`INT.max`).
            IntMax {
                rust_module: int,
                rust_name: max,
                description: "integer maximum",
                k_label: "maxInt(_,_)_INT-COMMON_Int_Int_Int",
                k_hook: Some("INT.max"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "maxInt" },
                argument_sorts: [Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `absInt`, absolute value (`INT.abs`).
            IntAbs {
                rust_module: int,
                rust_name: abs,
                description: "integer absolute value",
                k_label: "absInt(_)_INT-COMMON_Int_Int",
                k_hook: Some("INT.abs"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "absInt" },
                argument_sorts: [Int],
                result_sort: Int,
                functional: true
            }
            /// `_dividesInt_`, divisibility, defined by a prelude equation.
            IntDivides {
                rust_module: int,
                rust_name: divides,
                description: "integer divisibility",
                k_label: "_dividesInt__INT-COMMON_Bool_Int_Int",
                k_hook: None,
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " dividesInt ", ""] },
                argument_sorts: [Int, Int],
                result_sort: Bool,
                functional: true
            }
            /// `bitRangeInt`, unsigned bit-field extraction (`INT.bitRange`).
            IntBitRange {
                rust_module: int,
                rust_name: bit_range,
                description: "integer bit range",
                k_label: "bitRangeInt(_,_,_)_INT-COMMON_Int_Int_Int_Int",
                k_hook: Some("INT.bitRange"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "bitRangeInt" },
                argument_sorts: [Int, Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `signExtendBitRangeInt`, signed bit-field extraction (`INT.signExtendBitRange`).
            IntSignExtendBitRange {
                rust_module: int,
                rust_name: sign_extend_bit_range,
                description: "integer sign-extended bit range",
                k_label: "signExtendBitRangeInt(_,_,_)_INT-COMMON_Int_Int_Int_Int",
                k_hook: Some("INT.signExtendBitRange"),
                k_module: "INT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "signExtendBitRangeInt" },
                argument_sorts: [Int, Int, Int],
                result_sort: Int,
                functional: true
            }
            /// `_xorBool_`.
            BoolXor {
                rust_module: bool,
                rust_name: xor,
                description: "Boolean exclusive disjunction",
                k_label: "_xorBool_",
                k_hook: Some("BOOL.xor"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " xorBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_impliesBool_`.
            BoolImplies {
                rust_module: bool,
                rust_name: implies,
                description: "Boolean implication",
                k_label: "_impliesBool_",
                k_hook: Some("BOOL.implies"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " impliesBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_andThenBool_`, conjunction that concrete backends may short-circuit.
            BoolAndThen {
                rust_module: bool,
                rust_name: and_then,
                description: "Boolean short-circuit conjunction",
                k_label: "_andThenBool_",
                k_hook: Some("BOOL.andThen"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " andThenBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_orElseBool_`, disjunction that concrete backends may short-circuit.
            BoolOrElse {
                rust_module: bool,
                rust_name: or_else,
                description: "Boolean short-circuit disjunction",
                k_label: "_orElseBool_",
                k_hook: Some("BOOL.orElse"),
                k_module: "BOOL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " orElseBool ", ""] },
                argument_sorts: [Bool, Bool],
                result_sort: Bool,
                functional: true
            }
            /// `_+Bytes_` (`BYTES.concat`).
            BytesConcat {
                rust_module: bytes,
                rust_name: concat,
                description: "byte-string concatenation",
                k_label: "_+Bytes__BYTES-HOOKED_Bytes_Bytes_Bytes",
                k_hook: Some("BYTES.concat"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " +Bytes ", ""] },
                argument_sorts: [Bytes, Bytes],
                result_sort: Bytes,
                functional: true
            }
            /// Left padding (`BYTES.padLeft`).
            BytesPadLeft {
                rust_module: bytes,
                rust_name: pad_left,
                description: "byte-string left padding",
                k_label: "padLeftBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_Int_Int",
                k_hook: Some("BYTES.padLeft"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "padLeftBytes" },
                argument_sorts: [Bytes, Int, Int],
                result_sort: Bytes,
                functional: true
            }
            /// Byte reversal (`BYTES.reverse`).
            BytesReverse {
                rust_module: bytes,
                rust_name: reverse,
                description: "byte-string reversal",
                k_label: "reverseBytes(_)_BYTES-HOOKED_Bytes_Bytes",
                k_hook: Some("BYTES.reverse"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "reverseBytes" },
                argument_sorts: [Bytes],
                result_sort: Bytes,
                functional: true
            }
            /// Overwrite at an index (`BYTES.replaceAt`).
            BytesReplaceAt {
                rust_module: bytes,
                rust_name: replace_at,
                description: "byte-string replacement",
                k_label: "replaceAtBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_Int_Bytes",
                k_hook: Some("BYTES.replaceAt"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "replaceAtBytes" },
                argument_sorts: [Bytes, Int, Bytes],
                result_sort: Bytes,
                functional: true
            }
            /// `Int2Bytes(length, value, endianness)` (`BYTES.int2bytes`).
            BytesFromInt {
                rust_module: bytes,
                rust_name: from_int,
                description: "integer to fixed-length bytes",
                k_label: "Int2Bytes(_,_,_)_BYTES-HOOKED_Bytes_Int_Int_Endianness",
                k_hook: Some("BYTES.int2bytes"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Int2Bytes" },
                argument_sorts: [Int, Int, Endianness],
                result_sort: Bytes,
                functional: true
            }
            /// `Int2Bytes(value, endianness, signedness)`, minimal length, defined by prelude equations.
            BytesFromIntNoLen {
                rust_module: bytes,
                rust_name: from_int_no_len,
                description: "integer to minimal-length bytes",
                k_label: "Int2BytesNoLen",
                k_hook: None,
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Int2Bytes" },
                argument_sorts: [Int, Endianness, Signedness],
                result_sort: Bytes,
                functional: true
            }
            /// `Bytes2Int(bytes, endianness, signedness)` (`BYTES.bytes2int`).
            BytesToInt {
                rust_module: bytes,
                rust_name: to_int,
                description: "bytes to integer",
                k_label: "Bytes2Int(_,_,_)_BYTES-HOOKED_Int_Bytes_Endianness_Signedness",
                k_hook: Some("BYTES.bytes2int"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Bytes2Int" },
                argument_sorts: [Bytes, Endianness, Signedness],
                result_sort: Int,
                functional: true
            }
            /// `LE`, little-endian byte order.
            BytesLittleEndian {
                rust_module: bytes,
                rust_name: little_endian,
                description: "little-endian byte order",
                k_label: "littleEndianBytes",
                k_hook: None,
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["LE"] },
                argument_sorts: [],
                result_sort: Endianness,
                functional: false
            }
            /// `BE`, big-endian byte order.
            BytesBigEndian {
                rust_module: bytes,
                rust_name: big_endian,
                description: "big-endian byte order",
                k_label: "bigEndianBytes",
                k_hook: None,
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["BE"] },
                argument_sorts: [],
                result_sort: Endianness,
                functional: false
            }
            /// `Signed`, two's-complement interpretation.
            BytesSigned {
                rust_module: bytes,
                rust_name: signed,
                description: "signed interpretation",
                k_label: "signedBytes",
                k_hook: None,
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["Signed"] },
                argument_sorts: [],
                result_sort: Signedness,
                functional: false
            }
            /// `Unsigned`, unsigned interpretation.
            BytesUnsigned {
                rust_module: bytes,
                rust_name: unsigned,
                description: "unsigned interpretation",
                k_label: "unsignedBytes",
                k_hook: None,
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["Unsigned"] },
                argument_sorts: [],
                result_sort: Signedness,
                functional: false
            }
            /// `_+String_` (`STRING.concat`), linear in the operands' length.
            StringConcat {
                rust_module: string,
                rust_name: concat,
                description: "string concatenation",
                k_label: "_+String__STRING-COMMON_String_String_String",
                k_hook: Some("STRING.concat"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " +String ", ""] },
                argument_sorts: [String, String],
                result_sort: String,
                functional: true
            }
            /// `_==String_` (`STRING.eq`).
            StringEqual {
                rust_module: string,
                rust_name: eq,
                description: "string equality",
                k_label: "_==String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.eq"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ==String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `_=/=String_` (`STRING.ne`).
            StringNotEqual {
                rust_module: string,
                rust_name: ne,
                description: "string inequality",
                k_label: "_=/=String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.ne"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " =/=String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `_<String_` (`STRING.lt`).
            StringLess {
                rust_module: string,
                rust_name: lt,
                description: "string less-than comparison",
                k_label: "_<String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.lt"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `_<=String_` (`STRING.le`).
            StringLessEqual {
                rust_module: string,
                rust_name: le,
                description: "string less-than-or-equal comparison",
                k_label: "_<=String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.le"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <=String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `_>String_` (`STRING.gt`).
            StringGreater {
                rust_module: string,
                rust_name: gt,
                description: "string greater-than comparison",
                k_label: "_>String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.gt"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `_>=String_` (`STRING.ge`).
            StringGreaterEqual {
                rust_module: string,
                rust_name: ge,
                description: "string greater-than-or-equal comparison",
                k_label: "_>=String__STRING-COMMON_Bool_String_String",
                k_hook: Some("STRING.ge"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >=String ", ""] },
                argument_sorts: [String, String],
                result_sort: Bool,
                functional: true
            }
            /// `lengthString`, the number of code points (`STRING.length`).
            StringLength {
                rust_module: string,
                rust_name: length,
                description: "string length",
                k_label: "lengthString(_)_STRING-COMMON_Int_String",
                k_hook: Some("STRING.length"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "lengthString" },
                argument_sorts: [String],
                result_sort: Int,
                functional: true
            }
            /// `substrString(s, start, end)` over a half-open range (`STRING.substr`).
            StringSubstring {
                rust_module: string,
                rust_name: substr,
                description: "string substring",
                k_label: "substrString(_,_,_)_STRING-COMMON_String_String_Int_Int",
                k_hook: Some("STRING.substr"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "substrString" },
                argument_sorts: [String, Int, Int],
                result_sort: String,
                functional: true
            }
            /// `findString(haystack, needle, from)`, or -1 (`STRING.find`).
            StringFind {
                rust_module: string,
                rust_name: find,
                description: "string search",
                k_label: "findString(_,_,_)_STRING-COMMON_Int_String_String_Int",
                k_hook: Some("STRING.find"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "findString" },
                argument_sorts: [String, String, Int],
                result_sort: Int,
                functional: true
            }
            /// `chrChar`, the one-character string of a code point (`STRING.chr`).
            StringChr {
                rust_module: string,
                rust_name: chr,
                description: "code point to character",
                k_label: "chrChar(_)_STRING-COMMON_String_Int",
                k_hook: Some("STRING.chr"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "chrChar" },
                argument_sorts: [Int],
                result_sort: String,
                functional: true
            }
            /// `ordChar`, the code point of a one-character string (`STRING.ord`).
            StringOrd {
                rust_module: string,
                rust_name: ord,
                description: "character to code point",
                k_label: "ordChar(_)_STRING-COMMON_Int_String",
                k_hook: Some("STRING.ord"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "ordChar" },
                argument_sorts: [String],
                result_sort: Int,
                functional: true
            }
            /// `Int2String`, decimal (`STRING.int2string`).
            StringFromInt {
                rust_module: string,
                rust_name: from_int,
                description: "integer to decimal string",
                k_label: "Int2String(_)_STRING-COMMON_String_Int",
                k_hook: Some("STRING.int2string"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Int2String" },
                argument_sorts: [Int],
                result_sort: String,
                functional: true
            }
            /// `String2Int`, partial on non-numeric text (`STRING.string2int`).
            StringToInt {
                rust_module: string,
                rust_name: to_int,
                description: "decimal string to integer",
                k_label: "String2Int(_)_STRING-COMMON_Int_String",
                k_hook: Some("STRING.string2int"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "String2Int" },
                argument_sorts: [String],
                result_sort: Int,
                functional: true
            }
            /// `Bool2String`, defined by prelude equations.
            StringFromBool {
                rust_module: string,
                rust_name: from_bool,
                description: "Boolean to string",
                k_label: "Bool2String(_)_STRING-COMMON_String_Bool",
                k_hook: None,
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Bool2String" },
                argument_sorts: [Bool],
                result_sort: String,
                functional: true
            }
            /// `String2Bool`, defined by prelude equations.
            StringToBool {
                rust_module: string,
                rust_name: to_bool,
                description: "string to Boolean",
                k_label: "String2Bool(_)_STRING-COMMON_Bool_String",
                k_hook: None,
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "String2Bool" },
                argument_sorts: [String],
                result_sort: Bool,
                functional: true
            }
            /// `replaceAll(haystack, needle, replacement)` (`STRING.replaceAll`).
            StringReplaceAll {
                rust_module: string,
                rust_name: replace_all,
                description: "replace all string occurrences",
                k_label: "replaceAll(_,_,_)_STRING-COMMON_String_String_String_String",
                k_hook: Some("STRING.replaceAll"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "replaceAll" },
                argument_sorts: [String, String, String],
                result_sort: String,
                functional: true
            }
            /// `String2Base(s, base)` (`STRING.string2base`), partial on invalid radix or digits.
            StringToIntBase {
                rust_module: string,
                rust_name: to_int_base,
                description: "radix string to integer",
                k_label: "String2Base(_,_)_STRING-COMMON_Int_String_Int",
                k_hook: Some("STRING.string2base"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "String2Base" },
                argument_sorts: [String, Int],
                result_sort: Int,
                functional: true
            }
            /// `Base2String(n, base)` (`STRING.base2string`), partial on radix outside `2..=36`.
            StringFromIntBase {
                rust_module: string,
                rust_name: from_int_base,
                description: "integer to radix string",
                k_label: "Base2String(_,_)_STRING-COMMON_String_Int_Int",
                k_hook: Some("STRING.base2string"),
                k_module: "STRING",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Base2String" },
                argument_sorts: [Int, Int],
                result_sort: String,
                functional: true
            }
            /// `String2Bytes` (`BYTES.string2bytes`): one byte per code point, each below 256, as
            /// amendment AM-1 of k-rust's `docs/amendments.md` reads `domains.md`.
            BytesFromString {
                rust_module: bytes,
                rust_name: from_string,
                description: "string to bytes",
                k_label: "String2Bytes(_)_BYTES-HOOKED_Bytes_String",
                k_hook: Some("BYTES.string2bytes"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "String2Bytes" },
                argument_sorts: [String],
                result_sort: Bytes,
                functional: true
            }
            /// `Bytes2String` (`BYTES.bytes2string`): one code point per byte, as amendment AM-1 of
            /// k-rust's `docs/amendments.md` reads `domains.md`.
            BytesToString {
                rust_module: bytes,
                rust_name: to_string,
                description: "bytes to string",
                k_label: "Bytes2String(_)_BYTES-HOOKED_String_Bytes",
                k_hook: Some("BYTES.bytes2string"),
                k_module: "BYTES",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Bytes2String" },
                argument_sorts: [Bytes],
                result_sort: String,
                functional: true
            }
            /// `_==K_`, syntactic equality of terms of any sort (`KEQUAL.eq`).
            KEqualEq {
                rust_module: kequal,
                rust_name: eq,
                description: "term equality",
                k_label: "_==K_",
                k_hook: Some("KEQUAL.eq"),
                k_module: "K-EQUAL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ==K ", ""] },
                argument_sorts: [K, K],
                result_sort: Bool,
                functional: true
            }
            /// `_=/=K_`, syntactic inequality of terms of any sort (`KEQUAL.ne`).
            KEqualNe {
                rust_module: kequal,
                rust_name: ne,
                description: "term inequality",
                k_label: "_=/=K_",
                k_hook: Some("KEQUAL.ne"),
                k_module: "K-EQUAL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " =/=K ", ""] },
                argument_sorts: [K, K],
                result_sort: Bool,
                functional: true
            }
            /// `#if _ #then _ #else _ #fi` with symbol `ite`, sort-parametric in its
            /// branches (`KEQUAL.ite`). k-rust never evaluates the untaken branch but
            /// keeps its definedness as an obligation, which Java K's LLVM and Haskell
            /// backends drop (k-rust `docs/compatibility.md`, "Conditionals and Boolean
            /// connectives are strict").
            KEqualIte {
                rust_module: kequal,
                rust_name: ite,
                description: "sort-parametric conditional",
                k_label: "ite",
                k_hook: Some("KEQUAL.ite"),
                k_module: "K-EQUAL",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["#if ", " #then ", " #else ", " #fi"] },
                argument_sorts: [Bool, Parameter, Parameter],
                result_sort: Parameter,
                functional: true
            }
            /// `_+Float_` (`FLOAT.add`), rounding to nearest, ties to even, as its `smt-hook` states
            /// (`roundNearestTiesToEven`).
            FloatAdd {
                rust_module: float,
                rust_name: add,
                description: "floating-point addition",
                k_label: "_+Float__FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.add"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " +Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `_-Float_` (`FLOAT.sub`).
            FloatSub {
                rust_module: float,
                rust_name: sub,
                description: "floating-point subtraction",
                k_label: "_-Float__FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.sub"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " -Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `_*Float_` (`FLOAT.mul`).
            FloatMul {
                rust_module: float,
                rust_name: mul,
                description: "floating-point multiplication",
                k_label: "_*Float__FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.mul"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " *Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `_/Float_` (`FLOAT.div`).
            FloatDiv {
                rust_module: float,
                rust_name: div,
                description: "floating-point division",
                k_label: "_/Float__FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.div"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " /Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `--Float_`, sign negation (`FLOAT.neg`); `--Float 0.0` is `-0.0`.
            FloatNeg {
                rust_module: float,
                rust_name: neg,
                description: "floating-point negation",
                k_label: "--Float__FLOAT_Float_Float",
                k_hook: Some("FLOAT.neg"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["--Float ", ""] },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `_==Float_`, IEEE equality (`FLOAT.eq`): NaN equals nothing, and `0.0` equals `-0.0`.
            FloatEqual {
                rust_module: float,
                rust_name: eq,
                description: "floating-point equality",
                k_label: "_==Float_",
                k_hook: Some("FLOAT.eq"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " ==Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `_=/=Float_`, the negation of `==Float` (unhooked; defined in `FLOAT`).
            FloatNotEqual {
                rust_module: float,
                rust_name: ne,
                description: "floating-point inequality",
                k_label: "_=/=Float__FLOAT_Bool_Float_Float",
                k_hook: None,
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " =/=Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `_<Float_` (`FLOAT.lt`).
            FloatLess {
                rust_module: float,
                rust_name: lt,
                description: "floating-point less-than comparison",
                k_label: "_<Float__FLOAT_Bool_Float_Float",
                k_hook: Some("FLOAT.lt"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `_<=Float_` (`FLOAT.le`).
            FloatLessEqual {
                rust_module: float,
                rust_name: le,
                description: "floating-point less-than-or-equal comparison",
                k_label: "_<=Float__FLOAT_Bool_Float_Float",
                k_hook: Some("FLOAT.le"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " <=Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `_>Float_` (`FLOAT.gt`).
            FloatGreater {
                rust_module: float,
                rust_name: gt,
                description: "floating-point greater-than comparison",
                k_label: "_>Float__FLOAT_Bool_Float_Float",
                k_hook: Some("FLOAT.gt"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `_>=Float_` (`FLOAT.ge`).
            FloatGreaterEqual {
                rust_module: float,
                rust_name: ge,
                description: "floating-point greater-than-or-equal comparison",
                k_label: "_>=Float__FLOAT_Bool_Float_Float",
                k_hook: Some("FLOAT.ge"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Mixfix { pieces: &["", " >=Float ", ""] },
                argument_sorts: [Float, Float],
                result_sort: Bool,
                functional: true
            }
            /// `absFloat` (`FLOAT.abs`).
            FloatAbs {
                rust_module: float,
                rust_name: abs,
                description: "floating-point absolute value",
                k_label: "absFloat(_)_FLOAT_Float_Float",
                k_hook: Some("FLOAT.abs"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "absFloat" },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `floorFloat` (`FLOAT.floor`).
            FloatFloor {
                rust_module: float,
                rust_name: floor,
                description: "round toward negative infinity",
                k_label: "floorFloat(_)_FLOAT_Float_Float",
                k_hook: Some("FLOAT.floor"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "floorFloat" },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `ceilFloat` (`FLOAT.ceil`).
            FloatCeil {
                rust_module: float,
                rust_name: ceil,
                description: "round toward positive infinity",
                k_label: "ceilFloat(_)_FLOAT_Float_Float",
                k_hook: Some("FLOAT.ceil"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "ceilFloat" },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `truncFloat` (`FLOAT.trunc`).
            FloatTrunc {
                rust_module: float,
                rust_name: trunc,
                description: "round toward zero",
                k_label: "truncFloat(_)_FLOAT_Float_Float",
                k_hook: Some("FLOAT.trunc"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "truncFloat" },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `roundFloat(f, precision, exponentBits)` (`FLOAT.round`).
            FloatRound {
                rust_module: float,
                rust_name: round,
                description: "round to a precision and exponent range",
                k_label: "roundFloat(_,_,_)_FLOAT_Float_Float_Int_Int",
                k_hook: Some("FLOAT.round"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "roundFloat" },
                argument_sorts: [Float, Int, Int],
                result_sort: Float,
                functional: true
            }
            /// `rootFloat(f, n)`, the n-th root (`FLOAT.root`).
            FloatRoot {
                rust_module: float,
                rust_name: root,
                description: "floating-point n-th root",
                k_label: "rootFloat(_,_)_FLOAT_Float_Float_Int",
                k_hook: Some("FLOAT.root"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "rootFloat" },
                argument_sorts: [Float, Int],
                result_sort: Float,
                functional: true
            }
            /// `sqrtFloat`, `rootFloat(f, 2)` (unhooked; defined in `FLOAT`).
            FloatSqrt {
                rust_module: float,
                rust_name: sqrt,
                description: "floating-point square root",
                k_label: "sqrtFloat(_)_FLOAT_Float_Float",
                k_hook: None,
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "sqrtFloat" },
                argument_sorts: [Float],
                result_sort: Float,
                functional: true
            }
            /// `minFloat` (`FLOAT.min`).
            FloatMin {
                rust_module: float,
                rust_name: min,
                description: "floating-point minimum",
                k_label: "minFloat(_,_)_FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.min"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "minFloat" },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `maxFloat` (`FLOAT.max`).
            FloatMax {
                rust_module: float,
                rust_name: max,
                description: "floating-point maximum",
                k_label: "maxFloat(_,_)_FLOAT_Float_Float_Float",
                k_hook: Some("FLOAT.max"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "maxFloat" },
                argument_sorts: [Float, Float],
                result_sort: Float,
                functional: true
            }
            /// `isNaN` (`FLOAT.isNaN`).
            FloatIsNan {
                rust_module: float,
                rust_name: is_nan,
                description: "not-a-number test",
                k_label: "isNaN(_)_FLOAT_Bool_Float",
                k_hook: Some("FLOAT.isNaN"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "isNaN" },
                argument_sorts: [Float],
                result_sort: Bool,
                functional: true
            }
            /// `isInfinite` (unhooked; defined in `FLOAT`).
            FloatIsInfinite {
                rust_module: float,
                rust_name: is_infinite,
                description: "infinity test",
                k_label: "isInfinite(_)_FLOAT_Bool_Float",
                k_hook: None,
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "isInfinite" },
                argument_sorts: [Float],
                result_sort: Bool,
                functional: true
            }
            /// `signFloat`, true when the sign bit is set (`FLOAT.sign`).
            FloatSign {
                rust_module: float,
                rust_name: sign,
                description: "sign bit",
                k_label: "signFloat(_)_FLOAT_Bool_Float",
                k_hook: Some("FLOAT.sign"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "signFloat" },
                argument_sorts: [Float],
                result_sort: Bool,
                functional: true
            }
            /// `precisionFloat` (`FLOAT.precision`).
            FloatPrecision {
                rust_module: float,
                rust_name: precision,
                description: "bits of precision",
                k_label: "precisionFloat(_)_FLOAT_Int_Float",
                k_hook: Some("FLOAT.precision"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "precisionFloat" },
                argument_sorts: [Float],
                result_sort: Int,
                functional: true
            }
            /// `exponentBitsFloat` (`FLOAT.exponentBits`).
            FloatExponentBits {
                rust_module: float,
                rust_name: exponent_bits,
                description: "bits of exponent range",
                k_label: "exponentBitsFloat(_)_FLOAT_Int_Float",
                k_hook: Some("FLOAT.exponentBits"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "exponentBitsFloat" },
                argument_sorts: [Float],
                result_sort: Int,
                functional: true
            }
            /// `maxValueFloat(precision, exponentBits)` (`FLOAT.maxValue`).
            FloatMaxValue {
                rust_module: float,
                rust_name: max_value,
                description: "largest finite value of a format",
                k_label: "maxValueFloat(_,_)_FLOAT_Float_Int_Int",
                k_hook: Some("FLOAT.maxValue"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "maxValueFloat" },
                argument_sorts: [Int, Int],
                result_sort: Float,
                functional: true
            }
            /// `Int2Float(i, precision, exponentBits)` (`FLOAT.int2float`).
            FloatFromInt {
                rust_module: float,
                rust_name: from_int,
                description: "integer to float",
                k_label: "Int2Float(_,_,_)_FLOAT_Float_Int_Int_Int",
                k_hook: Some("FLOAT.int2float"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Int2Float" },
                argument_sorts: [Int, Int, Int],
                result_sort: Float,
                functional: true
            }
            /// `Float2Int` (`FLOAT.float2int`), the nearest integer; `domains.md` names no rule for a
            /// tie, so a tie is open: k-rust rounds it to even and marks the run.
            FloatToInt {
                rust_module: float,
                rust_name: to_int,
                description: "float to integer",
                k_label: "Float2Int(_)_FLOAT_Int_Float",
                k_hook: Some("FLOAT.float2int"),
                k_module: "FLOAT",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "Float2Int" },
                argument_sorts: [Float],
                result_sort: Int,
                functional: true
            }
            /// `#write(fd, value)` (`IO.write`): writes a string to a file descriptor
            /// and evaluates to `.K`; impure, so only a committed rewrite performs it.
            IoWrite {
                rust_module: io,
                rust_name: write,
                description: "write a string to a file descriptor",
                k_label: "#write(_,_)_K-IO_K_Int_String",
                k_hook: Some("IO.write"),
                k_module: "K-IO",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "#write" },
                argument_sorts: [Int, String],
                result_sort: K,
                functional: true
            }
            /// `#putc(fd, value)` (`IO.putc`): writes one byte to a file descriptor
            /// and evaluates to `.K`.
            IoPutc {
                rust_module: io,
                rust_name: putc,
                description: "write one byte to a file descriptor",
                k_label: "#putc(_,_)_K-IO_K_Int_Int",
                k_hook: Some("IO.putc"),
                k_module: "K-IO",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "#putc" },
                argument_sorts: [Int, Int],
                result_sort: K,
                functional: true
            }
            /// `#log(value)` (`IO.logString`): writes a line to the backend's log
            /// (k-rust prints it to standard error) and evaluates to `.K`.
            IoLog {
                rust_module: io,
                rust_name: log,
                description: "log a string",
                k_label: "#log",
                k_hook: Some("IO.logString"),
                k_module: "K-IO",
                k_notation: $crate::BuiltinOperationNotation::Call { name: "#log" },
                argument_sorts: [String],
                result_sort: K,
                functional: true
            }
        }
    };
}

macro_rules! define_builtin_operations {
    ($( $(#[$meta:meta])* $variant:ident {
        rust_module: $module:ident,
        rust_name: $name:ident,
        description: $description:literal,
        k_label: $label:literal,
        k_hook: $hook:expr,
        k_module: $k_module:literal,
        k_notation: $notation:expr,
        argument_sorts: [$($argument:ident),* $(,)?],
        result_sort: $result:ident,
        functional: $functional:literal
    })*) => {
        /// Exact compiler-provided operation identities for the pinned K 7.1.337
        /// `INT`, `BOOL`, and selected `BYTES` builtins used by qualified semantics.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum BuiltinOperation {
            $($(#[$meta])* $variant,)*
        }

        impl BuiltinOperation {
            /// Complete protocol catalog in stable semantic order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned operation specification.
            #[must_use]
            pub const fn spec(self) -> &'static BuiltinOperationSpec {
                match self {
                    $(Self::$variant => {
                        const SPEC: BuiltinOperationSpec = BuiltinOperationSpec {
                            rust_module: stringify!($module),
                            rust_name: stringify!($name),
                            description: $description,
                            k_label: $label,
                            k_hook: $hook,
                            k_module: $k_module,
                            k_notation: $notation,
                            argument_sorts: &[$($crate::__krs_operation_sort!($argument)),*],
                            result_sort: $crate::__krs_operation_sort!($result),
                            functional: $functional,
                        };
                        &SPEC
                    },)*
                }
            }

            /// Returns the result sort from the pinned builtin signature.
            #[must_use]
            pub const fn result_sort(self) -> OperationSort {
                self.spec().result_sort
            }

            /// Whether this pinned builtin is a K function and may root a simplifier lemma.
            #[must_use]
            pub const fn is_functional(self) -> bool {
                self.spec().functional
            }

            /// Returns the ordered argument sorts from the pinned builtin signature.
            #[must_use]
            pub const fn argument_sorts(self) -> &'static [OperationSort] {
                self.spec().argument_sorts
            }

            /// Whether the signature is sort-parametric or takes a `K` argument,
            /// so its sorts at a use site are not fixed by the catalog.
            #[must_use]
            pub const fn is_sort_generic(self) -> bool {
                let spec = self.spec();
                if spec.result_sort.builtin().is_none() {
                    return true;
                }
                let mut index = 0;
                while index < spec.argument_sorts.len() {
                    if spec.argument_sorts[index].builtin().is_none() {
                        return true;
                    }
                    index += 1;
                }
                false
            }
        }

        const _: () = {
            $(if let BuiltinOperationNotation::Mixfix { pieces } = BuiltinOperation::$variant.spec().k_notation {
                assert!(pieces.len() == BuiltinOperation::$variant.spec().argument_sorts.len() + 1);
            })*
        };
    };
}

__krs_builtin_operation_catalog!(define_builtin_operations);

impl BuiltinOperation {
    /// Whether the pinned prelude gives the operation an SMT translation
    /// (`smt-hook` or `smtlib`), so Z3 can see it in an `smt_lemma` (KF-043).
    ///
    /// The krs-k-rust catalog test checks this against the prepared prelude.
    #[must_use]
    pub const fn has_smt_translation(self) -> bool {
        matches!(
            self,
            Self::IntAdd
                | Self::IntSub
                | Self::IntMul
                | Self::IntTDiv
                | Self::IntMod
                | Self::IntPowMod
                | Self::IntShiftRight
                | Self::IntShiftLeft
                | Self::IntBitAnd
                | Self::IntBitXor
                | Self::IntBitOr
                | Self::IntGreaterEqual
                | Self::IntGreater
                | Self::IntLessEqual
                | Self::IntLess
                | Self::IntEqual
                | Self::IntNotEqual
                | Self::BoolNot
                | Self::BoolEqual
                | Self::BoolNotEqual
                | Self::BoolAnd
                | Self::BoolOr
                | Self::BytesLength
                | Self::IntTMod
                | Self::IntEDiv
                | Self::IntPow
                | Self::IntBitNot
                | Self::IntMin
                | Self::IntMax
                | Self::IntAbs
                | Self::BoolXor
                | Self::BoolImplies
                | Self::BoolAndThen
                | Self::BoolOrElse
                | Self::KEqualEq
                | Self::KEqualNe
                | Self::KEqualIte
                | Self::FloatAdd
                | Self::FloatSub
                | Self::FloatMul
                | Self::FloatDiv
                | Self::FloatNeg
                | Self::FloatEqual
                | Self::FloatNotEqual
                | Self::FloatLess
                | Self::FloatLessEqual
                | Self::FloatGreater
                | Self::FloatGreaterEqual
                | Self::FloatAbs
                | Self::FloatMin
                | Self::FloatMax
                | Self::FloatIsNan
        )
    }
}

/// What a Bool-valued builtin states when it is a conjunct of a rule's
/// `requires`, read without evaluating its operands: the facts the overlap
/// check uses to decide that two guards cannot both hold.
///
/// Every operation whose catalog result sort is `Bool` has a meaning other
/// than [`GuardMeaning::NonBoolean`], and only those do; a compile-time
/// assertion below enforces it, so a new Bool-valued builtin cannot be added
/// without deciding what it states.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuardMeaning {
    /// The catalog result sort is not `Bool`.
    NonBoolean,
    /// `notBool g`: holds exactly when its one operand is false.
    Negation,
    /// `andBool` and `andThenBool`: hold exactly when both operands hold.
    Conjunction,
    /// `orBool` and `orElseBool`: hold exactly when an operand holds.
    Disjunction,
    /// `impliesBool`: holds unless the first operand holds and the second
    /// does not.
    Implication,
    /// A binary relation literal; see [`RelationLiteral`].
    Relation(RelationLiteral),
    /// Bool-valued, with no complement among the builtins and no literal
    /// evaluation; the text says why.
    Opaque(&'static str),
}

/// `op(a, b)` read as a literal of a canonical relation `R`: it holds exactly
/// when `R(a, b)` (or `R(b, a)` when `swapped`) holds, if `positive`, or
/// exactly when it does not hold, otherwise.
///
/// Two literals of one relation on the same operands with opposite polarity
/// are complements, so no valuation satisfies both.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelationLiteral {
    /// The canonical relation, itself a positive, unswapped literal of itself.
    pub relation: BuiltinOperation,
    /// Whether the operands are read in reverse order.
    pub swapped: bool,
    /// Whether the literal is the relation (true) or its negation (false).
    pub positive: bool,
    /// Whether the relation is symmetric, so operand order never matters.
    pub symmetric: bool,
}

const fn relation(
    relation: BuiltinOperation,
    swapped: bool,
    positive: bool,
    symmetric: bool,
) -> GuardMeaning {
    GuardMeaning::Relation(RelationLiteral {
        relation,
        swapped,
        positive,
        symmetric,
    })
}

/// A strict total order `<`: `a < b`, `a > b` (`b < a`), `a >= b`
/// (`not a < b`, by totality) and `a <= b` (`not b < a`).
const fn order(less: BuiltinOperation, swapped: bool, positive: bool) -> GuardMeaning {
    relation(less, swapped, positive, false)
}

/// An equality and its negation; equality is symmetric.
const fn equality(equal: BuiltinOperation, positive: bool) -> GuardMeaning {
    relation(equal, false, positive, true)
}

impl BuiltinOperation {
    /// What the operation states as a guard conjunct (see [`GuardMeaning`]).
    ///
    /// Each classification follows from the operation's definition:
    /// `=/=Int`, `=/=Bool`, `=/=String`, `=/=K` and `=/=Float` are defined
    /// as `notBool` of the matching equality, and `xorBool` is `=/=Bool` by
    /// its truth table. `<Int` and `<String` (lexicographic on code points)
    /// are strict total orders, so `>=` is the negation of `<` and `<=` the
    /// negation of the converse. IEEE 754 `<Float` is not total: with a NaN
    /// operand `a <Float b` and `a >=Float b` are both false, so neither is
    /// the negation of the other and the Float orders are opaque.
    #[must_use]
    pub const fn guard_meaning(self) -> GuardMeaning {
        const FLOAT_ORDER: &str = "IEEE 754 order is partial: with a NaN operand a comparison \
                                   and its converse-negation are both false, so neither is \
                                   the negation of the other";
        const PREDICATE: &str = "a predicate no builtin complements";
        match self {
            Self::IntLess => order(Self::IntLess, false, true),
            Self::IntGreater => order(Self::IntLess, true, true),
            Self::IntGreaterEqual => order(Self::IntLess, false, false),
            Self::IntLessEqual => order(Self::IntLess, true, false),
            Self::IntEqual => equality(Self::IntEqual, true),
            Self::IntNotEqual => equality(Self::IntEqual, false),
            Self::StringLess => order(Self::StringLess, false, true),
            Self::StringGreater => order(Self::StringLess, true, true),
            Self::StringGreaterEqual => order(Self::StringLess, false, false),
            Self::StringLessEqual => order(Self::StringLess, true, false),
            Self::StringEqual => equality(Self::StringEqual, true),
            Self::StringNotEqual => equality(Self::StringEqual, false),
            Self::BoolEqual => equality(Self::BoolEqual, true),
            Self::BoolNotEqual | Self::BoolXor => equality(Self::BoolEqual, false),
            Self::KEqualEq => equality(Self::KEqualEq, true),
            Self::KEqualNe => equality(Self::KEqualEq, false),
            Self::FloatEqual => equality(Self::FloatEqual, true),
            Self::FloatNotEqual => equality(Self::FloatEqual, false),
            Self::BoolNot => GuardMeaning::Negation,
            Self::BoolAnd | Self::BoolAndThen => GuardMeaning::Conjunction,
            Self::BoolOr | Self::BoolOrElse => GuardMeaning::Disjunction,
            Self::BoolImplies => GuardMeaning::Implication,
            Self::FloatLess
            | Self::FloatLessEqual
            | Self::FloatGreater
            | Self::FloatGreaterEqual => GuardMeaning::Opaque(FLOAT_ORDER),
            Self::IntDivides | Self::FloatIsNan | Self::FloatIsInfinite | Self::FloatSign => {
                GuardMeaning::Opaque(PREDICATE)
            }
            Self::StringToBool => {
                GuardMeaning::Opaque("a partial conversion, defined only on \"true\" and \"false\"")
            }
            _ => GuardMeaning::NonBoolean,
        }
    }
}

impl BuiltinOperation {
    /// Whether the operation has a value on every argument of its sorts.
    ///
    /// `false` also when totality is not established here, so a reader that
    /// needs a defined term (the coverage lint's guard reading) stays sound.
    /// Excluded: every operation whose [`Self::domain`] is not total (division
    /// by zero, a negative shift, an index outside the bytes, ..), and the
    /// polymorphic `#if` and `Bytes2String`, whose values these readers do not
    /// compute.
    #[must_use]
    pub const fn is_total(self) -> bool {
        matches!(
            self,
            Self::IntAdd
                | Self::IntSub
                | Self::IntMul
                | Self::IntBitAnd
                | Self::IntBitXor
                | Self::IntBitOr
                | Self::IntBitNot
                | Self::IntMin
                | Self::IntMax
                | Self::IntAbs
                | Self::IntLess
                | Self::IntLessEqual
                | Self::IntGreater
                | Self::IntGreaterEqual
                | Self::IntEqual
                | Self::IntNotEqual
                | Self::BoolNot
                | Self::BoolEqual
                | Self::BoolNotEqual
                | Self::BoolAnd
                | Self::BoolOr
                | Self::BoolXor
                | Self::BoolImplies
                | Self::BoolAndThen
                | Self::BoolOrElse
                | Self::BytesLength
                | Self::BytesEmpty
                | Self::BytesConcat
                | Self::BytesReverse
                | Self::BytesToInt
                | Self::BytesLittleEndian
                | Self::BytesBigEndian
                | Self::BytesSigned
                | Self::BytesUnsigned
                | Self::StringConcat
                | Self::StringEqual
                | Self::StringNotEqual
                | Self::StringLess
                | Self::StringLessEqual
                | Self::StringGreater
                | Self::StringGreaterEqual
                | Self::StringLength
                | Self::StringFromInt
                | Self::StringFromBool
                | Self::StringReplaceAll
                | Self::KEqualEq
                | Self::KEqualNe
        )
    }
}

impl MapOperation {
    /// Whether the operation has a value on every operand of its sorts.
    ///
    /// Lookup is undefined for an absent key, and a term of several items,
    /// or a concatenation, is undefined when two of its keys are equal.
    #[must_use]
    pub const fn is_total(self) -> bool {
        matches!(
            self,
            Self::Empty
                | Self::Update
                | Self::InKeys
                | Self::Remove
                | Self::RemoveAll
                | Self::Keys
                | Self::KeysList
                | Self::Values
                | Self::Size
                | Self::UpdateAll
                | Self::GetOrDefault
        )
    }
}

impl MapOperation {
    /// Whether the operation builds a map rather than computing from one: the unit and the
    /// items, the constructors of the map's algebra. A term they make is a value, which
    /// evaluation leaves as written, so no simplification is rooted at one; every other
    /// operation is a function of the map.
    #[must_use]
    pub const fn builds_collection(self) -> bool {
        matches!(self, Self::Empty | Self::Item)
    }
}

impl ListOperation {
    /// Whether the operation has a value on every operand of its sorts.
    ///
    /// Indexed lookup, update, range and region replacement are undefined
    /// out of range, and `makeList` for a negative length.
    #[must_use]
    pub const fn is_total(self) -> bool {
        matches!(
            self,
            Self::Empty | Self::Item | Self::Concat | Self::Size | Self::Contains
        )
    }
}

impl ListOperation {
    /// Whether the operation builds a list rather than computing from one: the unit, the
    /// element and the concatenation, the constructors of the list's algebra. A term they make
    /// is a value, which evaluation leaves as written, so no simplification is rooted at one;
    /// every other operation is a function of the list.
    #[must_use]
    pub const fn builds_collection(self) -> bool {
        matches!(self, Self::Empty | Self::Item | Self::Concat)
    }
}

impl SetOperation {
    /// Whether the operation has a value on every operand of its sorts.
    ///
    /// Concatenation is defined only on disjoint operands, and `Set2List`
    /// fixes no element order, so neither is counted.
    #[must_use]
    pub const fn is_total(self) -> bool {
        matches!(
            self,
            Self::Empty
                | Self::Item
                | Self::Union
                | Self::Contains
                | Self::Difference
                | Self::Intersect
                | Self::Size
                | Self::IsSubset
                | Self::FromList
        )
    }
}

impl SetOperation {
    /// Whether the operation builds a set rather than computing from one: the unit, the element
    /// and the concatenation of disjoint sets, the constructors of the set's algebra. A term
    /// they make is a value, which evaluation leaves as written, so no simplification is rooted
    /// at one; every other operation, the union included, is a function of the set.
    #[must_use]
    pub const fn builds_collection(self) -> bool {
        matches!(self, Self::Empty | Self::Item | Self::Concat)
    }
}

/// A term a [`DomainFact`] reads, over the operands of the operation whose domain it states,
/// numbered in the catalog's operand order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainTerm {
    /// The operand at this position.
    Operand(usize),
    /// An `Int` literal.
    Int(i64),
    /// The length of the operand at this position: `lengthBytes` of a `Bytes`, `lengthString`
    /// of a `String`, `size` of a `List`. A length is never negative.
    Length(usize),
    /// `left -Int right`.
    Difference(&'static DomainTerm, &'static DomainTerm),
    /// `left +Int right`.
    Sum(&'static DomainTerm, &'static DomainTerm),
}

/// One Bool fact of an operation's domain ([`OperationDomain`]), over its operands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainFact {
    /// `left <Int right`.
    Less(DomainTerm, DomainTerm),
    /// `left <=Int right`.
    AtMost(DomainTerm, DomainTerm),
    /// `left ==Int right`.
    Equal(DomainTerm, DomainTerm),
    /// `term =/=Int 0`.
    NonZero(DomainTerm),
    /// `key in_keys(map)`: the operand at `key` is a key of the map at `map`.
    KeyOf {
        /// The key's position.
        key: usize,
        /// The map's position.
        map: usize,
    },
    /// `intersectSet(left, right) ==K .Set`: the two sets share no element.
    Disjoint {
        /// The left set's position.
        left: usize,
        /// The right set's position.
        right: usize,
    },
    /// `operand ==String t1 orElseBool operand ==String t2 ..`: the operand is one of the texts.
    OneOf {
        /// The `String` operand's position.
        operand: usize,
        /// The texts it may be.
        texts: &'static [&'static str],
    },
}

/// A bound of one operand by a constant, the form of a [`DomainFact`] that a reader of Int
/// guards reads (the coverage lint, the overlap check's evaluation).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperandBound {
    /// The operand is not zero.
    NonZero,
    /// The operand is at least the constant.
    AtLeast(i64),
    /// The operand is at most the constant.
    AtMost(i64),
}

impl DomainFact {
    /// The fact as a bound of one operand by a constant, `(position, bound)`, or `None` for a
    /// fact of another form.
    #[must_use]
    pub const fn operand_bound(self) -> Option<(usize, OperandBound)> {
        match self {
            Self::NonZero(DomainTerm::Operand(operand)) => Some((operand, OperandBound::NonZero)),
            Self::AtMost(DomainTerm::Int(least), DomainTerm::Operand(operand)) => {
                Some((operand, OperandBound::AtLeast(least)))
            }
            Self::Less(DomainTerm::Int(below), DomainTerm::Operand(operand)) => {
                Some((operand, OperandBound::AtLeast(below + 1)))
            }
            Self::AtMost(DomainTerm::Operand(operand), DomainTerm::Int(most)) => {
                Some((operand, OperandBound::AtMost(most)))
            }
            Self::Less(DomainTerm::Operand(operand), DomainTerm::Int(above)) => {
                Some((operand, OperandBound::AtMost(above - 1)))
            }
            _ => None,
        }
    }
}

/// Where an operation has a value, as KRS states it: the one statement every reader of a
/// builtin's definedness reads, the condition guard that tests a partial construct before a
/// sentence evaluates it (`krs_ir_levels::definedness`), the coverage lint's guard reading and
/// the overlap check's evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperationDomain {
    /// A value wherever its operands have one.
    Total,
    /// A value exactly where every fact holds, in the order a test states them (an operand's
    /// range before a fact that reads it as an index).
    Where(&'static [DomainFact]),
    /// Partial on some operands, or not shown total, with no condition a sentence states
    /// before it: the text says why. A condition that evaluates it tests nothing for it, so
    /// where it has no value the routes may still disagree (an LLVM run aborts).
    Untested(&'static str),
}

/// The domain facts the constant tables below share.
mod domain {
    use super::{DomainFact, DomainTerm};

    const fn operand(position: usize) -> DomainTerm {
        DomainTerm::Operand(position)
    }

    /// `0 <=Int operand`.
    pub(super) const fn natural(position: usize) -> DomainFact {
        DomainFact::AtMost(DomainTerm::Int(0), operand(position))
    }

    pub(super) const NONZERO_DIVISOR: [DomainFact; 1] = [DomainFact::NonZero(operand(1))];
    pub(super) const NATURAL_AMOUNT: [DomainFact; 1] = [natural(1)];
    /// `0 <=Int i`, `i <Int length(s)`: an index of the operand at 0, from its start.
    pub(super) const INDEX: [DomainFact; 2] = [
        natural(1),
        DomainFact::Less(operand(1), DomainTerm::Length(0)),
    ];
    /// `0 <=Int start`, `start <=Int end`, `end <=Int length(s)`: a range of the operand at 0.
    pub(super) const RANGE: [DomainFact; 3] = [
        natural(1),
        DomainFact::AtMost(operand(1), operand(2)),
        DomainFact::AtMost(operand(2), DomainTerm::Length(0)),
    ];
    /// `0 <=Int length`, `0 <=Int value`, `value <=Int 255`: a length and a byte value.
    pub(super) const PAD: [DomainFact; 3] = [
        natural(1),
        natural(2),
        DomainFact::AtMost(operand(2), DomainTerm::Int(255)),
    ];
    /// `0 <=Int i`, `i +Int length(src) <=Int length(dest)`: a region of the operand at 0 that
    /// the operand at 2 replaces.
    pub(super) const REGION: [DomainFact; 2] = [
        natural(1),
        DomainFact::AtMost(
            DomainTerm::Sum(&DomainTerm::Operand(1), &DomainTerm::Length(2)),
            DomainTerm::Length(0),
        ),
    ];
}

impl BuiltinOperation {
    /// Where the operation has a value ([`OperationDomain`]), from its meaning.
    ///
    /// - Truncating and Euclidean division and remainder have no value for a zero divisor, and
    ///   `_dividesInt_`, which is `I2 %Int I1 ==Int 0`, none for a zero `I1`.
    /// - A shift by a negative amount and a power with a negative exponent have none (KRS's
    ///   guard reading, [`OperandBound`], counts the exponent's sign alone), nor `^%Int` with a
    ///   negative exponent or a zero modulus, nor `log2Int` of a number below 1.
    /// - `bitRangeInt(I, IDX, LEN)` is `(I >>Int IDX) modInt (1 <<Int LEN)`, with a value for a
    ///   non-negative index and length; `signExtendBitRangeInt` also shifts by `LEN -Int 1`, so
    ///   its length is at least 1.
    /// - A byte read or update is at an index of the bytes, counted from the start, and an
    ///   update writes a byte value (`0` to `255`); a substring is a range of the bytes or the
    ///   string (`0 <= start <= end <= length`); padding takes a non-negative length and a byte
    ///   value; `replaceAtBytes(dest, i, src)` replaces a region of `dest` from a non-negative
    ///   `i`; `Int2Bytes(len, v, e)` a non-negative length.
    /// - `findString` searches from a position of the haystack, `0` to its length included (the
    ///   empty needle occurs at the end); `chrChar` takes a code point, `0` to `0x10FFFF`;
    ///   `ordChar` a string of one code point; `String2Bool` the text `"true"` or `"false"`.
    /// - `String2Int` has a value on a decimal integer's text only, which no builtin tests, so
    ///   it is untested; so are the operations defined by the prelude's equations alone, every
    ///   Float operation, whose domain KRS does not state, and I/O, whose value is its effect.
    #[must_use]
    pub const fn domain(self) -> OperationDomain {
        use domain::{INDEX, NATURAL_AMOUNT, NONZERO_DIVISOR, PAD, RANGE, REGION, natural};
        const POW_MOD: [DomainFact; 2] = [DomainFact::NonZero(DomainTerm::Operand(2)), natural(1)];
        const LOG2: [DomainFact; 1] =
            [DomainFact::Less(DomainTerm::Int(0), DomainTerm::Operand(0))];
        const DIVIDES: [DomainFact; 1] = [DomainFact::NonZero(DomainTerm::Operand(0))];
        const BIT_RANGE: [DomainFact; 2] = [natural(1), natural(2)];
        const SIGN_EXTEND: [DomainFact; 2] = [
            natural(1),
            DomainFact::AtMost(DomainTerm::Int(1), DomainTerm::Operand(2)),
        ];
        const BYTE_UPDATE: [DomainFact; 4] = [
            natural(1),
            DomainFact::Less(DomainTerm::Operand(1), DomainTerm::Length(0)),
            natural(2),
            DomainFact::AtMost(DomainTerm::Operand(2), DomainTerm::Int(255)),
        ];
        const LENGTH: [DomainFact; 1] = [natural(0)];
        const FIND: [DomainFact; 2] = [
            natural(2),
            DomainFact::AtMost(DomainTerm::Operand(2), DomainTerm::Length(0)),
        ];
        const CODE_POINT: [DomainFact; 2] = [
            natural(0),
            DomainFact::AtMost(DomainTerm::Operand(0), DomainTerm::Int(0x0010_FFFF)),
        ];
        const ONE_CODE_POINT: [DomainFact; 1] =
            [DomainFact::Equal(DomainTerm::Length(0), DomainTerm::Int(1))];
        const BOOLEAN_TEXT: [DomainFact; 1] = [DomainFact::OneOf {
            operand: 0,
            texts: &["true", "false"],
        }];
        const RADIX: [DomainFact; 2] = [
            DomainFact::AtMost(DomainTerm::Int(2), DomainTerm::Operand(1)),
            DomainFact::AtMost(DomainTerm::Operand(1), DomainTerm::Int(36)),
        ];
        match self {
            Self::IntTDiv | Self::IntTMod | Self::IntEDiv | Self::IntMod => {
                OperationDomain::Where(&NONZERO_DIVISOR)
            }
            Self::IntDivides => OperationDomain::Where(&DIVIDES),
            Self::IntShiftLeft | Self::IntShiftRight | Self::IntPow => {
                OperationDomain::Where(&NATURAL_AMOUNT)
            }
            Self::IntPowMod => OperationDomain::Where(&POW_MOD),
            Self::IntLog2 => OperationDomain::Where(&LOG2),
            Self::IntBitRange => OperationDomain::Where(&BIT_RANGE),
            Self::IntSignExtendBitRange => OperationDomain::Where(&SIGN_EXTEND),
            Self::BytesGet => OperationDomain::Where(&INDEX),
            Self::BytesUpdate => OperationDomain::Where(&BYTE_UPDATE),
            Self::BytesSubstring | Self::StringSubstring => OperationDomain::Where(&RANGE),
            Self::BytesPadRight | Self::BytesPadLeft => OperationDomain::Where(&PAD),
            Self::BytesReplaceAt => OperationDomain::Where(&REGION),
            Self::BytesFromInt => OperationDomain::Where(&LENGTH),
            Self::StringFind => OperationDomain::Where(&FIND),
            Self::StringChr => OperationDomain::Where(&CODE_POINT),
            Self::StringOrd => OperationDomain::Where(&ONE_CODE_POINT),
            Self::StringToBool => OperationDomain::Where(&BOOLEAN_TEXT),
            Self::StringFromIntBase => OperationDomain::Where(&RADIX),
            Self::StringToInt => OperationDomain::Untested(
                "defined on a decimal integer's text only, which no builtin tests",
            ),
            Self::StringToIntBase => OperationDomain::Untested(
                "defined on a radix integer's text with base in 2..=36 only, which no builtin tests",
            ),
            Self::BytesFromIntNoLen | Self::BytesFromString => OperationDomain::Untested(
                "defined by the prelude's equations, whose domain KRS does not restate",
            ),
            Self::IoWrite | Self::IoPutc | Self::IoLog => {
                OperationDomain::Untested("an I/O hook, whose value is its effect")
            }
            // `#if` is a function of its three operands, defined where each is, and
            // `Bytes2String` gives each byte its code point.
            Self::KEqualIte | Self::BytesToString => OperationDomain::Total,
            _ if self.is_total() => OperationDomain::Total,
            _ => OperationDomain::Untested("a Float operation, whose domain KRS does not state"),
        }
    }
}

impl MapOperation {
    /// Where the operation has a value ([`OperationDomain`]): a lookup at a key of the map. A
    /// juxtaposition of items is undefined where two keys are equal; KRS builds a map of several
    /// entries by updates, so the items it evaluates are one entry.
    #[must_use]
    pub const fn domain(self) -> OperationDomain {
        const KEY: [DomainFact; 1] = [DomainFact::KeyOf { key: 1, map: 0 }];
        match self {
            Self::Get => OperationDomain::Where(&KEY),
            _ => OperationDomain::Total,
        }
    }
}

impl ListOperation {
    /// Where the operation has a value ([`OperationDomain`]):
    ///
    /// - a read `L [ I ]` at an index of the list, a negative one counting from the end
    ///   (`-size(L) <= I < size(L)`);
    /// - an update `L [ I <- V ]` at an index from the start (`0 <= I < size(L)`), for which KRS
    ///   states no counting from the end;
    /// - `makeList(N, V)` of a non-negative length;
    /// - `range(L, F, B)` trimming counts the list holds (`0 <= F`, `0 <= B`, `F + B <= size(L)`);
    /// - `updateList(L, I, R)` replacing a region from a non-negative `I` (`I + size(R) <=
    ///   size(L)`).
    #[must_use]
    pub const fn domain(self) -> OperationDomain {
        use domain::{REGION, natural};
        const READ: [DomainFact; 2] = [
            DomainFact::Less(DomainTerm::Operand(1), DomainTerm::Length(0)),
            DomainFact::AtMost(
                DomainTerm::Difference(&DomainTerm::Int(0), &DomainTerm::Length(0)),
                DomainTerm::Operand(1),
            ),
        ];
        const UPDATE: [DomainFact; 2] = [
            DomainFact::Less(DomainTerm::Operand(1), DomainTerm::Length(0)),
            natural(1),
        ];
        const MAKE: [DomainFact; 1] = [natural(0)];
        const TRIM: [DomainFact; 3] = [
            natural(1),
            natural(2),
            DomainFact::AtMost(
                DomainTerm::Sum(&DomainTerm::Operand(1), &DomainTerm::Operand(2)),
                DomainTerm::Length(0),
            ),
        ];
        match self {
            Self::Get => OperationDomain::Where(&READ),
            Self::Update => OperationDomain::Where(&UPDATE),
            Self::Make => OperationDomain::Where(&MAKE),
            Self::Range => OperationDomain::Where(&TRIM),
            Self::UpdateAll => OperationDomain::Where(&REGION),
            _ => OperationDomain::Total,
        }
    }
}

impl SetOperation {
    /// Where the operation has a value ([`OperationDomain`]): a concatenation of disjoint sets.
    /// `Set2List` has a value, whose element order KRS does not fix.
    #[must_use]
    pub const fn domain(self) -> OperationDomain {
        const DISJOINT: [DomainFact; 1] = [DomainFact::Disjoint { left: 0, right: 1 }];
        match self {
            Self::Concat => OperationDomain::Where(&DISJOINT),
            _ => OperationDomain::Total,
        }
    }
}

// An operation counted total has the total domain, so the two statements of definedness agree;
// `is_total` leaves out a few total operations its readers do not evaluate (`#if`, `Set2List`).
const _: () = {
    const fn consistent(total: bool, domain: OperationDomain) -> bool {
        !total || matches!(domain, OperationDomain::Total)
    }
    let mut index = 0;
    while index < BuiltinOperation::ALL.len() {
        let operation = BuiltinOperation::ALL[index];
        assert!(consistent(operation.is_total(), operation.domain()));
        index += 1;
    }
    let mut index = 0;
    while index < MapOperation::ALL.len() {
        let operation = MapOperation::ALL[index];
        assert!(consistent(operation.is_total(), operation.domain()));
        index += 1;
    }
    let mut index = 0;
    while index < ListOperation::ALL.len() {
        let operation = ListOperation::ALL[index];
        assert!(consistent(operation.is_total(), operation.domain()));
        index += 1;
    }
    let mut index = 0;
    while index < SetOperation::ALL.len() {
        let operation = SetOperation::ALL[index];
        assert!(consistent(operation.is_total(), operation.domain()));
        index += 1;
    }
};

// Every Bool-valued builtin, and only those, has a guard meaning; a canonical
// relation is a positive, unswapped literal of itself with the same symmetry,
// and a symmetric relation never needs its operands swapped.
const _: () = {
    let mut index = 0;
    while index < BuiltinOperation::ALL.len() {
        let operation = BuiltinOperation::ALL[index];
        let boolean = matches!(
            operation.result_sort(),
            OperationSort::Builtin(BuiltinSort::Bool)
        );
        let meaning = operation.guard_meaning();
        assert!(
            boolean != matches!(meaning, GuardMeaning::NonBoolean),
            "a Bool-valued builtin needs a guard meaning, and only those have one"
        );
        if let GuardMeaning::Relation(literal) = meaning {
            assert!(!(literal.symmetric && literal.swapped));
            let GuardMeaning::Relation(canonical) = literal.relation.guard_meaning() else {
                panic!("a canonical relation is a relation literal of itself");
            };
            assert!(
                canonical.relation as usize == literal.relation as usize
                    && !canonical.swapped
                    && canonical.positive
                    && canonical.symmetric == literal.symmetric
            );
        }
        index += 1;
    }
};

/// Sort constraint on one collection-operation operand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectionOperandSort {
    /// Exactly this builtin sort.
    Builtin(BuiltinSort),
    /// A collection element, key, or value; it keeps its authored sort.
    Element,
}

/// Result sort of a collection operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectionResultSort {
    /// Exactly this builtin sort.
    Builtin(BuiltinSort),
    /// The sort expected at the use site. Both K backends project the `KItem`
    /// result to it: `{...}:>Sort` in source K and `project:Sort` natively.
    Projected,
}

/// K source spelling of a collection operation; operands use ordinary term rendering.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectionNotation {
    /// Literal pieces interleaved with the operands.
    /// There must be one more piece than the operation's arity.
    Mixfix {
        /// Literal text before, between, and after the operands.
        pieces: &'static [&'static str],
    },
    /// A comma-separated call `name(operand, ...)`.
    Call {
        /// Function name before the parenthesized operands.
        name: &'static str,
    },
}

/// Per-operation facts shared by the Rust facade, the compiler, and the pinned K adapters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CollectionOperationSpec {
    /// Human-readable operation description.
    pub description: &'static str,
    /// Exact native frontend K label.
    pub k_label: &'static str,
    /// The production's `hook(..)` in the pinned prelude.
    pub k_hook: Option<&'static str>,
    /// K module a definition imports to use the operation.
    pub k_module: &'static str,
    /// Application spelling used by the K printer.
    pub k_notation: CollectionNotation,
    /// Operand sorts in wire order; their count is the arity. For
    /// [`MapOperation::Item`] they describe one key/value entry, which a term
    /// repeats one or more times.
    pub operand_sorts: &'static [CollectionOperandSort],
    /// Result sort.
    pub result_sort: CollectionResultSort,
}

impl CollectionOperationSpec {
    /// Number of operands, or of operands per entry for [`MapOperation::Item`].
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.operand_sorts.len()
    }

    /// Whether both backends project the result to the sort expected at the use site.
    #[must_use]
    pub const fn is_projected(&self) -> bool {
        matches!(self.result_sort, CollectionResultSort::Projected)
    }
}

/// Rust marker path `k::builtin::<module>::<name>` of an ordinary collection application head.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FacadeMarker {
    /// Module under `k::builtin`.
    pub module: &'static str,
    /// Marker name within the module.
    pub name: &'static str,
}

/// Associative concatenation of one collection sort.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CollectionConcatenation {
    /// Exact native frontend K label.
    pub k_label: &'static str,
    /// Separator between juxtaposed operands in K source.
    pub separator: &'static str,
}

/// An ordinary collection operation that may head an authored term application.
pub trait CollectionApplication: Copy + fmt::Display {
    /// Builtin sort whose pinned K module supplies the operation.
    const SORT: BuiltinSort;
    /// Returns the pinned operation specification.
    fn spec(self) -> &'static CollectionOperationSpec;
    /// Returns the Rust facade marker path.
    fn facade_marker(self) -> FacadeMarker;
}

macro_rules! collection_operation_spec {
    (
        description: $description:literal,
        k_label: $label:literal,
        k_hook: $hook:expr,
        k_module: $k_module:literal,
        k_notation: $notation:expr,
        operand_sorts: [$($operand:ident $(($operand_sort:ident))?),* $(,)?],
        result_sort: $result:ident $(($result_sort:ident))?
    ) => {
        CollectionOperationSpec {
            description: $description,
            k_label: $label,
            k_hook: $hook,
            k_module: $k_module,
            k_notation: $notation,
            operand_sorts: &[$(CollectionOperandSort::$operand $((BuiltinSort::$operand_sort))?),*],
            result_sort: CollectionResultSort::$result $((BuiltinSort::$result_sort))?,
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_map_operation_catalog {
    ($callback:path) => {
        $callback! {
            rust_module: map;
            structural {
                /// One or more flattened key/value map items, also usable in associative matching.
                Item {
                    description: "Map item",
                    k_label: "_|->_",
                    k_hook: Some("MAP.element"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " |-> ", ""] },
                    operand_sorts: [Element, Element],
                    result_sort: Builtin(Map)
                }
            }
            term {
                /// Empty map unit (`.Map`), `map::empty()` as a term and
                /// `map![]` in a `cells!` entry or an initializer.
                Empty {
                    rust_name: empty,
                    description: "empty Map",
                    k_label: ".Map",
                    k_hook: Some("MAP.unit"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &[".Map"] },
                    operand_sorts: [],
                    result_sort: Builtin(Map)
                }
                /// Functional map update.
                Update {
                    rust_name: update,
                    description: "Map update",
                    k_label: "Map:update",
                    k_hook: Some("MAP.update"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " <- ", " ]"] },
                    operand_sorts: [Builtin(Map), Element, Element],
                    result_sort: Builtin(Map)
                }
                /// Partial lookup of the value associated with a key (`M [ K ]`).
                Get {
                    rust_name: get,
                    description: "Map lookup",
                    k_label: "Map:lookup",
                    k_hook: Some("MAP.lookup"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " ]"] },
                    operand_sorts: [Builtin(Map), Element],
                    result_sort: Projected
                }
                /// Boolean key membership (`K in_keys(M)`).
                InKeys {
                    rust_name: in_keys,
                    description: "Map key membership",
                    k_label: "_in_keys(_)_MAP_Bool_KItem_Map",
                    k_hook: Some("MAP.in_keys"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " in_keys(", ")"] },
                    operand_sorts: [Element, Builtin(Map)],
                    result_sort: Builtin(Bool)
                }
                /// Removal of one key (`M [ K <- undef ]`).
                Remove {
                    rust_name: remove,
                    description: "Map key removal",
                    k_label: "_[_<-undef]",
                    k_hook: Some("MAP.remove"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " <- undef ]"] },
                    operand_sorts: [Builtin(Map), Element],
                    result_sort: Builtin(Map)
                }
                /// Removal of every key in a set (`removeAll(M, S)`).
                RemoveAll {
                    rust_name: remove_all,
                    description: "Map removal of a key set",
                    k_label: "removeAll(_,_)_MAP_Map_Map_Set",
                    k_hook: Some("MAP.removeAll"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "removeAll" },
                    operand_sorts: [Builtin(Map), Builtin(Set)],
                    result_sort: Builtin(Map)
                }
                /// The set of keys (`keys(M)`).
                Keys {
                    rust_name: keys,
                    description: "Map key set",
                    k_label: "keys(_)_MAP_Set_Map",
                    k_hook: Some("MAP.keys"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "keys" },
                    operand_sorts: [Builtin(Map)],
                    result_sort: Builtin(Set)
                }
                /// The keys as a list (`keys_list(M)`).
                KeysList {
                    rust_name: keys_list,
                    description: "Map key list",
                    k_label: "keys_list(_)_MAP_List_Map",
                    k_hook: Some("MAP.keys_list"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "keys_list" },
                    operand_sorts: [Builtin(Map)],
                    result_sort: Builtin(List)
                }
                /// The values as a list (`values(M)`).
                Values {
                    rust_name: values,
                    description: "Map value list",
                    k_label: "values(_)_MAP_List_Map",
                    k_hook: Some("MAP.values"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "values" },
                    operand_sorts: [Builtin(Map)],
                    result_sort: Builtin(List)
                }
                /// The number of entries (`size(M)`).
                Size {
                    rust_name: size,
                    description: "Map size",
                    k_label: "sizeMap",
                    k_hook: Some("MAP.size"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "size" },
                    operand_sorts: [Builtin(Map)],
                    result_sort: Builtin(Int)
                }
                /// Update with every entry of a second map (`updateMap(M1, M2)`).
                UpdateAll {
                    rust_name: update_all,
                    description: "Map update with a map",
                    k_label: "updateMap(_,_)_MAP_Map_Map_Map",
                    k_hook: Some("MAP.updateAll"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Call { name: "updateMap" },
                    operand_sorts: [Builtin(Map), Builtin(Map)],
                    result_sort: Builtin(Map)
                }
                /// Total lookup with a default (`M [ K ] orDefault D`).
                GetOrDefault {
                    rust_name: get_or_default,
                    description: "Map lookup with default",
                    k_label: "Map:lookupOrDefault",
                    k_hook: Some("MAP.lookupOrDefault"),
                    k_module: "MAP",
                    k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " ] orDefault ", ""] },
                    operand_sorts: [Builtin(Map), Element, Element],
                    result_sort: Projected
                }
            }
        }
    };
}

macro_rules! define_map_operations {
    (
        rust_module: $module:ident;
        structural {
            $( $(#[$structural_meta:meta])* $structural:ident { $($structural_facts:tt)* } )*
        }
        term {
            $( $(#[$term_meta:meta])* $term:ident { rust_name: $name:ident, $($term_facts:tt)* } )*
        }
    ) => {
        /// Exact map-theory term operations needed by the IMP state slice.
        ///
        /// Map item keys and values are intentionally not assigned fake builtin sorts;
        /// their enclosing structured terms retain their authored sorts.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum MapOperation {
            $($(#[$structural_meta])* $structural,)*
            $($(#[$term_meta])* $term,)*
        }

        impl MapOperation {
            /// Complete Map catalog in stable semantic order.
            pub const ALL: [Self; [$(stringify!($structural),)* $(stringify!($term)),*].len()] =
                [$(Self::$structural,)* $(Self::$term),*];

            /// Returns the pinned operation specification.
            #[must_use]
            pub const fn spec(self) -> &'static CollectionOperationSpec {
                match self {
                    $(Self::$structural => {
                        const SPEC: CollectionOperationSpec =
                            collection_operation_spec!($($structural_facts)*);
                        &SPEC
                    },)*
                    $(Self::$term => {
                        const SPEC: CollectionOperationSpec = collection_operation_spec!($($term_facts)*);
                        &SPEC
                    },)*
                }
            }
        }

        /// Map operations available as ordinary term application heads.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(try_from = "MapOperation", into = "MapOperation")]
        pub enum TermMapOperation {
            $($(#[$term_meta])* $term,)*
        }

        impl TermMapOperation {
            /// Map operations which may occur as ordinary authored term applications, in stable semantic order.
            ///
            /// Map items retain their dedicated `map!` structural syntax.
            /// The empty map, update, lookup, and key membership resolve through the ordinary application-head registry.
            pub const ALL: [Self; [$(stringify!($term)),*].len()] = [$(Self::$term),*];

            /// Returns the pinned operation specification.
            #[must_use]
            pub const fn spec(self) -> &'static CollectionOperationSpec {
                match self {
                    $(Self::$term => MapOperation::$term.spec(),)*
                }
            }

            /// Returns the Rust facade marker path.
            #[must_use]
            pub const fn facade_marker(self) -> FacadeMarker {
                match self {
                    $(Self::$term => FacadeMarker {
                        module: stringify!($module),
                        name: stringify!($name),
                    },)*
                }
            }
        }

        impl TryFrom<MapOperation> for TermMapOperation {
            type Error = crate::GrammarTransportError;

            fn try_from(operation: MapOperation) -> Result<Self, Self::Error> {
                match operation {
                    $(MapOperation::$term => Ok(Self::$term),)*
                    $(MapOperation::$structural)|* => Err(crate::GrammarTransportError::InvalidApplication(
                        crate::transport::detail::GrammarApplicationReason::StructuralMapApplication,
                    )),
                }
            }
        }

        impl From<TermMapOperation> for MapOperation {
            fn from(operation: TermMapOperation) -> Self {
                match operation {
                    $(TermMapOperation::$term => Self::$term,)*
                }
            }
        }
    };
}

__krs_map_operation_catalog!(define_map_operations);

impl MapOperation {
    /// Whether the pinned prelude gives the operation an SMT translation; no
    /// Map operation has one (KF-043).
    #[must_use]
    pub const fn has_smt_translation(self) -> bool {
        false
    }

    /// Concatenation of Map terms: it joins map items and a cell's map remainder.
    pub const CONCATENATION: CollectionConcatenation = CollectionConcatenation {
        k_label: "_Map_",
        separator: " ",
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_list_operation_catalog {
    ($callback:path) => {
        $callback! {
            rust_module: list;
            /// Empty list unit (`.List`).
            Empty {
                rust_name: empty,
                description: "empty List",
                k_label: ".List",
                k_hook: Some("LIST.unit"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &[".List"] },
                operand_sorts: [],
                result_sort: Builtin(List)
            }
            /// Singleton list element (`ListItem(K)`).
            Item {
                rust_name: item,
                description: "List item",
                k_label: "ListItem",
                k_hook: Some("LIST.element"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Call { name: "ListItem" },
                operand_sorts: [Element],
                result_sort: Builtin(List)
            }
            /// Associative list concatenation (`L1 L2`).
            Concat {
                rust_name: concat,
                description: "List concatenation",
                k_label: "_List_",
                k_hook: Some("LIST.concat"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " ", ""] },
                operand_sorts: [Builtin(List), Builtin(List)],
                result_sort: Builtin(List)
            }
            /// Indexed element lookup (`L[I]`).
            Get {
                rust_name: get,
                description: "List lookup",
                k_label: "List:get",
                k_hook: Some("LIST.get"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " ]"] },
                operand_sorts: [Builtin(List), Builtin(Int)],
                result_sort: Projected
            }
            /// Persistent indexed update (`L[I <- K]`).
            Update {
                rust_name: update,
                description: "List update",
                k_label: "List:set",
                k_hook: Some("LIST.update"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " [ ", " <- ", " ]"] },
                operand_sorts: [Builtin(List), Builtin(Int), Element],
                result_sort: Builtin(List)
            }
            /// List length (`size(L)`).
            Size {
                rust_name: size,
                description: "List size",
                k_label: "sizeList",
                k_hook: Some("LIST.size"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Call { name: "size" },
                operand_sorts: [Builtin(List)],
                result_sort: Builtin(Int)
            }
            /// Repetition with a fixed length (`makeList(N, K)`).
            Make {
                rust_name: make,
                description: "List repetition",
                k_label: "makeList(_,_)_LIST_List_Int_KItem",
                k_hook: Some("LIST.make"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Call { name: "makeList" },
                operand_sorts: [Builtin(Int), Element],
                result_sort: Builtin(List)
            }
            /// Contiguous sublist after trimming a prefix and suffix (`range(L, I, J)`).
            Range {
                rust_name: range,
                description: "List range",
                k_label: "List:range",
                k_hook: Some("LIST.range"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Call { name: "range" },
                operand_sorts: [Builtin(List), Builtin(Int), Builtin(Int)],
                result_sort: Builtin(List)
            }
            /// Persistent replacement of a contiguous region (`updateList(L, I, R)`).
            UpdateAll {
                rust_name: update_all,
                description: "List range update",
                k_label: "updateList(_,_,_)_LIST_List_List_Int_List",
                k_hook: Some("LIST.updateAll"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Call { name: "updateList" },
                operand_sorts: [Builtin(List), Builtin(Int), Builtin(List)],
                result_sort: Builtin(List)
            }
            /// Boolean membership (`K in L`).
            Contains {
                rust_name: contains,
                description: "List membership",
                k_label: "_inList_",
                k_hook: Some("LIST.in"),
                k_module: "LIST",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " in ", ""] },
                operand_sorts: [Element, Builtin(List)],
                result_sort: Builtin(Bool)
            }
        }
    };
}

macro_rules! define_list_operations {
    (
        rust_module: $module:ident;
        $( $(#[$meta:meta])* $variant:ident { rust_name: $name:ident, $($facts:tt)* } )*
    ) => {
        /// Exact builtin-list operations selected from pinned module `LIST`.
        ///
        /// List elements deliberately retain their authored sorts. The K frontend
        /// injects them into `KItem` at `ListItem`, lookup, and update boundaries.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum ListOperation {
            $($(#[$meta])* $variant,)*
        }

        impl ListOperation {
            /// Complete List catalog in stable semantic order; every operation is an
            /// ordinary application head.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned operation specification.
            #[must_use]
            pub const fn spec(self) -> &'static CollectionOperationSpec {
                match self {
                    $(Self::$variant => {
                        const SPEC: CollectionOperationSpec = collection_operation_spec!($($facts)*);
                        &SPEC
                    },)*
                }
            }

            /// Returns the Rust facade marker path.
            #[must_use]
            pub const fn facade_marker(self) -> FacadeMarker {
                match self {
                    $(Self::$variant => FacadeMarker {
                        module: stringify!($module),
                        name: stringify!($name),
                    },)*
                }
            }
        }
    };
}

__krs_list_operation_catalog!(define_list_operations);

impl ListOperation {
    /// Whether the pinned prelude gives the operation an SMT translation
    /// (`smtlib` sequence symbols), so Z3 can see it in an `smt_lemma` (KF-043).
    #[must_use]
    pub const fn has_smt_translation(self) -> bool {
        matches!(self, Self::Empty | Self::Item | Self::Concat | Self::Size)
    }
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_set_operation_catalog {
    ($callback:path) => {
        $callback! {
            rust_module: set;
            /// Empty set unit (`.Set`).
            Empty {
                rust_name: empty,
                description: "empty Set",
                k_label: ".Set",
                k_hook: Some("SET.unit"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &[".Set"] },
                operand_sorts: [],
                result_sort: Builtin(Set)
            }
            /// Singleton set element (`SetItem(K)`).
            Item {
                rust_name: item,
                description: "Set item",
                k_label: "SetItem",
                k_hook: Some("SET.element"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Call { name: "SetItem" },
                operand_sorts: [Element],
                result_sort: Builtin(Set)
            }
            /// Associative, commutative concatenation (`S1 S2`), defined on disjoint operands.
            Concat {
                rust_name: concat,
                description: "Set concatenation",
                k_label: "_Set_",
                k_hook: Some("SET.concat"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " ", ""] },
                operand_sorts: [Builtin(Set), Builtin(Set)],
                result_sort: Builtin(Set)
            }
            /// Set union (`S1 |Set S2`), including overlapping operands.
            Union {
                rust_name: union,
                description: "Set union",
                k_label: "_|Set__SET_Set_Set_Set",
                k_hook: Some("SET.union"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " |Set ", ""] },
                operand_sorts: [Builtin(Set), Builtin(Set)],
                result_sort: Builtin(Set)
            }
            /// Boolean membership (`K in S`).
            Contains {
                rust_name: contains,
                description: "Set membership",
                k_label: "Set:in",
                k_hook: Some("SET.in"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " in ", ""] },
                operand_sorts: [Element, Builtin(Set)],
                result_sort: Builtin(Bool)
            }
            /// Set difference (`S1 -Set S2`).
            Difference {
                rust_name: difference,
                description: "Set difference",
                k_label: "Set:difference",
                k_hook: Some("SET.difference"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " -Set ", ""] },
                operand_sorts: [Builtin(Set), Builtin(Set)],
                result_sort: Builtin(Set)
            }
            /// Set intersection (`intersectSet(S1, S2)`).
            Intersect {
                rust_name: intersect,
                description: "Set intersection",
                k_label: "intersectSet(_,_)_SET_Set_Set_Set",
                k_hook: Some("SET.intersection"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Call { name: "intersectSet" },
                operand_sorts: [Builtin(Set), Builtin(Set)],
                result_sort: Builtin(Set)
            }
            /// The number of elements (`size(S)`).
            Size {
                rust_name: size,
                description: "Set size",
                k_label: "size(_)_SET_Int_Set",
                k_hook: Some("SET.size"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Call { name: "size" },
                operand_sorts: [Builtin(Set)],
                result_sort: Builtin(Int)
            }
            /// Inclusion (`S1 <=Set S2`).
            IsSubset {
                rust_name: is_subset,
                description: "Set inclusion",
                k_label: "_<=Set__SET_Bool_Set_Set",
                k_hook: Some("SET.inclusion"),
                k_module: "SET",
                k_notation: $crate::CollectionNotation::Mixfix { pieces: &["", " <=Set ", ""] },
                operand_sorts: [Builtin(Set), Builtin(Set)],
                result_sort: Builtin(Bool)
            }
            /// The elements as a list (`Set2List(S)`, module `COLLECTIONS`).
            ToList {
                rust_name: to_list,
                description: "Set to List conversion",
                k_label: "Set2List(_)_COLLECTIONS_List_Set",
                k_hook: Some("SET.set2list"),
                k_module: "COLLECTIONS",
                k_notation: $crate::CollectionNotation::Call { name: "Set2List" },
                operand_sorts: [Builtin(Set)],
                result_sort: Builtin(List)
            }
            /// The set of a list's elements (`List2Set(L)`, module `COLLECTIONS`).
            FromList {
                rust_name: from_list,
                description: "List to Set conversion",
                k_label: "List2Set(_)_COLLECTIONS_Set_List",
                k_hook: Some("SET.list2set"),
                k_module: "COLLECTIONS",
                k_notation: $crate::CollectionNotation::Call { name: "List2Set" },
                operand_sorts: [Builtin(List)],
                result_sort: Builtin(Set)
            }
        }
    };
}

macro_rules! define_set_operations {
    (
        rust_module: $module:ident;
        $( $(#[$meta:meta])* $variant:ident { rust_name: $name:ident, $($facts:tt)* } )*
    ) => {
        /// Exact builtin-Set operations selected from pinned module `SET`.
        ///
        /// Set elements deliberately retain their authored sorts. The K frontend
        /// injects them into `KItem` at item and membership boundaries.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum SetOperation {
            $($(#[$meta])* $variant,)*
        }

        impl SetOperation {
            /// Complete Set catalog in stable semantic order; every operation is an
            /// ordinary application head.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned operation specification.
            #[must_use]
            pub const fn spec(self) -> &'static CollectionOperationSpec {
                match self {
                    $(Self::$variant => {
                        const SPEC: CollectionOperationSpec = collection_operation_spec!($($facts)*);
                        &SPEC
                    },)*
                }
            }

            /// Returns the Rust facade marker path.
            #[must_use]
            pub const fn facade_marker(self) -> FacadeMarker {
                match self {
                    $(Self::$variant => FacadeMarker {
                        module: stringify!($module),
                        name: stringify!($name),
                    },)*
                }
            }
        }
    };
}

__krs_set_operation_catalog!(define_set_operations);

impl SetOperation {
    /// Whether the pinned prelude gives the operation an SMT translation; no
    /// Set operation has one (KF-043).
    #[must_use]
    pub const fn has_smt_translation(self) -> bool {
        false
    }
}

impl CollectionApplication for TermMapOperation {
    const SORT: BuiltinSort = BuiltinSort::Map;

    fn spec(self) -> &'static CollectionOperationSpec {
        TermMapOperation::spec(self)
    }

    fn facade_marker(self) -> FacadeMarker {
        TermMapOperation::facade_marker(self)
    }
}

impl CollectionApplication for ListOperation {
    const SORT: BuiltinSort = BuiltinSort::List;

    fn spec(self) -> &'static CollectionOperationSpec {
        ListOperation::spec(self)
    }

    fn facade_marker(self) -> FacadeMarker {
        ListOperation::facade_marker(self)
    }
}

impl CollectionApplication for SetOperation {
    const SORT: BuiltinSort = BuiltinSort::Set;

    fn spec(self) -> &'static CollectionOperationSpec {
        SetOperation::spec(self)
    }

    fn facade_marker(self) -> FacadeMarker {
        SetOperation::facade_marker(self)
    }
}

/// Per-operation facts for a total conversion between an unhooked `[token]` sort and `String`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TokenOperationSpec {
    /// Rust module under `k::builtin`.
    pub rust_module: &'static str,
    /// Rust marker name under `k::builtin::token`.
    pub rust_name: &'static str,
    /// Author-facing description used in diagnostics.
    pub description: &'static str,
    /// K hook name (`STRING.token2string` or `STRING.string2token`).
    pub k_hook: &'static str,
    /// Pinned KORE/K symbol name when specialized to `BuiltinSort::Id`.
    pub id_k_label: &'static str,
    /// K surface function name when specialized to `BuiltinSort::Id`.
    pub id_k_name: &'static str,
    /// Pinned K prelude module providing the `Id` operation (`ID`).
    pub id_k_module: &'static str,
}

#[doc(hidden)]
#[macro_export]
macro_rules! __krs_token_operation_catalog {
    ($callback:path) => {
        $callback! {
            rust_module: token;
            /// Convert an unhooked `[token]` sort value to its `String` text (`STRING.token2string`).
            ToString {
                rust_name: to_string,
                description: "token to string conversion",
                k_hook: "STRING.token2string",
                id_k_label: "Id2String(_)_ID-COMMON_String_Id",
                id_k_name: "Id2String",
                id_k_module: "ID"
            }
            /// Construct an unhooked `[token]` sort value from a `String` (`STRING.string2token`).
            FromString {
                rust_name: from_string,
                description: "string to token conversion",
                k_hook: "STRING.string2token",
                id_k_label: "String2Id(_)_ID-COMMON_Id_String",
                id_k_name: "String2Id",
                id_k_module: "ID"
            }
        }
    };
}

macro_rules! define_token_operations {
    (
        rust_module: $module:ident;
        $(
            $(#[$meta:meta])*
            $variant:ident {
                rust_name: $name:ident,
                description: $description:literal,
                k_hook: $k_hook:literal,
                id_k_label: $id_k_label:literal,
                id_k_name: $id_k_name:literal,
                id_k_module: $id_k_module:literal
            }
        )*
    ) => {
        /// Total conversions between an unhooked `[token]` sort (`Id` or `#[k::token]` struct)
        /// and K's `String` sort (`STRING.token2string` and `STRING.string2token`).
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum TokenOperation {
            $($(#[$meta])* $variant,)*
        }

        impl TokenOperation {
            /// Complete token-conversion catalog in stable order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// Returns the pinned token-conversion specification.
            #[must_use]
            pub const fn spec(self) -> &'static TokenOperationSpec {
                match self {
                    $(Self::$variant => {
                        const SPEC: TokenOperationSpec = TokenOperationSpec {
                            rust_module: stringify!($module),
                            rust_name: stringify!($name),
                            description: $description,
                            k_hook: $k_hook,
                            id_k_label: $id_k_label,
                            id_k_name: $id_k_name,
                            id_k_module: $id_k_module,
                        };
                        &SPEC
                    },)*
                }
            }

            /// Returns the Rust facade marker path.
            #[must_use]
            pub const fn facade_marker(self) -> FacadeMarker {
                let spec = self.spec();
                FacadeMarker {
                    module: spec.rust_module,
                    name: spec.rust_name,
                }
            }

            /// Both `STRING.token2string` and `STRING.string2token` are total in K.
            #[must_use]
            pub const fn is_total(self) -> bool {
                true
            }

            /// Both token conversions are total over their sorts.
            #[must_use]
            pub const fn domain(self) -> OperationDomain {
                OperationDomain::Total
            }
        }
    };
}

__krs_token_operation_catalog!(define_token_operations);

/// A collection sort whose operations a collection method can denote: K's
/// `Map`, `List` and `Set`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CollectionDomain {
    /// K's `Map`.
    Map,
    /// K's `List`.
    List,
    /// K's `Set`.
    Set,
}

impl CollectionDomain {
    /// Every domain, in the order diagnostics list them.
    pub const ALL: [Self; 3] = [Self::Map, Self::List, Self::Set];

    /// The domain's builtin sort.
    #[must_use]
    pub const fn sort(self) -> BuiltinSort {
        match self {
            Self::Map => BuiltinSort::Map,
            Self::List => BuiltinSort::List,
            Self::Set => BuiltinSort::Set,
        }
    }

    /// The domain of a builtin sort, if collection methods read in it.
    #[must_use]
    pub const fn of_sort(sort: BuiltinSort) -> Option<Self> {
        match sort {
            BuiltinSort::Map => Some(Self::Map),
            BuiltinSort::List => Some(Self::List),
            BuiltinSort::Set => Some(Self::Set),
            _ => None,
        }
    }

    /// The domain's sort as written (`Map`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Map => "Map",
            Self::List => "List",
            Self::Set => "Set",
        }
    }
}

/// The collection operation a [`CollectionMethod`] denotes in one domain.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CollectionReading {
    /// A Map operation.
    Map(TermMapOperation),
    /// A List operation.
    List(ListOperation),
    /// A Set operation.
    Set(SetOperation),
}

impl CollectionReading {
    /// The operation's pinned specification.
    #[must_use]
    pub const fn spec(self) -> &'static CollectionOperationSpec {
        match self {
            Self::Map(operation) => operation.spec(),
            Self::List(operation) => operation.spec(),
            Self::Set(operation) => operation.spec(),
        }
    }

    /// The facade marker of the call the method denotes (`map::get`).
    #[must_use]
    pub const fn facade_marker(self) -> FacadeMarker {
        match self {
            Self::Map(operation) => operation.facade_marker(),
            Self::List(operation) => operation.facade_marker(),
            Self::Set(operation) => operation.facade_marker(),
        }
    }
}

/// How a collection method is written: `receiver[index]`, or
/// `receiver.name(arguments..)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectionMethodSpelling {
    /// `m[k]`.
    Index,
    /// `m.name(..)`, named by the row's `rust_name`.
    Method,
}

/// The closed table of collection methods: index reads and methods without a
/// turbofish, in stable semantic order, passed to `$callback`.
///
/// Each row names its facade marker (`rust_name`, the method's name for a
/// method), how it is written, the argument of the denoted call its receiver
/// fills (`receiver`), and the operation it denotes in each domain, or
/// `None` where the domain has no such method. The receiver's sort chooses
/// the domain. A method exists where the collection is the natural receiver
/// and the Rust name does not mislead: a constructor (`empty`, `item`,
/// `list::make`, `set::from_list`) has no receiver; `set::concat` is defined
/// only on disjoint operands and `list::concat` joins two lists as no one
/// receiver's method; `list::range(l, i, j)` trims `i` elements from the
/// front and `j` from the back, which is no slice `i..j`, and
/// `list::update_all` replaces a region; each keeps its call as its only form.
#[doc(hidden)]
#[macro_export]
macro_rules! __krs_collection_method_catalog {
    ($callback:path) => {
        $callback! {
            /// `m[k]` is `map::get(m, k)` and `l[i]` is `list::get(l, i)`,
            /// partial as the calls are; a negative `i` counts from the end.
            Index {
                rust_name: index,
                written: Index,
                receiver: 0,
                map: Some($crate::TermMapOperation::Get),
                list: Some($crate::ListOperation::Get),
                set: None,
            }
            /// `m.get_or(k, d)` is `map::get_or_default(m, k, d)`.
            GetOr {
                rust_name: get_or,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::GetOrDefault),
                list: None,
                set: None,
            }
            /// `m.contains_key(k)` is `map::in_keys(k, m)`.
            ContainsKey {
                rust_name: contains_key,
                written: Method,
                receiver: 1,
                map: Some($crate::TermMapOperation::InKeys),
                list: None,
                set: None,
            }
            /// `m.update(k, v)` is `map::update(m, k, v)` and `l.update(i, x)`
            /// is `list::update(l, i, x)`.
            Update {
                rust_name: update,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::Update),
                list: Some($crate::ListOperation::Update),
                set: None,
            }
            /// `m.without(k)` is `map::remove(m, k)`.
            Without {
                rust_name: without,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::Remove),
                list: None,
                set: None,
            }
            /// `m.without_all(s)` is `map::remove_all(m, s)`.
            WithoutAll {
                rust_name: without_all,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::RemoveAll),
                list: None,
                set: None,
            }
            /// `m.extend(n)` is `map::update_all(m, n)`.
            Extend {
                rust_name: extend,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::UpdateAll),
                list: None,
                set: None,
            }
            /// `m.keys()` is `map::keys(m)`.
            Keys {
                rust_name: keys,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::Keys),
                list: None,
                set: None,
            }
            /// `m.keys_list()` is `map::keys_list(m)`.
            KeysList {
                rust_name: keys_list,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::KeysList),
                list: None,
                set: None,
            }
            /// `m.values()` is `map::values(m)`.
            Values {
                rust_name: values,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::Values),
                list: None,
                set: None,
            }
            /// `c.len()` is `map::size(c)`, `list::size(c)` or `set::size(c)`.
            Len {
                rust_name: len,
                written: Method,
                receiver: 0,
                map: Some($crate::TermMapOperation::Size),
                list: Some($crate::ListOperation::Size),
                set: Some($crate::SetOperation::Size),
            }
            /// `l.contains(x)` is `list::contains(x, l)` and `s.contains(x)` is
            /// `set::contains(x, s)`.
            Contains {
                rust_name: contains,
                written: Method,
                receiver: 1,
                map: None,
                list: Some($crate::ListOperation::Contains),
                set: Some($crate::SetOperation::Contains),
            }
            /// `s.union(t)` is `set::union(s, t)`.
            Union {
                rust_name: union,
                written: Method,
                receiver: 0,
                map: None,
                list: None,
                set: Some($crate::SetOperation::Union),
            }
            /// `s.difference(t)` is `set::difference(s, t)`.
            Difference {
                rust_name: difference,
                written: Method,
                receiver: 0,
                map: None,
                list: None,
                set: Some($crate::SetOperation::Difference),
            }
            /// `s.intersection(t)` is `set::intersect(s, t)`.
            Intersection {
                rust_name: intersection,
                written: Method,
                receiver: 0,
                map: None,
                list: None,
                set: Some($crate::SetOperation::Intersect),
            }
            /// `s.is_subset(t)` is `set::is_subset(s, t)`.
            IsSubset {
                rust_name: is_subset,
                written: Method,
                receiver: 0,
                map: None,
                list: None,
                set: Some($crate::SetOperation::IsSubset),
            }
            /// `s.to_list()` is `set::to_list(s)`.
            ToList {
                rust_name: to_list,
                written: Method,
                receiver: 0,
                map: None,
                list: None,
                set: Some($crate::SetOperation::ToList),
            }
        }
    };
}

macro_rules! define_collection_methods {
    ($(
        $(#[$meta:meta])*
        $variant:ident {
            rust_name: $name:ident,
            written: $written:ident,
            receiver: $receiver:literal,
            map: $map:expr,
            list: $list:expr,
            set: $set:expr $(,)?
        }
    )*) => {
        /// An index read or a collection method without a turbofish, which
        /// denotes the collection operation of the domain its receiver's
        /// inferred sort chooses.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum CollectionMethod {
            $($(#[$meta])* $variant,)*
        }

        impl CollectionMethod {
            /// Every method, in stable semantic order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// The facade marker's name; a method's name as written.
            #[must_use]
            pub const fn rust_name(self) -> &'static str {
                match self {
                    $(Self::$variant => stringify!($name),)*
                }
            }

            /// How the method is written.
            #[must_use]
            pub const fn spelling(self) -> CollectionMethodSpelling {
                match self {
                    $(Self::$variant => CollectionMethodSpelling::$written,)*
                }
            }

            /// The argument of the denoted call that the receiver fills: the
            /// collection is second in `map::in_keys(k, m)`, `list::contains(x, l)`
            /// and `set::contains(x, s)`, K's `K in_keys(M)`, `K in L` and `K in S`.
            #[must_use]
            pub const fn receiver(self) -> usize {
                match self {
                    $(Self::$variant => $receiver,)*
                }
            }

            /// What the method denotes in `domain`, or `None` when the domain
            /// has no such method.
            #[must_use]
            pub const fn reading(self, domain: CollectionDomain) -> Option<CollectionReading> {
                match (self, domain) {
                    $(
                        (Self::$variant, CollectionDomain::Map) => match $map {
                            Some(operation) => Some(CollectionReading::Map(operation)),
                            None => None,
                        },
                        (Self::$variant, CollectionDomain::List) => match $list {
                            Some(operation) => Some(CollectionReading::List(operation)),
                            None => None,
                        },
                        (Self::$variant, CollectionDomain::Set) => match $set {
                            Some(operation) => Some(CollectionReading::Set(operation)),
                            None => None,
                        },
                    )*
                }
            }
        }
    };
}

__krs_collection_method_catalog!(define_collection_methods);

impl CollectionMethod {
    /// The facade marker an index or a method names before its receiver's
    /// sort chooses the domain (`builtin::__collection::get_or`).
    #[must_use]
    pub const fn facade_marker(self) -> FacadeMarker {
        FacadeMarker {
            module: "__collection",
            name: self.rust_name(),
        }
    }

    /// The method written `receiver.name(..)` without a turbofish, if a row
    /// has that name; an index has none.
    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|method| {
            matches!(method.spelling(), CollectionMethodSpelling::Method)
                && method.rust_name() == name
        })
    }

    /// The domains that define the method, in [`CollectionDomain::ALL`] order.
    #[must_use]
    pub fn domains(self) -> Vec<CollectionDomain> {
        CollectionDomain::ALL
            .into_iter()
            .filter(|domain| self.reading(*domain).is_some())
            .collect()
    }

    /// The number of the denoted call's arguments, the receiver included;
    /// every reading has it.
    #[must_use]
    pub fn arity(self) -> usize {
        self.domains()
            .first()
            .and_then(|domain| self.reading(*domain))
            .map_or(0, |reading| reading.spec().arity())
    }

    /// The method as written, with `..` for its arguments: `m[..]`,
    /// `.get_or(..)`, `.len()`.
    #[must_use]
    pub fn written(self) -> String {
        match self.spelling() {
            CollectionMethodSpelling::Index => "[..]".to_owned(),
            CollectionMethodSpelling::Method if self.arity() == 1 => {
                format!(".{}()", self.rust_name())
            }
            CollectionMethodSpelling::Method => format!(".{}(..)", self.rust_name()),
        }
    }
}

// Every Mixfix notation has one more piece than its operation's arity.
const _: () = {
    let mut index = 0;
    while index < MapOperation::ALL.len() {
        let spec = MapOperation::ALL[index].spec();
        if let CollectionNotation::Mixfix { pieces } = spec.k_notation {
            assert!(pieces.len() == spec.arity() + 1);
        }
        index += 1;
    }
    let mut index = 0;
    while index < ListOperation::ALL.len() {
        let spec = ListOperation::ALL[index].spec();
        if let CollectionNotation::Mixfix { pieces } = spec.k_notation {
            assert!(pieces.len() == spec.arity() + 1);
        }
        index += 1;
    }
    let mut index = 0;
    while index < SetOperation::ALL.len() {
        let spec = SetOperation::ALL[index].spec();
        if let CollectionNotation::Mixfix { pieces } = spec.k_notation {
            assert!(pieces.len() == spec.arity() + 1);
        }
        index += 1;
    }
};

/// The closed set of matching-logic connectives of `k::ml` (KF-039), in
/// stable semantic order, passed to `$callback`. Each row names its facade
/// marker (`rust_name`), its K connective (`k_label`), and its operands:
/// `Predicate` operands are predicates, `Term` operands object terms, and
/// `Binder` the one closure of `ml::exists`.
#[doc(hidden)]
#[macro_export]
macro_rules! __krs_ml_connective_catalog {
    ($callback:path) => {
        $callback! {
            rust_module: ml;
            /// `ml::top()`: K's `#Top`, the predicate that always holds.
            Top { rust_name: top, k_label: "#Top", operands: [] }
            /// `ml::bottom()`: K's `#Bottom`, the predicate that never holds.
            Bottom { rust_name: bottom, k_label: "#Bottom", operands: [] }
            /// `ml::not(p)`: K's `#Not ( P )`, set complement (not `notBool`).
            Not { rust_name: not, k_label: "#Not", operands: [Predicate] }
            /// `ml::and(p, q)`: K's `P #And Q`.
            And { rust_name: and, k_label: "#And", operands: [Predicate, Predicate] }
            /// `ml::or(p, q)`: K's `P #Or Q`.
            Or { rust_name: or, k_label: "#Or", operands: [Predicate, Predicate] }
            /// `ml::implies(p, q)`: K's `P #Implies Q`.
            Implies { rust_name: implies, k_label: "#Implies", operands: [Predicate, Predicate] }
            /// `ml::equals(t, u)`: K's `{ T #Equals U }`, a statement that two
            /// patterns denote the same value.
            Equals { rust_name: equals, k_label: "#Equals", operands: [Term, Term] }
            /// `ml::ceil(t)`: K's `#Ceil ( T )`, the statement that `t` is defined.
            Ceil { rust_name: ceil, k_label: "#Ceil", operands: [Term] }
            /// `ml::exists(|x: S| p)`: K's `#Exists X:S . P`, a quantifier.
            Exists { rust_name: exists, k_label: "#Exists", operands: [Binder] }
        }
    };
}

/// One operand position of a matching-logic connective (KF-039).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum MlOperand {
    /// A nested predicate.
    Predicate,
    /// An object term of any sort.
    Term,
    /// The one closure `|x: S| p` of `ml::exists`.
    Binder,
}

macro_rules! define_ml_connectives {
    (
        rust_module: $module:ident;
        $(
            $(#[$meta:meta])*
            $variant:ident { rust_name: $name:ident, k_label: $label:literal, operands: [$($operand:ident),*] }
        )*
    ) => {
        /// A matching-logic connective of `k::ml` (KF-039). Its applications
        /// are predicates, never object terms: they occur only in claim
        /// conditions, simplification conditions, and predicate simplifications.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        #[serde(rename_all = "snake_case")]
        pub enum MlConnective {
            $($(#[$meta])* $variant,)*
        }

        impl MlConnective {
            /// Every connective, in stable semantic order.
            pub const ALL: [Self; [$(stringify!($variant)),*].len()] = [$(Self::$variant),*];

            /// The K connective, which both K and k-rust write without sort
            /// parameters (X9.1).
            #[must_use]
            pub const fn k_label(self) -> &'static str {
                match self {
                    $(Self::$variant => $label,)*
                }
            }

            /// The operand positions, in order.
            #[must_use]
            pub const fn operands(self) -> &'static [MlOperand] {
                match self {
                    $(Self::$variant => &[$(MlOperand::$operand),*],)*
                }
            }

            /// The Rust facade marker path (`ml::equals`).
            #[must_use]
            pub const fn facade_marker(self) -> FacadeMarker {
                match self {
                    $(Self::$variant => FacadeMarker {
                        module: stringify!($module),
                        name: stringify!($name),
                    },)*
                }
            }
        }
    };
}

__krs_ml_connective_catalog!(define_ml_connectives);
