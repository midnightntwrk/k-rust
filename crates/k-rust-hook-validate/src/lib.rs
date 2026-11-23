//! The static check of a hook module, and its identity.
//!
//! [`validate`] checks a module's bytes against the rules of `docs/hook-module-abi.md`, "The
//! module" and "Exports", before a host instantiates it (loading step 1), and computes its
//! identity, the SHA-256 digest of those bytes (step 2). Both hosts use it: the wasmtime provider
//! on desktop and k-rust-wasm in the browser, which validates the bytes before the page
//! instantiates them.
//!
//! The check is static: it reads the bytes and runs nothing. The manifest is the result of a call
//! (the `manifest` export), so the loader decodes and validates it after the first instantiation;
//! [`check_namespaces`] is the part of that later check which both loaders share.
//!
//! # What is refused
//!
//! - a component, or bytes that are not a valid module under [`FEATURES`] ([`Refusal::Component`],
//!   [`Refusal::Invalid`]): the closed feature set is enforced by wasmparser's validator with
//!   every other feature off, `floats` included;
//! - an import of any kind ([`Refusal::Import`]);
//! - a floating-point value type anywhere or a floating-point instruction ([`Refusal::Float`]);
//! - a start function ([`Refusal::Start`]);
//! - no memory, more than one, a 64-bit or a shared one, or one whose declared minimum or maximum
//!   exceeds the host's cap ([`Limits`]);
//! - a required export missing or of another kind or type ([`Refusal::MissingExport`],
//!   [`Refusal::WrongExport`]);
//! - an export of any kind under a name of [`RESERVED_EXPORTS`] ([`Refusal::ReservedExport`]);
//! - a custom section ([`Refusal::CustomSection`]).
//!
//! # Which refusal is reported
//!
//! A refusal names one offence, chosen deterministically:
//!
//! 1. the first offence that this crate's own scan finds, in byte order (a component, an import,
//!    a float, a start function, a memory, or bytes the scan cannot parse);
//! 2. otherwise the first error of wasmparser's validator under [`FEATURES`];
//! 3. otherwise a missing memory, then the required exports in the ABI's table order;
//! 4. otherwise the first export under a reserved name, in byte order;
//! 5. otherwise the first custom section.
//!
//! A custom section comes last so that the other diagnostics can use the module's `name` section
//! when there is one: a float in a function is reported with the function's name, which only an
//! unstripped module has. Stripping the module removes that offence and no other.
//!
//! Floats are refused twice over: the scan names the construct and its function, and the
//! validator (with `floats` disabled, which HM-02 found to be a complete check) refuses whatever
//! the scan would miss, so completeness rests on the validator.

mod namespaces;
mod scan;
#[cfg(test)]
mod tests;

use std::fmt;

use sha2::{Digest, Sha256};
use wasmparser::types::Types;
use wasmparser::{ExternalKind, ValType, Validator, WasmFeatures};

pub use namespaces::{
    K_RUST_BUILTIN_NAMESPACES, K_RUST_LIBRARY_NAMESPACES, KCORE_REGISTRY_NAMESPACES,
    NamespaceCollision, RESERVED_NAMESPACES, check_namespaces,
};

/// The features a hook module may use (`docs/hook-module-abi.md`, "Features"): mutable globals,
/// sign extension, multiple values, bulk memory and reference types restricted to `funcref`,
/// beyond the 1.0 core.
///
/// Every other wasmparser feature is off: `floats` (so the validator refuses every float type and
/// instruction), SIMD, threads, 64-bit and multiple memories, exceptions, tail calls, GC, the
/// component model and the rest. `GC_TYPES`, wasmparser's gate on `externref`, is off too: a
/// module imports nothing, so no host reference can reach it and `externref` has no use, and a
/// host engine built without GC support (the wasmtime provider) could not compile it.
pub const FEATURES: WasmFeatures = WasmFeatures::MUTABLE_GLOBAL
    .union(WasmFeatures::SIGN_EXTENSION)
    .union(WasmFeatures::MULTI_VALUE)
    .union(WasmFeatures::BULK_MEMORY)
    .union(WasmFeatures::REFERENCE_TYPES);

/// The export name of the fuel global that a host's fuel instrumentation adds to a module (the
/// browser's, `k-rust-hook-meter`): a mutable `i64`, the fuel left.
pub const METER_FUEL_EXPORT: &str = "k_rust_meter_fuel";

/// The export name of the flag that a host's fuel instrumentation adds to a module: a mutable
/// `i32`, nonzero when the instrumentation stopped the call because the fuel ran out.
pub const METER_EXHAUSTED_EXPORT: &str = "k_rust_meter_exhausted";

/// The export names no hook module may use, whatever the export's kind
/// (`docs/hook-module-abi.md`, "Exports").
///
/// A host whose engine meters no fuel instruments the module to meter itself, adding two exports
/// under these names that the host reads and writes around each call. A module that already
/// exported one could not be instrumented without renaming an export, so the instrumenting host
/// would have to refuse it while every other host accepted it. Refusing it everywhere keeps the
/// set of loadable modules the same on every host.
pub const RESERVED_EXPORTS: [&str; 2] = [METER_FUEL_EXPORT, METER_EXHAUSTED_EXPORT];

/// The size of a WebAssembly page; the ABI's features admit no custom page size.
pub const PAGE_BYTES: u64 = 65_536;

/// The host's limits that the static check applies.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Limits {
    /// The host's memory cap in bytes. A module whose memory declares a minimum or a maximum
    /// above it is refused; a module that declares no maximum is accepted, and the host enforces
    /// the cap when the module grows its memory.
    pub memory_cap_bytes: u64,
}

/// A module's identity: the SHA-256 digest of its bytes (`docs/hook-module-abi.md`, "Identity").
///
/// It is written as 64 lowercase hexadecimal digits ([`fmt::Display`], [`Identity::from_hex`]).
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Identity([u8; 32]);

impl Identity {
    /// The identity of `bytes`, whether or not they are a valid module.
    #[must_use]
    pub fn of(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
    }

    /// The identity with this digest.
    #[must_use]
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }

    /// The identity written as 64 hexadecimal digits (either case); `None` for anything else.
    #[must_use]
    pub fn from_hex(hex: &str) -> Option<Self> {
        let hex = hex.as_bytes();
        if hex.len() != 64 {
            return None;
        }
        let mut digest = [0; 32];
        for (byte, pair) in digest.iter_mut().zip(hex.as_chunks::<2>().0) {
            let digit = |c: u8| char::from(c).to_digit(16);
            *byte = u8::try_from(digit(pair[0])? << 4 | digit(pair[1])?).ok()?;
        }
        Some(Self(digest))
    }

    /// The digest.
    #[must_use]
    pub const fn digest(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for Identity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for Identity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Identity({self})")
    }
}

/// The size limits of a module's one memory, in pages of [`PAGE_BYTES`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MemoryLimits {
    /// The declared minimum (initial) size.
    pub minimum_pages: u64,
    /// The declared maximum size, if the module declares one.
    pub maximum_pages: Option<u64>,
}

/// The indices of the required exports: the memory's in the memory index space, the functions'
/// in the function index space (which, with no imports, numbers the module's own functions).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Exports {
    /// `memory`.
    pub memory: u32,
    /// `alloc`, `(i32) -> i32`.
    pub alloc: u32,
    /// `dealloc`, `(i32, i32) -> ()`.
    pub dealloc: u32,
    /// `manifest`, `() -> i64`.
    pub manifest: u32,
    /// `evaluate`, `(i32, i32) -> i64`.
    pub evaluate: u32,
}

/// A module that passed the static check.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ValidatedModule {
    /// The SHA-256 digest of the bytes checked.
    pub identity: Identity,
    /// The declared limits of its memory.
    pub memory: MemoryLimits,
    /// Its required exports.
    pub exports: Exports,
}

/// Where a floating-point construct occurs.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum FloatSite {
    /// A function type of the type section.
    Type {
        /// The type's index.
        index: u32,
    },
    /// A global of the global section.
    Global {
        /// The global's index.
        index: u32,
    },
    /// A function's body: a local, a block type, a typed `select` or an instruction.
    Function {
        /// The function's index.
        index: u32,
        /// Its name in the module's `name` section, if the module has one.
        name: Option<String>,
    },
}

impl fmt::Display for FloatSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Type { index } => write!(f, "type {index}"),
            Self::Global { index } => write!(f, "global {index}"),
            Self::Function { index, name: None } => write!(f, "function {index}"),
            Self::Function {
                index,
                name: Some(name),
            } => write!(f, "function {index} ({name})"),
        }
    }
}

/// Why a module is refused. Every offset is a byte offset into the module.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Refusal {
    /// The bytes are a component, not a core module.
    Component {
        /// The offset of the header.
        offset: u64,
    },
    /// The module imports something.
    Import {
        /// The import's module name.
        module: String,
        /// The import's item name.
        name: String,
        /// The offset of the import.
        offset: u64,
    },
    /// The module contains a floating-point type or instruction.
    Float {
        /// Where it occurs.
        site: FloatSite,
        /// What it is: `parameter of type f64`, `instruction F64Add`, ….
        construct: String,
        /// The offset of the item (the type, global, local entry or instruction) that holds it.
        offset: u64,
    },
    /// The module declares a start function.
    Start {
        /// The start function's index.
        function: u32,
        /// The offset of the start section.
        offset: u64,
    },
    /// The module defines no memory.
    NoMemory,
    /// The module defines more than one memory.
    MultipleMemories {
        /// The offset of the second memory.
        offset: u64,
    },
    /// The module's memory is 64-bit.
    Memory64 {
        /// The offset of the memory.
        offset: u64,
    },
    /// The module's memory is shared.
    SharedMemory {
        /// The offset of the memory.
        offset: u64,
    },
    /// The memory's declared minimum exceeds the host's cap, so no instance fits under it.
    MemoryMinimumAboveCap {
        /// The declared minimum, in pages.
        minimum_pages: u64,
        /// The host's cap, in bytes.
        cap_bytes: u64,
        /// The offset of the memory.
        offset: u64,
    },
    /// The memory's declared maximum exceeds the host's cap.
    MemoryMaximumAboveCap {
        /// The declared maximum, in pages.
        maximum_pages: u64,
        /// The host's cap, in bytes.
        cap_bytes: u64,
        /// The offset of the memory.
        offset: u64,
    },
    /// A required export is missing.
    MissingExport {
        /// The export's name.
        name: &'static str,
        /// What the ABI requires it to be.
        expected: &'static str,
    },
    /// A required export is of another kind or type than the ABI requires.
    WrongExport {
        /// The export's name.
        name: &'static str,
        /// What the ABI requires it to be.
        expected: &'static str,
        /// What the module exports under the name.
        found: String,
    },
    /// The module exports an item under a name of [`RESERVED_EXPORTS`].
    ReservedExport {
        /// The name.
        name: &'static str,
        /// The offset of the export.
        offset: u64,
    },
    /// The module contains a custom section.
    CustomSection {
        /// The section's name.
        name: String,
        /// The offset of the section.
        offset: u64,
    },
    /// The bytes are not a valid module under [`FEATURES`]: malformed, invalid, or using a
    /// feature outside the ABI's closed set. The message is wasmparser's.
    Invalid {
        /// The parser's or validator's message.
        message: String,
        /// The offset it gives.
        offset: u64,
    },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Component { offset } => write!(
                f,
                "the bytes are a component, not a core module (at offset {offset:#x})"
            ),
            Self::Import {
                module,
                name,
                offset,
            } => write!(
                f,
                "the module imports {module:?} {name:?} (at offset {offset:#x}); a hook module imports nothing"
            ),
            Self::Float {
                site,
                construct,
                offset,
            } => write!(
                f,
                "{site} has a floating-point {construct} (at offset {offset:#x}); a hook module contains no floating-point code"
            ),
            Self::Start { function, offset } => write!(
                f,
                "the module declares function {function} as its start function (at offset {offset:#x}); a hook module has none"
            ),
            Self::NoMemory => write!(
                f,
                "the module defines no memory; a hook module defines exactly one"
            ),
            Self::MultipleMemories { offset } => write!(
                f,
                "the module defines a second memory (at offset {offset:#x}); a hook module defines exactly one"
            ),
            Self::Memory64 { offset } => write!(
                f,
                "the module's memory is 64-bit (at offset {offset:#x}); a hook module's memory is 32-bit"
            ),
            Self::SharedMemory { offset } => write!(
                f,
                "the module's memory is shared (at offset {offset:#x}); a hook module's memory is not"
            ),
            Self::MemoryMinimumAboveCap {
                minimum_pages,
                cap_bytes,
                offset,
            } => write!(
                f,
                "the module's memory declares a minimum of {minimum_pages} pages, above the host's cap of {cap_bytes} bytes (at offset {offset:#x})"
            ),
            Self::MemoryMaximumAboveCap {
                maximum_pages,
                cap_bytes,
                offset,
            } => write!(
                f,
                "the module's memory declares a maximum of {maximum_pages} pages, above the host's cap of {cap_bytes} bytes (at offset {offset:#x})"
            ),
            Self::MissingExport { name, expected } => {
                write!(f, "the module does not export {name:?}, {expected}")
            }
            Self::WrongExport {
                name,
                expected,
                found,
            } => write!(
                f,
                "the module exports {name:?} as {found}; the ABI requires {expected}"
            ),
            Self::ReservedExport { name, offset } => write!(
                f,
                "the module exports {name:?} (at offset {offset:#x}); the ABI reserves the name for a host's fuel instrumentation"
            ),
            Self::CustomSection { name, offset } => write!(
                f,
                "the module has a custom section {name:?} (at offset {offset:#x}); a hook module is shipped stripped"
            ),
            Self::Invalid { message, offset } => write!(
                f,
                "the bytes are not a valid WebAssembly module under the hook-module ABI's features: {message} (at offset {offset:#x})"
            ),
        }
    }
}

impl std::error::Error for Refusal {}

/// The shape the ABI requires of an export.
#[derive(Clone, Copy)]
enum Shape {
    Memory,
    Func {
        params: &'static [ValType],
        results: &'static [ValType],
    },
}

/// The required exports (`docs/hook-module-abi.md`, "Exports"), in the table's order.
const REQUIRED: [(&str, Shape, &str); 5] = [
    ("memory", Shape::Memory, "a memory"),
    (
        "alloc",
        Shape::Func {
            params: &[ValType::I32],
            results: &[ValType::I32],
        },
        "a function (i32) -> i32",
    ),
    (
        "dealloc",
        Shape::Func {
            params: &[ValType::I32, ValType::I32],
            results: &[],
        },
        "a function (i32, i32) -> ()",
    ),
    (
        "manifest",
        Shape::Func {
            params: &[],
            results: &[ValType::I64],
        },
        "a function () -> i64",
    ),
    (
        "evaluate",
        Shape::Func {
            params: &[ValType::I32, ValType::I32],
            results: &[ValType::I64],
        },
        "a function (i32, i32) -> i64",
    ),
];

/// Checks `bytes` against the hook-module ABI v1 and computes their identity.
///
/// # Errors
///
/// The [`Refusal`] naming the module's offence; the crate documentation lists the offences and
/// which one is reported when there are several.
pub fn validate(bytes: &[u8], limits: &Limits) -> Result<ValidatedModule, Refusal> {
    let scan = scan::scan(bytes, limits)?;
    let types = Validator::new_with_features(FEATURES)
        .validate_all(bytes)
        .map_err(|error| scan::invalid(&error))?;
    let memory = scan.memory.ok_or(Refusal::NoMemory)?;
    let mut indices = [0; 5];
    for ((name, shape, expected), index) in REQUIRED.into_iter().zip(&mut indices) {
        *index = required_export(&scan.exports, &types, name, shape, expected)?;
    }
    if let Some((name, offset)) = scan.exports.iter().find_map(|(export, _, _, offset)| {
        RESERVED_EXPORTS
            .into_iter()
            .find(|reserved| reserved == export)
            .map(|reserved| (reserved, *offset))
    }) {
        return Err(Refusal::ReservedExport { name, offset });
    }
    if let Some((name, offset)) = scan.custom_section {
        return Err(Refusal::CustomSection { name, offset });
    }
    let [memory_index, alloc, dealloc, manifest, evaluate] = indices;
    Ok(ValidatedModule {
        identity: Identity::of(bytes),
        memory,
        exports: Exports {
            memory: memory_index,
            alloc,
            dealloc,
            manifest,
            evaluate,
        },
    })
}

/// The index of the export `name`, which must have `shape`.
fn required_export(
    exports: &[(String, ExternalKind, u32, u64)],
    types: &Types,
    name: &'static str,
    shape: Shape,
    expected: &'static str,
) -> Result<u32, Refusal> {
    // The validator refuses duplicate export names, so the first is the only one.
    let Some(&(_, kind, index, _)) = exports.iter().find(|(export, ..)| export == name) else {
        return Err(Refusal::MissingExport { name, expected });
    };
    let wrong = |found: String| Refusal::WrongExport {
        name,
        expected,
        found,
    };
    match (shape, kind) {
        (Shape::Memory, ExternalKind::Memory) => Ok(index),
        (Shape::Func { params, results }, ExternalKind::Func) => {
            let types = types.as_ref();
            let ty = types[types.core_function_at(index)].unwrap_func();
            if ty.params() == params && ty.results() == results {
                Ok(index)
            } else {
                Err(wrong(format!(
                    "a function {}",
                    scan::signature(ty.params(), ty.results())
                )))
            }
        }
        (_, kind) => Err(wrong(scan::kind_name(kind).into())),
    }
}
