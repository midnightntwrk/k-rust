//! The binary encoding of the hook-module ABI, version 1.
//!
//! `docs/hook-module-abi.md` is the normative description of the ABI: the exports a module
//! provides, the calling convention, and the encodings this crate implements. Both sides use
//! this crate: the host that loads a module (natively or in the browser) and the module's own
//! glue, built for `wasm32-unknown-unknown`.
//!
//! Three payloads cross the boundary:
//! - the [`Manifest`], which the module's `manifest` export returns ([`encode_manifest`],
//!   [`decode_manifest`]);
//! - a [`Request`], the entry index and the argument [`Reading`]s the host passes to the
//!   module's `evaluate` export ([`encode_request`], [`decode_request`]);
//! - the [`Outcome`] `evaluate` returns ([`encode_outcome`], [`decode_outcome`]).
//!
//! The encoding is canonical: every value of the interface's types has exactly one encoding,
//! and a decoder refuses every byte string that is not the encoding of a value (an unknown tag, a
//! flag other than 0 or 1, an integer with a redundant sign byte, malformed UTF-8, trailing
//! bytes). Encoding and decoding are syntactic: whether a reading or an outcome conforms to an
//! entry, and whether a manifest is valid, are the host's checks ([`Reading::conforms`],
//! [`Manifest::validate`]), not the codec's.
//!
//! Errors are values: a decoder never panics, whatever the input. It allocates for the items it
//! has decoded (each of which consumed input), never for a length or a count it has only read,
//! and nesting deeper than [`MAX_DEPTH`] is refused on both sides rather than overflowing a
//! stack.
//!
//! [`Reading::conforms`]: k_rust_hooks::Reading::conforms

mod decode;
mod encode;
mod error;

#[cfg(test)]
mod tests;

pub use decode::{
    decode_alternative, decode_entry, decode_kind, decode_manifest, decode_outcome, decode_reading,
    decode_request, decode_value,
};
pub use encode::{
    encode_alternative, encode_entry, encode_kind, encode_manifest, encode_outcome, encode_reading,
    encode_request, encode_value,
};
pub use error::{DecodeDefect, DecodeError, EncodeError, Item};

use k_rust_hooks::{EntryIndex, Reading};

#[doc(no_inline)]
pub use k_rust_hooks::{Manifest, Outcome};

/// The ABI version this crate implements.
pub const ABI_VERSION: u32 = 1;

/// The four bytes a manifest starts with, before its version.
pub const MANIFEST_MAGIC: [u8; 4] = *b"\0khm";

/// The deepest nesting of values, readings and kinds the ABI admits.
///
/// A top-level value, reading or kind is at depth 1; an element of a list, a field of a
/// constructed value, an element of a list reading and the element kind of a list kind are one
/// level deeper than their container.
pub const MAX_DEPTH: usize = 64;

/// The names of the exports a hook module provides.
pub mod export {
    /// The module's linear memory.
    pub const MEMORY: &str = "memory";
    /// `alloc(len: i32) -> i32`: a buffer of `len` bytes the host may write.
    pub const ALLOC: &str = "alloc";
    /// `dealloc(ptr: i32, len: i32)`: frees a buffer `alloc` or a returned span handed out.
    pub const DEALLOC: &str = "dealloc";
    /// `manifest() -> i64`: the span of the encoded manifest.
    pub const MANIFEST: &str = "manifest";
    /// `evaluate(ptr: i32, len: i32) -> i64`: the span of the encoded outcome of the request
    /// at `ptr`.
    pub const EVALUATE: &str = "evaluate";
}

/// A buffer in a module's linear memory, as `manifest` and `evaluate` return it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Span {
    /// The address of its first byte.
    pub ptr: u32,
    /// Its length in bytes.
    pub len: u32,
}

impl Span {
    /// The span as the export's `i64` result bits: `ptr` in the low 32 bits, `len` in the
    /// high 32 bits.
    #[must_use]
    pub fn to_bits(self) -> u64 {
        u64::from(self.len) << 32 | u64::from(self.ptr)
    }

    /// The span an export's `i64` result bits denote.
    #[must_use]
    pub fn from_bits(bits: u64) -> Self {
        Self {
            ptr: (bits & 0xffff_ffff) as u32,
            len: (bits >> 32) as u32,
        }
    }
}

/// What the host passes to `evaluate`: an entry, by its position in the manifest, and one
/// reading per parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Request {
    /// The entry's index in [`Manifest::entries`].
    pub entry: EntryIndex,
    /// The readings of the application's arguments, in order.
    pub readings: Vec<Reading>,
}
