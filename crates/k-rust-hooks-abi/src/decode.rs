//! The decoders. Each accepts exactly the encodings `encode` writes and refuses every other byte
//! string with a [`DecodeError`]; none panics, and none allocates for a length or count before
//! checking it against the bytes that remain.

use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, Entry, EntryIndex,
    Kind, ListReading, Manifest, Outcome, Reading, RequirementIndex, Undefinedness, Value,
};

use crate::encode::{redundant_sign_byte, tag};
use crate::error::{DecodeDefect, DecodeError, Item};
use crate::{ABI_VERSION, MANIFEST_MAGIC, MAX_DEPTH, Request};

type Result<T> = std::result::Result<T, DecodeError>;

/// The most items a decoder reserves room for before it has decoded them.
const SEQUENCE_RESERVATION: usize = 64;

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn error<T>(&self, offset: usize, defect: DecodeDefect) -> Result<T> {
        Err(DecodeError { offset, defect })
    }

    fn remaining(&self) -> usize {
        self.bytes.len() - self.at
    }

    fn take(&mut self, len: usize, start: usize) -> Result<&'a [u8]> {
        if len > self.remaining() {
            return self.error(start, DecodeDefect::UnexpectedEnd);
        }
        let taken = &self.bytes[self.at..self.at + len];
        self.at += len;
        Ok(taken)
    }

    fn byte(&mut self) -> Result<u8> {
        let start = self.at;
        Ok(self.take(1, start)?[0])
    }

    fn u32(&mut self) -> Result<u32> {
        let start = self.at;
        let bytes = self.take(4, start)?;
        Ok(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    }

    fn usize(&mut self) -> Result<usize> {
        let start = self.at;
        let value = self.u32()?;
        usize::try_from(value).or_else(|_| self.error(start, DecodeDefect::Overflow))
    }

    /// A count of items, each of which takes at least one byte, so a count above the bytes that
    /// remain is refused before anything is allocated for it.
    fn count(&mut self) -> Result<usize> {
        let start = self.at;
        let count = self.usize()?;
        if count > self.remaining() {
            return self.error(start, DecodeDefect::UnexpectedEnd);
        }
        Ok(count)
    }

    /// A `seq(T)`. The reservation is capped: a count is only a claim until its items decode,
    /// and reserving it in full would cost `count` times the size of `T` before any is read.
    fn sequence<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let count = self.count()?;
        let mut items = Vec::with_capacity(count.min(SEQUENCE_RESERVATION));
        for _ in 0..count {
            items.push(item(self)?);
        }
        Ok(items)
    }

    fn tag(&mut self, item: Item, known: u8) -> Result<(u8, usize)> {
        let start = self.at;
        let tag = self.byte()?;
        if tag > known {
            return self.error(start, DecodeDefect::UnknownTag { item, tag });
        }
        Ok((tag, start))
    }

    fn flag(&mut self) -> Result<bool> {
        Ok(self.tag(Item::Flag, 1)?.0 == 1)
    }

    fn bytes(&mut self) -> Result<&'a [u8]> {
        let start = self.at;
        let len = self.usize()?;
        self.take(len, start)
    }

    fn string(&mut self) -> Result<String> {
        let start = self.at;
        let bytes = self.bytes()?;
        match std::str::from_utf8(bytes) {
            Ok(string) => Ok(string.to_owned()),
            Err(_) => self.error(start, DecodeDefect::InvalidUtf8),
        }
    }

    fn strings(&mut self) -> Result<Vec<String>> {
        self.sequence(Self::string)
    }

    fn int(&mut self) -> Result<BigInt> {
        let start = self.at;
        let bytes = self.bytes()?;
        let canonical = match bytes {
            [] => true,
            [only] => *only != 0,
            [first, second, ..] => !redundant_sign_byte(*first, *second),
        };
        if !canonical {
            return self.error(start, DecodeDefect::NonCanonicalInt);
        }
        Ok(if bytes.is_empty() {
            BigInt::from(0)
        } else {
            BigInt::from_signed_bytes_be(bytes)
        })
    }

    fn depth(&self, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return self.error(self.at, DecodeDefect::TooDeep);
        }
        Ok(())
    }

    fn value(&mut self, depth: usize) -> Result<Value> {
        self.depth(depth)?;
        let (tag, _) = self.tag(Item::Value, tag::value::LIST)?;
        Ok(match tag {
            tag::value::INT => Value::Int(self.int()?),
            tag::value::BOOL => Value::Bool(self.flag()?),
            tag::value::BYTES => Value::Bytes(self.bytes()?.to_vec()),
            tag::value::STRING => Value::String(self.string()?),
            tag::value::CONSTRUCTED => {
                let requirement = RequirementIndex(self.usize()?);
                let fields = self.sequence(|reader| reader.value(depth + 1))?;
                Value::Constructed {
                    requirement,
                    fields,
                }
            }
            _ => Value::List(self.sequence(|reader| reader.value(depth + 1))?),
        })
    }

    fn reading(&mut self, depth: usize) -> Result<Reading> {
        self.depth(depth)?;
        let (tag, _) = self.tag(Item::Reading, tag::reading::LIST)?;
        Ok(match tag {
            tag::reading::VALUE => Reading::Value(self.value(depth)?),
            tag::reading::MISMATCH => Reading::Mismatch,
            tag::reading::OPAQUE => Reading::Opaque,
            _ => {
                let complete = self.flag()?;
                let elements = self.sequence(|reader| reader.reading(depth + 1))?;
                Reading::List(ListReading { elements, complete })
            }
        })
    }

    fn class(&mut self) -> Result<ChosenClass> {
        self.tag(Item::ChosenClass, tag::class::OUTSIDE_DOMAIN)?;
        Ok(ChosenClass::OutsideDomain)
    }

    fn alternative(&mut self) -> Result<Alternative> {
        let (tag, _) = self.tag(Item::Alternative, tag::alternative::ARGUMENT)?;
        Ok(match tag {
            tag::alternative::VALUE => Alternative::Value(self.value(1)?),
            _ => Alternative::Argument(self.usize()?),
        })
    }

    fn alternatives(&mut self) -> Result<Vec<Alternative>> {
        self.sequence(Self::alternative)
    }

    fn outcome(&mut self) -> Result<Outcome> {
        let (tag, _) = self.tag(Item::Outcome, tag::outcome::FAILED)?;
        Ok(match tag {
            tag::outcome::VALUE => Outcome::Value(self.value(1)?),
            tag::outcome::STATED => Outcome::Undefined(Undefinedness::Stated),
            tag::outcome::UNDESCRIBED => Outcome::Undefined(Undefinedness::Undescribed {
                alternatives: self.alternatives()?,
            }),
            tag::outcome::CHOSEN => {
                let value = self.value(1)?;
                let class = self.class()?;
                let alternatives = self.alternatives()?;
                Outcome::Chosen {
                    value,
                    class,
                    alternatives,
                }
            }
            tag::outcome::NOT_APPLICABLE => Outcome::NotApplicable,
            _ => Outcome::Failed(self.string()?),
        })
    }

    fn sort(&mut self) -> Result<BuiltinSort> {
        let (tag, _) = self.tag(Item::BuiltinSort, tag::sort::STRING)?;
        Ok(match tag {
            tag::sort::INT => BuiltinSort::Int,
            tag::sort::BOOL => BuiltinSort::Bool,
            tag::sort::BYTES => BuiltinSort::Bytes,
            _ => BuiltinSort::String,
        })
    }

    fn kind(&mut self, depth: usize) -> Result<Kind> {
        self.depth(depth)?;
        let (tag, _) = self.tag(Item::Kind, tag::kind::LIST)?;
        Ok(match tag {
            tag::kind::SORT => Kind::Sort(self.sort()?),
            tag::kind::CONSTRUCTOR => Kind::Constructor(RequirementIndex(self.usize()?)),
            _ => Kind::List(Box::new(self.kind(depth + 1)?)),
        })
    }

    fn requirement(&mut self) -> Result<ConstructorRequirement> {
        let sort = self.string()?;
        let fields = self.sequence(Self::sort)?;
        Ok(ConstructorRequirement { sort, fields })
    }

    fn entry(&mut self) -> Result<Entry> {
        let name = self.string()?;
        let aliases = self.strings()?;
        let requirements = self.sequence(Self::requirement)?;
        let parameters = self.sequence(|reader| reader.kind(1))?;
        let result = self.kind(1)?;
        let (definedness, _) = self.tag(Item::Definedness, tag::definedness::PARTIAL)?;
        let definedness = match definedness {
            tag::definedness::ON_EVERY_ARGUMENT => Definedness::OnEveryArgument,
            _ => Definedness::Partial,
        };
        let mismatch = if self.flag()? {
            Some(self.outcome()?)
        } else {
            None
        };
        let chosen_classes = self.sequence(Self::class)?;
        Ok(Entry {
            name,
            aliases,
            requirements,
            parameters,
            result,
            definedness,
            mismatch,
            chosen_classes,
        })
    }

    fn manifest(&mut self) -> Result<Manifest> {
        if self.take(4, 0).ok() != Some(&MANIFEST_MAGIC[..]) {
            return self.error(0, DecodeDefect::BadMagic);
        }
        let version = self.u32()?;
        if version != ABI_VERSION {
            return self.error(4, DecodeDefect::UnsupportedVersion(version));
        }
        let provider = self.string()?;
        let namespaces = self.strings()?;
        let entries = self.sequence(Self::entry)?;
        Ok(Manifest {
            provider,
            namespaces,
            entries,
        })
    }

    fn request(&mut self) -> Result<Request> {
        let entry = EntryIndex(self.usize()?);
        let readings = self.sequence(|reader| reader.reading(1))?;
        Ok(Request { entry, readings })
    }

    fn end(&self) -> Result<()> {
        if self.remaining() == 0 {
            Ok(())
        } else {
            self.error(self.at, DecodeDefect::TrailingBytes)
        }
    }
}

fn whole<'a, T>(bytes: &'a [u8], item: impl FnOnce(&mut Reader<'a>) -> Result<T>) -> Result<T> {
    let mut reader = Reader::new(bytes);
    let decoded = item(&mut reader)?;
    reader.end()?;
    Ok(decoded)
}

/// The value `bytes` encode.
///
/// # Errors
///
/// A [`DecodeError`] when `bytes` are not exactly the encoding of a value.
pub fn decode_value(bytes: &[u8]) -> Result<Value> {
    whole(bytes, |reader| reader.value(1))
}

/// The reading `bytes` encode.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_reading(bytes: &[u8]) -> Result<Reading> {
    whole(bytes, |reader| reader.reading(1))
}

/// The alternative `bytes` encode.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_alternative(bytes: &[u8]) -> Result<Alternative> {
    whole(bytes, Reader::alternative)
}

/// The outcome `bytes` encode: what `evaluate` returned.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_outcome(bytes: &[u8]) -> Result<Outcome> {
    whole(bytes, Reader::outcome)
}

/// The kind `bytes` encode.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_kind(bytes: &[u8]) -> Result<Kind> {
    whole(bytes, |reader| reader.kind(1))
}

/// The entry `bytes` encode.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_entry(bytes: &[u8]) -> Result<Entry> {
    whole(bytes, Reader::entry)
}

/// The manifest `bytes` encode, header included: what `manifest` returned.
///
/// Decoding is syntactic; the host validates the manifest ([`Manifest::validate`]) before it
/// serves any entry.
///
/// # Errors
///
/// As [`decode_value`]; [`DecodeDefect::BadMagic`] and [`DecodeDefect::UnsupportedVersion`] are
/// found before anything after the header is read.
pub fn decode_manifest(bytes: &[u8]) -> Result<Manifest> {
    whole(bytes, Reader::manifest)
}

/// The request `bytes` encode: what the host passed to `evaluate`.
///
/// # Errors
///
/// As [`decode_value`].
pub fn decode_request(bytes: &[u8]) -> Result<Request> {
    whole(bytes, Reader::request)
}
