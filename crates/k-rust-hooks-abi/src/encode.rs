//! The encoders. Each writes the one encoding `docs/hook-module-abi.md` gives its value.

use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::num_traits::Zero;
use k_rust_hooks::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, Entry, EntryIndex,
    Kind, ListReading, Manifest, Outcome, Reading, Undefinedness, Value,
};

use crate::error::EncodeError;
use crate::{ABI_VERSION, MANIFEST_MAGIC, MAX_DEPTH};

pub(crate) mod tag {
    pub(crate) mod value {
        pub(crate) const INT: u8 = 0x00;
        pub(crate) const BOOL: u8 = 0x01;
        pub(crate) const BYTES: u8 = 0x02;
        pub(crate) const STRING: u8 = 0x03;
        pub(crate) const CONSTRUCTED: u8 = 0x04;
        pub(crate) const LIST: u8 = 0x05;
    }
    pub(crate) mod reading {
        pub(crate) const VALUE: u8 = 0x00;
        pub(crate) const MISMATCH: u8 = 0x01;
        pub(crate) const OPAQUE: u8 = 0x02;
        pub(crate) const LIST: u8 = 0x03;
    }
    pub(crate) mod outcome {
        pub(crate) const VALUE: u8 = 0x00;
        pub(crate) const STATED: u8 = 0x01;
        pub(crate) const UNDESCRIBED: u8 = 0x02;
        pub(crate) const CHOSEN: u8 = 0x03;
        pub(crate) const NOT_APPLICABLE: u8 = 0x04;
        pub(crate) const FAILED: u8 = 0x05;
    }
    pub(crate) mod alternative {
        pub(crate) const VALUE: u8 = 0x00;
        pub(crate) const ARGUMENT: u8 = 0x01;
    }
    pub(crate) mod class {
        pub(crate) const OUTSIDE_DOMAIN: u8 = 0x00;
    }
    pub(crate) mod sort {
        pub(crate) const INT: u8 = 0x00;
        pub(crate) const BOOL: u8 = 0x01;
        pub(crate) const BYTES: u8 = 0x02;
        pub(crate) const STRING: u8 = 0x03;
    }
    pub(crate) mod kind {
        pub(crate) const SORT: u8 = 0x00;
        pub(crate) const CONSTRUCTOR: u8 = 0x01;
        pub(crate) const LIST: u8 = 0x02;
    }
    pub(crate) mod definedness {
        pub(crate) const ON_EVERY_ARGUMENT: u8 = 0x00;
        pub(crate) const PARTIAL: u8 = 0x01;
    }
}

type Result<T> = std::result::Result<T, EncodeError>;

struct Writer {
    bytes: Vec<u8>,
}

impl Writer {
    fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    fn byte(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    fn flag(&mut self, flag: bool) {
        self.byte(u8::from(flag));
    }

    fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn index(&mut self, index: usize) -> Result<()> {
        let index = u32::try_from(index).map_err(|_| EncodeError::IndexTooLarge(index))?;
        self.u32(index);
        Ok(())
    }

    fn count(&mut self, count: usize) -> Result<()> {
        let count = u32::try_from(count).map_err(|_| EncodeError::TooLong(count))?;
        self.u32(count);
        Ok(())
    }

    fn bytes(&mut self, bytes: &[u8]) -> Result<()> {
        self.count(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    fn string(&mut self, string: &str) -> Result<()> {
        self.bytes(string.as_bytes())
    }

    fn strings(&mut self, strings: &[String]) -> Result<()> {
        self.count(strings.len())?;
        strings.iter().try_for_each(|string| self.string(string))
    }

    fn int(&mut self, value: &BigInt) -> Result<()> {
        self.bytes(&int_bytes(value))
    }

    fn value(&mut self, value: &Value, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(EncodeError::TooDeep);
        }
        match value {
            Value::Int(value) => {
                self.byte(tag::value::INT);
                self.int(value)
            }
            Value::Bool(value) => {
                self.byte(tag::value::BOOL);
                self.flag(*value);
                Ok(())
            }
            Value::Bytes(value) => {
                self.byte(tag::value::BYTES);
                self.bytes(value)
            }
            Value::String(value) => {
                self.byte(tag::value::STRING);
                self.string(value)
            }
            Value::Constructed {
                requirement,
                fields,
            } => {
                self.byte(tag::value::CONSTRUCTED);
                self.index(requirement.0)?;
                self.count(fields.len())?;
                fields
                    .iter()
                    .try_for_each(|field| self.value(field, depth + 1))
            }
            Value::List(elements) => {
                self.byte(tag::value::LIST);
                self.count(elements.len())?;
                elements
                    .iter()
                    .try_for_each(|element| self.value(element, depth + 1))
            }
        }
    }

    fn reading(&mut self, reading: &Reading, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(EncodeError::TooDeep);
        }
        match reading {
            Reading::Value(value) => {
                self.byte(tag::reading::VALUE);
                self.value(value, depth)
            }
            Reading::Mismatch => {
                self.byte(tag::reading::MISMATCH);
                Ok(())
            }
            Reading::Opaque => {
                self.byte(tag::reading::OPAQUE);
                Ok(())
            }
            Reading::List(ListReading { elements, complete }) => {
                self.byte(tag::reading::LIST);
                self.flag(*complete);
                self.count(elements.len())?;
                elements
                    .iter()
                    .try_for_each(|element| self.reading(element, depth + 1))
            }
        }
    }

    fn class(&mut self, class: ChosenClass) -> Result<()> {
        match class {
            ChosenClass::OutsideDomain => self.byte(tag::class::OUTSIDE_DOMAIN),
            other => return Err(EncodeError::UnsupportedClass(other)),
        }
        Ok(())
    }

    fn alternative(&mut self, alternative: &Alternative) -> Result<()> {
        match alternative {
            Alternative::Value(value) => {
                self.byte(tag::alternative::VALUE);
                self.value(value, 1)
            }
            Alternative::Argument(index) => {
                self.byte(tag::alternative::ARGUMENT);
                self.index(*index)
            }
        }
    }

    fn alternatives(&mut self, alternatives: &[Alternative]) -> Result<()> {
        self.count(alternatives.len())?;
        alternatives
            .iter()
            .try_for_each(|alternative| self.alternative(alternative))
    }

    fn outcome(&mut self, outcome: &Outcome) -> Result<()> {
        match outcome {
            Outcome::Value(value) => {
                self.byte(tag::outcome::VALUE);
                self.value(value, 1)
            }
            Outcome::Undefined(Undefinedness::Stated) => {
                self.byte(tag::outcome::STATED);
                Ok(())
            }
            Outcome::Undefined(Undefinedness::Undescribed { alternatives }) => {
                self.byte(tag::outcome::UNDESCRIBED);
                self.alternatives(alternatives)
            }
            Outcome::Chosen {
                value,
                class,
                alternatives,
            } => {
                self.byte(tag::outcome::CHOSEN);
                self.value(value, 1)?;
                self.class(*class)?;
                self.alternatives(alternatives)
            }
            Outcome::NotApplicable => {
                self.byte(tag::outcome::NOT_APPLICABLE);
                Ok(())
            }
            Outcome::Failed(message) => {
                self.byte(tag::outcome::FAILED);
                self.string(message)
            }
        }
    }

    fn sort(&mut self, sort: BuiltinSort) {
        self.byte(match sort {
            BuiltinSort::Int => tag::sort::INT,
            BuiltinSort::Bool => tag::sort::BOOL,
            BuiltinSort::Bytes => tag::sort::BYTES,
            BuiltinSort::String => tag::sort::STRING,
        });
    }

    fn kind(&mut self, kind: &Kind, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(EncodeError::TooDeep);
        }
        match kind {
            Kind::Sort(sort) => {
                self.byte(tag::kind::SORT);
                self.sort(*sort);
                Ok(())
            }
            Kind::Constructor(requirement) => {
                self.byte(tag::kind::CONSTRUCTOR);
                self.index(requirement.0)
            }
            Kind::List(element) => {
                self.byte(tag::kind::LIST);
                self.kind(element, depth + 1)
            }
        }
    }

    fn requirement(&mut self, requirement: &ConstructorRequirement) -> Result<()> {
        self.string(&requirement.sort)?;
        self.count(requirement.fields.len())?;
        for field in &requirement.fields {
            self.sort(*field);
        }
        Ok(())
    }

    fn entry(&mut self, entry: &Entry) -> Result<()> {
        self.string(&entry.name)?;
        self.strings(&entry.aliases)?;
        self.count(entry.requirements.len())?;
        entry
            .requirements
            .iter()
            .try_for_each(|requirement| self.requirement(requirement))?;
        self.count(entry.parameters.len())?;
        entry
            .parameters
            .iter()
            .try_for_each(|kind| self.kind(kind, 1))?;
        self.kind(&entry.result, 1)?;
        self.byte(match entry.definedness {
            Definedness::OnEveryArgument => tag::definedness::ON_EVERY_ARGUMENT,
            Definedness::Partial => tag::definedness::PARTIAL,
        });
        match &entry.mismatch {
            None => self.flag(false),
            Some(outcome) => {
                self.flag(true);
                self.outcome(outcome)?;
            }
        }
        self.count(entry.chosen_classes.len())?;
        entry
            .chosen_classes
            .iter()
            .try_for_each(|class| self.class(*class))
    }

    fn manifest(&mut self, manifest: &Manifest) -> Result<()> {
        self.bytes.extend_from_slice(&MANIFEST_MAGIC);
        self.u32(ABI_VERSION);
        self.string(&manifest.provider)?;
        self.strings(&manifest.namespaces)?;
        self.count(manifest.entries.len())?;
        manifest
            .entries
            .iter()
            .try_for_each(|entry| self.entry(entry))
    }
}

/// The shortest big-endian two's-complement bytes of `value`; zero is the empty string.
pub(crate) fn int_bytes(value: &BigInt) -> Vec<u8> {
    if value.is_zero() {
        return Vec::new();
    }
    let mut bytes = value.to_signed_bytes_be();
    let redundant = bytes
        .windows(2)
        .take_while(|pair| redundant_sign_byte(pair[0], pair[1]))
        .count();
    bytes.drain(..redundant);
    bytes
}

/// Whether `first`, followed by `second`, repeats `second`'s sign: dropping it denotes the same
/// integer.
pub(crate) fn redundant_sign_byte(first: u8, second: u8) -> bool {
    (first == 0x00 && second & 0x80 == 0) || (first == 0xff && second & 0x80 != 0)
}

fn with(write: impl FnOnce(&mut Writer) -> Result<()>) -> Result<Vec<u8>> {
    let mut writer = Writer::new();
    write(&mut writer)?;
    Ok(writer.bytes)
}

/// The encoding of `value`.
///
/// # Errors
///
/// An [`EncodeError`] when a length or index exceeds `u32::MAX` or the value nests deeper than
/// [`MAX_DEPTH`].
pub fn encode_value(value: &Value) -> Result<Vec<u8>> {
    with(|writer| writer.value(value, 1))
}

/// The encoding of `reading`.
///
/// # Errors
///
/// As [`encode_value`].
pub fn encode_reading(reading: &Reading) -> Result<Vec<u8>> {
    with(|writer| writer.reading(reading, 1))
}

/// The encoding of `alternative`.
///
/// # Errors
///
/// As [`encode_value`].
pub fn encode_alternative(alternative: &Alternative) -> Result<Vec<u8>> {
    with(|writer| writer.alternative(alternative))
}

/// The encoding of `outcome`: what `evaluate` returns.
///
/// # Errors
///
/// As [`encode_value`], and [`EncodeError::UnsupportedClass`] for a class this ABI version has
/// no code for.
pub fn encode_outcome(outcome: &Outcome) -> Result<Vec<u8>> {
    with(|writer| writer.outcome(outcome))
}

/// The encoding of `kind`.
///
/// # Errors
///
/// As [`encode_value`].
pub fn encode_kind(kind: &Kind) -> Result<Vec<u8>> {
    with(|writer| writer.kind(kind, 1))
}

/// The encoding of `entry`.
///
/// # Errors
///
/// As [`encode_outcome`].
pub fn encode_entry(entry: &Entry) -> Result<Vec<u8>> {
    with(|writer| writer.entry(entry))
}

/// The encoding of `manifest`, its header included: what `manifest` returns.
///
/// # Errors
///
/// As [`encode_outcome`].
pub fn encode_manifest(manifest: &Manifest) -> Result<Vec<u8>> {
    with(|writer| writer.manifest(manifest))
}

/// The encoding of a request for `entry` on `readings`: what the host passes to `evaluate`.
///
/// # Errors
///
/// As [`encode_value`].
pub fn encode_request(entry: EntryIndex, readings: &[Reading]) -> Result<Vec<u8>> {
    with(|writer| {
        writer.index(entry.0)?;
        writer.count(readings.len())?;
        readings
            .iter()
            .try_for_each(|reading| writer.reading(reading, 1))
    })
}
