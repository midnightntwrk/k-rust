//! A hook module over a toy provider, for the module checks (`tests/module/check.sh`) and the
//! glue's tests (`tests/glue.rs`, which includes this file).
//!
//! It is shaped like KRYPTO's module: an [`FnProvider`] built with `expect`, entries that compute
//! on `Int` readings with `BigInt` arithmetic, on `Bytes`, and on a constructor requirement, and
//! a partial entry with a stated `\bottom`.

use k_rust_hooks_guest::k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks_guest::k_rust_hooks::{
    BuiltinSort, ConstructorRequirement, Definedness, Entry, FnEntry, FnProvider, Kind, Outcome,
    Reading, RequirementIndex, StopPoll, Stopped, Undefinedness, Value,
};

k_rust_hooks_guest::export_hook_module!(provider);

/// The toy provider, serving `TOY`.
///
/// # Panics
///
/// If its entries do not form a valid manifest, which the glue's tests rule out.
#[must_use]
pub fn provider() -> FnProvider {
    FnProvider::new("toy", ["TOY"], entries()).expect("the toy entries form a valid manifest")
}

const INT: Kind = Kind::Sort(BuiltinSort::Int);
const BYTES: Kind = Kind::Sort(BuiltinSort::Bytes);
const PAIR: Kind = Kind::Constructor(RequirementIndex(0));

fn entries() -> Vec<FnEntry> {
    vec![
        FnEntry::new(Entry::new("TOY.add", vec![INT, INT], INT), add),
        FnEntry::new(Entry::new("TOY.mul", vec![INT, INT], INT), mul),
        FnEntry::new(
            Entry::new("TOY.div", vec![INT, INT], INT).definedness(Definedness::Partial),
            div,
        ),
        FnEntry::new(Entry::new("TOY.reverse", vec![BYTES], BYTES), reverse),
        FnEntry::new(
            Entry::new("TOY.swap", vec![PAIR], PAIR)
                .requirement(ConstructorRequirement::new(
                    "Pair",
                    [BuiltinSort::Int, BuiltinSort::Int],
                ))
                .definedness(Definedness::Partial)
                .on_mismatch(Outcome::Undefined(Undefinedness::Stated)),
            swap,
        ),
    ]
}

/// Both readings' integers, when both are values.
fn ints(readings: &[Reading]) -> Option<[&BigInt; 2]> {
    match readings {
        [Reading::Value(Value::Int(a)), Reading::Value(Value::Int(b))] => Some([a, b]),
        _ => None,
    }
}

fn add(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(ints(readings).map_or(Outcome::NotApplicable, |[a, b]| {
        Outcome::Value(Value::Int(a + b))
    }))
}

fn mul(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(ints(readings).map_or(Outcome::NotApplicable, |[a, b]| {
        Outcome::Value(Value::Int(a * b))
    }))
}

/// Truncating division; `\bottom` on a zero divisor.
fn div(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(match ints(readings) {
        None => Outcome::NotApplicable,
        Some([_, b]) if *b == BigInt::ZERO => Outcome::Undefined(Undefinedness::Stated),
        Some([a, b]) => Outcome::Value(Value::Int(a / b)),
    })
}

fn reverse(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(match readings {
        [Reading::Value(Value::Bytes(bytes))] => {
            Outcome::Value(Value::Bytes(bytes.iter().rev().copied().collect()))
        }
        _ => Outcome::NotApplicable,
    })
}

fn swap(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(match readings {
        [
            Reading::Value(Value::Constructed {
                requirement,
                fields,
            }),
        ] => match fields.as_slice() {
            [a, b] => Outcome::Value(Value::Constructed {
                requirement: *requirement,
                fields: vec![b.clone(), a.clone()],
            }),
            _ => Outcome::Failed("TOY.swap: a Pair without two fields".into()),
        },
        _ => Outcome::NotApplicable,
    })
}
