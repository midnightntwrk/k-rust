//! The alt_bn128 entries: `KRYPTO.bn128valid`, `bn128g2valid`, `bn128add`, `bn128mul` and
//! `bn128ate`, whose points are constructor requirements (`G1Point(Int, Int)`,
//! `G2Point(Int, Int, Int, Int)`) of each entry (`k_rust_hooks::krypto_mapping`, "BN128").
//!
//! The hooks are those of the alt_bn128 curve of EIP-196 and EIP-197 (amendment AM-3 of
//! `docs/amendments.md`): functions on points of G1 (affine pairs over the base field `Fq` on
//! `y² = x³ + 3`, with `(0, 0)` the point at infinity) and of G2 (pairs over `Fq2`, written
//! `c0` first as the K production `G2Point ::= "(" Int "x" Int "," Int "x" Int ")"` declares, in
//! the order-r subgroup, with four zeros the point at infinity). A `Value` reading at a point
//! requirement holds the literal coordinates the constructor was applied to; whether they are a
//! point is this module's question. Coordinates that are no point (negative, of more than 32
//! bytes, not below the field modulus, off the curve, outside G2's subgroup) denote no point in
//! any model, exactly as a term the host reads `Mismatch` does, so both get one outcome:
//! [`non_point`].
//!
//! `krypto.md` describes these hooks on points only. A validity check is `false` on a non-point
//! (it is the check), so it has a value on every argument; a sum, a product or a pairing of a
//! non-point, and a pairing of lists of different lengths, is a `\bottom` the description says
//! nothing of ([`undescribed`]), so another model may give the first argument (sum, product) or
//! `false` (pairing) there.

use std::sync::LazyLock;

use k_rust_hooks::num_bigint::{BigInt, Sign};
use k_rust_hooks::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, Entry, FnEntry,
    Kind, ListReading, Outcome, Reading, RequirementIndex, StopPoll, Stopped, Undefinedness, Value,
};
use substrate_bn::{AffineG1, AffineG2, Fq, Fq2, Fr, G1, G2, Group, Gt, pairing_batch};

/// One of the five BN128 functions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Operation {
    /// `bn128valid`: whether a G1 argument is a point.
    Valid,
    /// `bn128g2valid`: whether a G2 argument is a point.
    G2Valid,
    /// `bn128add`: the sum of two G1 points.
    Add,
    /// `bn128mul`: a G1 point times an `Int`.
    Mul,
    /// `bn128ate`: whether the pairing product of two lists of points is one.
    Ate,
}

impl Operation {
    fn name(self) -> &'static str {
        match self {
            Self::Valid => "KRYPTO.bn128valid",
            Self::G2Valid => "KRYPTO.bn128g2valid",
            Self::Add => "KRYPTO.bn128add",
            Self::Mul => "KRYPTO.bn128mul",
            Self::Ate => "KRYPTO.bn128ate",
        }
    }
}

/// The `\bottom` the description says nothing of, with what another model gives instead: the
/// first argument as written for a sum or a product, `false` for a pairing. `None` for a
/// validity check, which has a value on every argument.
fn undescribed(operation: Operation) -> Option<Outcome> {
    let alternative = match operation {
        Operation::Valid | Operation::G2Valid => return None,
        Operation::Add | Operation::Mul => Alternative::Argument(0),
        Operation::Ate => Alternative::Value(Value::Bool(false)),
    };
    Some(Outcome::Undefined(Undefinedness::Undescribed {
        alternatives: vec![alternative],
    }))
}

/// The outcome of `operation` on a non-point: an argument (or a pairing's list element) that
/// denotes no point in any model, whether the host read it `Mismatch` or its literal coordinates
/// are no point. It is the entry's declared mismatch outcome (pairings declare none: their list
/// parameters never read `Mismatch` at the top level) and the evaluator's on such coordinates.
fn non_point(operation: Operation) -> Outcome {
    undescribed(operation).unwrap_or(Outcome::Value(Value::Bool(false)))
}

/// The requirement of the G1 point notation, `G1Point ::= "(" Int "," Int ")"`.
fn g1_requirement() -> ConstructorRequirement {
    ConstructorRequirement::new("G1Point", [BuiltinSort::Int, BuiltinSort::Int])
}

/// The requirement of the G2 point notation, `G2Point ::= "(" Int "x" Int "," Int "x" Int ")"`.
fn g2_requirement() -> ConstructorRequirement {
    ConstructorRequirement::new("G2Point", [BuiltinSort::Int; 4])
}

/// The first requirement of an entry, as a kind.
const FIRST: Kind = Kind::Constructor(RequirementIndex(0));

/// The BN128 entries.
pub(crate) fn entries() -> Vec<FnEntry> {
    let validity = |operation: Operation, requirement: ConstructorRequirement| {
        Entry::new(operation.name(), vec![FIRST], Kind::Sort(BuiltinSort::Bool))
            .requirement(requirement)
            .definedness(Definedness::OnEveryArgument)
            .on_mismatch(non_point(operation))
    };
    let group = |operation: Operation, second: Kind| {
        Entry::new(operation.name(), vec![FIRST, second], FIRST)
            .requirement(g1_requirement())
            .on_mismatch(non_point(operation))
            .chosen(ChosenClass::OutsideDomain)
    };
    let pairing = Entry::new(
        Operation::Ate.name(),
        vec![
            Kind::List(Box::new(FIRST)),
            Kind::List(Box::new(Kind::Constructor(RequirementIndex(1)))),
        ],
        Kind::Sort(BuiltinSort::Bool),
    )
    .requirement(g1_requirement())
    .requirement(g2_requirement())
    .chosen(ChosenClass::OutsideDomain);
    vec![
        FnEntry::new(validity(Operation::Valid, g1_requirement()), bn128_valid),
        FnEntry::new(
            validity(Operation::G2Valid, g2_requirement()),
            bn128_g2_valid,
        ),
        FnEntry::new(group(Operation::Add, FIRST), bn128_add),
        FnEntry::new(
            group(Operation::Mul, Kind::Sort(BuiltinSort::Int)),
            bn128_mul,
        ),
        FnEntry::new(pairing, bn128_ate),
    ]
}

/// What a BN128 function can know about one point argument.
enum Point<T> {
    /// The point.
    Value(T),
    /// The argument denotes no point in any model.
    Absent,
    /// The argument's value depends on terms the host cannot see.
    Opaque,
}

/// A reading the protocol does not produce at the parameter's kind: a broken invariant of the
/// host, which is a failure, never `\bottom`.
fn malformed(operation: Operation, what: &str) -> Outcome {
    Outcome::Failed(format!(
        "{}: the host gave {what} a reading its kind does not admit",
        operation.name()
    ))
}

/// Reads the `N` integer coordinates of a point at `requirement`; `None` for a malformed
/// reading.
fn point_coordinates<const N: usize>(
    reading: &Reading,
    requirement: RequirementIndex,
) -> Option<Point<[BigInt; N]>> {
    match reading {
        Reading::Value(Value::Constructed {
            requirement: read,
            fields,
        }) if *read == requirement && fields.len() == N => {
            let mut coordinates: [BigInt; N] = std::array::from_fn(|_| BigInt::default());
            for (coordinate, field) in coordinates.iter_mut().zip(fields) {
                let Value::Int(value) = field else {
                    return None;
                };
                coordinate.clone_from(value);
            }
            Some(Point::Value(coordinates))
        }
        Reading::Mismatch => Some(Point::Absent),
        Reading::Opaque => Some(Point::Opaque),
        Reading::Value(_) | Reading::List(_) => None,
    }
}

/// Reads a G1 point at `requirement`; `None` for a malformed reading.
fn read_g1(reading: &Reading, requirement: RequirementIndex) -> Option<Point<G1>> {
    Some(match point_coordinates::<2>(reading, requirement)? {
        Point::Value(coordinates) => g1_value(&coordinates).map_or(Point::Absent, Point::Value),
        Point::Absent => Point::Absent,
        Point::Opaque => Point::Opaque,
    })
}

/// Reads a G2 point at `requirement`; `None` for a malformed reading.
fn read_g2(reading: &Reading, requirement: RequirementIndex) -> Option<Point<G2>> {
    Some(match point_coordinates::<4>(reading, requirement)? {
        Point::Value(coordinates) => g2_value(&coordinates).map_or(Point::Absent, Point::Value),
        Point::Absent => Point::Absent,
        Point::Opaque => Point::Opaque,
    })
}

/// The 32-byte big-endian encoding of a coordinate, if it is a non-negative integer that fits.
fn coordinate_bytes(value: &BigInt) -> Option<[u8; 32]> {
    let (sign, significant) = value.to_bytes_be();
    if sign == Sign::Minus || significant.len() > 32 {
        return None;
    }
    let mut bytes = [0_u8; 32];
    bytes[32 - significant.len()..].copy_from_slice(&significant);
    Some(bytes)
}

fn g1_value([x, y]: &[BigInt; 2]) -> Option<G1> {
    let x = Fq::from_slice(&coordinate_bytes(x)?).ok()?;
    let y = Fq::from_slice(&coordinate_bytes(y)?).ok()?;
    if x.is_zero() && y.is_zero() {
        Some(G1::zero())
    } else {
        AffineG1::new(x, y).ok().map(Into::into)
    }
}

fn g2_value([x_c0, x_c1, y_c0, y_c1]: &[BigInt; 4]) -> Option<G2> {
    let x_c0 = Fq::from_slice(&coordinate_bytes(x_c0)?).ok()?;
    let x_c1 = Fq::from_slice(&coordinate_bytes(x_c1)?).ok()?;
    let y_c0 = Fq::from_slice(&coordinate_bytes(y_c0)?).ok()?;
    let y_c1 = Fq::from_slice(&coordinate_bytes(y_c1)?).ok()?;
    if x_c0.is_zero() && x_c1.is_zero() && y_c0.is_zero() && y_c1.is_zero() {
        Some(G2::zero())
    } else {
        AffineG2::new(Fq2::new(x_c0, x_c1), Fq2::new(y_c0, y_c1))
            .ok()
            .map(Into::into)
    }
}

/// A validity check: `true` on a point, the non-point outcome (`false`) on a term that is a
/// point in no model, and no outcome on a term that may be either.
fn validity<T>(operation: Operation, point: Option<Point<T>>) -> Outcome {
    match point {
        Some(Point::Value(_)) => Outcome::Value(Value::Bool(true)),
        Some(Point::Absent) => non_point(operation),
        Some(Point::Opaque) => Outcome::NotApplicable,
        None => malformed(operation, "its point"),
    }
}

/// A call with another number of readings than the entry's parameters, which the host refuses
/// before calling.
fn arity(operation: Operation) -> Outcome {
    Outcome::Failed(format!(
        "{}: called with another number of readings than its parameters",
        operation.name()
    ))
}

fn bn128_valid(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let [point] = readings else {
        return Ok(arity(Operation::Valid));
    };
    Ok(validity(
        Operation::Valid,
        read_g1(point, RequirementIndex(0)),
    ))
}

fn bn128_g2_valid(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let [point] = readings else {
        return Ok(arity(Operation::G2Valid));
    };
    Ok(validity(
        Operation::G2Valid,
        read_g2(point, RequirementIndex(0)),
    ))
}

fn bn128_add(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let operation = Operation::Add;
    let [left, right] = readings else {
        return Ok(arity(operation));
    };
    let (Some(left), Some(right)) = (
        read_g1(left, RequirementIndex(0)),
        read_g1(right, RequirementIndex(0)),
    ) else {
        return Ok(malformed(operation, "a point"));
    };
    // A non-point makes the sum undefined whatever the other argument is, so it is checked
    // before an opaque argument can leave the call unevaluated.
    Ok(match (left, right) {
        (Point::Absent, _) | (_, Point::Absent) => non_point(operation),
        (Point::Opaque, _) | (_, Point::Opaque) => Outcome::NotApplicable,
        (Point::Value(left), Point::Value(right)) => Outcome::Value(g1_result(left + right)),
    })
}

fn bn128_mul(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let operation = Operation::Mul;
    let [point, scalar] = readings else {
        return Ok(arity(operation));
    };
    let Some(point) = read_g1(point, RequirementIndex(0)) else {
        return Ok(malformed(operation, "its point"));
    };
    // Every `Int` is a scalar; an `Opaque` scalar may denote any `Int`.
    let scalar = match scalar {
        Reading::Value(Value::Int(scalar)) => Some(scalar),
        Reading::Opaque => None,
        Reading::Value(_) | Reading::Mismatch | Reading::List(_) => {
            return Ok(malformed(operation, "its scalar"));
        }
    };
    Ok(match (point, scalar) {
        (Point::Absent, _) => non_point(operation),
        (Point::Opaque, _) | (_, None) => Outcome::NotApplicable,
        (Point::Value(point), Some(scalar)) => Outcome::Value(g1_result(point * g1_scalar(scalar))),
    })
}

/// The order r of G1, big-endian:
/// `0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001`, decimal
/// 21888242871839275222246405745257275088548364400416034343698204186575808495617. Every point P
/// of G1 satisfies r*P = O. It is built from its bytes, not parsed from its decimal
/// digits: num-bigint parses a decimal string through `f64` arithmetic, which a hook module must
/// not contain (`wasm-tools validate --features=-floats`).
const G1_ORDER: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

static G1_ORDER_INT: LazyLock<BigInt> =
    LazyLock::new(|| BigInt::from_bytes_be(Sign::Plus, &G1_ORDER));

/// Scalar multiplication in G1 is the Z-module action of `Int` on the group, defined for every
/// integer n. Because G1 has prime order r, n*P = (n mod r)*P with the non-negative residue, so
/// every `Int` maps to one element of Fr.
fn g1_scalar(scalar: &BigInt) -> Fr {
    let order = &*G1_ORDER_INT;
    let mut residue = scalar % order;
    if residue.sign() == Sign::Minus {
        residue += order;
    }
    let bytes = coordinate_bytes(&residue).expect("a residue mod r fits in 32 unsigned bytes");
    Fr::from_slice(&bytes).expect("a residue mod r is a canonical element of Fr")
}

/// A G1 point written with the point notation: its affine coordinates, `(0, 0)` at infinity.
fn g1_result(value: G1) -> Value {
    let (x, y) = if let Some(affine) = AffineG1::from_jacobian(value) {
        let mut x = [0_u8; 32];
        let mut y = [0_u8; 32];
        affine
            .x()
            .to_big_endian(&mut x)
            .expect("a fixed-width Fq coordinate encodes into 32 bytes");
        affine
            .y()
            .to_big_endian(&mut y)
            .expect("a fixed-width Fq coordinate encodes into 32 bytes");
        (
            BigInt::from_bytes_be(Sign::Plus, &x),
            BigInt::from_bytes_be(Sign::Plus, &y),
        )
    } else {
        (BigInt::from(0), BigInt::from(0))
    };
    Value::Constructed {
        requirement: RequirementIndex(0),
        fields: vec![Value::Int(x), Value::Int(y)],
    }
}

/// A list argument: `Some` for a `List` node read element-wise, `None` for a term that may
/// denote any list; `Err` for a reading a list parameter does not admit.
fn read_list(reading: &Reading) -> Result<Option<&ListReading>, ()> {
    match reading {
        Reading::List(list) => Ok(Some(list)),
        Reading::Opaque => Ok(None),
        Reading::Value(_) | Reading::Mismatch => Err(()),
    }
}

fn bn128_ate(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let operation = Operation::Ate;
    let [g1_list, g2_list] = readings else {
        return Ok(arity(operation));
    };
    let (Ok(g1_list), Ok(g2_list)) = (read_list(g1_list), read_list(g2_list)) else {
        return Ok(malformed(operation, "a list"));
    };
    // The pairing is defined only on lists of equal length, whatever their elements are.
    if let (Some(g1_list), Some(g2_list)) = (g1_list, g2_list)
        && g1_list.complete
        && g2_list.complete
        && g1_list.elements.len() != g2_list.elements.len()
    {
        return Ok(undescribed(operation).expect("a pairing's `\\bottom` is undescribed"));
    }

    // Every known element is read before an opaque one can leave the call unevaluated,
    // because a single non-point makes the pairing undefined for every instance of the rest.
    poll.check()?;
    let mut opaque =
        !g1_list.is_some_and(|list| list.complete) || !g2_list.is_some_and(|list| list.complete);
    let mut g1_points = Vec::new();
    for element in g1_list.iter().flat_map(|list| &list.elements) {
        poll.check()?;
        match read_g1(element, RequirementIndex(0)) {
            Some(Point::Value(point)) => g1_points.push(point),
            Some(Point::Absent) => return Ok(non_point(operation)),
            Some(Point::Opaque) => opaque = true,
            None => return Ok(malformed(operation, "a G1 element")),
        }
    }
    let mut g2_points = Vec::new();
    for element in g2_list.iter().flat_map(|list| &list.elements) {
        poll.check()?;
        match read_g2(element, RequirementIndex(1)) {
            Some(Point::Value(point)) => g2_points.push(point),
            Some(Point::Absent) => return Ok(non_point(operation)),
            Some(Point::Opaque) => opaque = true,
            None => return Ok(malformed(operation, "a G2 element")),
        }
    }
    if opaque {
        return Ok(Outcome::NotApplicable);
    }

    let pairs: Vec<(G1, G2)> = g1_points.into_iter().zip(g2_points).collect();
    Ok(Outcome::Value(Value::Bool(
        pairing_batch(&pairs) == Gt::one(),
    )))
}

#[cfg(test)]
mod tests {
    //! krypto.rs's BN128 tests, on the readings the host gives for their terms (the reading of
    //! a term is the host's: which constructor is the point notation, injections, variables),
    //! with the host's mismatch short-circuit (protocol step 4) applied by [`host`].

    use super::*;
    use k_rust_hooks::{Exhausted, NeverStop};

    fn entry(operation: Operation) -> FnEntry {
        entries()
            .into_iter()
            .find(|entry| entry.entry.name == operation.name())
            .expect("an entry per operation")
    }

    /// The host's steps 4-5: a top-level `Mismatch` takes the declared outcome, any other
    /// readings go to the evaluator.
    fn host(operation: Operation, readings: &[Reading]) -> Outcome {
        let entry = entry(operation);
        assert!(
            readings
                .iter()
                .zip(&entry.entry.parameters)
                .all(|(reading, kind)| reading.conforms(kind, &entry.entry.requirements)),
            "{readings:?} are readings the host gives at {:?}",
            entry.entry.parameters
        );
        if readings.contains(&Reading::Mismatch) {
            return entry.entry.mismatch.expect("a declared mismatch outcome");
        }
        (entry.evaluate)(readings, &mut NeverStop).expect("never stopped")
    }

    fn decimal(value: &str) -> BigInt {
        BigInt::parse_bytes(value.as_bytes(), 10).expect("decimal curve fixture")
    }

    fn hex_coordinate(value: &str) -> BigInt {
        BigInt::parse_bytes(value.as_bytes(), 16).expect("hexadecimal curve fixture")
    }

    fn constructed(requirement: usize, coordinates: impl IntoIterator<Item = BigInt>) -> Value {
        Value::Constructed {
            requirement: RequirementIndex(requirement),
            fields: coordinates.into_iter().map(Value::Int).collect(),
        }
    }

    /// The G1 point notation applied to literal coordinates.
    fn g1_point(x: BigInt, y: BigInt) -> Reading {
        Reading::Value(constructed(0, [x, y]))
    }

    /// The G2 point notation applied to literal coordinates, at the entry's `requirement`.
    fn g2_point_at(requirement: usize, coordinates: [BigInt; 4]) -> Reading {
        Reading::Value(constructed(requirement, coordinates))
    }

    fn g2_generator_coordinates() -> [BigInt; 4] {
        [
            decimal(
                "10857046999023057135944570762232829481370756359578518086990519993285655852781",
            ),
            decimal(
                "11559732032986387107991004021392285783925812861821192530917403151452391805634",
            ),
            decimal("8495653923123431417604973247489272438418190587263600148770280649306958101930"),
            decimal("4082367875863433681332203403145435568316851327593401208105741076214120093531"),
        ]
    }

    /// The G2 generator as `bn128g2valid` reads it.
    fn g2_generator() -> Reading {
        g2_point_at(0, g2_generator_coordinates())
    }

    /// The G2 generator as a `bn128ate` G2 element.
    fn q() -> Reading {
        g2_point_at(1, g2_generator_coordinates())
    }

    fn generator() -> Reading {
        g1_point(1.into(), 2.into())
    }

    fn off_curve() -> Reading {
        g1_point(1.into(), 3.into())
    }

    fn point_list(elements: Vec<Reading>) -> Reading {
        Reading::List(ListReading {
            elements,
            complete: true,
        })
    }

    fn list_with_rest(elements: Vec<Reading>) -> Reading {
        Reading::List(ListReading {
            elements,
            complete: false,
        })
    }

    fn boolean(value: bool) -> Outcome {
        Outcome::Value(Value::Bool(value))
    }

    fn point(value: Reading) -> Outcome {
        match value {
            Reading::Value(value) => Outcome::Value(value),
            other => panic!("{other:?} is not a point value"),
        }
    }

    /// `Bottom(Undescribed)` of a sum or a product.
    fn group_bottom() -> Outcome {
        Outcome::Undefined(Undefinedness::Undescribed {
            alternatives: vec![Alternative::Argument(0)],
        })
    }

    /// `Bottom(Undescribed)` of a pairing.
    fn pairing_bottom() -> Outcome {
        Outcome::Undefined(Undefinedness::Undescribed {
            alternatives: vec![Alternative::Value(Value::Bool(false))],
        })
    }

    fn field_modulus() -> BigInt {
        decimal("21888242871839275222246405745257275088696311157297823662689037894645226208583")
    }

    fn negated_generator() -> Reading {
        g1_point(
            1.into(),
            decimal(
                "21888242871839275222246405745257275088696311157297823662689037894645226208581",
            ),
        )
    }

    fn doubled() -> Reading {
        g1_point(
            hex_coordinate("030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3"),
            hex_coordinate("15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4"),
        )
    }

    /// ethereum/execution-specs' `one_point_not_in_subgroup` vector, encoded imaginary-first
    /// for calldata; the K production is c0-first, so each Fq2 pair is reversed here.
    fn non_subgroup_g2() -> [BigInt; 4] {
        [
            8.into(),
            0.into(),
            hex_coordinate("2588360d269af2cd3e0803839ea274c2b8f062a6308e8da85fd774c26f1bcb87"),
            hex_coordinate("00d3270b7da683f988d3889abcdad9776ecd45abaca689f1118c3fd33404b439"),
        ]
    }

    /// The BN128 rows of `k_rust_hooks`'s KRYPTO mapping test (`krypto_entries`), as written
    /// there.
    fn spec_entries() -> Vec<Entry> {
        use BuiltinSort::{Bool, Int};
        let sort = Kind::Sort;
        let c = |index: usize| Kind::Constructor(RequirementIndex(index));
        let g1 = || ConstructorRequirement::new("G1Point", [Int, Int]);
        let g2 = || ConstructorRequirement::new("G2Point", [Int, Int, Int, Int]);
        let undescribed = |alternative: Alternative| {
            Outcome::Undefined(Undefinedness::Undescribed {
                alternatives: vec![alternative],
            })
        };
        let validity = |name: &str, requirement: ConstructorRequirement| {
            Entry::new(name, vec![c(0)], sort(Bool))
                .requirement(requirement)
                .definedness(Definedness::OnEveryArgument)
                .on_mismatch(Outcome::Value(Value::Bool(false)))
        };
        let group = |name: &str, parameters: Vec<Kind>| {
            Entry::new(name, parameters, c(0))
                .requirement(g1())
                .on_mismatch(undescribed(Alternative::Argument(0)))
                .chosen(ChosenClass::OutsideDomain)
        };
        vec![
            validity("KRYPTO.bn128valid", g1()),
            validity("KRYPTO.bn128g2valid", g2()),
            group("KRYPTO.bn128add", vec![c(0), c(0)]),
            group("KRYPTO.bn128mul", vec![c(0), sort(Int)]),
            Entry::new(
                "KRYPTO.bn128ate",
                vec![Kind::List(Box::new(c(0))), Kind::List(Box::new(c(1)))],
                sort(Bool),
            )
            .requirement(g1())
            .requirement(g2())
            .chosen(ChosenClass::OutsideDomain),
        ]
    }

    #[test]
    fn the_entries_are_the_specs() {
        let entries: Vec<Entry> = entries().into_iter().map(|entry| entry.entry).collect();
        assert_eq!(entries, spec_entries());
        for entry in &entries {
            entry
                .validate(crate::NAMESPACES)
                .unwrap_or_else(|error| panic!("{error}"));
        }
    }

    #[test]
    fn the_declared_mismatch_outcome_is_the_outcome_on_coordinates_that_are_no_point() {
        let out_of_field = || g1_point(field_modulus(), 2.into());
        let negative = || g1_point((-1).into(), 2.into());
        let too_wide = || g1_point(BigInt::from(1) << 256, 2.into());
        let two = || Reading::Value(Value::Int(2.into()));
        for (operation, readings) in [
            (Operation::Valid, vec![off_curve()]),
            (Operation::Valid, vec![out_of_field()]),
            (Operation::Valid, vec![negative()]),
            (Operation::Valid, vec![too_wide()]),
            (Operation::Add, vec![off_curve(), generator()]),
            (Operation::Add, vec![generator(), out_of_field()]),
            (Operation::Add, vec![Reading::Opaque, negative()]),
            (Operation::Add, vec![too_wide(), Reading::Opaque]),
            (Operation::Mul, vec![off_curve(), two()]),
            (Operation::Mul, vec![out_of_field(), Reading::Opaque]),
        ] {
            let declared = entry(operation).entry.mismatch;
            assert_eq!(declared, Some(non_point(operation)), "{operation:?}");
            assert_eq!(
                Some(host(operation, &readings)),
                declared,
                "{operation:?} {readings:?}"
            );
        }
        // G2: off the curve, out of the field, outside the subgroup.
        let mut off_curve_g2 = g2_generator_coordinates();
        off_curve_g2[2] += 1;
        for coordinates in [
            off_curve_g2,
            [field_modulus(), 0.into(), 0.into(), 0.into()],
            non_subgroup_g2(),
        ] {
            let declared = entry(Operation::G2Valid).entry.mismatch;
            assert_eq!(declared, Some(non_point(Operation::G2Valid)));
            assert_eq!(
                Some(host(Operation::G2Valid, &[g2_point_at(0, coordinates)])),
                declared
            );
        }
        // A pairing declares none; its elements' non-point outcome is the same function's.
        assert_eq!(entry(Operation::Ate).entry.mismatch, None);
        assert_eq!(non_point(Operation::Ate), pairing_bottom());
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![off_curve()]), point_list(vec![q()])]
            ),
            non_point(Operation::Ate)
        );
    }

    #[test]
    fn validates_concrete_bn128_g1_points() {
        for (name, point, expected) in [
            ("infinity", g1_point(0.into(), 0.into()), true),
            ("generator", generator(), true),
            ("off curve", off_curve(), false),
            ("out of field", g1_point(field_modulus(), 2.into()), false),
        ] {
            assert_eq!(
                host(Operation::Valid, &[point]),
                boolean(expected),
                "{name}"
            );
        }
        // `g1Point(X, 2)`: a constructor application with a field that is no literal.
        assert_eq!(
            host(Operation::Valid, &[Reading::Opaque]),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn validates_concrete_bn128_g2_points_and_subgroup() {
        let mut off_curve = g2_generator_coordinates();
        off_curve[2] =
            decimal("8495653923123431417604973247489272438418190587263600148770280649306958101931");
        for (name, coordinates, expected) in [
            ("generator", g2_generator_coordinates(), true),
            ("infinity", std::array::from_fn(|_| 0.into()), true),
            ("off curve", off_curve, false),
            (
                "out of field",
                [field_modulus(), 0.into(), 0.into(), 0.into()],
                false,
            ),
            ("outside the order-r subgroup", non_subgroup_g2(), false),
        ] {
            assert_eq!(
                host(Operation::G2Valid, &[g2_point_at(0, coordinates)]),
                boolean(expected),
                "{name}"
            );
        }
    }

    #[test]
    fn orders_g2_coordinates_as_the_k_production_declares() {
        let [x_c0, x_c1, y_c0, y_c1] = g2_generator_coordinates();
        let calldata_order = g2_point_at(0, [x_c1, x_c0, y_c1, y_c0]);
        assert_eq!(host(Operation::G2Valid, &[g2_generator()]), boolean(true));
        assert_eq!(host(Operation::G2Valid, &[calldata_order]), boolean(false));
    }

    #[test]
    fn adds_concrete_bn128_g1_points() {
        let left = g1_point(
            hex_coordinate("18b18acfb4c2c30276db5411368e7185b311dd124691610c5d3b74034e093dc9"),
            hex_coordinate("063c909c4720840cb5134cb9f59fa749755796819658d32efc0d288198f37266"),
        );
        let right = g1_point(
            hex_coordinate("07c2b7f58a84bd6145f00c9c2bc0bb1a187f20ff2c92963a88019e7c6a014eed"),
            hex_coordinate("06614e20c147e940f2d70da3f74c9a17df361706a4485c742bd6788478fa17d7"),
        );
        let expected = g1_point(
            hex_coordinate("2243525c5efd4b9c3d3c45ac0ca3fe4dd85e830a4ce6b65fa1eeaee202839703"),
            hex_coordinate("301d1d33be6da8e509df21cc35964723180eed7532537db9ae5e7d48f195c915"),
        );
        assert_eq!(host(Operation::Add, &[left, right]), point(expected));

        let infinity = g1_point(0.into(), 0.into());
        assert_eq!(
            host(Operation::Add, &[infinity.clone(), infinity.clone()]),
            point(infinity)
        );
        assert_eq!(
            host(Operation::Add, &[off_curve(), generator()]),
            group_bottom()
        );
        // Another `G1Point` constructor is not the point notation: the host reads `Mismatch`.
        assert_eq!(
            host(Operation::Add, &[generator(), Reading::Mismatch]),
            group_bottom()
        );
        // A variable.
        assert_eq!(
            host(Operation::Add, &[Reading::Opaque, generator()]),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn the_g1_order_bytes_are_the_decimal_order() {
        assert_eq!(
            *G1_ORDER_INT,
            decimal(
                "21888242871839275222246405745257275088548364400416034343698204186575808495617"
            )
        );
    }

    #[test]
    fn multiplies_concrete_bn128_g1_points_with_reduced_scalars() {
        let scalar = |value: BigInt| Reading::Value(Value::Int(value));
        let mul = |point: Reading, value: BigInt| host(Operation::Mul, &[point, scalar(value)]);
        let group_order = G1_ORDER_INT.clone();

        assert_eq!(mul(generator(), 2.into()), point(doubled()));
        assert_eq!(
            mul(generator(), 0.into()),
            point(g1_point(0.into(), 0.into()))
        );
        assert_eq!(mul(off_curve(), 2.into()), group_bottom());
        assert_eq!(mul(generator(), (-1).into()), point(negated_generator()));
        assert_eq!(
            mul(generator(), group_order.clone()),
            point(g1_point(0.into(), 0.into()))
        );
        assert_eq!(mul(generator(), &group_order + 2), point(doubled()));

        let max_scalar = (BigInt::from(1) << 256) - 1;
        let max_reduced = &max_scalar % &group_order;
        assert_eq!(mul(generator(), max_scalar), mul(generator(), max_reduced));

        let two_to_256 = BigInt::from(1) << 256;
        let two_to_256_reduced = &two_to_256 % &group_order;
        assert_eq!(
            mul(generator(), two_to_256),
            mul(generator(), two_to_256_reduced)
        );

        let negated_doubled = g1_point(
            hex_coordinate("030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3"),
            field_modulus()
                - hex_coordinate(
                    "15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4",
                ),
        );
        assert_eq!(
            mul(generator(), -(&group_order + BigInt::from(2))),
            point(negated_doubled)
        );

        let large_negative = -(BigInt::from(1) << 300_usize);
        let large_negative_residue =
            ((&large_negative % &group_order) + &group_order) % &group_order;
        assert!(large_negative_residue.sign() != Sign::Minus);
        assert_eq!(
            mul(generator(), large_negative),
            mul(generator(), large_negative_residue)
        );

        // A variable scalar.
        assert_eq!(
            host(Operation::Mul, &[generator(), Reading::Opaque]),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn evaluates_concrete_bn128_pairing_products() {
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(Vec::new()), point_list(Vec::new())]
            ),
            boolean(true)
        );
        // The host looks through the elements' injections into `KItem`.
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![generator()]), point_list(vec![q()])]
            ),
            boolean(false)
        );
        assert_eq!(
            host(
                Operation::Ate,
                &[
                    point_list(vec![generator(), negated_generator()]),
                    point_list(vec![q(), q()]),
                ]
            ),
            boolean(true)
        );
    }

    #[test]
    fn rejects_malformed_concrete_bn128_pairing_arguments() {
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![generator()]), point_list(Vec::new())]
            ),
            pairing_bottom()
        );
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![off_curve()]), point_list(vec![q()])]
            ),
            pairing_bottom()
        );
        // A domain value element.
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![Reading::Mismatch]), point_list(vec![q()])]
            ),
            pairing_bottom()
        );
        // `REST` alone: a list of unknown length.
        assert_eq!(
            host(
                Operation::Ate,
                &[list_with_rest(Vec::new()), point_list(Vec::new())]
            ),
            Outcome::NotApplicable
        );
        // A variable element.
        assert_eq!(
            host(
                Operation::Ate,
                &[point_list(vec![Reading::Opaque]), point_list(vec![q()])]
            ),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn constructor_terms_other_than_the_point_constructors_are_not_points() {
        // Another constructor, a G1 point at G2, a domain value: the host reads `Mismatch`.
        assert_eq!(host(Operation::Valid, &[Reading::Mismatch]), boolean(false));
        assert_eq!(
            host(Operation::Add, &[Reading::Mismatch, Reading::Mismatch]),
            group_bottom()
        );
        assert_eq!(
            host(
                Operation::Mul,
                &[Reading::Mismatch, Reading::Value(Value::Int(2.into()))]
            ),
            group_bottom()
        );
        assert_eq!(
            host(Operation::G2Valid, &[Reading::Mismatch]),
            boolean(false)
        );
    }

    #[test]
    fn arguments_the_call_cannot_see_leave_it_unevaluated() {
        // `f(1,2)`, `f()`, `g1Point(h(),2)`, `l()`, `g()`: the host reads `Opaque`.
        assert_eq!(
            host(Operation::Valid, &[Reading::Opaque]),
            Outcome::NotApplicable
        );
        assert_eq!(
            host(Operation::Add, &[Reading::Opaque, generator()]),
            Outcome::NotApplicable
        );
        assert_eq!(
            host(Operation::Mul, &[generator(), Reading::Opaque]),
            Outcome::NotApplicable
        );
        assert_eq!(
            host(Operation::Ate, &[Reading::Opaque, point_list(Vec::new())]),
            Outcome::NotApplicable
        );
        assert_eq!(
            host(Operation::G2Valid, &[Reading::Opaque]),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn a_non_point_argument_is_bottom_whatever_the_opaque_ones_are() {
        for non_point in [Reading::Mismatch, off_curve()] {
            assert_eq!(
                host(Operation::Add, &[Reading::Opaque, non_point.clone()]),
                group_bottom()
            );
            assert_eq!(
                host(Operation::Add, &[non_point.clone(), Reading::Opaque]),
                group_bottom()
            );
            assert_eq!(
                host(Operation::Mul, &[non_point.clone(), Reading::Opaque]),
                group_bottom()
            );
            assert_eq!(
                host(
                    Operation::Ate,
                    &[list_with_rest(vec![non_point]), point_list(vec![q()])]
                ),
                pairing_bottom()
            );
        }
        assert_eq!(
            host(
                Operation::Ate,
                &[
                    point_list(vec![Reading::Opaque]),
                    point_list(vec![q(), q()])
                ]
            ),
            pairing_bottom()
        );
        // A non-point G2 element (a G1 point) after an opaque G1 element.
        assert_eq!(
            host(
                Operation::Ate,
                &[
                    point_list(vec![Reading::Opaque]),
                    point_list(vec![Reading::Mismatch])
                ]
            ),
            pairing_bottom()
        );
        // Unknown length with only valid or opaque elements stays unevaluated.
        assert_eq!(
            host(
                Operation::Ate,
                &[
                    list_with_rest(vec![generator()]),
                    point_list(vec![q(), q()])
                ]
            ),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn the_point_constructor_is_identified_by_its_signature_not_its_name() {
        // The host identifies the notation; on its `Value` readings the provider computes.
        assert_eq!(host(Operation::Valid, &[generator()]), boolean(true));
        assert_eq!(host(Operation::Valid, &[off_curve()]), boolean(false));
        assert_eq!(host(Operation::G2Valid, &[g2_generator()]), boolean(true));
        assert_eq!(
            host(Operation::Add, &[generator(), generator()]),
            point(doubled())
        );
        assert_eq!(
            host(
                Operation::Mul,
                &[generator(), Reading::Value(Value::Int(2.into()))]
            ),
            point(doubled())
        );
        assert_eq!(
            host(
                Operation::Ate,
                &[
                    point_list(vec![generator(), negated_generator()]),
                    point_list(vec![q(), q()])
                ]
            ),
            boolean(true)
        );
        // A different `G1Point` constructor is not a point; a function application may be.
        assert_eq!(host(Operation::Valid, &[Reading::Mismatch]), boolean(false));
        assert_eq!(
            host(Operation::Valid, &[Reading::Opaque]),
            Outcome::NotApplicable
        );
    }

    #[test]
    fn several_constructors_with_the_point_signature_identify_none() {
        // Either candidate of an unidentified notation, or the notation with no definition at
        // hand, reads `Opaque`; a constructor without the signature, or any constructor where
        // none has it, reads `Mismatch`.
        assert_eq!(
            host(Operation::Valid, &[Reading::Opaque]),
            Outcome::NotApplicable
        );
        assert_eq!(
            host(Operation::Add, &[Reading::Opaque, Reading::Opaque]),
            Outcome::NotApplicable
        );
        assert_eq!(host(Operation::Valid, &[Reading::Mismatch]), boolean(false));
        assert_eq!(
            host(Operation::Add, &[generator(), Reading::Mismatch]),
            group_bottom()
        );
        assert_eq!(host(Operation::G2Valid, &[g2_generator()]), boolean(true));
    }

    /// Counts polls, and stops at the poll numbered `stop_at` (from 1).
    struct CountingPoll {
        polls: usize,
        stop_at: Option<usize>,
    }

    impl CountingPoll {
        fn new(stop_at: Option<usize>) -> Self {
            Self { polls: 0, stop_at }
        }
    }

    impl StopPoll for CountingPoll {
        fn check(&mut self) -> Result<(), Stopped> {
            self.polls += 1;
            if self.stop_at == Some(self.polls) {
                Err(Stopped::raised())
            } else {
                Ok(())
            }
        }

        fn exhausted(&mut self, _resource: Exhausted) -> Stopped {
            Stopped::raised()
        }
    }

    #[test]
    fn interrupted_bn128_pairing_stops_before_the_product() {
        let readings = [
            point_list(vec![generator(), generator()]),
            point_list(vec![q(), q()]),
        ];
        let mut poll = CountingPoll::new(Some(1));
        assert_eq!(
            (entry(Operation::Ate).evaluate)(&readings, &mut poll),
            Err(Stopped::raised())
        );
        assert_eq!(poll.polls, 1);
    }

    #[test]
    fn a_pairing_polls_once_then_once_per_element_up_to_the_first_non_point() {
        let polls = |readings: &[Reading]| {
            let mut poll = CountingPoll::new(None);
            let outcome = (entry(Operation::Ate).evaluate)(readings, &mut poll).expect("no stop");
            (outcome, poll.polls)
        };
        // Lists of different lengths: `\bottom` before any poll.
        assert_eq!(
            polls(&[point_list(vec![generator()]), point_list(Vec::new())]),
            (pairing_bottom(), 0)
        );
        assert_eq!(
            polls(&[point_list(Vec::new()), point_list(Vec::new())]),
            (boolean(true), 1)
        );
        assert_eq!(
            polls(&[
                point_list(vec![generator(), negated_generator()]),
                point_list(vec![q(), q()]),
            ]),
            (boolean(true), 5)
        );
        // The first non-point ends the reading: here the second G1 element.
        assert_eq!(
            polls(&[
                point_list(vec![generator(), off_curve()]),
                point_list(vec![q(), q()]),
            ]),
            (pairing_bottom(), 3)
        );
        // An opaque element is passed over; the G2 non-point after it is the fourth poll.
        assert_eq!(
            polls(&[
                point_list(vec![Reading::Opaque, generator()]),
                point_list(vec![Reading::Mismatch, q()]),
            ]),
            (pairing_bottom(), 4)
        );
        // A non-list argument has no elements to poll for.
        assert_eq!(
            polls(&[Reading::Opaque, point_list(vec![q()])]),
            (Outcome::NotApplicable, 2)
        );
        // Every element of an incomplete list is read.
        assert_eq!(
            polls(&[
                list_with_rest(vec![generator()]),
                point_list(vec![q(), q()])
            ]),
            (Outcome::NotApplicable, 4)
        );
    }

    #[test]
    fn validity_sum_and_product_never_poll() {
        let mut poll = CountingPoll::new(Some(1));
        for (operation, readings) in [
            (Operation::Valid, vec![generator()]),
            (Operation::G2Valid, vec![g2_generator()]),
            (Operation::Add, vec![generator(), generator()]),
            (
                Operation::Mul,
                vec![generator(), Reading::Value(Value::Int(2.into()))],
            ),
        ] {
            assert!(
                matches!(
                    (entry(operation).evaluate)(&readings, &mut poll),
                    Ok(Outcome::Value(_))
                ),
                "{operation:?}"
            );
        }
        assert_eq!(poll.polls, 0);
    }

    #[test]
    fn readings_the_protocol_does_not_give_are_failures() {
        let evaluate = |operation: Operation, readings: &[Reading]| {
            (entry(operation).evaluate)(readings, &mut NeverStop).expect("no stop")
        };
        let int = || Reading::Value(Value::Int(1.into()));
        for (operation, readings) in [
            (Operation::Valid, vec![]),
            (Operation::Valid, vec![int()]),
            (Operation::Valid, vec![g2_generator()]),
            (Operation::G2Valid, vec![generator()]),
            (Operation::Add, vec![generator()]),
            (Operation::Add, vec![generator(), point_list(Vec::new())]),
            (Operation::Mul, vec![generator(), generator()]),
            (Operation::Ate, vec![generator(), point_list(Vec::new())]),
            (
                Operation::Ate,
                vec![point_list(vec![q()]), point_list(vec![q()])],
            ),
            (
                Operation::Ate,
                vec![point_list(vec![generator()]), point_list(vec![generator()])],
            ),
        ] {
            assert!(
                matches!(evaluate(operation, &readings), Outcome::Failed(_)),
                "{operation:?} {readings:?}"
            );
        }
    }
}
