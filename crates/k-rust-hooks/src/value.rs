//! Values a provider reads and returns, the kinds that type them, and the host's readings of
//! the arguments of an application.

use num_bigint::BigInt;

use crate::entry::ConstructorRequirement;

/// A builtin domain sort a parameter, a result or a constructor field may have.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum BuiltinSort {
    /// K's `Int`: an arbitrary-precision integer.
    Int,
    /// K's `Bool`.
    Bool,
    /// K's `Bytes`: a sequence of octets.
    Bytes,
    /// K's `String`.
    String,
}

impl BuiltinSort {
    /// The sort's name in K.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Bool => "Bool",
            Self::Bytes => "Bytes",
            Self::String => "String",
        }
    }
}

/// The index of a constructor requirement in its entry's
/// [`requirements`](crate::Entry::requirements).
///
/// Requirements are local to an entry, so an entry is self-contained: the host resolves each
/// entry's requirements against the definition when the definition is loaded, and two entries
/// that state the same requirement get the same constructor.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RequirementIndex(pub usize);

/// What a parameter or a result of an entry is.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Kind {
    /// A value of a builtin domain sort.
    Sort(BuiltinSort),
    /// A term written with the constructor the requirement names.
    Constructor(RequirementIndex),
    /// A K `List` whose elements are of the inner kind.
    List(Box<Kind>),
}

/// A ground value: what a provider computes on, and what it returns.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Value {
    /// An `Int`.
    Int(BigInt),
    /// A `Bool`.
    Bool(bool),
    /// A `Bytes` value.
    Bytes(Vec<u8>),
    /// A `String` value.
    String(String),
    /// An application of the constructor a requirement of the entry names, to literal fields
    /// of the requirement's field sorts, in order.
    Constructed {
        /// The requirement, in the entry's list.
        requirement: RequirementIndex,
        /// The fields, one per field sort of the requirement.
        fields: Vec<Value>,
    },
    /// A `List` value, its elements in order.
    List(Vec<Value>),
}

impl Value {
    /// The value of a builtin sort, if it is one.
    #[must_use]
    pub fn builtin_sort(&self) -> Option<BuiltinSort> {
        match self {
            Self::Int(_) => Some(BuiltinSort::Int),
            Self::Bool(_) => Some(BuiltinSort::Bool),
            Self::Bytes(_) => Some(BuiltinSort::Bytes),
            Self::String(_) => Some(BuiltinSort::String),
            Self::Constructed { .. } | Self::List(_) => None,
        }
    }

    /// Whether the value is one of `kind`, with requirement indices read in `requirements`
    /// (the entry's).
    #[must_use]
    pub fn conforms(&self, kind: &Kind, requirements: &[ConstructorRequirement]) -> bool {
        match (self, kind) {
            (Self::List(elements), Kind::List(element)) => elements
                .iter()
                .all(|value| value.conforms(element, requirements)),
            (
                Self::Constructed {
                    requirement,
                    fields,
                },
                Kind::Constructor(expected),
            ) => {
                requirement == expected
                    && requirements.get(requirement.0).is_some_and(|shape| {
                        shape.fields.len() == fields.len()
                            && shape
                                .fields
                                .iter()
                                .zip(fields)
                                .all(|(sort, field)| field.builtin_sort() == Some(*sort))
                    })
            }
            (value, Kind::Sort(sort)) => value.builtin_sort() == Some(*sort),
            _ => false,
        }
    }
}

/// The host's reading of one argument of an application at the parameter's [`Kind`].
///
/// A provider evaluates on readings, not on terms: it never sees the definition. The host
/// produces exactly these forms, one per parameter kind:
///
/// | parameter kind | readings |
/// |---|---|
/// | `Sort(s)` | `Value` of sort `s` when the argument is a domain value of `s` as written (no injection is looked through); `Opaque` for every other term, a literal of another sort included |
/// | `Constructor(r)` | `Value(Constructed { requirement: r, .. })`, `Mismatch` or `Opaque`, by the rules below |
/// | `List(k)` | `List` when the argument (injections looked through) is a `List` node, its elements read at `k`; `Opaque` for every other term |
///
/// So `Mismatch` arises only at a constructor requirement, top-level or as a list element, and
/// `Value(Value::List(..))` is never an argument reading: a list arrives element-wise, complete
/// or not ([`ListReading::values`] gives the ground case).
///
/// A constructor requirement's argument, after injections are looked through:
/// - a variable or a conjunction is `Opaque`;
/// - a domain value, a map, a list or a set is `Mismatch` (constructors are free, so it denotes
///   no application of the constructor in any model);
/// - an application whose head is not a free constructor (a function, an equation head) is
///   `Opaque`: it may denote the constructor's application or not;
/// - a free constructor's application, by the requirement's resolution in the definition:
///   - *identified* (exactly one constructor has the requirement's shape): its application with
///     every field a domain value of the field's sort is `Value`, with a field of another form
///     `Opaque`; any other constructor's application is `Mismatch`;
///   - *undeclared* (no constructor has the shape): every constructor application is `Mismatch`;
///   - *unidentified* (several constructors have the shape, or no definition is at hand): an
///     application of a constructor with the shape is `Opaque`, of any other `Mismatch`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Reading {
    /// The argument's value.
    Value(Value),
    /// The argument is definitely not of the requirement's shape: no instance of it is.
    Mismatch,
    /// The argument's value depends on terms the host cannot see (a variable, a function
    /// application), or on a resolution that is not unique.
    Opaque,
    /// A `List` node at a list parameter, read element-wise.
    List(ListReading),
}

impl Reading {
    /// The value read, if the reading is one.
    #[must_use]
    pub fn value(&self) -> Option<&Value> {
        match self {
            Self::Value(value) => Some(value),
            Self::Mismatch | Self::Opaque | Self::List(_) => None,
        }
    }

    /// Whether the reading is one the host produces at `kind` (the table above), with
    /// requirement indices read in `requirements` (the entry's).
    #[must_use]
    pub fn conforms(&self, kind: &Kind, requirements: &[ConstructorRequirement]) -> bool {
        match (self, kind) {
            (Self::Opaque, _) | (Self::Mismatch, Kind::Constructor(_)) => true,
            (Self::Value(Value::List(_)), _) => false,
            (Self::Value(value), Kind::Sort(_) | Kind::Constructor(_)) => {
                value.conforms(kind, requirements)
            }
            (Self::List(list), Kind::List(element)) => list
                .elements
                .iter()
                .all(|reading| reading.conforms(element, requirements)),
            _ => false,
        }
    }
}

/// A `List` argument read element-wise.
///
/// A K list term is a sequence of known elements around at most one unseen part (a variable or
/// a function application standing for a list). `elements` are the known elements in order
/// (those before and after the unseen part, as the host reads them); `complete` holds when there
/// is no unseen part, so the list has exactly these elements.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ListReading {
    /// The known elements, each read at the list parameter's element kind.
    pub elements: Vec<Reading>,
    /// Whether the elements are all of the list's elements.
    pub complete: bool,
}

impl ListReading {
    /// The list's values when it is complete and every element is a value: the ground list.
    #[must_use]
    pub fn values(&self) -> Option<Vec<&Value>> {
        if !self.complete {
            return None;
        }
        self.elements.iter().map(Reading::value).collect()
    }
}
