//! `JSON.string2json` and `JSON.json2string` (`json.md`): the conversions between a JSON text and
//! a term of `JSON-SYNTAX`'s sort; a responsibility, not an algorithm.
//!
//! K's text settles what each has a value at (kk:t475-json-string-conversions), and names none of
//! the values:
//!
//! - `String2JSON` at a string written in valid JSON (RFC 8259 and ECMA-404's 2nd edition, the
//!   versions t475 reads: one value with whitespace around it and nothing after it) has one term
//!   of the JSON sort no sentence names. krust's term ([`parse`], class `json-term`): `null`,
//!   `true` and `false` the sort's null and Bools; an integer literal with no fraction and no
//!   exponent an `Int`, exact at every size (`-0` is the Int 0); every other number the binary64
//!   `Float` nearest it; a string its decoded code points; an object's members and an array's
//!   elements in their written order.
//! - At the edges of valid JSON (kk:t805-json-valid-text-edges: an object holding a name twice,
//!   a string escape of a lone UTF-16 surrogate, a number whose nearest binary64 is infinite) the
//!   text is valid and `String2JSON` has one term no sentence names there too (class
//!   `json-edge-term`, citing t805). krust's term keeps every member of an object, a repeated
//!   name included, in written order, two equal decoded names staying two members; writes each
//!   lone surrogate as U+FFFD (the term being unnamed, every string is a candidate under every
//!   reading of kk:t802's surrogate point, so the pick rests on no reading of it); and reads a
//!   number beyond binary64 as the infinity of its sign, its nearest binary64 value under
//!   round-to-nearest.
//! - `String2JSON` at a string not written in valid JSON has no value (t475 (6)): the text's
//!   answer, which no registry row reads, so nothing is recorded and no mode stops.
//! - `JSON2String` at a term JSON's syntax has a string for has one string no sentence names.
//!   krust's string ([`write`], class `json-text`): no whitespace, members and elements in the
//!   term's order, a string escaping `"`, `\` and the control characters only, a binary64 Float
//!   in its shortest round-trip decimal, written with a `.` or an exponent, and a finite Float of
//!   another format as the decimal body of the text `Float2String` writes for it, without its
//!   format suffix (`1.0f` is `1.00000000e+00`, `float::json_number_of`).
//! - `JSON2String` at a term JSON's syntax has no string for is the open point
//!   json2string-non-json-term (kk:t795-json2string-non-json-term (6)), decided `converted`: one
//!   string no sentence names. That is an infinite or NaN Float of any format (`Infinityf` too),
//!   an entry standing alone, an object holding a value that is no entry (`{ 1 }`), an array
//!   holding an entry, an entry whose value is an entry, and a term holding any of these as a
//!   part (`[ Infinity ]`). krust writes the term's JSON text with each such Float written
//!   `Infinity`, `-Infinity` or `NaN`, each entry as `"k":v`, and each object and array with its
//!   items as they stand.
//! - In a text whose JSON sort a subsort production of its own extends (`syntax JSON ::= Foo`),
//!   `JSON2String` reads the open point json-subsort-extension (kk:t803-json-sort-subsort-only),
//!   decided `own-sort-productions`: the text is unextended, so `JSON2String` has a value at every
//!   term of the sort, the library's own as everywhere and an injected ground constructor term of
//!   `Foo` at t795's point, which krust writes as that term's compact KORE text. `String2JSON` is
//!   no reading of it (json.md:34-35 carries no assumption, t803 (5)).
//!
//! Every value either hook gives is an implementation-chosen value (`ChosenClass::JsonTerm`,
//! `ChosenClass::JsonEdgeTerm`, `ChosenClass::JsonText`, citing t475 or t805, no registry row):
//! only a default-mode execution takes it.
//!
//! Gap (ticket krust-json-strict-names-t475, not blocking): a strict run of the round trip
//! `JSON2String(String2JSON(S))` leaves `String2JSON` unevaluated, as every withheld class is,
//! and then stops at rule-blocks-with-undefined-result, not naming t475.
//!
//! The sort's terms are built from, and read through, the definition's own symbols, found by the
//! K label `json.md` gives each production (`symbol(JSONnull)`, `symbol(JSONEntry)`,
//! `symbol(JSONObject)`, `symbol(JSONList)`, `symbol(JSONs)`), which a symbol declaration's
//! `symbol'Kywd'` attribute holds, and the list's terminator by its shape, the one nullary
//! constructor of the list's sort. Where K's text, or the specifications it reads, rule nothing,
//! the application is refused with a named ticket, its value not computed: a sort with
//! constructors of its own, a Float literal the backend reads no value of.
//!
//! `JSON.isValid`, which no builtin file declares and a definition may (kore.k's `isValidJson`,
//! `(String) : Bool`, `total`), is whether a String is written in valid JSON: `true` exactly at
//! the Strings in `String2JSON`'s domain, `false` at every other, a value the text settles at
//! every String (kk:t475-json-string-conversions (4), (6); [`valid_text`] states the grammar).
//! It reads only the String's code points, by its own check of the grammar, not through
//! [`parse`], whose refusals (a nesting deeper than [`MAX_DEPTH`]) are no verdict on validity.

mod valid_text;

use std::sync::Arc;

use num_bigint::BigInt;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::value::RawValue;

use super::{
    BuiltinResult, HookResult, Stated, Undefinedness, UnsupportedHookReason, at_open_points,
    bool_term, expect_arity, float, string::read_string,
};
use crate::{
    definition::BackendDefinition,
    externalize,
    open_point::{CONVERTED, OWN_SORT_PRODUCTIONS, OpenPoint, REST, chosen_reading},
    term::{Sort, Symbol, Term, TermKind},
};
use k_rust_kore::{kore::printer::Printer, names::BuiltinSort};

/// Ticket: a JSON sort whose symbols are not `JSON-SYNTAX`'s as `json.md` declares them, or that
/// has constructors of its own (t475 (7) sets that text aside).
pub(crate) const EXTENDED_SORT: &str = "krust-json-extended-sort-pending-t475";
/// Ticket: a finite Float literal at `JSON2String` that the backend reads no value of, so writes
/// no `Float2String` text for: a format with a field of 1, a text beyond
/// `MAX_FLOAT_CANONICAL_BITS`, a literal above its format's range.
pub(crate) const FLOAT_FORMAT: &str = "krust-json2string-float-format-pending-t475";
// (Moved: `[ Infinity ]` was the ticket `krust-json2string-nested-non-json-pending-t795`, and
// `Infinityf` and `1.0f` the ticket `krust-json2string-float-format-pending-t475`: t795 (6)
// reaches a Float of every infinite or NaN value whatever its suffix, and a term holding one,
// and a finite Float of another format has the number its `Float2String` text writes.
// `krust-json2string-misplaced-entry-pending-t795` (`{ 1 }`, `[ "k" : true ]`, an entry's value
// an entry) is t795's `converted` case too, no text of JSON's grammar having such an object or
// array. `krust-json-subsort-extension-pending-t803` is the open point json-subsort-extension.
// `krust-json-duplicate-key-pending-t475`, `krust-json-lone-surrogate-pending-t475` and
// `krust-json-number-beyond-binary64-pending-t475` are valid texts with one term no sentence
// names, kk:t805-json-valid-text-edges, class `json-edge-term`.)

/// The deepest nesting either conversion follows; deeper texts and terms are refused as too
/// large, not ruled on.
const MAX_DEPTH: usize = 512;

/// kk:t795-json2string-non-json-term's readings other than `converted`.
const SYNTAX: &str = "syntax";

/// A JSON value as krust reads a valid JSON text, or a term of the JSON sort.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Node {
    Null,
    Bool(bool),
    Int(BigInt),
    /// A finite binary64 value.
    Float(f64),
    /// An infinite or NaN Float of any format, named `Infinity`, `-Infinity` or `NaN`: a part of a
    /// term JSON's syntax has no string for (kk:t795-json2string-non-json-term (6)). [`parse`]
    /// gives an infinity only at a number beyond binary64 (kk:t805-json-valid-text-edges).
    NonFinite(&'static str),
    /// A finite Float of a format other than binary64, as the number its `Float2String` text
    /// writes (`float::json_number_of`). Only a read of a term gives one.
    Spelled(String),
    /// A part of a term JSON's syntax has no string for, written by krust under t795's
    /// `converted`: an entry where a value stands, an object or array holding a misplaced item,
    /// a ground term of a sort of the text's own below JSON. Only a read of a term gives one.
    Written(String),
    String(String),
    Array(Vec<Node>),
    Object(Vec<(String, Node)>),
}

impl Node {
    /// Whether the node is or holds a [`Node::NonFinite`] or a [`Node::Written`], so that its
    /// string is t795's.
    fn holds_non_json(&self) -> bool {
        match self {
            Self::NonFinite(_) | Self::Written(_) => true,
            Self::Array(elements) => elements.iter().any(Self::holds_non_json),
            Self::Object(members) => members.iter().any(|(_, value)| value.holds_non_json()),
            _ => false,
        }
    }
}

/// Why a text has no term krust gives.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Refusal {
    /// The text is not written in valid JSON.
    Invalid,
    /// A case no ruling reaches, named by its ticket.
    Ticket(&'static str, String),
    /// Nesting deeper than [`MAX_DEPTH`].
    TooDeep,
}

/// An object's members in their written order, duplicates kept, each name's and value's raw text
/// (a name is decoded by [`string_value`], which reads a lone surrogate escape too).
struct Members(Vec<(Box<RawValue>, Box<RawValue>)>);

impl<'de> Deserialize<'de> for Members {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Of;
        impl<'de> Visitor<'de> for Of {
            type Value = Members;
            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a JSON object")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Members, A::Error> {
                let mut members = Vec::new();
                while let Some(member) = map.next_entry::<Box<RawValue>, Box<RawValue>>()? {
                    members.push(member);
                }
                Ok(Members(members))
            }
        }
        deserializer.deserialize_map(Of)
    }
}

/// The value `text` is written as, where it is written in valid JSON.
pub(crate) fn parse(text: &str) -> Result<Node, Refusal> {
    // A `RawValue` read validates the whole text against JSON's grammar, rejects trailing input
    // (a NUL included) and follows any nesting without recursing; it reads a `\u` escape's four
    // digits without asking whether they name a code point.
    Ok(parse_with_edges(text)?.0)
}

/// [`parse`]'s value, and whether the text is at an edge of valid JSON
/// (kk:t805-json-valid-text-edges): an object holds a name twice, compared after decoding, a
/// string escape names a lone surrogate, or a number's nearest binary64 is infinite.
fn parse_with_edges(text: &str) -> Result<(Node, bool), Refusal> {
    let raw: Box<RawValue> = serde_json::from_str(text).map_err(|_| Refusal::Invalid)?;
    let mut edge = false;
    let node = node(raw.get(), 0, &mut edge)?;
    Ok((node, edge))
}

/// Whether `arguments` is one `String` literal written in valid JSON that krust gives a term:
/// where `String2JSON`'s value is one term no sentence names (`ChosenClass::JsonTerm`, or
/// `ChosenClass::JsonEdgeTerm` where [`at_an_edge`]).
pub(super) fn has_a_term(arguments: &[Term]) -> bool {
    matches!(arguments, [text] if read_string(text).is_some_and(|text| parse(text).is_ok()))
}

/// Whether `arguments` is one `String` literal written in valid JSON at one of its edges
/// (kk:t805-json-valid-text-edges), where krust gives a term ([`parse_with_edges`]).
pub(super) fn at_an_edge(arguments: &[Term]) -> bool {
    matches!(
        arguments,
        [text] if read_string(text)
            .is_some_and(|text| matches!(parse_with_edges(text), Ok((_, true))))
    )
}

/// The value of `raw`, a valid JSON value without surrounding whitespace; `edge` set where it is
/// at an edge of valid JSON ([`parse_with_edges`]).
fn node(raw: &str, depth: usize, edge: &mut bool) -> Result<Node, Refusal> {
    if depth > MAX_DEPTH {
        return Err(Refusal::TooDeep);
    }
    // `raw` was validated, so its structure reads; names and strings are decoded by
    // `string_value`, which reads every escape.
    let structure = |_| Refusal::Invalid;
    Ok(match raw.as_bytes().first() {
        Some(b'{') => {
            let Members(members) = serde_json::from_str(raw).map_err(structure)?;
            let mut names = std::collections::BTreeSet::new();
            let mut object = Vec::with_capacity(members.len());
            for (name, value) in members {
                let name = string_value(name.get(), edge);
                // krust keeps every member, a repeated name too, in written order.
                *edge |= !names.insert(name.clone());
                object.push((name, node(value.get(), depth + 1, edge)?));
            }
            Node::Object(object)
        }
        Some(b'[') => {
            let elements: Vec<Box<RawValue>> = serde_json::from_str(raw).map_err(structure)?;
            Node::Array(
                elements
                    .iter()
                    .map(|element| node(element.get(), depth + 1, edge))
                    .collect::<Result<_, _>>()?,
            )
        }
        Some(b'"') => Node::String(string_value(raw, edge)),
        _ => match raw {
            "null" => Node::Null,
            "true" => Node::Bool(true),
            "false" => Node::Bool(false),
            number => self::number(number, edge)?,
        },
    })
}

/// The code points of `raw`, a valid JSON string with its quotes, its escapes decoded: a pair of
/// surrogate escapes the code point it encodes, and a lone surrogate escape U+FFFD, krust's
/// `String` holding Unicode scalar values only (`edge` set there).
fn string_value(raw: &str, edge: &mut bool) -> String {
    let body = &raw[1..raw.len() - 1];
    let mut units: Vec<u16> = Vec::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            let mut buffer = [0; 2];
            units.extend_from_slice(c.encode_utf16(&mut buffer));
            continue;
        }
        let unit = match chars.next() {
            Some('u') => {
                let digits: String = chars.by_ref().take(4).collect();
                u16::from_str_radix(&digits, 16).expect("a validated \\u escape")
            }
            Some('b') => 0x08,
            Some('f') => 0x0c,
            Some('n') => 0x0a,
            Some('r') => 0x0d,
            Some('t') => 0x09,
            Some(other) => other as u16,
            None => unreachable!("a validated string ends no escape early"),
        };
        units.push(unit);
    }
    char::decode_utf16(units.iter().copied())
        .map(|unit| {
            unit.unwrap_or_else(|_| {
                *edge = true;
                char::REPLACEMENT_CHARACTER
            })
        })
        .collect()
}

/// A JSON number's value from its text: an `Int` where it has no fraction and no exponent, read
/// exactly, and otherwise the binary64 value nearest it (Rust's reading rounds correctly, ties to
/// even). Where that nearest value is infinite (`1e400`), krust's term is that infinity, the
/// value round-to-nearest gives (`edge` set: kk:t805-json-valid-text-edges).
fn number(text: &str, edge: &mut bool) -> Result<Node, Refusal> {
    if !text.contains(['.', 'e', 'E']) {
        return text
            .parse::<BigInt>()
            .map(Node::Int)
            .map_err(|_| Refusal::Invalid);
    }
    let value = text.parse::<f64>().map_err(|_| Refusal::Invalid)?;
    if value.is_finite() {
        return Ok(Node::Float(value));
    }
    *edge = true;
    Ok(Node::NonFinite(if value > 0.0 {
        "Infinity"
    } else {
        "-Infinity"
    }))
}

/// krust's JSON text of `node` (class `json-text`): at a node holding a [`Node::NonFinite`],
/// t795's `converted` string, writing that part as its name (`[Infinity]`), no JSON text.
pub(crate) fn write(node: &Node) -> String {
    let mut out = String::new();
    write_into(node, &mut out);
    out
}

fn write_into(node: &Node, out: &mut String) {
    match node {
        Node::Null => out.push_str("null"),
        Node::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
        Node::Int(value) => out.push_str(&value.to_string()),
        Node::Float(value) => out.push_str(&binary64_text(*value)),
        Node::NonFinite(name) => out.push_str(name),
        Node::Spelled(text) | Node::Written(text) => out.push_str(text),
        Node::String(value) => out.push_str(&string_text(value)),
        Node::Array(elements) => {
            out.push('[');
            for (index, element) in elements.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                write_into(element, out);
            }
            out.push(']');
        }
        Node::Object(members) => {
            out.push('{');
            for (index, (key, value)) in members.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push_str(&string_text(key));
                out.push(':');
                write_into(value, out);
            }
            out.push('}');
        }
    }
}

/// A JSON string of `value`: `"`, `\` and the control characters escaped, nothing else.
fn string_text(value: &str) -> String {
    serde_json::to_string(value).expect("a string serializes")
}

/// The shortest decimal that reads back as the finite binary64 `value`, with a `.` or an
/// exponent so that [`parse`] reads it back as a Float, not an Int.
fn binary64_text(value: f64) -> String {
    let text = format!("{value:?}");
    debug_assert!(text.contains(['.', 'e']), "{text}");
    text
}

/// The definition's `JSON-SYNTAX` symbols.
struct Symbols<'a> {
    null: &'a Arc<Symbol>,
    entry: &'a Arc<Symbol>,
    object: &'a Arc<Symbol>,
    list: &'a Arc<Symbol>,
    cons: &'a Arc<Symbol>,
    nil: &'a Arc<Symbol>,
    json: Sort,
    key: Sort,
    /// The sorts below JSON that are none of `JSON-SYNTAX`'s `String`, `Int`, `Float` and `Bool`
    /// nor below one of them: each a subsort of the text's own (kk:t803-json-sort-subsort-only).
    own_subsorts: Vec<Sort>,
}

fn extended(detail: impl Into<String>) -> Refusal {
    Refusal::Ticket(EXTENDED_SORT, detail.into())
}

impl<'a> Symbols<'a> {
    /// The symbols, each found by its K label and checked against `json.md`'s declaration.
    fn of(definition: &'a BackendDefinition) -> Result<Self, Refusal> {
        let labelled = |label: &str, arity: usize| {
            definition
                .symbol_labelled(label)
                .filter(|symbol| {
                    symbol.argument_sorts.len() == arity
                        && symbol.sort_variables.is_empty()
                        && symbol.attributes.declares_constructor()
                })
                .ok_or_else(|| extended(format!("no one constructor {label} of arity {arity}")))
        };
        let null = labelled("JSONnull", 0)?;
        let entry = labelled("JSONEntry", 2)?;
        let object = labelled("JSONObject", 1)?;
        let list = labelled("JSONList", 1)?;
        let cons = labelled("JSONs", 2)?;
        let json = null.result_sort;
        let jsons = cons.result_sort;
        let key = entry.argument_sorts[0];
        let shaped = entry.result_sort == json
            && entry.argument_sorts[1] == json
            && [object, list]
                .iter()
                .all(|symbol| symbol.result_sort == json && symbol.argument_sorts[0] == jsons)
            && cons.argument_sorts == [json, jsons];
        if !shaped {
            return Err(extended(
                "JSON-SYNTAX's symbols have other sorts than json.md's",
            ));
        }
        let mut nils = definition.symbols().values().filter(|symbol| {
            symbol.result_sort == jsons
                && symbol.argument_sorts.is_empty()
                && symbol.attributes.declares_constructor()
        });
        let (Some(nil), None) = (nils.next(), nils.next()) else {
            return Err(extended("the JSONs sort has no one nullary constructor"));
        };
        let own = [null, entry, object, list];
        if definition.symbols().values().any(|symbol| {
            symbol.result_sort == json
                && symbol.attributes.declares_constructor()
                && !own.iter().any(|known| known.name == symbol.name)
        }) {
            return Err(extended("the JSON sort has constructors of its own"));
        }
        // JSON-SYNTAX's own subsort productions of the sort are `String`, `Int`, `Float` and
        // `Bool` (json.md:24); every sort below JSON is one of them, or below one of them, unless
        // a production of the text's own makes it a subsort (kk:t803-json-sort-subsort-only).
        let graph = definition.sort_graph();
        let library = [
            BuiltinSort::String,
            BuiltinSort::Int,
            BuiltinSort::Float,
            BuiltinSort::Bool,
        ]
        .map(Sort::builtin);
        let below_json = graph
            .closures()
            .find(|(sort, _)| *sort.sort() == json)
            .map(|(_, below)| below.iter().map(|sort| *sort.sort()).collect::<Vec<_>>())
            .unwrap_or_default();
        let own_subsorts = below_json
            .into_iter()
            .filter(|sort| {
                *sort != json
                    && !library
                        .iter()
                        .any(|known| graph.check_subsort(sort, known) == Ok(true))
            })
            .collect();
        Ok(Self {
            null,
            entry,
            object,
            list,
            cons,
            nil,
            json,
            key,
            own_subsorts,
        })
    }

    /// Whether a subsort production of the text's own extends the JSON sort, so that
    /// `JSON2String` reads the open point json-subsort-extension (kk:t803-json-sort-subsort-only).
    fn subsort_extended(&self) -> bool {
        !self.own_subsorts.is_empty()
    }

    fn apply(symbol: &Arc<Symbol>, arguments: Vec<Term>) -> Term {
        Term::application(symbol.clone(), Vec::new(), arguments)
    }

    /// `literal`, of the builtin sort `from`, as a term of `to`.
    fn inject(from: BuiltinSort, to: Sort, literal: Term) -> Term {
        let from = Sort::builtin(from);
        if from == to {
            literal
        } else {
            Term::injection(from, to, literal)
        }
    }

    /// The term of `node`.
    fn term(&self, node: &Node) -> Term {
        match node {
            Node::Null => Self::apply(self.null, Vec::new()),
            Node::Bool(value) => Self::inject(BuiltinSort::Bool, self.json, Term::bool(*value)),
            Node::Int(value) => Self::inject(BuiltinSort::Int, self.json, Term::int(value.clone())),
            Node::Float(value) => {
                Self::inject(BuiltinSort::Float, self.json, float::binary64_term(*value))
            }
            Node::Spelled(_) | Node::Written(_) => {
                unreachable!("only a read of a term gives a spelled or written part")
            }
            // `parse` gives an infinity at a number beyond binary64: that binary64 value.
            Node::NonFinite(name) => Self::inject(
                BuiltinSort::Float,
                self.json,
                float::binary64_term(match *name {
                    "Infinity" => f64::INFINITY,
                    "-Infinity" => f64::NEG_INFINITY,
                    _ => f64::NAN,
                }),
            ),
            Node::String(value) => {
                Self::inject(BuiltinSort::String, self.json, Term::string(value))
            }
            Node::Array(elements) => Self::apply(
                self.list,
                vec![self.items(elements.iter().map(|e| self.term(e)))],
            ),
            Node::Object(members) => Self::apply(
                self.object,
                vec![self.items(members.iter().map(|(key, value)| {
                    Self::apply(
                        self.entry,
                        vec![
                            Self::inject(BuiltinSort::String, self.key, Term::string(key)),
                            self.term(value),
                        ],
                    )
                }))],
            ),
        }
    }

    fn items(&self, items: impl DoubleEndedIterator<Item = Term>) -> Term {
        items
            .rev()
            .fold(Self::apply(self.nil, Vec::new()), |tail, head| {
                Self::apply(self.cons, vec![head, tail])
            })
    }
}

/// Why a term has no text krust writes.
enum Unread {
    /// The term is not built from `JSON-SYNTAX`'s constructors over literals.
    Symbolic,
    Refused(Refusal),
}

impl Symbols<'_> {
    /// The node `term` is. A part JSON's grammar has no text for, at the argument itself or
    /// inside it, is a [`Node::Written`] (kk:t795-json2string-non-json-term (6)): an entry where
    /// a value stands (alone, in an array, as an entry's value), an object holding a value that
    /// is no entry, and a ground term of a sort of the text's own below JSON.
    fn read(&self, term: &Term, depth: usize) -> Result<Node, Unread> {
        if depth > MAX_DEPTH {
            return Err(Unread::Refused(Refusal::TooDeep));
        }
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => {
                if symbol.name == self.null.name {
                    Ok(Node::Null)
                } else if symbol.name == self.list.name {
                    let elements = self
                        .listed(&arguments[0])?
                        .into_iter()
                        .map(|element| self.read(element, depth + 1))
                        .collect::<Result<_, _>>()?;
                    Ok(Node::Array(elements))
                } else if symbol.name == self.object.name {
                    self.object(&arguments[0], depth)
                } else if symbol.name == self.entry.name {
                    let (key, value) = self.member(arguments, depth)?;
                    Ok(Node::Written(entry_text(&key, &value)))
                } else if symbol.attributes.declares_constructor() {
                    Err(Unread::Refused(extended(format!(
                        "{} is no constructor of json.md's JSON sort",
                        symbol.name
                    ))))
                } else {
                    Err(Unread::Symbolic)
                }
            }
            TermKind::Injection { term, .. } if self.own_subsorts.contains(&term.sort()) => {
                // A term of the text's own sort, which JSON's syntax has no text for: krust
                // writes it as its compact KORE text, once it is a ground constructor term.
                if constructor_value(term) {
                    Ok(Node::Written(
                        Printer::compact().print_pattern(&externalize::term(term)),
                    ))
                } else {
                    Err(Unread::Symbolic)
                }
            }
            TermKind::Injection { term, .. } => self.literal(term),
            _ => Err(Unread::Symbolic),
        }
    }

    /// An object of the `JSONs` list `members`: its entries' names and values, and where it holds
    /// a value that is no entry, the [`Node::Written`] text of the object with each item as it
    /// stands (`{1}`).
    fn object(&self, members: &Term, depth: usize) -> Result<Node, Unread> {
        let mut entries = Vec::new();
        let mut items = Vec::new();
        let mut stray = false;
        for member in self.listed(members)? {
            if let TermKind::Application {
                symbol, arguments, ..
            } = member.kind()
                && symbol.name == self.entry.name
            {
                let (key, value) = self.member(arguments, depth)?;
                items.push(entry_text(&key, &value));
                entries.push((key, value));
            } else {
                let value = self.read(member, depth + 1)?;
                items.push(write(&value));
                stray = true;
            }
        }
        Ok(if stray {
            Node::Written(format!("{{{}}}", items.join(",")))
        } else {
            Node::Object(entries)
        })
    }

    /// An entry's key and value.
    fn member(&self, arguments: &[Term], depth: usize) -> Result<(String, Node), Unread> {
        let key = match arguments[0].kind() {
            TermKind::Injection { term, .. } => read_string(term),
            _ => read_string(&arguments[0]),
        }
        .ok_or(Unread::Symbolic)?
        .to_owned();
        Ok((key, self.read(&arguments[1], depth + 1)?))
    }

    /// A literal of `String`, `Int`, `Bool` or `Float` injected into the JSON sort. An infinite or
    /// NaN Float of any format is a [`Node::NonFinite`], at the argument itself or inside it
    /// (kk:t795-json2string-non-json-term (6)); a finite Float of a format other than binary64 is
    /// a [`Node::Spelled`], refused only where the backend reads no value of it.
    fn literal(&self, term: &Term) -> Result<Node, Unread> {
        if let Some(value) = read_string(term) {
            return Ok(Node::String(value.to_owned()));
        }
        if let Some(value) = super::read_int(term) {
            return Ok(Node::Int(value));
        }
        if let Some(value) = super::read_bool(term) {
            return Ok(Node::Bool(value));
        }
        if let Some(name) = float::non_finite_of(term) {
            return Ok(Node::NonFinite(name));
        }
        match float::binary64_of(term) {
            Some(Some(value)) if value.is_finite() => Ok(Node::Float(value)),
            // `non_finite_of` reads every infinite or NaN token; a binary64 value read so is one.
            Some(Some(value)) => Ok(Node::NonFinite(if value.is_nan() {
                "NaN"
            } else if value > 0.0 {
                "Infinity"
            } else {
                "-Infinity"
            })),
            Some(None) => float::json_number_of(term)
                .map(Node::Spelled)
                .ok_or_else(|| {
                    Unread::Refused(Refusal::Ticket(
                        FLOAT_FORMAT,
                        "a Float literal the backend reads no value of".to_owned(),
                    ))
                }),
            None => Err(Unread::Symbolic),
        }
    }

    /// The items of a `JSONs` list, in order.
    fn listed<'t>(&self, mut list: &'t Term) -> Result<Vec<&'t Term>, Unread> {
        let mut items = Vec::new();
        loop {
            let TermKind::Application {
                symbol, arguments, ..
            } = list.kind()
            else {
                return Err(Unread::Symbolic);
            };
            if symbol.name == self.nil.name {
                return Ok(items);
            }
            if symbol.name != self.cons.name {
                return Err(Unread::Symbolic);
            }
            items.push(&arguments[0]);
            list = &arguments[1];
        }
    }
}

/// An entry's text, `"k":v`.
fn entry_text(key: &str, value: &Node) -> String {
    let mut text = string_text(key);
    text.push(':');
    write_into(value, &mut text);
    text
}

/// Whether `term` is built from constructors, injections and domain values alone: a value no
/// step rewrites, which krust writes ([`Symbols::read`]).
fn constructor_value(term: &Term) -> bool {
    match term.kind() {
        TermKind::DomainValue { .. } => true,
        TermKind::Injection { term, .. } => constructor_value(term),
        TermKind::Application {
            symbol, arguments, ..
        } => symbol.attributes.declares_constructor() && arguments.iter().all(constructor_value),
        _ => false,
    }
}

fn refused(hook: &str, refusal: Refusal) -> BuiltinResult {
    let detail = match refusal {
        Refusal::Ticket(ticket, detail) => {
            format!("{hook} is not evaluated here: {detail} (ticket {ticket})")
        }
        Refusal::TooDeep => format!(
            "{hook} is not evaluated at a nesting deeper than {MAX_DEPTH} levels in this backend"
        ),
        Refusal::Invalid => unreachable!("an invalid text has no value, refused by no ticket"),
    };
    BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange { detail })
}

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    definition: Option<&BackendDefinition>,
) -> HookResult<BuiltinResult> {
    match hook {
        "JSON.string2json" => string2json(arguments, definition),
        "JSON.json2string" => json2string(arguments, definition),
        "JSON.isValid" => is_valid(arguments),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// Without a definition there are no `JSON-SYNTAX` symbols to build or read a term with.
fn without_definition() -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented)
}

fn string2json(
    arguments: &[Term],
    definition: Option<&BackendDefinition>,
) -> HookResult<BuiltinResult> {
    const HOOK: &str = "JSON.string2json";
    expect_arity(HOOK, arguments, 1)?;
    let Some(text) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let node = match parse(text) {
        Ok(node) => node,
        // A string not written in valid JSON is outside the strings json.md:34-35 states
        // `String2JSON` converts, where the text gives no value (t475 (6)): the text's answer,
        // which no registry row reads, so nothing is recorded and no mode stops.
        Err(Refusal::Invalid) => return Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
        Err(refusal) => return Ok(refused(HOOK, refusal)),
    };
    let Some(definition) = definition else {
        return Ok(without_definition());
    };
    Ok(match Symbols::of(definition) {
        Ok(symbols) => BuiltinResult::Value(symbols.term(&node)),
        Err(refusal) => refused(HOOK, refusal),
    })
}

/// `JSON.isValid(S)`: whether `S`'s code points are one JSON text ([`valid_text`]). Every String
/// has the one value its grammar decides, so the value is the text's, in every mode, with no
/// reading; a String the argument does not hold yet (a variable, a function application) leaves
/// it unevaluated.
fn is_valid(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("JSON.isValid", arguments, 1)?;
    let Some(text) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(bool_term(valid_text::is_json_text(
        text.chars().map(u32::from),
    ))))
}

fn json2string(
    arguments: &[Term],
    definition: Option<&BackendDefinition>,
) -> HookResult<BuiltinResult> {
    const HOOK: &str = "JSON.json2string";
    expect_arity(HOOK, arguments, 1)?;
    let Some(definition) = definition else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let symbols = match Symbols::of(definition) {
        Ok(symbols) => symbols,
        Err(refusal) => return Ok(refused(HOOK, refusal)),
    };
    // The whole term is read before any point is: a ticket anywhere in it refuses the
    // application, whatever non-JSON part it also holds.
    let node = match symbols.read(&arguments[0], 0) {
        Ok(node) => node,
        Err(Unread::Symbolic) => return Ok(BuiltinResult::NotApplicable),
        Err(Unread::Refused(refusal)) => return Ok(refused(HOOK, refusal)),
    };
    let text = write(&node);
    let mut readings = Vec::new();
    // In a text a subsort production of its own extends, whether 35-37 gives `JSON2String` a
    // value at all is json-subsort-extension's (kk:t803-json-sort-subsort-only (5)), at the
    // library's terms as at an injected one.
    let subsort = OpenPoint::JSON_SUBSORT_EXTENSION;
    let extension = symbols
        .subsort_extended()
        .then(|| chosen_reading(subsort, false));
    if let Some(reading) = extension {
        readings.push((subsort, reading));
    }
    let non_json = OpenPoint::JSON2STRING_NON_JSON_TERM;
    let conversion = node
        .holds_non_json()
        .then(|| chosen_reading(non_json, false));
    if let Some(reading) = conversion {
        readings.push((non_json, reading));
    }
    let Some(&(point, _)) = readings.last() else {
        return Ok(BuiltinResult::Value(Term::string(text)));
    };
    at_open_points(point, &readings, &arguments[0], || {
        let rest = |reading| reading == REST;
        let extension = extension.map(Option::unwrap_or_default);
        let conversion = conversion.map(Option::unwrap_or_default);
        if extension.is_some_and(rest) || conversion.is_some_and(rest) {
            return Some(Stated::Nothing);
        }
        if extension.is_some_and(|reading| reading != OWN_SORT_PRODUCTIONS) {
            // inherited-constructors: no sentence states a value; krust computes none.
            return None;
        }
        match conversion {
            None | Some(CONVERTED) => {
                Some(Stated::Answer(BuiltinResult::Value(Term::string(&text))))
            }
            Some(SYNTAX) => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
            Some(_) => None,
        }
    })
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;

    use super::{Node, Refusal, parse, parse_with_edges, write};

    /// `text`'s node, which is at an edge of valid JSON (kk:t805-json-valid-text-edges).
    fn at_edge(text: &str) -> Node {
        match parse_with_edges(text) {
            Ok((node, true)) => node,
            other => panic!("{text}: {other:?}"),
        }
    }

    /// `JSON.isValid` is dispatched with no definition: a Bool at every String, `true` exactly
    /// where the grammar holds (each `false` beside a `true` differing only in the cause),
    /// unevaluated at a variable, an arity error at two arguments. Its value is the text's, so no
    /// implementation-chosen class fires at it.
    #[test]
    fn json_is_valid_dispatch_gives_the_grammar_s_bool() {
        use crate::{
            builtin::{
                BuiltinError, BuiltinResult, HookOutcome, Undefinedness, chosen_value,
                evaluate_hook,
            },
            term::{Sort, Term, Variable},
        };
        let is_valid = |argument: Term| evaluate_hook("JSON.isValid", &[argument]);
        for (good, bad) in [
            ("null", ""),
            ("[1]", "[1,]"),
            (r#"{"a":1,"a":2}"#, r#"{"a":1,"a":}"#),
            ("1e400", "1e"),
            (r#""\ud800""#, r#""\ud80""#),
            (" null", "\u{FEFF}null"),
            ("[0]", "[NaN]"),
            ("null", "null\0"),
        ] {
            assert_eq!(
                is_valid(Term::string(good)),
                Ok(Ok(BuiltinResult::Value(Term::bool(true)))),
                "{good:?}"
            );
            assert_eq!(
                is_valid(Term::string(bad)),
                Ok(Ok(BuiltinResult::Value(Term::bool(false)))),
                "{bad:?}"
            );
        }
        let deep = format!("{}{}", "[".repeat(100_000), "]".repeat(100_000));
        assert_eq!(
            is_valid(Term::string(&deep)),
            Ok(Ok(BuiltinResult::Value(Term::bool(true))))
        );
        let variable = Term::variable(Variable::new("S", Sort::simple("SortString")));
        assert_eq!(
            is_valid(variable.clone()),
            Ok(Ok(BuiltinResult::NotApplicable))
        );
        assert!(matches!(
            evaluate_hook("JSON.isValid", &[Term::string("1"), Term::string("1")]),
            Ok(Err(BuiltinError::WrongArity {
                expected: 1,
                actual: 2,
                ..
            }))
        ));
        for outcome in [
            HookOutcome::Value(&Term::bool(true)),
            HookOutcome::Value(&Term::bool(false)),
            HookOutcome::Unknown,
            HookOutcome::Bottom(Undefinedness::Stated),
        ] {
            for argument in [Term::string("[1]"), Term::string("[1,]"), variable.clone()] {
                assert_eq!(
                    chosen_value("JSON.isValid", &[argument], outcome, true),
                    None
                );
            }
        }
    }

    /// `json-term` and `json-text` cite t475 and no row, are withheld in strict mode, and fire
    /// only where the hook gives a value: never at an invalid text or a symbolic argument.
    #[test]
    fn the_json_classes_cite_t475_and_fire_only_at_a_value() {
        use crate::{
            builtin::{ChosenClass, HookOutcome, Undefinedness, chosen_value},
            registry_rows::chosen_row,
            term::{Sort, Term, Variable},
        };
        for class in [ChosenClass::JsonTerm, ChosenClass::JsonText] {
            assert_eq!(class.ruling(), Some("kk:t475-json-string-conversions"));
            assert!(class.withheld_in_strict() && !class.may_be_undefined());
            assert_eq!(chosen_row("JSON.string2json", class), None);
            assert_eq!(chosen_row("JSON.json2string", class), None);
        }
        assert!(!ChosenClass::OutsideDomain.withheld_in_strict());
        let class = |hook: &str, argument: Term, outcome| {
            chosen_value(hook, &[argument], outcome, false).map(|chosen| chosen.class)
        };
        let variable = Term::variable(Variable::new("S", Sort::simple("SortString")));
        // At an edge of valid JSON the term is kk:t805-json-valid-text-edges's.
        let edge = ChosenClass::JsonEdgeTerm;
        assert_eq!(edge.ruling(), Some("kk:t805-json-valid-text-edges"));
        assert!(edge.withheld_in_strict() && !edge.may_be_undefined());
        assert_eq!(chosen_row("JSON.string2json", edge), None);
        for text in [r#"{"a":1,"a":2}"#, r#""\ud800""#, "1e400"] {
            assert_eq!(
                class("JSON.string2json", Term::string(text), HookOutcome::Unknown),
                Some(edge),
                "{text:?}"
            );
        }
        for text in ["", "NaN", "null\0x"] {
            assert_eq!(
                class("JSON.string2json", Term::string(text), HookOutcome::Unknown),
                None,
                "{text:?}"
            );
        }
        assert_eq!(
            class("JSON.string2json", variable.clone(), HookOutcome::Unknown),
            None
        );
        assert_eq!(
            class(
                "JSON.string2json",
                Term::string("[1]"),
                HookOutcome::Unknown
            ),
            Some(ChosenClass::JsonTerm)
        );
        let value = Term::string("1");
        assert_eq!(
            class(
                "JSON.json2string",
                variable.clone(),
                HookOutcome::Value(&value)
            ),
            Some(ChosenClass::JsonText)
        );
        assert_eq!(
            class("JSON.json2string", variable.clone(), HookOutcome::Unknown),
            None
        );
        assert_eq!(
            class(
                "JSON.string2json",
                Term::string(""),
                HookOutcome::Bottom(Undefinedness::Stated)
            ),
            None
        );
    }

    /// Strict RFC 8259: one value, whitespace around it, nothing after it.
    #[test]
    fn a_text_not_written_in_valid_json_has_no_term() {
        for text in [
            "",
            " ",
            "NaN",
            "Infinity",
            "-Infinity",
            "null\0x",
            "nul",
            "1 2",
            "[1,]",
            "{\"a\":1,}",
            "01",
            "1.",
            ".5",
            "+1",
            "'a'",
            "\"a\nb\"",
            "[1] x",
            "{\"a\"}",
            "// c\n1",
            "True",
        ] {
            assert_eq!(parse(text), Err(Refusal::Invalid), "{text:?}");
        }
        assert_eq!(parse(" \t\r\nnull \n"), Ok(Node::Null));
        assert_eq!(parse("1"), Ok(Node::Int(1.into())));
        assert_eq!(parse("\"a\""), Ok(Node::String("a".into())));
    }

    /// An integer literal is an exact `Int` at every size; a fraction or an exponent makes a
    /// binary64 `Float`.
    #[test]
    fn numbers_read_as_int_or_binary64_float() {
        let big = "123456789012345678901234567890123456789";
        assert_eq!(parse(big), Ok(Node::Int(big.parse::<BigInt>().unwrap())));
        assert_eq!(parse("-0"), Ok(Node::Int(0.into())));
        assert_eq!(parse("-12"), Ok(Node::Int((-12).into())));
        assert_eq!(parse("1.5"), Ok(Node::Float(1.5)));
        assert_eq!(parse("1e2"), Ok(Node::Float(100.0)));
        assert_eq!(parse("1E-2"), Ok(Node::Float(0.01)));
        assert_eq!(parse("0.1"), Ok(Node::Float(0.1)));
        let Ok(Node::Float(zero)) = parse("-0.0") else {
            panic!("-0.0")
        };
        assert!(zero == 0.0 && zero.is_sign_negative());
        assert_eq!(parse("1e-400"), Ok(Node::Float(0.0)));
        assert!(matches!(parse_with_edges("1e-400"), Ok((_, false))));
        // Beyond binary64: krust's term is the infinity of the number's sign (t805).
        assert_eq!(at_edge("1e400"), Node::NonFinite("Infinity"));
        assert_eq!(
            at_edge("[-1e400]"),
            Node::Array(vec![Node::NonFinite("-Infinity")])
        );
    }

    #[test]
    fn escapes_decode_to_code_points_and_a_lone_surrogate_is_u_fffd() {
        assert_eq!(
            parse(r#""a\"\\\/\b\f\n\r\tAé😀""#),
            Ok(Node::String("a\"\\/\u{8}\u{c}\n\r\tAé😀".into()))
        );
        assert_eq!(parse(r#""\u0000""#), Ok(Node::String("\0".into())));
        assert_eq!(parse(r#""😀""#), Ok(Node::String("😀".into())));
        assert!(matches!(parse_with_edges(r#""😀""#), Ok((_, false))));
        assert_eq!(at_edge(r#""\ud800""#), Node::String("\u{fffd}".into()));
        assert_eq!(
            at_edge(r#""a\udc00\ud800b""#),
            Node::String("a\u{fffd}\u{fffd}b".into())
        );
        assert_eq!(
            at_edge(r#"{"\ud800":["\udc00"]}"#),
            Node::Object(vec![(
                "\u{fffd}".into(),
                Node::Array(vec![Node::String("\u{fffd}".into())])
            )])
        );
    }

    #[test]
    fn nested_values_keep_their_order_and_a_repeated_name_is_kept() {
        assert_eq!(
            parse(r#"{"b":[1,{"a":null}],"a":true}"#),
            Ok(Node::Object(vec![
                (
                    "b".into(),
                    Node::Array(vec![
                        Node::Int(1.into()),
                        Node::Object(vec![("a".into(), Node::Null)])
                    ])
                ),
                ("a".into(), Node::Bool(true)),
            ]))
        );
        // Every member is kept in written order, a repeated name too (t805); names are compared
        // decoded.
        assert_eq!(
            at_edge(r#"{"a":1,"a":2}"#),
            Node::Object(vec![
                ("a".into(), Node::Int(1.into())),
                ("a".into(), Node::Int(2.into()))
            ])
        );
        assert!(matches!(
            parse_with_edges(r#"[{"x":{"a":1,"a":2}}]"#),
            Ok((_, true))
        ));
        assert!(matches!(
            parse_with_edges(r#"[{"a":1},{"a":2}]"#),
            Ok((_, false))
        ));
        let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
        assert!(matches!(parse(&deep), Ok(Node::Array(_))));
        let deeper = format!("{}{}", "[".repeat(600), "]".repeat(600));
        assert_eq!(parse(&deeper), Err(Refusal::TooDeep));
    }

    /// krust's text reads back as the node it was written from.
    #[test]
    fn written_text_reads_back() {
        for text in [
            "null",
            "true",
            "-7",
            "123456789012345678901234567890",
            "1.0",
            "-0.0",
            "0.1",
            "1e300",
            "5e-324",
            r#""a\"\\\n\u0001é😀""#,
            r#"{"b":[1,{"a":null}],"a":[]}"#,
            "[[],{}]",
        ] {
            let node = parse(text).unwrap();
            let written = write(&node);
            assert_eq!(parse(&written), Ok(node.clone()), "{text} -> {written}");
            assert_eq!(write(&parse(&written).unwrap()), written, "{text}");
        }
        assert_eq!(write(&parse(" [ 1 , \"a\" ] ").unwrap()), r#"[1,"a"]"#);
        assert_eq!(write(&parse(r#"{ "k" : true }"#).unwrap()), r#"{"k":true}"#);
        assert_eq!(write(&Node::Float(1.0)), "1.0");
        assert_eq!(write(&Node::Float(1e16)), "1e16");
        // A repeated name is written back as it stands.
        let repeated = r#"{"a":1,"a":2}"#;
        assert_eq!(write(&parse(repeated).unwrap()), repeated);
    }

    /// A finite Float of another format is written as the decimal body of its `Float2String`
    /// text, a number of JSON's syntax, which `parse` reads back as a binary64 Float.
    #[test]
    fn a_float_of_another_format_is_written_as_its_float2string_number() {
        use crate::term::{Sort, Term};
        let float = |token: &str| Term::raw_domain_value(Sort::simple("SortFloat"), token);
        for (token, number) in [
            ("1.0f", "1.00000000e+00"),
            ("-0.5f", "-5.00000000e-01"),
            ("0.0f", "0e+00"),
            ("1.5p20x8", "15e-1"),
        ] {
            let written = super::float::json_number_of(&float(token));
            assert_eq!(written.as_deref(), Some(number), "{token}");
            assert!(
                matches!(parse(number), Ok(Node::Float(_))),
                "{token}: {number}"
            );
        }
        for token in ["Infinityf", "NaN", "1.0p1x8"] {
            assert_eq!(super::float::json_number_of(&float(token)), None, "{token}");
        }
    }

    /// A term holding an infinite or NaN Float as a part is t795's (6): its `converted` string
    /// writes that part by name, and only such a term holds a non-JSON part.
    #[test]
    fn a_non_finite_part_is_written_by_name() {
        let node = Node::Array(vec![
            Node::NonFinite("Infinity"),
            Node::Object(vec![("k".into(), Node::NonFinite("NaN"))]),
            Node::NonFinite("-Infinity"),
        ]);
        assert!(node.holds_non_json());
        assert_eq!(write(&node), r#"[Infinity,{"k":NaN},-Infinity]"#);
        assert!(!parse(r#"[1.5,{"k":null}]"#).unwrap().holds_non_json());
    }
}
