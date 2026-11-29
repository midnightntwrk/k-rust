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
//! - `String2JSON` at a string not written in valid JSON has no value (t475 (6)), the registry's
//!   departure row string2json-invalid-json deciding `rest`: a default-mode run takes krust's pick
//!   `no-value`, the text column's mutant, and a strict run stops.
//! - `JSON2String` at a term JSON's syntax has a string for has one string no sentence names.
//!   krust's string ([`write`], class `json-text`): no whitespace, members and elements in the
//!   term's order, a string escaping `"`, `\` and the control characters only, a binary64 Float
//!   in its shortest round-trip decimal, written with a `.` or an exponent.
//! - `JSON2String` at an infinite or NaN Float of any format (`Infinityf` too), at an entry
//!   standing alone, and at a term holding such a Float as a part (`[ Infinity ]`), is the open
//!   point json2string-non-json-term (kk:t795-json2string-non-json-term (6)), decided
//!   `converted`: one string no sentence names, which krust writes as its JSON text with each
//!   such Float written `Infinity`, `-Infinity` or `NaN` and the entry as the member `"k":v`.
//!
//! Every value either hook gives is an implementation-chosen value (`ChosenClass::JsonTerm`,
//! `ChosenClass::JsonText`, citing t475, no registry row): only a default-mode execution takes it.
//!
//! The sort's terms are built from, and read through, the definition's own symbols, found by the
//! K label `json.md` gives each production (`symbol(JSONnull)`, `symbol(JSONEntry)`,
//! `symbol(JSONObject)`, `symbol(JSONList)`, `symbol(JSONs)`), which a symbol declaration's
//! `symbol'Kywd'` attribute holds, and the list's terminator by its shape, the one nullary
//! constructor of the list's sort. Where K's text, or the specifications it reads, rule nothing,
//! the application is refused with a named ticket, its value not computed: a duplicate key, a
//! lone surrogate escape, a number beyond binary64, a sort with constructors of its own, a sort
//! a subsort production of the text's own extends (kk:t803-json-sort-subsort-only, whose row
//! is not yet in the registry), a finite Float of another format than binary64, `{ 1 }`, an
//! entry where a value stands.

use std::sync::Arc;

use num_bigint::BigInt;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::value::RawValue;

use super::{
    BuiltinResult, HookResult, Stated, Undefinedness, UnsupportedHookReason, at_open_point,
    expect_arity, float, string::read_string,
};
use crate::{
    definition::BackendDefinition,
    open_point::{CONVERTED, NO_VALUE, OpenPoint, REST, chosen_or_picked, chosen_reading},
    term::{Sort, Symbol, Term, TermKind},
};
use k_rust_kore::names::BuiltinSort;

/// Ticket: an object holding one key twice. RFC 8259 says names SHOULD be unique and that
/// behaviour at a duplicate is unpredictable; which term, if any, such a text converts to is
/// pending the owner's reading of the specifications.
pub(crate) const DUPLICATE_KEY: &str = "krust-json-duplicate-key-pending-t475";
/// Ticket: a string escape of a lone UTF-16 surrogate (`"\ud800"`), which JSON's grammar admits
/// and which names no code point.
pub(crate) const LONE_SURROGATE: &str = "krust-json-lone-surrogate-pending-t475";
/// Ticket: a number whose nearest binary64 value is infinite (`1e400`), which JSON's grammar
/// admits and JSON excludes as a value.
pub(crate) const NUMBER_BEYOND_BINARY64: &str = "krust-json-number-beyond-binary64-pending-t475";
/// Ticket: a JSON sort whose symbols are not `JSON-SYNTAX`'s as `json.md` declares them, or that
/// has constructors of its own (t475 (7) sets that text aside).
pub(crate) const EXTENDED_SORT: &str = "krust-json-extended-sort-pending-t475";
/// Ticket: a Float of a format other than binary64 at `JSON2String`.
pub(crate) const FLOAT_FORMAT: &str = "krust-json2string-float-format-pending-t475";
/// Ticket: an object holding a value that is no entry (`{ 1 }`), an array holding an entry
/// (`[ "k" : true ]`), or an entry whose value is an entry (t795 (6) rules none).
pub(crate) const MISPLACED_ENTRY: &str = "krust-json2string-misplaced-entry-pending-t795";
/// Ticket: a JSON sort that a subsort production of the text's own extends (`syntax JSON ::= Foo`,
/// a sort below JSON that is none of `JSON-SYNTAX`'s `String`, `Int`, `Float` and `Bool`).
/// Whether such a text is extended "with their own constructors" (json.md:35-36) is
/// kk:t803-json-sort-subsort-only's point: its registry row json-subsort-extension, decided
/// `own-sort-productions` (the text is unextended, and `JSON2String` at an injected term of the
/// sort below is kk:t795-json2string-non-json-term's `converted`), is not yet in
/// `kcore/open-points.toml`, so both hooks are refused in such a text until it is.
pub(crate) const SUBSORT_EXTENSION: &str = "krust-json-subsort-extension-pending-t803";
// (Moved: `[ Infinity ]`, an infinite or NaN Float inside an object or an array, was the ticket
// `krust-json2string-nested-non-json-pending-t795`, and `Infinityf` the ticket
// `krust-json2string-float-format-pending-t475`; t795 (6) reaches a Float of every infinite or
// NaN value whatever its precision suffix, and a term holding one as a part, so each is that
// point's `converted` case, kk:t795-json2string-non-json-term.)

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
    /// term JSON's syntax has no string for (kk:t795-json2string-non-json-term (6)). Only a read of
    /// a term gives one; [`parse`] never does, a JSON text having no such number.
    NonFinite(&'static str),
    String(String),
    Array(Vec<Node>),
    Object(Vec<(String, Node)>),
}

impl Node {
    /// Whether the node is or holds a [`Node::NonFinite`], so that its string is t795's.
    fn holds_non_json(&self) -> bool {
        match self {
            Self::NonFinite(_) => true,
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

/// An object's members in their written order, duplicates kept, each value's raw text.
struct Members(Vec<(String, Box<RawValue>)>);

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
                while let Some(member) = map.next_entry::<String, Box<RawValue>>()? {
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
    let raw: Box<RawValue> = serde_json::from_str(text).map_err(|_| Refusal::Invalid)?;
    node(raw.get(), 0)
}

/// Whether `arguments` is one `String` literal written in valid JSON that krust gives a term:
/// where `String2JSON`'s value is one term no sentence names (`ChosenClass::JsonTerm`).
pub(super) fn has_a_term(arguments: &[Term]) -> bool {
    matches!(arguments, [text] if read_string(text).is_some_and(|text| parse(text).is_ok()))
}

/// The value of `raw`, a valid JSON value without surrounding whitespace.
fn node(raw: &str, depth: usize) -> Result<Node, Refusal> {
    if depth > MAX_DEPTH {
        return Err(Refusal::TooDeep);
    }
    // `raw` was validated, so a read of it fails only where its content names no value krust
    // builds: a string escape of a lone surrogate.
    let surrogate = |_| {
        Refusal::Ticket(
            LONE_SURROGATE,
            format!("a string escape names a lone UTF-16 surrogate in {raw}"),
        )
    };
    Ok(match raw.as_bytes().first() {
        Some(b'{') => {
            let Members(members) = serde_json::from_str(raw).map_err(surrogate)?;
            let mut keys = std::collections::BTreeSet::new();
            let mut object = Vec::with_capacity(members.len());
            for (key, value) in members {
                if !keys.insert(key.clone()) {
                    return Err(Refusal::Ticket(
                        DUPLICATE_KEY,
                        format!("an object holds the key {key:?} twice"),
                    ));
                }
                object.push((key, node(value.get(), depth + 1)?));
            }
            Node::Object(object)
        }
        Some(b'[') => {
            let elements: Vec<Box<RawValue>> = serde_json::from_str(raw).map_err(surrogate)?;
            Node::Array(
                elements
                    .iter()
                    .map(|element| node(element.get(), depth + 1))
                    .collect::<Result<_, _>>()?,
            )
        }
        Some(b'"') => Node::String(serde_json::from_str(raw).map_err(surrogate)?),
        _ => match raw {
            "null" => Node::Null,
            "true" => Node::Bool(true),
            "false" => Node::Bool(false),
            number => self::number(number)?,
        },
    })
}

/// A JSON number's value from its text: an `Int` where it has no fraction and no exponent, read
/// exactly, and otherwise the binary64 value nearest it (Rust's reading rounds correctly, ties to
/// even).
fn number(text: &str) -> Result<Node, Refusal> {
    if !text.contains(['.', 'e', 'E']) {
        return text
            .parse::<BigInt>()
            .map(Node::Int)
            .map_err(|_| Refusal::Invalid);
    }
    let value = text.parse::<f64>().map_err(|_| Refusal::Invalid)?;
    if value.is_finite() {
        Ok(Node::Float(value))
    } else {
        Err(Refusal::Ticket(
            NUMBER_BEYOND_BINARY64,
            format!("the number {text} is beyond binary64's finite values"),
        ))
    }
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
        if let Some(own) = below_json.iter().find(|sort| {
            **sort != json
                && !library
                    .iter()
                    .any(|known| graph.check_subsort(sort, known) == Ok(true))
        }) {
            return Err(Refusal::Ticket(
                SUBSORT_EXTENSION,
                format!(
                    "the JSON sort has the subsort {} of the text's own, which \
                     kk:t803-json-sort-subsort-only rules on and no registry row reads yet",
                    own.name()
                ),
            ));
        }
        Ok(Self {
            null,
            entry,
            object,
            list,
            cons,
            nil,
            json,
            key,
        })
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
            // `parse` gives none; the binary64 value of the name, were one built.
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
    /// A term JSON's syntax has no string for, standing alone: kk:t795's point, with krust's
    /// string under `converted`.
    NonJson(String),
    Refused(Refusal),
}

impl Symbols<'_> {
    /// The node `term` is, at a position where a value stands (`top` at the argument itself).
    fn read(&self, term: &Term, top: bool, depth: usize) -> Result<Node, Unread> {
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
                    let mut elements = Vec::new();
                    for element in self.listed(&arguments[0])? {
                        if is(element, self.entry) {
                            return Err(misplaced("an array holds an entry"));
                        }
                        elements.push(self.read(element, false, depth + 1)?);
                    }
                    Ok(Node::Array(elements))
                } else if symbol.name == self.object.name {
                    let mut members = Vec::new();
                    for member in self.listed(&arguments[0])? {
                        let TermKind::Application {
                            symbol, arguments, ..
                        } = member.kind()
                        else {
                            return Err(symbolic_or_misplaced(member));
                        };
                        if symbol.name != self.entry.name {
                            return Err(symbolic_or_misplaced(member));
                        }
                        members.push(self.member(arguments, depth)?);
                    }
                    Ok(Node::Object(members))
                } else if symbol.name == self.entry.name {
                    if !top {
                        return Err(misplaced("an entry stands where a value does"));
                    }
                    let (key, value) = self.member(arguments, depth)?;
                    let mut text = string_text(&key);
                    text.push(':');
                    write_into(&value, &mut text);
                    Err(Unread::NonJson(text))
                } else if symbol.attributes.declares_constructor() {
                    Err(Unread::Refused(extended(format!(
                        "{} is no constructor of json.md's JSON sort",
                        symbol.name
                    ))))
                } else {
                    Err(Unread::Symbolic)
                }
            }
            TermKind::Injection { term, .. } => self.literal(term),
            _ => Err(Unread::Symbolic),
        }
    }

    /// An entry's key and value; its value may not be an entry.
    fn member(&self, arguments: &[Term], depth: usize) -> Result<(String, Node), Unread> {
        let key = match arguments[0].kind() {
            TermKind::Injection { term, .. } => read_string(term),
            _ => read_string(&arguments[0]),
        }
        .ok_or(Unread::Symbolic)?
        .to_owned();
        if is(&arguments[1], self.entry) {
            return Err(misplaced("an entry's value is an entry"));
        }
        Ok((key, self.read(&arguments[1], false, depth + 1)?))
    }

    /// A literal of `String`, `Int`, `Bool` or `Float` injected into the JSON sort. An infinite or
    /// NaN Float of any format is a [`Node::NonFinite`], at the argument itself or inside it
    /// (kk:t795-json2string-non-json-term (6)); a finite Float of a format other than binary64 is
    /// refused.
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
            Some(None) => Err(Unread::Refused(Refusal::Ticket(
                FLOAT_FORMAT,
                "a Float of a format other than binary64".to_owned(),
            ))),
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

fn is(term: &Term, symbol: &Arc<Symbol>) -> bool {
    matches!(term.kind(), TermKind::Application { symbol: head, .. } if head.name == symbol.name)
}

fn misplaced(detail: &str) -> Unread {
    Unread::Refused(Refusal::Ticket(MISPLACED_ENTRY, detail.to_owned()))
}

/// An object's member that is no entry: a value (`{ 1 }`, refused) or a term not yet built.
fn symbolic_or_misplaced(member: &Term) -> Unread {
    match member.kind() {
        TermKind::Injection { .. } => misplaced("an object holds a value that is no entry"),
        TermKind::Application { symbol, .. } if symbol.attributes.declares_constructor() => {
            misplaced("an object holds a value that is no entry")
        }
        _ => Unread::Symbolic,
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
        Refusal::Invalid => unreachable!("an invalid text is the open point's"),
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
        Err(Refusal::Invalid) => {
            // The row is a departure decided `rest` on main, and krust picks `no-value`, its
            // text column. KCore's rel51 drops the row as settled at `no-value`; when it lands
            // the record of the pick goes, and this arm gives `\bottom` with no point.
            let point = OpenPoint::STRING2JSON_INVALID_JSON;
            let own = chosen_or_picked(point, false, NO_VALUE);
            return at_open_point(point, &[own], &arguments[0], || match own? {
                REST => Some(Stated::Nothing),
                NO_VALUE => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
                _ => None,
            });
        }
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
    // The whole term is read before the point is: a ticket anywhere in it refuses the
    // application, whatever non-JSON part it also holds.
    let unread = match symbols.read(&arguments[0], true, 0) {
        Ok(node) if !node.holds_non_json() => {
            return Ok(BuiltinResult::Value(Term::string(write(&node))));
        }
        Ok(node) => Unread::NonJson(write(&node)),
        Err(unread) => unread,
    };
    match unread {
        Unread::Symbolic => Ok(BuiltinResult::NotApplicable),
        Unread::Refused(refusal) => Ok(refused(HOOK, refusal)),
        Unread::NonJson(text) => {
            let point = OpenPoint::JSON2STRING_NON_JSON_TERM;
            let reading = chosen_reading(point, false);
            at_open_point(point, &[reading], &arguments[0], || match reading? {
                CONVERTED => Some(Stated::Answer(BuiltinResult::Value(Term::string(&text)))),
                SYNTAX => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
                REST => Some(Stated::Nothing),
                _ => None,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;

    use super::{
        DUPLICATE_KEY, LONE_SURROGATE, NUMBER_BEYOND_BINARY64, Node, Refusal, parse, write,
    };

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
        for text in ["", "NaN", "null\0x", r#"{"a":1,"a":2}"#] {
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

    fn ticket(text: &str) -> &'static str {
        match parse(text) {
            Err(Refusal::Ticket(ticket, _)) => ticket,
            other => panic!("{text}: {other:?}"),
        }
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
        assert_eq!(ticket("1e400"), NUMBER_BEYOND_BINARY64);
        assert_eq!(ticket("[-1e400]"), NUMBER_BEYOND_BINARY64);
    }

    #[test]
    fn escapes_decode_to_code_points_and_a_lone_surrogate_is_a_ticket() {
        assert_eq!(
            parse(r#""a\"\\\/\b\f\n\r\tAé😀""#),
            Ok(Node::String("a\"\\/\u{8}\u{c}\n\r\tAé😀".into()))
        );
        assert_eq!(parse(r#""\u0000""#), Ok(Node::String("\0".into())));
        assert_eq!(ticket(r#""\ud800""#), LONE_SURROGATE);
        assert_eq!(ticket(r#"{"k":["\udc00"]}"#), LONE_SURROGATE);
    }

    #[test]
    fn nested_values_keep_their_order_and_a_duplicate_key_is_a_ticket() {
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
        assert_eq!(ticket(r#"{"a":1,"a":1}"#), DUPLICATE_KEY);
        // Keys are compared decoded.
        assert_eq!(ticket(r#"{"a":1,"a":2}"#), DUPLICATE_KEY);
        assert_eq!(ticket(r#"[{"x":{"a":1,"a":2}}]"#), DUPLICATE_KEY);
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
