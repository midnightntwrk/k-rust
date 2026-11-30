//! KORE JSON version 1 serialization.
//!
//! The text, JSON, and binary codecs and every traversal of [`Pattern`] and its sorts are iterative and impose no depth limit.
//! [`to_value`], [`to_value_source`], and [`codec::from_value`](super::codec::from_value) build or read a [`serde_json::Value`], whose own serialization, cloning, and destruction recurse once per level; host and RPC ingress therefore decodes KORE from its JSON text with [`from_str`] instead.
//! A [`Pattern`]'s `serde::Serialize` goes through that value and recurses alike.
//! KAST term traits and text codecs, backend pattern internalization, and backend term passes retain their own native-stack bounds.
//!
//! ```toml algorithm
//! id = "kore.json.encode_source"
//! name = "encode KORE JSON from a pattern source"
//! sites = ["to_value_source", "source_to_string", "pattern_fields"]
//! variable = "p = expanded KORE pattern nodes; s = expanded sort nodes in emitted fields; B = string/name payload bytes processed; O = output bytes; h = traversal depth. Source-node acquisition is charged separately when PatternSource::node is not constant-time."
//! counters = []
//! no_counter = "observation JSON counts are recorded by its backend caller"
//!
//! [[cost]]
//! mode = "one JSON value"
//! bound = "O(p + s + B) codec work and returned JSON-value space, plus the cost of acquiring p PatternSource nodes; sorts and string/name payloads are copied into the owned JSON tree. Pending tasks retain siblings and fields along depth h; expanded output counts shared occurrences separately."
//!
//! [[cost]]
//! mode = "one compact JSON string"
//! bound = "O(p + s + B + O) codec work plus the cost of acquiring p PatternSource nodes; O(O) returned-string space plus pending task/source storage along the traversal frontier (including child/sort vectors), not the complete JSON value. A one-node string can have arbitrarily many payload/output bytes."
//! ```

use crate::json_tree::{self, Node};
use smallvec::{SmallVec, smallvec};
use std::borrow::Cow;

use super::{
    ast::{Associativity, KoreString, Pattern, Sort, Symbol, Variable, VariableKind},
    lexical::{self, Problem},
    node::{PatternNode, PatternSource},
    string::{LiteralEncoding, text_from_bytes},
};

pub const FORMAT: &str = "KORE";
/// The version of KORE JSON (the `{"format": "KORE", "version": 1}` envelope), the
/// interchange format of KORE patterns that k-rust shares with other K tools: it names the
/// format this module reads and writes, the reader refuses any other number, and it never moves
/// on k-rust's initiative.
/// k-rust reads the subset of the format `docs/compatibility.md` documents, and a fix or
/// narrowing of that reading or of what k-rust writes, like a change of a document's content,
/// leaves the number as it is and is a result change of the k-rust revision ("Format versions"
/// in `docs/compatibility.md`), so one number does not make two revisions read one document
/// alike.
pub const VERSION: u32 = 1;

#[derive(Debug)]
pub enum Error {
    Syntax {
        line: usize,
        column: usize,
        message: String,
    },
    Shape(String),
    Lexical {
        kind: &'static str,
        text: String,
        problems: Vec<Problem>,
    },
    UnsupportedFormat(String),
    UnsupportedVersion(u32),
    EmptyMultiOr,
}

impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Syntax {
                line,
                column,
                message,
            } => write!(formatter, "{message} at line {line} column {column}"),
            Self::Shape(message) => formatter.write_str(message),
            Self::Lexical {
                kind,
                text,
                problems,
            } => {
                write!(
                    formatter,
                    "Lexical {} in {kind} : {text}",
                    if problems.len() == 1 {
                        "error"
                    } else {
                        "errors"
                    }
                )?;
                for problem in problems {
                    write!(formatter, " * {problem}")?;
                }
                Ok(())
            }
            Self::UnsupportedFormat(format) => {
                write!(formatter, "unsupported KORE JSON format {format:?}")
            }
            Self::UnsupportedVersion(version) => {
                write!(formatter, "unsupported KORE JSON version {version}")
            }
            Self::EmptyMultiOr => formatter.write_str("MultiOr requires at least one argument"),
        }
    }
}

impl std::error::Error for Error {}

impl From<json_tree::Error> for Error {
    fn from(error: json_tree::Error) -> Self {
        Self::Syntax {
            line: error.line,
            column: error.column,
            message: error.message,
        }
    }
}

pub(super) struct Fields {
    values: Vec<(String, Node)>,
}

impl Fields {
    pub(super) fn new(node: Node) -> Result<Self, Error> {
        let kind = node.kind();
        Ok(Self {
            values: node
                .into_object()
                .ok_or_else(|| Error::Shape(format!("invalid type: {kind}, expected an object")))?,
        })
    }

    fn take(&mut self, name: &str) -> Option<Node> {
        self.values
            .iter()
            .position(|(key, _)| key == name)
            .map(|index| self.values.swap_remove(index).1)
    }

    pub(super) fn required(&mut self, name: &str) -> Result<Node, Error> {
        self.take(name)
            .ok_or_else(|| Error::Shape(format!("missing field `{name}`")))
    }

    pub(super) fn string(&mut self, name: &str) -> Result<String, Error> {
        expect_string(self.required(name)?, name)
    }

    pub(super) fn array(&mut self, name: &str) -> Result<Vec<Node>, Error> {
        expect_array(self.required(name)?, name)
    }

    pub(super) fn finish(self) -> Result<(), Error> {
        if let Some((name, _)) = self.values.first() {
            Err(Error::Shape(format!("unknown field `{name}`")))
        } else {
            Ok(())
        }
    }
}

pub(super) fn expect_string(node: Node, field: &str) -> Result<String, Error> {
    let kind = node.kind();
    node.into_string().ok_or_else(|| {
        Error::Shape(format!(
            "invalid type: {kind}, expected a string for field `{field}`"
        ))
    })
}

fn expect_array(node: Node, field: &str) -> Result<Vec<Node>, Error> {
    let kind = node.kind();
    node.into_array().ok_or_else(|| {
        Error::Shape(format!(
            "invalid type: {kind}, expected an array for field `{field}`"
        ))
    })
}

pub(super) fn expect_u32(mut node: Node, field: &str) -> Result<u32, Error> {
    let kind = node.kind();
    let value = match &mut node {
        Node::Number(value) => std::mem::take(value),
        _ => {
            return Err(Error::Shape(format!(
                "invalid type: {kind}, expected u32 for field `{field}`"
            )));
        }
    };
    value.parse().map_err(|_| {
        Error::Shape(format!(
            "invalid value: {value}, expected u32 for field `{field}`"
        ))
    })
}

fn require_lexical(kind: &'static str, text: &str, problems: Vec<Problem>) -> Result<(), Error> {
    if problems.is_empty() {
        Ok(())
    } else {
        Err(Error::Lexical {
            kind,
            text: text.to_owned(),
            problems,
        })
    }
}

pub fn from_str(input: &str) -> Result<Pattern, Error> {
    let root = json_tree::parse(input)?;
    let mut envelope = Fields::new(root)?;
    let format = envelope.string("format")?;
    let version = expect_u32(envelope.required("version")?, "version")?;
    let term = envelope.required("term")?;
    // Version-one producers are allowed to attach metadata beside the envelope.
    if format != FORMAT {
        return Err(Error::UnsupportedFormat(format));
    }
    if version != VERSION {
        return Err(Error::UnsupportedVersion(version));
    }
    build_pattern(term)
}

/// Compatibility alias for the now-unbounded from_str.
#[deprecated(note = "from_str has no depth limit")]
pub fn from_str_unbounded(input: &str) -> Result<Pattern, Error> {
    from_str(input)
}

pub fn to_string(pattern: &Pattern) -> Result<String, Error> {
    Ok(json_tree::to_string(
        &source_to_node(pattern, MemberOrder::Schema),
        false,
    ))
}

pub fn to_string_pretty(pattern: &Pattern) -> Result<String, Error> {
    Ok(json_tree::to_string(
        &source_to_node(pattern, MemberOrder::Schema),
        true,
    ))
}

pub fn to_value(pattern: &Pattern) -> Result<serde_json::Value, Error> {
    to_value_source(pattern)
}

/// A pattern serializes as its KORE JSON envelope, the [`serde_json::Value`] that [`to_value`]
/// builds: with any serializer, a value holding a pattern serializes as it does when it holds
/// that envelope as a `serde_json::Value`.
/// Write a pattern alone with [`to_string`], which uses explicit stacks at any depth.
impl serde::Serialize for Pattern {
    // stack-accepted(kore-pattern-serialize): serde writes the envelope, and the envelope is dropped, one stack frame per level of the pattern. See docs/backend-port.md#stack-bounds.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        to_value(self)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

/// Encode a pattern one node at a time, without materializing its KORE tree.
pub fn to_value_source<'a, S: PatternSource<'a>>(source: S) -> Result<serde_json::Value, Error> {
    Ok(source_to_node(source, MemberOrder::Schema).into_value())
}

/// The JSON tree of the envelope of `source`, every object's members ordered by key: the members
/// and order of the [`serde_json::Value`] that [`to_value_source`] returns, whose objects order
/// their members by key. Writing the tree with [`json_tree::to_string`] therefore gives the text
/// that writing that value gives, while building, writing, and dropping the tree use explicit
/// stacks at any depth.
pub fn to_node_source<'a, S: PatternSource<'a>>(source: S) -> Node {
    source_to_node(source, MemberOrder::Key)
}

enum EncodeTask<'a, S> {
    Text(&'static str),
    Number(String),
    Static(&'static str),
    String(Cow<'a, str>),
    Pattern(S),
    PatternArray(Vec<S>),
    Sort(Cow<'a, Sort>),
    SortArray(Cow<'a, [Sort]>),
}

type EncodeFields<'a, S> = SmallVec<[(&'static str, EncodeTask<'a, S>); 5]>;

fn string_task<'a, S>(value: impl Into<Cow<'a, str>>) -> EncodeTask<'a, S> {
    EncodeTask::String(value.into())
}

fn symbol_tasks<'a, S>(symbol: Cow<'a, Symbol>) -> (EncodeTask<'a, S>, EncodeTask<'a, S>) {
    match symbol {
        Cow::Borrowed(symbol) => (
            string_task(symbol.name.as_str()),
            EncodeTask::SortArray(Cow::Borrowed(&symbol.sort_parameters)),
        ),
        Cow::Owned(symbol) => (
            string_task(symbol.name),
            EncodeTask::SortArray(Cow::Owned(symbol.sort_parameters)),
        ),
    }
}

fn variable_tasks<'a, S>(
    variable: Cow<'a, Variable>,
) -> (VariableKind, EncodeTask<'a, S>, EncodeTask<'a, S>) {
    match variable {
        Cow::Borrowed(variable) => (
            variable.kind,
            string_task(variable.name.as_str()),
            EncodeTask::Sort(Cow::Borrowed(&variable.sort)),
        ),
        Cow::Owned(variable) => (
            variable.kind,
            string_task(variable.name),
            EncodeTask::Sort(Cow::Owned(variable.sort)),
        ),
    }
}

fn pattern_array<'a, S>(patterns: Vec<S>) -> EncodeTask<'a, S> {
    EncodeTask::PatternArray(patterns)
}

fn envelope_fields<'a, S>(source: S) -> EncodeFields<'a, S> {
    smallvec![
        ("format", EncodeTask::Static(FORMAT)),
        ("version", EncodeTask::Number(VERSION.to_string())),
        ("term", EncodeTask::Pattern(source)),
    ]
}

/// Serialize the KORE JSON envelope directly from a pattern source. The task stack follows the
/// expanded tree, while the output buffer holds only its final JSON bytes.
pub fn source_to_string<'a, S: PatternSource<'a>>(source: S) -> String {
    let mut output = Vec::new();
    let mut stack = Vec::new();
    push_string_object(envelope_fields(source), &mut stack);
    while let Some(task) = stack.pop() {
        match task {
            EncodeTask::Text(value) => output.extend_from_slice(value.as_bytes()),
            EncodeTask::Number(value) => output.extend_from_slice(value.as_bytes()),
            EncodeTask::Static(value) => {
                // Invariant: schema keys and tags contain only ASCII letters and digits.
                output.push(b'"');
                output.extend_from_slice(value.as_bytes());
                output.push(b'"');
            }
            EncodeTask::String(value) => {
                serde_json::to_writer(&mut output, &value).expect("writing to a Vec cannot fail");
            }
            EncodeTask::PatternArray(patterns) => {
                stack.push(EncodeTask::Text("]"));
                for (index, pattern) in patterns.into_iter().enumerate().rev() {
                    stack.push(EncodeTask::Pattern(pattern));
                    if index != 0 {
                        stack.push(EncodeTask::Text(","));
                    }
                }
                stack.push(EncodeTask::Text("["));
            }
            EncodeTask::SortArray(sorts) => {
                stack.push(EncodeTask::Text("]"));
                match sorts {
                    Cow::Borrowed(sorts) => {
                        for (index, sort) in sorts.iter().enumerate().rev() {
                            stack.push(EncodeTask::Sort(Cow::Borrowed(sort)));
                            if index != 0 {
                                stack.push(EncodeTask::Text(","));
                            }
                        }
                    }
                    Cow::Owned(sorts) => {
                        for (index, sort) in sorts.into_iter().enumerate().rev() {
                            stack.push(EncodeTask::Sort(Cow::Owned(sort)));
                            if index != 0 {
                                stack.push(EncodeTask::Text(","));
                            }
                        }
                    }
                }
                stack.push(EncodeTask::Text("["));
            }
            EncodeTask::Sort(sort) => push_string_object(sort_fields(sort), &mut stack),
            EncodeTask::Pattern(pattern) => {
                push_string_object(pattern_fields(pattern.node()), &mut stack);
            }
        }
    }
    String::from_utf8(output).expect("JSON serialization emits UTF-8")
}

fn push_string_object<'a, S>(mut fields: EncodeFields<'a, S>, stack: &mut Vec<EncodeTask<'a, S>>) {
    fields.sort_by(|left, right| left.0.cmp(right.0));
    stack.push(EncodeTask::Text("}"));
    for (index, (key, value)) in fields.into_iter().enumerate().rev() {
        stack.push(value);
        stack.push(EncodeTask::Text(":"));
        stack.push(EncodeTask::Static(key));
        if index != 0 {
            stack.push(EncodeTask::Text(","));
        }
    }
    stack.push(EncodeTask::Text("{"));
}

fn sort_fields<'a, S>(sort: Cow<'a, Sort>) -> EncodeFields<'a, S> {
    enum Parts<'a> {
        Variable(Cow<'a, str>),
        Application(Cow<'a, str>, Cow<'a, [Sort]>),
    }
    let parts = match sort {
        Cow::Borrowed(Sort::Variable(name)) => Parts::Variable(Cow::Borrowed(name)),
        Cow::Borrowed(Sort::Application { name, arguments }) => {
            Parts::Application(Cow::Borrowed(name), Cow::Borrowed(arguments))
        }
        Cow::Owned(sort) => match sort.into_parts() {
            (name, None) => Parts::Variable(Cow::Owned(name)),
            (name, Some(arguments)) => Parts::Application(Cow::Owned(name), Cow::Owned(arguments)),
        },
    };
    match parts {
        Parts::Variable(name) => {
            smallvec![
                ("tag", EncodeTask::Static("SortVar")),
                ("name", string_task(name)),
            ]
        }
        Parts::Application(name, arguments) => smallvec![
            ("tag", EncodeTask::Static("SortApp")),
            ("name", string_task(name)),
            ("args", EncodeTask::SortArray(arguments)),
        ],
    }
}

fn pattern_fields<'a, S: PatternSource<'a>>(node: PatternNode<'a, S>) -> EncodeFields<'a, S> {
    match node {
        PatternNode::String(value) => smallvec![
            ("tag", EncodeTask::Static("String")),
            (
                "value",
                string_task(json_string_value(&value, LiteralEncoding::Utf8))
            ),
        ],
        PatternNode::Variable(variable) => {
            let (kind, name, sort) = variable_tasks(variable);
            smallvec![
                (
                    "tag",
                    EncodeTask::Static(if kind == VariableKind::Element {
                        "EVar"
                    } else {
                        "SVar"
                    })
                ),
                ("name", name),
                ("sort", sort),
            ]
        }
        PatternNode::Application { symbol, arguments } => {
            let (name, sorts) = symbol_tasks(symbol);
            smallvec![
                ("tag", EncodeTask::Static("App")),
                ("name", name),
                ("sorts", sorts),
                ("args", pattern_array(arguments)),
            ]
        }
        PatternNode::Top { sort } => smallvec![
            ("tag", EncodeTask::Static("Top")),
            ("sort", EncodeTask::Sort(sort)),
        ],
        PatternNode::Bottom { sort } => smallvec![
            ("tag", EncodeTask::Static("Bottom")),
            ("sort", EncodeTask::Sort(sort)),
        ],
        PatternNode::And { sort, arguments } => smallvec![
            ("tag", EncodeTask::Static("And")),
            ("sort", EncodeTask::Sort(sort)),
            ("patterns", pattern_array(arguments)),
        ],
        PatternNode::Or { sort, arguments } => smallvec![
            ("tag", EncodeTask::Static("Or")),
            ("sort", EncodeTask::Sort(sort)),
            ("patterns", pattern_array(arguments)),
        ],
        PatternNode::Not { sort, argument } => smallvec![
            ("tag", EncodeTask::Static("Not")),
            ("sort", EncodeTask::Sort(sort)),
            ("arg", EncodeTask::Pattern(argument)),
        ],
        PatternNode::Next { sort, argument } => smallvec![
            ("tag", EncodeTask::Static("Next")),
            ("sort", EncodeTask::Sort(sort)),
            ("dest", EncodeTask::Pattern(argument)),
        ],
        PatternNode::Implies { sort, left, right } => smallvec![
            ("tag", EncodeTask::Static("Implies")),
            ("sort", EncodeTask::Sort(sort)),
            ("first", EncodeTask::Pattern(left)),
            ("second", EncodeTask::Pattern(right)),
        ],
        PatternNode::Iff { sort, left, right } => smallvec![
            ("tag", EncodeTask::Static("Iff")),
            ("sort", EncodeTask::Sort(sort)),
            ("first", EncodeTask::Pattern(left)),
            ("second", EncodeTask::Pattern(right)),
        ],
        PatternNode::Rewrites { sort, left, right } => smallvec![
            ("tag", EncodeTask::Static("Rewrites")),
            ("sort", EncodeTask::Sort(sort)),
            ("source", EncodeTask::Pattern(left)),
            ("dest", EncodeTask::Pattern(right)),
        ],
        PatternNode::Exists {
            sort,
            variable,
            body,
        } => {
            let (_, name, var_sort) = variable_tasks(variable);
            smallvec![
                ("tag", EncodeTask::Static("Exists")),
                ("sort", EncodeTask::Sort(sort)),
                ("var", name),
                ("varSort", var_sort),
                ("arg", EncodeTask::Pattern(body)),
            ]
        }
        PatternNode::Forall {
            sort,
            variable,
            body,
        } => {
            let (_, name, var_sort) = variable_tasks(variable);
            smallvec![
                ("tag", EncodeTask::Static("Forall")),
                ("sort", EncodeTask::Sort(sort)),
                ("var", name),
                ("varSort", var_sort),
                ("arg", EncodeTask::Pattern(body)),
            ]
        }
        PatternNode::Mu { variable, body } => {
            let (_, name, var_sort) = variable_tasks(variable);
            smallvec![
                ("tag", EncodeTask::Static("Mu")),
                ("var", name),
                ("varSort", var_sort),
                ("arg", EncodeTask::Pattern(body)),
            ]
        }
        PatternNode::Nu { variable, body } => {
            let (_, name, var_sort) = variable_tasks(variable);
            smallvec![
                ("tag", EncodeTask::Static("Nu")),
                ("var", name),
                ("varSort", var_sort),
                ("arg", EncodeTask::Pattern(body)),
            ]
        }
        PatternNode::Ceil {
            operand_sort,
            result_sort,
            argument,
        } => smallvec![
            ("tag", EncodeTask::Static("Ceil")),
            ("argSort", EncodeTask::Sort(operand_sort)),
            ("sort", EncodeTask::Sort(result_sort)),
            ("arg", EncodeTask::Pattern(argument)),
        ],
        PatternNode::Floor {
            operand_sort,
            result_sort,
            argument,
        } => smallvec![
            ("tag", EncodeTask::Static("Floor")),
            ("argSort", EncodeTask::Sort(operand_sort)),
            ("sort", EncodeTask::Sort(result_sort)),
            ("arg", EncodeTask::Pattern(argument)),
        ],
        PatternNode::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => smallvec![
            ("tag", EncodeTask::Static("Equals")),
            ("argSort", EncodeTask::Sort(operand_sort)),
            ("sort", EncodeTask::Sort(result_sort)),
            ("first", EncodeTask::Pattern(left)),
            ("second", EncodeTask::Pattern(right)),
        ],
        PatternNode::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => smallvec![
            ("tag", EncodeTask::Static("In")),
            ("argSort", EncodeTask::Sort(operand_sort)),
            ("sort", EncodeTask::Sort(result_sort)),
            ("first", EncodeTask::Pattern(left)),
            ("second", EncodeTask::Pattern(right)),
        ],
        PatternNode::DomainValue { sort, value } => {
            let value = json_string_value(&value, LiteralEncoding::of_domain_value(&sort));
            smallvec![
                ("tag", EncodeTask::Static("DV")),
                ("sort", EncodeTask::Sort(sort)),
                ("value", string_task(value)),
            ]
        }
        PatternNode::AssociativeApplication {
            associativity,
            symbol,
            arguments,
        } => {
            let (name, sorts) = symbol_tasks(symbol);
            smallvec![
                (
                    "tag",
                    EncodeTask::Static(if associativity == Associativity::Left {
                        "LeftAssoc"
                    } else {
                        "RightAssoc"
                    })
                ),
                ("symbol", name),
                ("sorts", sorts),
                ("argss", pattern_array(arguments)),
            ]
        }
    }
}

/// The KORE JSON node of `pattern` alone, the `term` of its envelope (`to_node_source`), every
/// object's members ordered by key: the node a document embedding KORE JSON patterns holds.
pub(super) fn term_node(pattern: &Pattern) -> Node {
    let envelope = source_to_node(pattern, MemberOrder::Key)
        .into_object()
        .expect("an envelope is an object");
    envelope
        .into_iter()
        .find_map(|(key, node)| (key == "term").then_some(node))
        .expect("an envelope holds its term")
}

/// The KORE JSON node of `sort`, as a pattern's sort is written: the `sort` of the node of a
/// variable of that sort ([`term_node`]), so a sort and a pattern's sorts are encoded alike.
pub(super) fn sort_node(sort: &Sort) -> Node {
    let variable = Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name: String::from("X"),
        sort: sort.clone(),
    });
    term_node(&variable)
        .into_object()
        .expect("a variable's node is an object")
        .into_iter()
        .find_map(|(key, node)| (key == "sort").then_some(node))
        .expect("a variable's node holds its sort")
}

/// The order of an object's members in a tree [`source_to_node`] builds.
#[derive(Clone, Copy, Eq, PartialEq)]
enum MemberOrder {
    /// The order in which the schema lists them.
    Schema,
    /// By key.
    Key,
}

fn source_to_node<'a, S: PatternSource<'a>>(source: S, order: MemberOrder) -> Node {
    enum Build<'a, S> {
        Enter(EncodeTask<'a, S>),
        Array(usize),
        Object(SmallVec<[&'static str; 5]>),
    }

    let push_node_object = |mut fields: EncodeFields<'a, S>, tasks: &mut Vec<Build<'a, S>>| {
        if order == MemberOrder::Key {
            fields.sort_by(|left, right| left.0.cmp(right.0));
        }
        let (keys, children): (SmallVec<[_; 5]>, SmallVec<[_; 5]>) = fields.into_iter().unzip();
        tasks.push(Build::Object(keys));
        tasks.extend(children.into_iter().rev().map(Build::Enter));
    };

    let mut tasks = Vec::new();
    push_node_object(envelope_fields(source), &mut tasks);
    let mut values = Vec::new();
    // Invariant: each finish task follows its children, which are appended to values in field order.
    while let Some(task) = tasks.pop() {
        match task {
            Build::Enter(EncodeTask::Text(_)) => {
                unreachable!("JSON punctuation is not a node field")
            }
            Build::Enter(EncodeTask::Number(value)) => values.push(Node::Number(value)),
            Build::Enter(EncodeTask::Static(value)) => values.push(Node::String(value.to_owned())),
            Build::Enter(EncodeTask::String(value)) => {
                values.push(Node::String(value.into_owned()))
            }
            Build::Enter(EncodeTask::Pattern(source)) => {
                push_node_object(pattern_fields(source.node()), &mut tasks);
            }
            Build::Enter(EncodeTask::Sort(sort)) => {
                push_node_object(sort_fields(sort), &mut tasks);
            }
            Build::Enter(EncodeTask::PatternArray(patterns)) => {
                tasks.push(Build::Array(patterns.len()));
                tasks.extend(
                    patterns
                        .into_iter()
                        .rev()
                        .map(|pattern| Build::Enter(EncodeTask::Pattern(pattern))),
                );
            }
            Build::Enter(EncodeTask::SortArray(sorts)) => {
                tasks.push(Build::Array(sorts.len()));
                match sorts {
                    Cow::Borrowed(sorts) => tasks.extend(
                        sorts
                            .iter()
                            .rev()
                            .map(|sort| Build::Enter(EncodeTask::Sort(Cow::Borrowed(sort)))),
                    ),
                    Cow::Owned(sorts) => tasks.extend(
                        sorts
                            .into_iter()
                            .rev()
                            .map(|sort| Build::Enter(EncodeTask::Sort(Cow::Owned(sort)))),
                    ),
                }
            }
            Build::Array(count) => {
                let children = values.split_off(values.len() - count);
                values.push(Node::Array(children));
            }
            Build::Object(keys) => {
                let start = values.len() - keys.len();
                let fields = keys
                    .into_iter()
                    .map(str::to_owned)
                    .zip(values.drain(start..))
                    .collect();
                values.push(Node::Object(fields));
            }
        }
    }
    values.pop().expect("the source has a root node")
}

enum SortHead {
    Variable(String),
    Application(String),
}

fn sort_head(node: Node) -> Result<(SortHead, Vec<Node>), Error> {
    let mut fields = Fields::new(node)?;
    let tag = fields.string("tag")?;
    let result = match tag.as_str() {
        "SortVar" => (SortHead::Variable(fields.string("name")?), Vec::new()),
        "SortApp" => (
            SortHead::Application(fields.string("name")?),
            fields.array("args")?,
        ),
        _ => {
            return Err(Error::Shape(format!(
                "unknown variant `{tag}`, expected `SortVar` or `SortApp`"
            )));
        }
    };
    fields.finish()?;
    Ok(result)
}

pub(super) fn build_sort(root: Node) -> Result<Sort, Error> {
    struct Frame {
        head: SortHead,
        remaining: std::vec::IntoIter<Node>,
        built: Vec<Sort>,
    }

    impl Frame {
        fn new(node: Node) -> Result<Self, Error> {
            let (head, children) = sort_head(node)?;
            Ok(Self {
                head,
                remaining: children.into_iter(),
                built: Vec::new(),
            })
        }

        fn finish(self) -> Sort {
            match self.head {
                SortHead::Variable(name) => Sort::Variable(name),
                SortHead::Application(name) => Sort::Application {
                    name,
                    arguments: self.built,
                },
            }
        }
    }

    let mut stack = vec![Frame::new(root)?];
    loop {
        if let Some(child) = stack.last_mut().and_then(|frame| frame.remaining.next()) {
            stack.push(Frame::new(child)?);
            continue;
        }
        let sort = stack.pop().expect("the root sort frame remains").finish();
        if let Some(parent) = stack.last_mut() {
            parent.built.push(sort);
        } else {
            return Ok(sort);
        }
    }
}

#[derive(Clone, Copy)]
enum LeftRight {
    Left,
    Right,
}

enum PatternHead {
    String(String),
    Variable(Variable),
    Application(Symbol),
    Top(Sort),
    Bottom(Sort),
    And(Sort),
    Or(Sort),
    Not(Sort),
    Next(Sort),
    Implies(Sort),
    Iff(Sort),
    Rewrites(Sort),
    Exists(Sort, Variable),
    Forall(Sort, Variable),
    Mu(Variable),
    Nu(Variable),
    Ceil(Sort, Sort),
    Floor(Sort, Sort),
    Equals(Sort, Sort),
    In(Sort, Sort),
    DomainValue(Sort, String),
    MultiOr(LeftRight, Sort),
    Associative(Associativity, Symbol),
}

/// The payload of a JSON string's code points stored by `encoding` (see [`LiteralEncoding`]).
fn json_string_bytes(value: &str, encoding: LiteralEncoding) -> KoreString {
    match encoding {
        LiteralEncoding::Utf8 => KoreString::from(value),
        LiteralEncoding::Bytes => KoreString::from(
            value
                .chars()
                .map(|character| {
                    u8::try_from(u32::from(character))
                        .expect("JSON KORE lexical validation limits Bytes values to Latin-1")
                })
                .collect::<Vec<_>>(),
        ),
    }
}

/// The code points of a payload stored by `encoding`, as a JSON string.
fn json_string_value(value: &KoreString, encoding: LiteralEncoding) -> String {
    match encoding {
        LiteralEncoding::Bytes if !value.is_wide() => {
            value.as_bytes().iter().copied().map(char::from).collect()
        }
        // A wide `Bytes` value stores the UTF-8 of its code points (`KoreString::wide`).
        LiteralEncoding::Bytes | LiteralEncoding::Utf8 => match value.as_utf8() {
            Ok(text) => text.to_owned(),
            Err(_) => text_from_bytes(value.as_bytes()),
        },
    }
}

fn variable(kind: VariableKind, name: String, sort: Sort) -> Variable {
    Variable { kind, name, sort }
}

fn symbol(name: String, sorts: Vec<Node>) -> Result<Symbol, Error> {
    Ok(Symbol {
        name,
        sort_parameters: sorts
            .into_iter()
            .map(build_sort)
            .collect::<Result<_, _>>()?,
    })
}

fn pattern_head(node: Node) -> Result<(PatternHead, Vec<Node>), Error> {
    let mut fields = Fields::new(node)?;
    let tag = fields.string("tag")?;
    let mut children = Vec::new();
    let head = match tag.as_str() {
        "String" => PatternHead::String(fields.string("value")?),
        "EVar" | "SVar" => {
            let kind = if tag == "EVar" {
                VariableKind::Element
            } else {
                VariableKind::Set
            };
            let name = fields.string("name")?;
            let problems = if kind == VariableKind::Element {
                lexical::identifier_problems(&name)
            } else {
                lexical::set_variable_problems(&name)
            };
            require_lexical(
                if kind == VariableKind::Element {
                    "element variable"
                } else {
                    "set variable"
                },
                &name,
                problems,
            )?;
            PatternHead::Variable(variable(kind, name, build_sort(fields.required("sort")?)?))
        }
        "App" => {
            let name = fields.string("name")?;
            require_lexical("app symbol", &name, lexical::symbol_problems(&name))?;
            let head = PatternHead::Application(symbol(name, fields.array("sorts")?)?);
            children = fields.array("args")?;
            head
        }
        "Top" => PatternHead::Top(build_sort(fields.required("sort")?)?),
        "Bottom" => PatternHead::Bottom(build_sort(fields.required("sort")?)?),
        "And" | "Or" => {
            let sort = build_sort(fields.required("sort")?)?;
            children = if let Some(patterns) = fields.take("patterns") {
                if fields.take("first").is_some() {
                    return Err(Error::Shape("unknown field `first`".into()));
                }
                if fields.take("second").is_some() {
                    return Err(Error::Shape("unknown field `second`".into()));
                }
                expect_array(patterns, "patterns")?
            } else {
                vec![fields.required("first")?, fields.required("second")?]
            };
            if tag == "And" {
                PatternHead::And(sort)
            } else {
                PatternHead::Or(sort)
            }
        }
        "Not" => {
            let head = PatternHead::Not(build_sort(fields.required("sort")?)?);
            children.push(fields.required("arg")?);
            head
        }
        "Next" => {
            let head = PatternHead::Next(build_sort(fields.required("sort")?)?);
            children.push(fields.required("dest")?);
            head
        }
        "Implies" | "Iff" => {
            let sort = build_sort(fields.required("sort")?)?;
            children.push(fields.required("first")?);
            children.push(fields.required("second")?);
            if tag == "Implies" {
                PatternHead::Implies(sort)
            } else {
                PatternHead::Iff(sort)
            }
        }
        "Rewrites" => {
            let head = PatternHead::Rewrites(build_sort(fields.required("sort")?)?);
            children.push(fields.required("source")?);
            children.push(fields.required("dest")?);
            head
        }
        "Exists" | "Forall" => {
            let sort = build_sort(fields.required("sort")?)?;
            let name = fields.string("var")?;
            require_lexical(
                "quantifier variable",
                &name,
                lexical::identifier_problems(&name),
            )?;
            let variable = variable(
                VariableKind::Element,
                name,
                build_sort(fields.required("varSort")?)?,
            );
            children.push(fields.required("arg")?);
            if tag == "Exists" {
                PatternHead::Exists(sort, variable)
            } else {
                PatternHead::Forall(sort, variable)
            }
        }
        "Mu" | "Nu" => {
            let name = fields.string("var")?;
            require_lexical(
                "fixpoint expression variable",
                &name,
                lexical::set_variable_problems(&name),
            )?;
            let variable = variable(
                VariableKind::Set,
                name,
                build_sort(fields.required("varSort")?)?,
            );
            children.push(fields.required("arg")?);
            if tag == "Mu" {
                PatternHead::Mu(variable)
            } else {
                PatternHead::Nu(variable)
            }
        }
        "Ceil" | "Floor" => {
            let operand = build_sort(fields.required("argSort")?)?;
            let result = build_sort(fields.required("sort")?)?;
            children.push(fields.required("arg")?);
            if tag == "Ceil" {
                PatternHead::Ceil(operand, result)
            } else {
                PatternHead::Floor(operand, result)
            }
        }
        "Equals" | "In" => {
            let operand = build_sort(fields.required("argSort")?)?;
            let result = build_sort(fields.required("sort")?)?;
            children.push(fields.required("first")?);
            children.push(fields.required("second")?);
            if tag == "Equals" {
                PatternHead::Equals(operand, result)
            } else {
                PatternHead::In(operand, result)
            }
        }
        "DV" => {
            let sort = build_sort(fields.required("sort")?)?;
            let value = fields.string("value")?;
            // A `Bytes` value's characters are its bytes' values; any other value is any
            // sequence of code points.
            if LiteralEncoding::of_domain_value(&sort) == LiteralEncoding::Bytes {
                require_lexical(
                    "domain value string",
                    &value,
                    lexical::latin1_problems(&value),
                )?;
            }
            PatternHead::DomainValue(sort, value)
        }
        "MultiOr" => {
            let associativity = match fields.string("assoc")?.as_str() {
                "Left" => LeftRight::Left,
                "Right" => LeftRight::Right,
                other => {
                    return Err(Error::Shape(format!(
                        "unknown variant `{other}`, expected `Left` or `Right`"
                    )));
                }
            };
            let head = PatternHead::MultiOr(associativity, build_sort(fields.required("sort")?)?);
            children = fields.array("argss")?;
            head
        }
        "LeftAssoc" | "RightAssoc" => {
            let name = fields.string("symbol")?;
            require_lexical("left-assoc symbol", &name, lexical::symbol_problems(&name))?;
            let associativity = if tag == "LeftAssoc" {
                Associativity::Left
            } else {
                Associativity::Right
            };
            let head =
                PatternHead::Associative(associativity, symbol(name, fields.array("sorts")?)?);
            children = fields.array("argss")?;
            head
        }
        _ => {
            return Err(Error::Shape(format!(
                "unknown variant `{tag}`, expected a KORE pattern tag"
            )));
        }
    };
    fields.finish()?;
    Ok((head, children))
}

pub(super) fn build_pattern(root: Node) -> Result<Pattern, Error> {
    struct Frame {
        head: PatternHead,
        remaining: std::vec::IntoIter<Node>,
        built: Vec<Pattern>,
    }

    impl Frame {
        fn new(node: Node) -> Result<Self, Error> {
            let (head, children) = pattern_head(node)?;
            Ok(Self {
                head,
                remaining: children.into_iter(),
                built: Vec::new(),
            })
        }

        fn finish(self) -> Result<Pattern, Error> {
            let mut children = self.built.into_iter();
            let mut child = || {
                Box::new(
                    children
                        .next()
                        .expect("the JSON frame supplies every pattern child"),
                )
            };
            Ok(match self.head {
                PatternHead::String(value) => {
                    Pattern::String(json_string_bytes(&value, LiteralEncoding::Utf8))
                }
                PatternHead::Variable(variable) => Pattern::Variable(variable),
                PatternHead::Application(symbol) => Pattern::Application {
                    symbol,
                    arguments: children.collect(),
                },
                PatternHead::Top(sort) => Pattern::Top { sort },
                PatternHead::Bottom(sort) => Pattern::Bottom { sort },
                PatternHead::And(sort) => Pattern::And {
                    sort,
                    arguments: children.collect(),
                },
                PatternHead::Or(sort) => Pattern::Or {
                    sort,
                    arguments: children.collect(),
                },
                PatternHead::Not(sort) => Pattern::Not {
                    sort,
                    argument: child(),
                },
                PatternHead::Next(sort) => Pattern::Next {
                    sort,
                    argument: child(),
                },
                PatternHead::Implies(sort) => Pattern::Implies {
                    sort,
                    left: child(),
                    right: child(),
                },
                PatternHead::Iff(sort) => Pattern::Iff {
                    sort,
                    left: child(),
                    right: child(),
                },
                PatternHead::Rewrites(sort) => Pattern::Rewrites {
                    sort,
                    left: child(),
                    right: child(),
                },
                PatternHead::Exists(sort, variable) => Pattern::Exists {
                    sort,
                    variable: Box::new(variable),
                    body: child(),
                },
                PatternHead::Forall(sort, variable) => Pattern::Forall {
                    sort,
                    variable: Box::new(variable),
                    body: child(),
                },
                PatternHead::Mu(variable) => Pattern::Mu {
                    variable: Box::new(variable),
                    body: child(),
                },
                PatternHead::Nu(variable) => Pattern::Nu {
                    variable: Box::new(variable),
                    body: child(),
                },
                PatternHead::Ceil(operand_sort, result_sort) => Pattern::Ceil {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    argument: child(),
                },
                PatternHead::Floor(operand_sort, result_sort) => Pattern::Floor {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    argument: child(),
                },
                PatternHead::Equals(operand_sort, result_sort) => Pattern::Equals {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    left: child(),
                    right: child(),
                },
                PatternHead::In(operand_sort, result_sort) => Pattern::In {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    left: child(),
                    right: child(),
                },
                PatternHead::DomainValue(sort, value) => {
                    let encoding = LiteralEncoding::of_domain_value(&sort);
                    Pattern::DomainValue {
                        sort,
                        value: json_string_bytes(&value, encoding),
                    }
                }
                PatternHead::MultiOr(associativity, sort) => {
                    let mut arguments = children;
                    let first = arguments.next().ok_or(Error::EmptyMultiOr)?;
                    match associativity {
                        LeftRight::Left => arguments.fold(first, |left, right| Pattern::Or {
                            sort: sort.clone(),
                            arguments: vec![left, right],
                        }),
                        LeftRight::Right => {
                            let mut arguments = std::iter::once(first).chain(arguments).rev();
                            let last = arguments.next().expect("MultiOr has at least one argument");
                            arguments.fold(last, |right, left| Pattern::Or {
                                sort: sort.clone(),
                                arguments: vec![left, right],
                            })
                        }
                    }
                }
                // No operand reads, as it parses from KORE text: such a form is no valid pattern
                // (kk:t691-assoc-chain (1)(f)), which validity decides, and the JSON a text with
                // one is written to reads back. The reference KORE JSON schema types `argss` as
                // non-empty; krust accepts an empty one so that the JSON route reaches validity
                // and gives the text route's verdict (invalid, kk:t691-assoc-chain (1)(f)),
                // rather than a reader error the text route never gives.
                PatternHead::Associative(associativity, symbol) => {
                    Pattern::AssociativeApplication {
                        associativity,
                        symbol,
                        arguments: children.collect(),
                    }
                }
            })
        }
    }

    let mut stack = vec![Frame::new(root)?];
    loop {
        if let Some(child) = stack.last_mut().and_then(|frame| frame.remaining.next()) {
            stack.push(Frame::new(child)?);
            continue;
        }
        let pattern = stack
            .pop()
            .expect("the root pattern frame remains")
            .finish()?;
        if let Some(parent) = stack.last_mut() {
            parent.built.push(pattern);
        } else {
            return Ok(pattern);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kore::parser::parse_pattern;
    use serde_json::{Value, json};

    #[test]
    fn source_writer_matches_value_serialization() {
        for source in [
            r#"\top{S{}}()"#,
            r#"\bottom{S{}}()"#,
            r#"\and{S{}}(\dv{S{}}("a"), X:S{})"#,
            r#"\not{S{}}(\or{S{}}(X:S{}, Y:S{}))"#,
            r#"\exists{S{}}(X:S{}, \equals{S{}, S{}}(X:S{}, Y:S{}))"#,
            r#"\rewrites{S{}}(\ceil{S{}, S{}}(X:S{}), \floor{S{}, S{}}(Y:S{}))"#,
        ] {
            let pattern = parse_pattern(source).unwrap();
            assert_eq!(
                source_to_string(&pattern),
                serde_json::to_string(&to_value(&pattern).unwrap()).unwrap(),
                "{source}"
            );
        }
    }

    fn sort() -> Value {
        json!({ "tag": "SortApp", "name": "S", "args": [] })
    }

    fn app(name: &str) -> Value {
        json!({ "tag": "App", "name": name, "sorts": [], "args": [] })
    }

    fn document(term: Value) -> String {
        json!({ "format": "KORE", "version": 1, "term": term }).to_string()
    }

    fn decode(term: Value) -> Result<Pattern, Error> {
        from_str(&document(term))
    }

    #[test]
    fn accepts_binary_and_or_fields_from_legacy_version_one_producers() {
        let decoded = from_str(
            r#"{
                "format": "KORE",
                "version": 1,
                "term": {
                    "tag": "And",
                    "sort": { "tag": "SortApp", "name": "SortK", "args": [] },
                    "first": {
                        "tag": "EVar",
                        "name": "X",
                        "sort": { "tag": "SortApp", "name": "SortK", "args": [] }
                    },
                    "second": {
                        "tag": "EVar",
                        "name": "Y",
                        "sort": { "tag": "SortApp", "name": "SortK", "args": [] }
                    }
                }
            }"#,
        )
        .unwrap();

        assert_eq!(
            decoded,
            parse_pattern(r"\and{SortK{}}(X:SortK{}, Y:SortK{})").unwrap()
        );
    }

    #[test]
    fn serializes_variadic_and_or_fields_without_collapsing_arity() {
        let pattern = parse_pattern(r"\or{SortK{}}()").unwrap();
        let encoded = to_string(&pattern).unwrap();

        assert!(encoded.contains(r#""patterns":[]"#));
        assert!(!encoded.contains(r#""first""#));
        assert_eq!(from_str(&encoded).unwrap(), pattern);
    }

    /// A `Bytes` value round-trips any bytes, one character per byte; any other value and a
    /// string pattern round-trip any code points, beyond U+00FF too, as the KORE text does.
    #[test]
    fn round_trips_arbitrary_bytes_and_code_points() {
        let sort = |name: &str| Sort::Application {
            name: name.into(),
            arguments: Vec::new(),
        };
        for pattern in [
            Pattern::DomainValue {
                sort: sort("SortBytes"),
                value: KoreString::from(vec![0xff, 0x80, 0x00, b'A']),
            },
            Pattern::DomainValue {
                sort: sort("SortString"),
                value: KoreString::from("\u{ff}\u{80}\0A≤Ā🙂"),
            },
            Pattern::String(KoreString::from("Ā≤")),
        ] {
            let encoded = to_string(&pattern).unwrap();
            assert_eq!(from_str(&encoded).unwrap(), pattern, "{encoded}");
        }
        let string = to_string(&Pattern::DomainValue {
            sort: sort("SortString"),
            value: KoreString::from("é"),
        })
        .unwrap();
        assert!(string.contains(r#""value":"é""#), "{string}");
        let bytes = to_string(&Pattern::DomainValue {
            sort: sort("SortBytes"),
            value: KoreString::from(vec![0xe9]),
        })
        .unwrap();
        assert!(bytes.contains(r#""value":"é""#), "{bytes}");
    }

    #[test]
    fn both_json_entry_points_decode_without_a_depth_limit() {
        let sort = r#"{"tag":"SortApp","name":"SortK","args":[]}"#;
        let mut term = format!(r#"{{"tag":"Top","sort":{sort}}}"#);
        for _ in 0..140 {
            term = format!(r#"{{"tag":"Not","sort":{sort},"arg":{term}}}"#);
        }
        let source = format!(r#"{{"format":"KORE","version":1,"term":{term}}}"#);

        assert!(from_str(&source).is_ok());
        #[allow(deprecated)]
        {
            assert!(from_str_unbounded(&source).is_ok());
        }
    }

    #[test]
    fn converts_deep_kore_patterns_to_json_values_without_a_depth_limit() {
        let sort = Sort::Application {
            name: "SortK".into(),
            arguments: Vec::new(),
        };
        let pattern = (0..160).fold(Pattern::Top { sort: sort.clone() }, |argument, _| {
            Pattern::Not {
                sort: sort.clone(),
                argument: Box::new(argument),
            }
        });

        assert!(to_value(&pattern).is_ok());
    }

    #[test]
    fn rejects_names_and_bytes_values_outside_their_lexical_classes() {
        let cases = [
            (
                json!({ "tag": "SVar", "name": "X", "sort": sort() }),
                "Lexical errors in set variable : X",
            ),
            (
                json!({ "tag": "EVar", "name": "foo bar", "sort": sort() }),
                "Lexical error in element variable : foo bar",
            ),
            (
                json!({ "tag": "EVar", "name": "é", "sort": sort() }),
                "Lexical error in element variable : é",
            ),
            (
                json!({ "tag": "App", "name": "a b", "sorts": [], "args": [] }),
                "Lexical error in app symbol : a b",
            ),
            (
                json!({ "tag": "App", "name": "", "sorts": [], "args": [] }),
                "Lexical error in app symbol : ",
            ),
            // A `Bytes` value's characters are its bytes, so U+2264 is none.
            (
                json!({
                    "tag": "DV",
                    "sort": { "tag": "SortApp", "name": "SortBytes", "args": [] },
                    "value": "≤",
                }),
                "Lexical error in domain value string : ≤",
            ),
            (
                json!({ "tag": "Mu", "var": "X", "varSort": sort(), "arg": app("a") }),
                "Lexical errors in fixpoint expression variable : X",
            ),
        ];

        for (term, expected_prefix) in cases {
            let error = decode(term).expect_err("a lexical error must be rejected");
            assert!(
                error.to_string().starts_with(expected_prefix),
                "expected {expected_prefix:?}, got {error}"
            );
        }
    }

    #[test]
    fn rejects_unknown_fields_below_the_envelope_only() {
        assert!(
            decode(json!({ "tag": "Top", "sort": sort(), "bogus": 1 }))
                .unwrap_err()
                .to_string()
                .contains("unknown field")
        );
        assert!(
            decode(json!({
                "tag": "Top",
                "sort": { "tag": "SortApp", "name": "S", "args": [], "bogus": 1 }
            }))
            .unwrap_err()
            .to_string()
            .contains("unknown field")
        );
        assert!(
            decode(json!({
                "tag": "And",
                "sort": sort(),
                "patterns": [app("a")],
                "first": app("b")
            }))
            .unwrap_err()
            .to_string()
            .contains("unknown field `first`")
        );

        let source = json!({
            "format": "KORE",
            "version": 1,
            "term": { "tag": "Top", "sort": sort() },
            "extra": 1
        })
        .to_string();
        assert!(from_str(&source).is_ok());
    }

    #[test]
    fn decodes_multi_or_into_nested_binary_ors_by_associativity() {
        let multi_or = |assoc: &str, argss: Vec<Value>| json!({ "tag": "MultiOr", "assoc": assoc, "sort": sort(), "argss": argss });
        let left = decode(multi_or("Left", vec![app("a"), app("b"), app("c")])).unwrap();
        let right = decode(multi_or("Right", vec![app("a"), app("b"), app("c")])).unwrap();
        let one = decode(multi_or("Left", vec![app("a")])).unwrap();

        assert_eq!(
            left,
            parse_pattern(r"\or{S{}}(\or{S{}}(a{}(), b{}()), c{}())").unwrap()
        );
        assert_eq!(
            right,
            parse_pattern(r"\or{S{}}(a{}(), \or{S{}}(b{}(), c{}()))").unwrap()
        );
        assert_eq!(one, parse_pattern("a{}()").unwrap());
        assert_eq!(
            decode(multi_or("Left", Vec::new()))
                .unwrap_err()
                .to_string(),
            "MultiOr requires at least one argument"
        );
        assert!(decode(multi_or("Middle", vec![app("a")])).is_err());
    }

    #[test]
    fn accepted_names_round_trip_through_text() {
        for term in [
            json!({ "tag": "EVar", "name": "X-1'", "sort": sort() }),
            json!({ "tag": "SVar", "name": "@X-1'", "sort": sort() }),
            json!({ "tag": "App", "name": "\\foo", "sorts": [], "args": [] }),
        ] {
            let pattern = decode(term).unwrap();
            assert_eq!(parse_pattern(&pattern.to_string()).unwrap(), pattern);
        }
    }

    /// Every way a document can fail to be a KORE JSON pattern is refused with an error that
    /// names the cause, and where it lies: the JSON text's position for a syntax error, the
    /// field and the JSON type it holds for a field of the wrong type or value, and the
    /// offending tag, field or name otherwise. Each message is the one place that cause is
    /// reported, so each case checks it exactly.
    #[test]
    fn rejects_each_malformed_document_naming_its_cause() {
        let envelope = |format: Value, version: Value, term: Value| {
            json!({ "format": format, "version": version, "term": term }).to_string()
        };
        let kore = |term: Value| envelope(json!("KORE"), json!(1), term);
        let cases = [
            (
                r#"{"format":"KORE","version":1,"term":"#.to_owned(),
                "expected a JSON value at line 1 column 37",
            ),
            (
                "{\n  \"format\": \"KORE\",\n  \"version\": 1,\n  \"term\": nul\n}".to_owned(),
                "expected `null` at line 4 column 11",
            ),
            (
                envelope(json!("XML"), json!(1), app("a")),
                r#"unsupported KORE JSON format "XML""#,
            ),
            (
                envelope(json!("KORE"), json!(2), app("a")),
                "unsupported KORE JSON version 2",
            ),
            (
                envelope(json!(1), json!(1), app("a")),
                "invalid type: number, expected a string for field `format`",
            ),
            (
                envelope(json!("KORE"), json!("1"), app("a")),
                "invalid type: string, expected u32 for field `version`",
            ),
            (
                envelope(json!("KORE"), json!(-1), app("a")),
                "invalid value: -1, expected u32 for field `version`",
            ),
            (
                envelope(json!("KORE"), json!(4_294_967_296_u64), app("a")),
                "invalid value: 4294967296, expected u32 for field `version`",
            ),
            (
                kore(json!({ "tag": "App", "name": "a", "sorts": [], "args": "x" })),
                "invalid type: string, expected an array for field `args`",
            ),
            (
                kore(json!({ "tag": "Top", "sort": { "tag": "SortFoo", "name": "S" } })),
                "unknown variant `SortFoo`, expected `SortVar` or `SortApp`",
            ),
            (
                kore(json!({
                    "tag": "And",
                    "sort": sort(),
                    "patterns": [app("a")],
                    "second": app("b")
                })),
                "unknown field `second`",
            ),
        ];
        for (document, expected) in cases {
            let error = from_str(&document).expect_err(&document);
            assert_eq!(error.to_string(), expected, "{document}");
        }

        // An associative application with no operand reads, as it parses from KORE text, and
        // round-trips; validity refuses it (kk:t691-assoc-chain (1)(f)), not the reader.
        let empty = kore(json!({ "tag": "LeftAssoc", "symbol": "f", "sorts": [], "argss": [] }));
        let read = from_str(&empty).expect("no operand reads");
        assert_eq!(
            read,
            crate::kore::parser::parse_pattern(r"\left-assoc{}(f{}())").unwrap()
        );
        assert_eq!(from_str(&to_string(&read).unwrap()).unwrap(), read);

        let quantifier = kore(json!({
            "tag": "Exists",
            "sort": sort(),
            "var": "a b",
            "varSort": sort(),
            "arg": app("a")
        }));
        let error = from_str(&quantifier).expect_err("an invalid quantifier variable");
        assert!(
            error
                .to_string()
                .starts_with("Lexical error in quantifier variable : a b"),
            "{error}"
        );
        // Displaying an error passes on the failure of the writer it is written to.
        struct Refuses;
        impl std::fmt::Write for Refuses {
            fn write_str(&mut self, _: &str) -> std::fmt::Result {
                Err(std::fmt::Error)
            }
        }
        assert!(std::fmt::Write::write_fmt(&mut Refuses, format_args!("{error}")).is_err());
    }
}

#[cfg(test)]
#[path = "json_properties.rs"]
mod properties;
