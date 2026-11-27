//! KORE definition JSON, version 1: a KORE definition, module or sentence as a JSON document.
//!
//! KORE JSON version 1 ([`super::json`]) is the interchange format of KORE *patterns*; it has no
//! form for the sentences and modules around them. This format adds exactly that, and nothing
//! else: every pattern and every sort in a document, attributes included, is written as KORE JSON
//! version 1 writes it, so a reader of patterns reads the patterns of a definition unchanged.
//!
//! The format is lossless: a definition read from KORE text, written as this JSON, read back and
//! printed is the text of the definition printed directly ([`super::printer::Printer`]), and
//! the AST read back equals the AST written. A document is therefore a complete stand-in for the
//! text, and a reader never needs the text form.
//!
//! # Schema
//!
//! ```text
//! Document   = { "format": "KORE-DEFINITION", "version": 1, "definition": Definition }
//! Definition = { "attributes": [Pattern], "modules": [Module] }
//! Module     = { "name": string, "attributes": [Pattern], "sentences": [Sentence] }
//! Sentence   = { "tag": "Import", "module": string, "attributes": [Pattern] }
//!            | { "tag": "Sort", "hooked": bool, "name": string, "parameters": [string],
//!                "attributes": [Pattern] }
//!            | { "tag": "Symbol", "hooked": bool, "name": string, "sortParameters": [Sort],
//!                "argumentSorts": [Sort], "resultSort": Sort, "attributes": [Pattern] }
//!            | { "tag": "Alias", "name": string, "sortParameters": [Sort],
//!                "argumentSorts": [Sort], "resultSort": Sort, "left": Pattern,
//!                "right": Pattern, "attributes": [Pattern] }
//!            | { "tag": "Axiom" | "Claim", "parameters": [string], "pattern": Pattern,
//!                "attributes": [Pattern] }
//! Pattern, Sort: KORE JSON version 1 terms and sorts (without the envelope).
//! ```
//!
//! An attribute is the pattern KORE writes for it, an application such as `hook{}("INT.add")`.
//! A reader refuses an unknown format, another version, an unknown tag and an unknown field.

use crate::json_tree::{self, Node};

use super::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol};
use super::json::{
    Error, Fields, build_pattern, build_sort, expect_string, expect_u32, sort_node, term_node,
};

pub const FORMAT: &str = "KORE-DEFINITION";
/// The version of this format; a reader refuses any other number.
pub const VERSION: u32 = 1;

/// `definition` as a document of this format.
#[must_use]
pub fn definition_to_string(definition: &Definition, pretty: bool) -> String {
    let document = object([
        ("format", Node::String(FORMAT.into())),
        ("version", Node::Number(VERSION.to_string())),
        ("definition", definition_node(definition)),
    ]);
    json_tree::to_string(&document, pretty)
}

/// The definition a document of this format holds.
///
/// # Errors
///
/// Returns an error for malformed JSON, another format or version, or a document that does not
/// follow the schema.
pub fn definition_from_str(input: &str) -> Result<Definition, Error> {
    let mut envelope = Fields::new(json_tree::parse(input)?)?;
    let format = envelope.string("format")?;
    if format != FORMAT {
        return Err(Error::UnsupportedFormat(format));
    }
    let version = expect_u32(envelope.required("version")?, "version")?;
    if version != VERSION {
        return Err(Error::UnsupportedVersion(version));
    }
    let definition = read_definition(envelope.required("definition")?)?;
    envelope.finish()?;
    Ok(definition)
}

/// `sentence` as JSON, the schema's `Sentence`.
#[must_use]
pub fn sentence_to_string(sentence: &Sentence, pretty: bool) -> String {
    json_tree::to_string(&sentence_node(sentence), pretty)
}

/// The sentence a JSON text of the schema's `Sentence` holds.
///
/// # Errors
///
/// Returns an error for malformed JSON or a value that does not follow the schema.
pub fn sentence_from_str(input: &str) -> Result<Sentence, Error> {
    read_sentence(json_tree::parse(input)?)
}

/// The attributes a JSON text of the schema's `[Pattern]` holds, as a document's `attributes`
/// member writes them.
///
/// # Errors
///
/// Returns an error for malformed JSON, a value that is not an array, or an element that is not a
/// KORE JSON version 1 term.
pub fn attributes_from_str(input: &str) -> Result<Attributes, Error> {
    let node = json_tree::parse(input)?;
    let kind = node.kind();
    let nodes = node.into_array().ok_or_else(|| {
        Error::Shape(format!(
            "invalid type: {kind}, expected an array of attributes"
        ))
    })?;
    read_attributes(nodes)
}

/// The JSON node of `definition` (the schema's `Definition`).
#[must_use]
pub fn definition_node(definition: &Definition) -> Node {
    object([
        ("attributes", attributes_node(&definition.attributes)),
        (
            "modules",
            Node::Array(definition.modules.iter().map(module_node).collect()),
        ),
    ])
}

/// The JSON node of `module` (the schema's `Module`).
#[must_use]
pub fn module_node(module: &Module) -> Node {
    object([
        ("name", Node::String(module.name.clone())),
        ("attributes", attributes_node(&module.attributes)),
        (
            "sentences",
            Node::Array(module.sentences.iter().map(sentence_node).collect()),
        ),
    ])
}

/// The JSON node of `sentence` (the schema's `Sentence`).
#[must_use]
pub fn sentence_node(sentence: &Sentence) -> Node {
    match sentence {
        Sentence::Import { module, attributes } => object([
            ("tag", Node::String("Import".into())),
            ("module", Node::String(module.clone())),
            ("attributes", attributes_node(attributes)),
        ]),
        Sentence::SortDeclaration {
            hooked,
            name,
            parameters,
            attributes,
        } => object([
            ("tag", Node::String("Sort".into())),
            ("hooked", Node::Bool(*hooked)),
            ("name", Node::String(name.clone())),
            ("parameters", strings_node(parameters)),
            ("attributes", attributes_node(attributes)),
        ]),
        Sentence::SymbolDeclaration {
            hooked,
            symbol,
            argument_sorts,
            result_sort,
            attributes,
        } => object([
            ("tag", Node::String("Symbol".into())),
            ("hooked", Node::Bool(*hooked)),
            ("name", Node::String(symbol.name.clone())),
            ("sortParameters", sorts_node(&symbol.sort_parameters)),
            ("argumentSorts", sorts_node(argument_sorts)),
            ("resultSort", sort_node(result_sort)),
            ("attributes", attributes_node(attributes)),
        ]),
        Sentence::AliasDeclaration {
            alias,
            argument_sorts,
            result_sort,
            left,
            right,
            attributes,
        } => object([
            ("tag", Node::String("Alias".into())),
            ("name", Node::String(alias.name.clone())),
            ("sortParameters", sorts_node(&alias.sort_parameters)),
            ("argumentSorts", sorts_node(argument_sorts)),
            ("resultSort", sort_node(result_sort)),
            ("left", term_node(left)),
            ("right", term_node(right)),
            ("attributes", attributes_node(attributes)),
        ]),
        Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } => axiom_node("Axiom", parameters, pattern, attributes),
        Sentence::Claim {
            parameters,
            pattern,
            attributes,
        } => axiom_node("Claim", parameters, pattern, attributes),
    }
}

fn axiom_node(
    tag: &str,
    parameters: &[String],
    pattern: &Pattern,
    attributes: &Attributes,
) -> Node {
    object([
        ("tag", Node::String(tag.into())),
        ("parameters", strings_node(parameters)),
        ("pattern", term_node(pattern)),
        ("attributes", attributes_node(attributes)),
    ])
}

/// The JSON node of `attributes`: each attribute's pattern, in order.
#[must_use]
pub fn attributes_node(attributes: &Attributes) -> Node {
    Node::Array(attributes.0.iter().map(term_node).collect())
}

fn sorts_node(sorts: &[Sort]) -> Node {
    Node::Array(sorts.iter().map(sort_node).collect())
}

fn strings_node(strings: &[String]) -> Node {
    Node::Array(strings.iter().cloned().map(Node::String).collect())
}

fn object<const N: usize>(members: [(&str, Node); N]) -> Node {
    Node::Object(
        members
            .into_iter()
            .map(|(key, node)| (key.to_owned(), node))
            .collect(),
    )
}

fn read_definition(node: Node) -> Result<Definition, Error> {
    let mut fields = Fields::new(node)?;
    let attributes = read_attributes(fields.array("attributes")?)?;
    let modules = fields
        .array("modules")?
        .into_iter()
        .map(read_module)
        .collect::<Result<_, _>>()?;
    fields.finish()?;
    Ok(Definition {
        attributes,
        modules,
    })
}

fn read_module(node: Node) -> Result<Module, Error> {
    let mut fields = Fields::new(node)?;
    let name = fields.string("name")?;
    let attributes = read_attributes(fields.array("attributes")?)?;
    let sentences = fields
        .array("sentences")?
        .into_iter()
        .map(read_sentence)
        .collect::<Result<_, _>>()?;
    fields.finish()?;
    Ok(Module {
        name,
        sentences,
        attributes,
    })
}

/// The sentence a `Sentence` node holds.
///
/// # Errors
///
/// Returns an error for a node that does not follow the schema.
pub fn read_sentence(node: Node) -> Result<Sentence, Error> {
    let mut fields = Fields::new(node)?;
    let tag = fields.string("tag")?;
    let sentence = match tag.as_str() {
        "Import" => Sentence::Import {
            module: fields.string("module")?,
            attributes: read_attributes(fields.array("attributes")?)?,
        },
        "Sort" => Sentence::SortDeclaration {
            hooked: read_bool(fields.required("hooked")?, "hooked")?,
            name: fields.string("name")?,
            parameters: read_strings(fields.array("parameters")?, "parameters")?,
            attributes: read_attributes(fields.array("attributes")?)?,
        },
        "Symbol" => Sentence::SymbolDeclaration {
            hooked: read_bool(fields.required("hooked")?, "hooked")?,
            symbol: Symbol {
                name: fields.string("name")?,
                sort_parameters: read_sorts(fields.array("sortParameters")?)?,
            },
            argument_sorts: read_sorts(fields.array("argumentSorts")?)?,
            result_sort: build_sort(fields.required("resultSort")?)?,
            attributes: read_attributes(fields.array("attributes")?)?,
        },
        "Alias" => Sentence::AliasDeclaration {
            alias: Symbol {
                name: fields.string("name")?,
                sort_parameters: read_sorts(fields.array("sortParameters")?)?,
            },
            argument_sorts: read_sorts(fields.array("argumentSorts")?)?,
            result_sort: build_sort(fields.required("resultSort")?)?,
            left: Box::new(build_pattern(fields.required("left")?)?),
            right: Box::new(build_pattern(fields.required("right")?)?),
            attributes: read_attributes(fields.array("attributes")?)?,
        },
        "Axiom" | "Claim" => {
            let parameters = read_strings(fields.array("parameters")?, "parameters")?;
            let pattern = Box::new(build_pattern(fields.required("pattern")?)?);
            let attributes = read_attributes(fields.array("attributes")?)?;
            if tag == "Axiom" {
                Sentence::Axiom {
                    parameters,
                    pattern,
                    attributes,
                }
            } else {
                Sentence::Claim {
                    parameters,
                    pattern,
                    attributes,
                }
            }
        }
        _ => return Err(Error::Shape(format!("unknown sentence tag `{tag}`"))),
    };
    fields.finish()?;
    Ok(sentence)
}

fn read_attributes(nodes: Vec<Node>) -> Result<Attributes, Error> {
    nodes
        .into_iter()
        .map(build_pattern)
        .collect::<Result<_, _>>()
        .map(Attributes)
}

fn read_sorts(nodes: Vec<Node>) -> Result<Vec<Sort>, Error> {
    nodes.into_iter().map(build_sort).collect()
}

fn read_strings(nodes: Vec<Node>, field: &str) -> Result<Vec<String>, Error> {
    nodes
        .into_iter()
        .map(|node| expect_string(node, field))
        .collect()
}

fn read_bool(node: Node, field: &str) -> Result<bool, Error> {
    match node {
        Node::Bool(value) => Ok(value),
        other => Err(Error::Shape(format!(
            "invalid type: {}, expected a boolean for field `{field}`",
            other.kind()
        ))),
    }
}
