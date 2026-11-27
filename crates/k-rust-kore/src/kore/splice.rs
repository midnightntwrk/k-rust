//! Replacing attribute lists in the text of a KORE definition, every other byte kept.
//!
//! An attribute list is written `[` through `]`, and its byte range is the parser's
//! ([`parse_definition_with_attribute_spans`]). Replacing those bytes by another attribute list,
//! printed by [`Attributes`]' compact `Display`, changes that list and nothing else: the new text
//! also starts with `[` and ends with `]`, which are tokens of their own, so it cannot merge with
//! the token before or after it, and the bytes outside the replaced ranges are copied unchanged
//! (comments, whitespace, other sentences, other attributes). The text written is nevertheless
//! checked rather than assumed: it is parsed again and must be the definition read from `text`
//! with exactly the asked lists replaced.
//!
//! Two consequences of printing the new list: a comment inside a replaced list goes with it, and
//! a list written over several lines becomes one line, so the lines after it are renumbered.

use std::collections::BTreeSet;
use std::fmt;
use std::ops::Range;

use super::ast::{Attributes, Definition, Sentence};
use super::parser::{ParseError, parse_definition, parse_definition_with_attribute_spans};
use super::query::{SentenceKind, sentence_attributes_mut};

/// Which attribute list of a definition to replace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttributeTarget<'a> {
    /// The definition's own list, the one before its first module.
    Definition,
    /// The list of the module with this name, the one after its `endmodule`.
    Module(&'a str),
    /// The list of one sentence of the module with this name.
    Sentence {
        module: &'a str,
        sentence: SentenceSelector<'a>,
    },
}

/// Which sentence of a module an [`AttributeTarget::Sentence`] names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SentenceSelector<'a> {
    /// The sentence at this position among the module's sentences, from 0, every kind counted
    /// (as [`super::query::sentences`] counts `index`).
    Index(usize),
    /// The one sentence that declares `name`, of `kind` where given: a sort's name (a hooked sort
    /// is of kind [`SentenceKind::Sort`]), a symbol's or an alias's name (a hooked symbol is of
    /// kind [`SentenceKind::Symbol`]), or an import's module. An axiom or a claim declares no
    /// name, so it is selected by index.
    Named {
        kind: Option<SentenceKind>,
        name: &'a str,
    },
}

/// One replacement: the list `target` names becomes `attributes`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttributeEdit<'a> {
    pub target: AttributeTarget<'a>,
    pub attributes: Attributes,
}

/// Why a replacement was refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SpliceError {
    /// The text is not a KORE definition.
    Parse(ParseError),
    /// The definition declares no module of this name.
    NoModule { module: String },
    /// The definition declares more than one module of this name, so the name selects none.
    DuplicateModule { module: String, count: usize },
    /// The module has no sentence the target selects; `target` describes it.
    NoSentence { target: String },
    /// More than one sentence of the module declares the name; `target` describes the selection
    /// and `indices` the sentences it fits.
    AmbiguousSentence { target: String, indices: Vec<usize> },
    /// Two replacements name the same list; `target` describes the second.
    RepeatedTarget { target: String },
    /// The text written does not read back as the definition with the lists replaced: a defect
    /// of the splice, or new attributes whose print does not read back as them (a name or
    /// string that is no KORE token, which a parsed or JSON-read attribute never holds).
    Unfaithful { message: String },
}

impl fmt::Display for SpliceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(error) => write!(formatter, "not a KORE definition: {error}"),
            Self::NoModule { module } => {
                write!(formatter, "no module {module:?} in the KORE definition")
            }
            Self::DuplicateModule { module, count } => write!(
                formatter,
                "module {module:?} is declared {count} times in the KORE definition"
            ),
            Self::NoSentence { target } => write!(formatter, "no {target}"),
            Self::AmbiguousSentence { target, indices } => {
                write!(formatter, "{target} is ambiguous: sentences {indices:?}")
            }
            Self::RepeatedTarget { target } => {
                write!(
                    formatter,
                    "the attributes of the {target} are replaced twice"
                )
            }
            Self::Unfaithful { message } => write!(formatter, "attribute splice: {message}"),
        }
    }
}

impl std::error::Error for SpliceError {}

impl fmt::Display for AttributeTarget<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Definition => formatter.write_str("definition"),
            Self::Module(module) => write!(formatter, "module {module:?}"),
            Self::Sentence { module, sentence } => match sentence {
                SentenceSelector::Index(index) => {
                    write!(formatter, "sentence {index} of module {module:?}")
                }
                SentenceSelector::Named { kind, name } => write!(
                    formatter,
                    "{} {name:?} of module {module:?}",
                    kind.map_or("sentence named", kind_word)
                ),
            },
        }
    }
}

fn kind_word(kind: SentenceKind) -> &'static str {
    match kind {
        SentenceKind::Import => "import",
        SentenceKind::Sort => "sort",
        SentenceKind::Symbol => "symbol",
        SentenceKind::Alias => "alias",
        SentenceKind::Axiom => "axiom",
        SentenceKind::Claim => "claim",
    }
}

/// `text` with the attribute list `target` names replaced by `attributes`, every other byte
/// unchanged. See [`replace_attributes_many`].
///
/// # Errors
///
/// As [`replace_attributes_many`].
pub fn replace_attributes(
    text: &str,
    target: AttributeTarget<'_>,
    attributes: &Attributes,
) -> Result<String, SpliceError> {
    replace_attributes_many(
        text,
        &[AttributeEdit {
            target,
            attributes: attributes.clone(),
        }],
    )
}

/// `text`, a KORE definition, with each edit's list replaced by its attributes, compactly
/// printed, and every byte outside the replaced lists unchanged. The text is parsed once, the
/// replacements are made in one pass, and the result is parsed once more to check it.
///
/// # Errors
///
/// A text that does not parse; a target naming a module the text does not declare, or declares
/// more than once; a sentence index past the module's sentences; a name no sentence of the
/// module declares, or more than one does; and two edits naming the same list. Each error names
/// the module or sentence. [`SpliceError::Unfaithful`] would report a result that does not read
/// back as asked.
pub fn replace_attributes_many(
    text: &str,
    edits: &[AttributeEdit<'_>],
) -> Result<String, SpliceError> {
    let (mut definition, spans) =
        parse_definition_with_attribute_spans(text).map_err(SpliceError::Parse)?;
    let mut replacements: Vec<(Range<usize>, &Attributes)> = Vec::with_capacity(edits.len());
    let mut seen = BTreeSet::new();
    for edit in edits {
        let place = resolve(&definition, edit.target)?;
        if !seen.insert(place) {
            return Err(SpliceError::RepeatedTarget {
                target: edit.target.to_string(),
            });
        }
        let (range, slot) = match place {
            Place::Definition => (spans.definition.clone(), &mut definition.attributes),
            Place::Module(module) => (
                spans.modules[module].module.clone(),
                &mut definition.modules[module].attributes,
            ),
            Place::Sentence(module, index) => (
                spans.modules[module].sentences[index].clone(),
                sentence_attributes_mut(&mut definition.modules[module].sentences[index]),
            ),
        };
        slot.clone_from(&edit.attributes);
        replacements.push((range, &edit.attributes));
    }
    // Distinct lists never overlap: each is a bracketed list at the end of its own sentence or
    // module, or the definition's before every module.
    replacements.sort_by_key(|(range, _)| range.start);
    let mut output = String::with_capacity(text.len());
    let mut cursor = 0;
    for (range, attributes) in replacements {
        output.push_str(&text[cursor..range.start]);
        output.push_str(&attributes.to_string());
        cursor = range.end;
    }
    output.push_str(&text[cursor..]);
    let reread = parse_definition(&output).map_err(|error| SpliceError::Unfaithful {
        message: format!("the text written does not parse: {error}"),
    })?;
    if reread != definition {
        return Err(SpliceError::Unfaithful {
            message: "the text written reads back as another definition".to_owned(),
        });
    }
    Ok(output)
}

/// An attribute list of a parsed definition, by position.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Place {
    Definition,
    Module(usize),
    Sentence(usize, usize),
}

fn resolve(definition: &Definition, target: AttributeTarget<'_>) -> Result<Place, SpliceError> {
    let module_named = |name: &str| {
        let mut positions = definition
            .modules
            .iter()
            .enumerate()
            .filter(|(_, module)| module.name == name)
            .map(|(position, _)| position);
        let first = positions.next().ok_or_else(|| SpliceError::NoModule {
            module: name.to_owned(),
        })?;
        let others = positions.count();
        if others > 0 {
            return Err(SpliceError::DuplicateModule {
                module: name.to_owned(),
                count: others + 1,
            });
        }
        Ok(first)
    };
    match target {
        AttributeTarget::Definition => Ok(Place::Definition),
        AttributeTarget::Module(name) => module_named(name).map(Place::Module),
        AttributeTarget::Sentence { module, sentence } => {
            let position = module_named(module)?;
            let sentences = &definition.modules[position].sentences;
            match sentence {
                SentenceSelector::Index(index) if index < sentences.len() => {
                    Ok(Place::Sentence(position, index))
                }
                SentenceSelector::Index(_) => Err(SpliceError::NoSentence {
                    target: format!("{target} (it has {} sentences)", sentences.len()),
                }),
                SentenceSelector::Named { kind, name } => {
                    let indices: Vec<usize> = sentences
                        .iter()
                        .enumerate()
                        .filter(|(_, sentence)| {
                            kind.is_none_or(|kind| SentenceKind::of(sentence) == kind)
                                && declared_name(sentence) == Some(name)
                        })
                        .map(|(index, _)| index)
                        .collect();
                    match indices.as_slice() {
                        [index] => Ok(Place::Sentence(position, *index)),
                        [] => Err(SpliceError::NoSentence {
                            target: target.to_string(),
                        }),
                        _ => Err(SpliceError::AmbiguousSentence {
                            target: target.to_string(),
                            indices,
                        }),
                    }
                }
            }
        }
    }
}

/// The name a sentence declares: a sort's, a symbol's or an alias's, or an import's module.
fn declared_name(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::Import { module, .. } => Some(module),
        Sentence::SortDeclaration { name, .. } => Some(name),
        Sentence::SymbolDeclaration { symbol, .. } => Some(&symbol.name),
        Sentence::AliasDeclaration { alias, .. } => Some(&alias.name),
        Sentence::Axiom { .. } | Sentence::Claim { .. } => None,
    }
}
