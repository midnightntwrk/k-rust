//! The program text of a term: a KAST term of a definition written back as text of the grammar a
//! program of that definition is read with, through that grammar's own productions, and the KORE
//! pattern such a text is when the grammar's texts are KORE texts.
//!
//! A production is a sequence of items: terminals, which are the text a parse of it read, and
//! non-terminals, each of which is one argument of the term it builds, in order. So the text of
//! an application is its production's items in order: each terminal as written, each
//! non-terminal replaced by the text of the argument in its place. A token is its own text.
//! Nothing else is written, and nothing is chosen by a label's name:
//!
//! - **Injections print nothing.** A subsort's term stands where its supersort is expected with
//!   no production of its own; the walk checks that the term's sort is the expected sort or a
//!   subsort of it in the module's subsort order, and refuses otherwise
//!   ([`UnparseError::SortMismatch`]). The root is checked against the sort asked for, which is
//!   how a term that is not at that sort is refused.
//! - **User lists are written in their program spelling.** A program writes `List{X, sep}` as
//!   its elements separated by `sep`, and the empty list as no text: the terminator production's
//!   item (`.Xs`) is the notation of rules, not of programs, and a separator after the last
//!   element does not parse (`inner/parser/lists.rs`, "A program grammar parses the empty list as
//!   the empty string"). A list is recognised by the `userList` attribute the lowering of
//!   `List{..}` gives both of its productions, its cons by its two non-terminals and its
//!   terminator by none, as the program grammar recognises them.
//! - **Lexemes are separated by one space.** Two adjacent lexemes are never concatenated, which
//!   could read as one longer lexeme; whether a space separates lexemes is the grammar's layout's
//!   to say, and the read-back below confirms it.
//! - **No brackets are written.** Where a grammar's priorities or associativities would need a
//!   bracket around a child, the text written does not read back as the term, and the read-back
//!   refuses it ([`UnparseError::ReadBackDiffers`], [`UnparseError::ReadBackRefused`]).
//!
//! The text is then read back by the program parser of the module the productions were taken
//! from, at the sort asked for, and must be read as the term ([`program_text`]): the walk is
//! sound only where the text it writes reads one way, which the grammar decides, not the walk.
//! A term the grammar cannot write is refused with a named [`UnparseError`], never approximated.

use std::fmt;

use crate::definition::{
    AttributeKey, LabelHead, ProductionCatalog, ProductionItem, ResolvedDefinition, Sentence,
};
use crate::inner::ProgramParser;
use crate::kast::{Sort, Term};
use crate::kore::{ast::Pattern, validity::pattern_from_text};

/// Why a term has no program text, or no KORE pattern of its text.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum UnparseError {
    /// The parser's module is not a module of the definition.
    MissingModule { module: String },
    /// The module's subsorts are circular, so no sort order decides where a term may stand.
    CircularSubsorts { module: String },
    /// A term that is not text of a grammar: a variable, a rewrite, an `as` pattern, a K
    /// sequence or an injected label. `kind` names which.
    NotGrammarText { kind: &'static str },
    /// An application of a label no production of the module builds.
    NoProduction { label: String },
    /// An application of a label more than one production of the module builds with its number
    /// of arguments, which would spell it differently.
    SeveralProductions { label: String, count: usize },
    /// An application of a label of a parametric production, or a label with sort arguments:
    /// which instance the text denotes is not written by its items.
    Parametric { label: String },
    /// An application whose number of arguments is not its production's number of
    /// non-terminals.
    Arity {
        label: String,
        arguments: usize,
        non_terminals: usize,
    },
    /// An application of a label whose production has a regex item: the text the item matches
    /// is a token's, which the application does not hold.
    RegexItem { label: String },
    /// A token of a sort no token production of the module declares.
    NoTokenProduction { sort: Sort },
    /// A term whose sort is neither the sort expected where it stands nor a subsort of it.
    /// `term` names the term by its label or token text.
    SortMismatch {
        term: String,
        found: Sort,
        expected: Sort,
    },
    /// A user list's cons production whose items are not an element, one separator terminal and
    /// the list, in that order.
    ListShape { label: String },
    /// The tail of a user list's cons that is neither that list's cons nor its terminator.
    ListTail { sort: Sort, term: String },
    /// The empty list of a non-empty user list (`NeList`), which no program text writes.
    EmptyNonEmptyList { sort: Sort },
    /// The text written does not parse at the sort in the module's program grammar.
    ReadBackRefused { text: String, error: String },
    /// The text written parses, but as another term: the grammar needs something the walk does
    /// not write (a bracket, for instance).
    ReadBackDiffers { text: String },
    /// The text written reads back as the term but is not a KORE pattern, or is no KORE text.
    NotKore { text: String, error: String },
}

impl fmt::Display for UnparseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingModule { module } => {
                write!(formatter, "module {module} is not in the definition")
            }
            Self::CircularSubsorts { module } => write!(
                formatter,
                "the subsorts of module {module} are circular, so no sort order places a term"
            ),
            Self::NotGrammarText { kind } => {
                write!(formatter, "a {kind} is not text of a grammar")
            }
            Self::NoProduction { label } => {
                write!(
                    formatter,
                    "no production of the module builds label {label}"
                )
            }
            Self::SeveralProductions { label, count } => write!(
                formatter,
                "{count} productions of the module build label {label}; which one spells the \
                 term is not decided"
            ),
            Self::Parametric { label } => write!(
                formatter,
                "label {label} is parametric; its text does not write which instance it denotes"
            ),
            Self::Arity {
                label,
                arguments,
                non_terminals,
            } => write!(
                formatter,
                "an application of {label} has {arguments} arguments, its production \
                 {non_terminals} non-terminals"
            ),
            Self::RegexItem { label } => write!(
                formatter,
                "the production of label {label} has a regex item, whose text an application \
                 does not hold"
            ),
            Self::NoTokenProduction { sort } => {
                write!(
                    formatter,
                    "no token production of the module declares sort {sort}"
                )
            }
            Self::SortMismatch {
                term,
                found,
                expected,
            } => write!(
                formatter,
                "{term} has sort {found}, which is neither {expected} nor a subsort of it"
            ),
            Self::ListShape { label } => write!(
                formatter,
                "the list production of {label} is not an element, a separator and the list"
            ),
            Self::ListTail { sort, term } => write!(
                formatter,
                "the tail {term} of a {sort} list is neither its cons nor its terminator"
            ),
            Self::EmptyNonEmptyList { sort } => write!(
                formatter,
                "the empty {sort} is the empty list of a non-empty list, which no text writes"
            ),
            Self::ReadBackRefused { text, error } => write!(
                formatter,
                "the text written, {text:?}, does not read back: {error}"
            ),
            Self::ReadBackDiffers { text } => write!(
                formatter,
                "the text written, {text:?}, reads back as another term"
            ),
            Self::NotKore { text, error } => write!(
                formatter,
                "the text written, {text:?}, is not a KORE pattern: {error}"
            ),
        }
    }
}

impl std::error::Error for UnparseError {}

/// The program text of `term` at `sort` in the grammar of `parser`'s module of `definition`,
/// written through the module's productions and confirmed by reading it back with `parser` as
/// `term` (module documentation).
///
/// `parser` must be the program parser of that module of `definition`
/// ([`ProgramParser::from_resolved`]); the productions written are the ones it reads.
pub fn program_text(
    definition: &ResolvedDefinition,
    parser: &ProgramParser,
    term: &Term,
    sort: &Sort,
) -> Result<String, UnparseError> {
    let text = unparse(definition, parser.module(), term, sort)?;
    let read = parser
        .parse(sort, &text)
        .map_err(|error| UnparseError::ReadBackRefused {
            text: text.clone(),
            error: error.to_string(),
        })?;
    if parser.present(read).term() != term {
        return Err(UnparseError::ReadBackDiffers { text });
    }
    Ok(text)
}

/// The KORE pattern whose text is the program text of `term` at `sort` ([`program_text`]), for a
/// grammar whose texts at `sort` spell KORE patterns, such as `kore-syntax.k`'s `KorePattern`.
///
/// The text is read as KORE text (`kore::validity::pattern_from_text`): a text that does not
/// parse as a KORE pattern, or whose string literal writes a character outside printable ASCII as
/// itself, which no KORE text does, is refused ([`UnparseError::NotKore`]).
pub fn kore_pattern_of(
    definition: &ResolvedDefinition,
    parser: &ProgramParser,
    term: &Term,
    sort: &Sort,
) -> Result<Pattern, UnparseError> {
    let text = program_text(definition, parser, term, sort)?;
    pattern_from_text(&text).map_err(|error| UnparseError::NotKore {
        text,
        error: error.to_string(),
    })
}

/// The text of `term` at `sort` through the productions of `module`, not read back.
fn unparse(
    definition: &ResolvedDefinition,
    module: &str,
    term: &Term,
    sort: &Sort,
) -> Result<String, UnparseError> {
    let id = definition
        .module_id(module)
        .ok_or_else(|| UnparseError::MissingModule {
            module: module.to_owned(),
        })?;
    let catalog = definition.production_catalog(id);
    let views = definition.views();
    let subsorts = views
        .subsorts(id)
        .map_err(|_| UnparseError::CircularSubsorts {
            module: module.to_owned(),
        })?;
    let writer = Writer {
        catalog: &catalog,
        subsort: &|lesser: &Sort, greater: &Sort| subsorts.less_than(lesser, greater),
    };
    let mut lexemes = Vec::new();
    writer.write(term, sort, &mut lexemes)?;
    Ok(lexemes.join(" "))
}

struct Writer<'w> {
    catalog: &'w ProductionCatalog<'static>,
    subsort: &'w dyn Fn(&Sort, &Sort) -> bool,
}

/// A production's fields the walk reads.
struct Spelling<'p> {
    sort: &'p Sort,
    items: &'p [ProductionItem],
    /// The `userList` attribute's value, `*` or `+`, on both productions of a user list.
    user_list: Option<&'p str>,
}

impl Writer<'_> {
    /// Push the lexemes of `term`, which stands where `expected` is expected, onto `lexemes`.
    fn write(
        &self,
        term: &Term,
        expected: &Sort,
        lexemes: &mut Vec<String>,
    ) -> Result<(), UnparseError> {
        crate::stack::guarded(|| match term.unannotated() {
            Term::Token { token, sort } => {
                if self.catalog.token_productions_for(sort).is_empty() {
                    return Err(UnparseError::NoTokenProduction { sort: sort.clone() });
                }
                self.check_sort(&format!("token {token:?}"), sort, expected)?;
                if !token.is_empty() {
                    lexemes.push(token.clone());
                }
                Ok(())
            }
            Term::Apply { label, arguments } => {
                let spelling =
                    self.spelling(&label.name, !label.parameters.is_empty(), arguments)?;
                self.check_sort(&format!("label {}", label.name), spelling.sort, expected)?;
                if spelling.user_list.is_some() {
                    return self.write_list(&label.name, &spelling, arguments, lexemes);
                }
                let mut arguments = arguments.iter();
                for item in spelling.items {
                    match item {
                        ProductionItem::Terminal(text) => {
                            if !text.is_empty() {
                                lexemes.push(text.clone());
                            }
                        }
                        ProductionItem::NonTerminal { sort, .. } => {
                            let argument = arguments
                                .next()
                                .expect("the arity is checked against the non-terminals");
                            self.write(argument, sort, lexemes)?;
                        }
                        // A regex item is a token production's, and a token is a `Term::Token`;
                        // an application of a label whose production has one would need a text
                        // the term does not hold.
                        ProductionItem::RegexTerminal { .. } => {
                            return Err(UnparseError::RegexItem {
                                label: label.name.clone(),
                            });
                        }
                    }
                }
                Ok(())
            }
            Term::Variable { .. } => Err(UnparseError::NotGrammarText { kind: "variable" }),
            Term::Rewrite { .. } => Err(UnparseError::NotGrammarText { kind: "rewrite" }),
            Term::As { .. } => Err(UnparseError::NotGrammarText { kind: "as pattern" }),
            Term::Sequence(_) => Err(UnparseError::NotGrammarText { kind: "K sequence" }),
            Term::InjectedLabel(_) => Err(UnparseError::NotGrammarText {
                kind: "injected label",
            }),
            Term::Annotated { .. } => unreachable!("unannotated"),
        })
    }

    /// The production that spells an application of `label` to `arguments`: the one production
    /// of the module with that label and as many non-terminals as there are arguments.
    fn spelling(
        &self,
        label: &str,
        has_parameters: bool,
        arguments: &[Term],
    ) -> Result<Spelling<'_>, UnparseError> {
        let productions = self.catalog.productions_for(&LabelHead::new(label));
        if productions.is_empty() {
            return Err(UnparseError::NoProduction {
                label: label.to_owned(),
            });
        }
        let spellings = productions
            .iter()
            .map(|id| match self.catalog.production(*id) {
                Sentence::Production {
                    parameters,
                    sort,
                    items,
                    attributes,
                    ..
                } => (
                    parameters.is_empty(),
                    Spelling {
                        sort,
                        items,
                        user_list: attributes.string(AttributeKey::UserList),
                    },
                ),
                _ => unreachable!("production catalogs contain only productions"),
            })
            .collect::<Vec<_>>();
        let arity = |spelling: &Spelling<'_>| {
            spelling
                .items
                .iter()
                .filter(|item| matches!(item, ProductionItem::NonTerminal { .. }))
                .count()
        };
        let first_arity = arity(&spellings[0].1);
        let mut matching = spellings
            .into_iter()
            .filter(|(_, spelling)| arity(spelling) == arguments.len())
            .collect::<Vec<_>>();
        match matching.len() {
            0 => Err(UnparseError::Arity {
                label: label.to_owned(),
                arguments: arguments.len(),
                non_terminals: first_arity,
            }),
            1 => {
                let (closed, spelling) = matching.pop().expect("one");
                if !closed || has_parameters {
                    return Err(UnparseError::Parametric {
                        label: label.to_owned(),
                    });
                }
                Ok(spelling)
            }
            count => Err(UnparseError::SeveralProductions {
                label: label.to_owned(),
                count,
            }),
        }
    }

    /// Write the user list whose first node, an application of `label` to `arguments`, is
    /// spelled by `spelling`: its elements separated by the cons production's separator, the
    /// empty list as no text.
    fn write_list(
        &self,
        label: &str,
        spelling: &Spelling<'_>,
        arguments: &[Term],
        lexemes: &mut Vec<String>,
    ) -> Result<(), UnparseError> {
        let list_sort = spelling.sort;
        if arguments.is_empty() {
            // The terminator: the empty list.
            if spelling.user_list == Some("+") {
                return Err(UnparseError::EmptyNonEmptyList {
                    sort: list_sort.clone(),
                });
            }
            return Ok(());
        }
        let (element_sort, separator) = list_cons_shape(label, spelling)?;
        let mut node = arguments;
        let mut first = true;
        // Invariant: `node` holds the arguments of a cons of `label`; the elements before it
        // have been written, each but the first after a separator.
        loop {
            let [element, tail] = node else {
                unreachable!("a cons has the two arguments its arity check counted")
            };
            if !first && !separator.is_empty() {
                lexemes.push(separator.to_owned());
            }
            first = false;
            self.write(element, element_sort, lexemes)?;
            let tail_name = || match tail.unannotated() {
                Term::Apply { label, .. } => format!("label {}", label.name),
                Term::Token { token, .. } => format!("token {token:?}"),
                _ => "a term that is not an application".to_owned(),
            };
            let Term::Apply {
                label: tail_label,
                arguments: tail_arguments,
            } = tail.unannotated()
            else {
                return Err(UnparseError::ListTail {
                    sort: list_sort.clone(),
                    term: tail_name(),
                });
            };
            if tail_label.name == label && tail_label.parameters.is_empty() {
                node = tail_arguments;
                continue;
            }
            let tail_spelling = self.spelling(
                &tail_label.name,
                !tail_label.parameters.is_empty(),
                tail_arguments,
            )?;
            let is_terminator = tail_spelling.user_list.is_some()
                && tail_spelling.sort == list_sort
                && tail_arguments.is_empty();
            if !is_terminator {
                return Err(UnparseError::ListTail {
                    sort: list_sort.clone(),
                    term: tail_name(),
                });
            }
            return Ok(());
        }
    }

    fn check_sort(&self, term: &str, found: &Sort, expected: &Sort) -> Result<(), UnparseError> {
        if found == expected || (self.subsort)(found, expected) {
            Ok(())
        } else {
            Err(UnparseError::SortMismatch {
                term: term.to_owned(),
                found: found.clone(),
                expected: expected.clone(),
            })
        }
    }
}

/// The element sort and separator of a user list's cons production, whose items are the element,
/// the separator terminal and the list, as the lowering of `List{X, sep}` writes them.
fn list_cons_shape<'s>(
    label: &str,
    spelling: &Spelling<'s>,
) -> Result<(&'s Sort, &'s str), UnparseError> {
    match spelling.items {
        [
            ProductionItem::NonTerminal { sort: element, .. },
            ProductionItem::Terminal(separator),
            ProductionItem::NonTerminal { sort: list, .. },
        ] if list == spelling.sort => Ok((element, separator.as_str())),
        _ => Err(UnparseError::ListShape {
            label: label.to_owned(),
        }),
    }
}
