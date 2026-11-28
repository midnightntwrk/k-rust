//! Rewrites of a KORE definition's text, every byte outside the change kept: two that change its
//! form and not its meaning, the mechanics of a third, and one that takes a named hypothesis.
//!
//! - [`wrap_rewrite_sides`]: each side `φ` of a rewrite axiom `\rewrites{S}(φ, ψ)` becomes
//!   `\and{S}(\top{S}(), φ)`. In every model `\top{S}()` denotes the whole carrier of `S`, and
//!   `\and{S}` denotes intersection, so `\and{S}(\top{S}(), φ)` and `φ` denote the same set under
//!   every valuation. Replacing a subpattern by one of the same denotation under every valuation
//!   leaves the denotation of every pattern around it unchanged (each connective's denotation is a
//!   function of its operands' denotations), so the axiom states what it stated. No hypothesis on
//!   the models is taken.
//! - [`add_has_domain_values`]: the attribute `hasDomainValues{}()` is added to each sort
//!   declaration that carries a `hook{}(…)` attribute and lacks it. A hooked sort's domain values
//!   are keyed on its hook (kk:t405-hook-attribute D, settled), and what `hasDomainValues{}()`
//!   would state (kk:t440-hookless-token-dv (1)) reaches no hooked sort, so the attribute adds no
//!   sentence there. A sort with no `hook` attribute is never touched: there t440 leaves open what
//!   the attribute states.
//!
//! [`prepend_sentences`] is the mechanics of a third: it writes given sentences at the start of a
//! one-module text, refusing a text that already declares a name its caller reserves. Whether the
//! sentences keep the text's meaning is its caller's argument (`k_rust::llvm_wrap::add_k_prelude`
//! writes only declarations of names the text does not declare and a `simplification` axiom).
//!
//! [`mark_free_constructors`] is of another kind: it does NOT keep the text's meaning. It marks
//! each symbol declaration the text leaves unmarked as a free constructor, and so takes the named
//! hypothesis [`FREE_CONSTRUCTOR_HYPOTHESIS`], "every non-function symbol is a free constructor":
//! the text written states what the input states and, besides, that each symbol it marked is a
//! free constructor (distinct applications of it, and its applications and those of every other
//! constructor, denote disjoint sets). A free constructor's application denotes exactly one
//! element, and distinct argument tuples give distinct elements, so the marks are `constructor{}()`,
//! `functional{}()` and `injective{}()`, each added where the declaration lacks it: all three
//! state the one hypothesis, and the last two are no assumption beyond it. An answer on the text it
//! writes holds under that hypothesis wherever it reports a symbol marked, and its report names
//! the hypothesis for that reason.
//!
//! Each edits the text by inserting bytes at offsets the crate's parser and lexer give, and never
//! reprint a sentence. The text written is checked rather than assumed: it is parsed again and
//! must be the definition read from the input with exactly the reported changes made.

use std::fmt;
use std::ops::Range;

use super::ast::{Attributes, Definition, Pattern, Sentence, Sort, Symbol};
use super::lexer::{Token, TokenKind, lex};
use super::parser::{
    ParseError, parse_definition, parse_definition_with_attribute_spans,
    parse_definition_with_spans,
};
use super::query::attribute;
use super::walk::children;

/// The text a rewrite wrote and what it changed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rewritten<T> {
    /// The definition's text after the rewrite; the input's own bytes where nothing changed.
    pub text: String,
    /// Each place the rewrite reached, in module and sentence order.
    pub applied: Vec<T>,
}

/// What became of one side of a rewrite.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SideOutcome {
    /// The side `φ` was written `\and{S}(\top{S}(), φ)`.
    Wrapped,
    /// The side was already `\and{S}(\top{S}(), φ)`, two operands, at the rewrite's own sort `S`,
    /// so it was left as it is rather than wrapped twice.
    AlreadyWrapped,
}

impl SideOutcome {
    /// The outcome's name in reports: `wrapped` or `already-wrapped`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Wrapped => "wrapped",
            Self::AlreadyWrapped => "already-wrapped",
        }
    }
}

/// One rewrite of an axiom that [`wrap_rewrite_sides`] reached.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteWrap {
    /// The module holding the axiom.
    pub module: String,
    /// The axiom's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The rewrite's position among the axiom's rewrites, from 0 in written order: 0 for an
    /// axiom that is one rewrite.
    pub rewrite: usize,
    /// The rewrite's sort, as KORE writes it.
    pub sort: String,
    pub left: SideOutcome,
    pub right: SideOutcome,
}

/// One sort declaration [`add_has_domain_values`] gave the attribute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DomainValuesAdded {
    /// The module holding the declaration.
    pub module: String,
    /// The declaration's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The sort's name.
    pub sort: String,
}

/// One sentence [`prepend_sentences`] wrote; or, with kind `reused`, a sentence of the text that
/// `k_rust::llvm_wrap::add_k_prelude` found equal to one it would have written, and did not write.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SentenceAdded {
    /// The module it was written into, or that holds it.
    pub module: String,
    /// Its position among the module's sentences in the text written, from 0, every kind counted.
    pub sentence: usize,
    /// `sort`, `symbol`, `alias`, `axiom`, `claim` or `import` for a sentence written; `reused`
    /// for one the text already held.
    pub kind: &'static str,
    /// The name it declares (a sort's, a symbol's, an alias's, an import's module), `None` for an
    /// axiom or a claim.
    pub name: Option<String>,
}

/// Why a rewrite was refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormRewriteError {
    /// The text is not a KORE definition.
    Parse(ParseError),
    /// The text as a whole is not one the rewrite applies to, for the reason given.
    RefusedText { reason: String },
    /// An axiom the rewrite cannot read as rules: `\rewrites` where no rule's sides are, so which
    /// patterns are its sides is not determined.
    Refused {
        module: String,
        sentence: usize,
        reason: String,
    },
    /// The offsets found do not match the parsed sentence, or the text written does not read back
    /// as the definition with exactly the reported changes: a defect of this module.
    Unfaithful { message: String },
}

impl fmt::Display for FormRewriteError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(error) => write!(formatter, "not a KORE definition: {error}"),
            Self::RefusedText { reason } => write!(formatter, "the text is refused: {reason}"),
            Self::Refused {
                module,
                sentence,
                reason,
            } => write!(
                formatter,
                "sentence {sentence} of module {module:?} is refused: {reason}"
            ),
            Self::Unfaithful { message } => write!(formatter, "form rewrite: {message}"),
        }
    }
}

impl std::error::Error for FormRewriteError {}

/// `text`, a KORE definition, with each side `φ` of each rewrite of each axiom written
/// `\and{S}(\top{S}(), φ)`, `S` the rewrite's sort, and every other byte unchanged.
///
/// The rewrites of an axiom are those on its spine: the axiom's pattern itself, the right operand
/// of an `\implies` on the spine, and each operand of an `\and` on the spine. A `\rewrites` with a
/// requires clause written in its left side, `\rewrites{S}(\and{S}(L, R), ψ)`, is one rewrite whose
/// left side is that whole conjunction, and it is wrapped as a whole. A side already
/// `\and{S}(\top{S}(), φ)` (two operands, the first `\top` at the rewrite's sort) is left as is and
/// reported [`SideOutcome::AlreadyWrapped`]. Claims, and axioms with no rewrite, are not touched.
///
/// # Errors
///
/// A text that does not parse; an axiom with a `\rewrites` off its spine (inside a rewrite's side,
/// the left operand of an `\implies`, or under any other connective, application or binder), which
/// is refused for the whole text, naming the axiom, since which patterns are rule sides is not
/// determined there; and [`FormRewriteError::Unfaithful`].
pub fn wrap_rewrite_sides(text: &str) -> Result<Rewritten<RewriteWrap>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let tokens = lex(text).map_err(|error| FormRewriteError::Unfaithful {
        message: format!("the text parses but does not lex: {error}"),
    })?;
    let mut expected = definition.clone();
    let mut insertions = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let rewrites = spine_rewrites(pattern).map_err(|reason| FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason,
            })?;
            if rewrites.is_empty() {
                continue;
            }
            // The token walk below follows the parsed pattern; where it fails, the sides' bytes
            // are not determined, and the axiom is refused by name rather than guessed at.
            let located = |error: FormRewriteError| match error {
                FormRewriteError::Unfaithful { message } => FormRewriteError::Refused {
                    module: module.name.clone(),
                    sentence: index,
                    reason: format!("its rewrites' sides are not found in the text: {message}"),
                },
                other => other,
            };
            let span = spans
                .get(module_position, index)
                .ok_or_else(|| located(unfaithful("no span for a parsed sentence")))?;
            let first = tokens.partition_point(|token| token.offset < span.start);
            let start = axiom_pattern_start(&tokens, first).map_err(located)?;
            let Sentence::Axiom {
                pattern: expected_pattern,
                ..
            } = &mut expected.modules[module_position].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            for (rewrite, path) in rewrites.iter().enumerate() {
                let (sort, sides) =
                    rewrite_sides(pattern, path, &tokens, start).map_err(located)?;
                let target = node_mut(expected_pattern, path)?;
                let Pattern::Rewrites { left, right, .. } = target else {
                    return Err(unfaithful("the path does not end at a rewrite"));
                };
                let mut outcome = [SideOutcome::AlreadyWrapped; 2];
                for (slot, (side, range)) in [left, right].into_iter().zip(sides).enumerate() {
                    if is_wrapped(side, &sort) {
                        continue;
                    }
                    outcome[slot] = SideOutcome::Wrapped;
                    insertions.push((range.start, format!("\\and{{{sort}}}(\\top{{{sort}}}(), ")));
                    insertions.push((range.end, ")".to_owned()));
                    let inner = std::mem::replace(&mut **side, Pattern::Top { sort: sort.clone() });
                    **side = and_top(&sort, inner);
                }
                applied.push(RewriteWrap {
                    module: module.name.clone(),
                    sentence: index,
                    rewrite,
                    sort: sort.to_string(),
                    left: outcome[0],
                    right: outcome[1],
                });
            }
        }
    }
    let text = write_checked(text, insertions, &expected)?;
    Ok(Rewritten { text, applied })
}

/// `text`, a KORE definition, with `hasDomainValues{}()` added at the end of the attribute list
/// of each sort declaration that carries a `hook` attribute and no `hasDomainValues` one, and
/// every other byte unchanged. Whether a sort carries a hook is read from its attributes, not from
/// the `hooked-sort` keyword. A sort with no `hook` attribute is never given the attribute.
///
/// # Errors
///
/// A text that does not parse, and [`FormRewriteError::Unfaithful`].
pub fn add_has_domain_values(text: &str) -> Result<Rewritten<DomainValuesAdded>, FormRewriteError> {
    let (definition, spans) =
        parse_definition_with_attribute_spans(text).map_err(FormRewriteError::Parse)?;
    let mut expected = definition.clone();
    let mut insertions = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::SortDeclaration {
                name, attributes, ..
            } = sentence
            else {
                continue;
            };
            if attribute(attributes, "hook").is_none()
                || attribute(attributes, "hasDomainValues").is_some()
            {
                continue;
            }
            let list = spans
                .modules
                .get(module_position)
                .and_then(|module| module.sentences.get(index))
                .ok_or_else(|| unfaithful("no attribute span for a parsed sentence"))?;
            if list.is_empty() || !text[list.clone()].ends_with(']') {
                return Err(unfaithful("an attribute span does not end with ']'"));
            }
            // The list holds the `hook` attribute, so the new one follows a comma.
            insertions.push((list.end - 1, format!(", {HAS_DOMAIN_VALUES}{{}}()")));
            let Sentence::SortDeclaration {
                attributes: expected_attributes,
                ..
            } = &mut expected.modules[module_position].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            expected_attributes.0.push(Pattern::Application {
                symbol: Symbol {
                    name: HAS_DOMAIN_VALUES.to_owned(),
                    sort_parameters: Vec::new(),
                },
                arguments: Vec::new(),
            });
            applied.push(DomainValuesAdded {
                module: module.name.clone(),
                sentence: index,
                sort: name.clone(),
            });
        }
    }
    let text = write_checked(text, insertions, &expected)?;
    Ok(Rewritten { text, applied })
}

/// `text`, a KORE definition of exactly one module, with `sentences` written at the start of that
/// module, in the order given, each on a line of its own right after the module's name, and every
/// other byte unchanged. Each sentence is written as the crate's printer writes it on one line.
///
/// The sentences are refused where the text already declares, in a sort, symbol or alias
/// declaration, a name of `reserved`: the reason names each such name with the module and the
/// sentence that declares it. A caller passes at least the names `sentences` declare, so that no
/// name is declared twice.
///
/// Every sentence written earlier in the module moves `sentences.len()` places later; positions
/// of the module's sentences are to be taken from the text written.
///
/// # Errors
///
/// A text that does not parse; [`FormRewriteError::RefusedText`] for a text with no module or more
/// than one, or one declaring a name of `reserved`; and [`FormRewriteError::Unfaithful`].
pub fn prepend_sentences(
    text: &str,
    sentences: &[Sentence],
    reserved: &[&str],
) -> Result<Rewritten<SentenceAdded>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let [module] = definition.modules.as_slice() else {
        return Err(FormRewriteError::RefusedText {
            reason: format!(
                "it has {} modules, not one, so which module the sentences belong to is not \
                 determined",
                definition.modules.len()
            ),
        });
    };
    let clashes: Vec<String> = module
        .sentences
        .iter()
        .enumerate()
        .filter_map(|(index, sentence)| {
            let name = match sentence {
                Sentence::SortDeclaration { name, .. } => name,
                Sentence::SymbolDeclaration { symbol, .. } => &symbol.name,
                Sentence::AliasDeclaration { alias, .. } => &alias.name,
                _ => return None,
            };
            reserved
                .contains(&name.as_str())
                .then(|| format!("{name} (sentence {index} of module {:?})", module.name))
        })
        .collect();
    if !clashes.is_empty() {
        return Err(FormRewriteError::RefusedText {
            reason: format!("it already declares {}", clashes.join(", ")),
        });
    }
    // Before the module's first sentence, each new one followed by a line break and the first
    // sentence's own indentation; in an empty module, after its name, each on a new line.
    let insertion = if let Some(first) = spans.get(0, 0) {
        let line_start = text[..first.start]
            .rfind('\n')
            .map_or(0, |offset| offset + 1);
        let indentation = &text[line_start..first.start];
        let indentation = if indentation.trim().is_empty() {
            indentation
        } else {
            "  "
        };
        let written: String = sentences
            .iter()
            .map(|sentence| format!("{sentence}\n{indentation}"))
            .collect();
        (first.start, written)
    } else {
        let tokens = lex(text).map_err(|error| FormRewriteError::Unfaithful {
            message: format!("the text parses but does not lex: {error}"),
        })?;
        let keyword = tokens
            .iter()
            .position(|token| token.kind == TokenKind::Module)
            .ok_or_else(|| unfaithful("no 'module' token in a text with a module"))?;
        let name = tokens
            .get(keyword + 1)
            .filter(|token| token.kind == TokenKind::Id && token.text == module.name)
            .ok_or_else(|| unfaithful("the 'module' token is not followed by its name"))?;
        let written: String = sentences
            .iter()
            .map(|sentence| format!("\n  {sentence}"))
            .collect();
        (name.offset + name.text.len(), written)
    };
    let mut expected = definition.clone();
    expected.modules[0]
        .sentences
        .splice(0..0, sentences.iter().cloned());
    let applied = sentences
        .iter()
        .enumerate()
        .map(|(index, sentence)| {
            let (kind, name) = match sentence {
                Sentence::Import { module, .. } => ("import", Some(module.clone())),
                Sentence::SortDeclaration { name, .. } => ("sort", Some(name.clone())),
                Sentence::SymbolDeclaration { symbol, .. } => ("symbol", Some(symbol.name.clone())),
                Sentence::AliasDeclaration { alias, .. } => ("alias", Some(alias.name.clone())),
                Sentence::Axiom { .. } => ("axiom", None),
                Sentence::Claim { .. } => ("claim", None),
            };
            SentenceAdded {
                module: module.name.clone(),
                sentence: index,
                kind,
                name,
            }
        })
        .collect();
    let text = write_checked(text, vec![insertion], &expected)?;
    Ok(Rewritten { text, applied })
}

/// The name of the hypothesis [`mark_free_constructors`] takes: every symbol the text marks
/// neither `function{}()` nor `constructor{}()`, and that no mark of its own shows to be evaluated,
/// is a free constructor. A free constructor is a constructor (`constructor{}()`), each of its
/// applications denotes exactly one element (`functional{}()`), and distinct argument tuples give
/// distinct elements (`injective{}()`): the three marks state this one hypothesis.
pub const FREE_CONSTRUCTOR_HYPOTHESIS: &str = "every-non-function-symbol-is-a-free-constructor";

/// One symbol declaration [`mark_free_constructors`] marked a free constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstructorMarked {
    /// The module holding the declaration.
    pub module: String,
    /// The declaration's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The symbol's name.
    pub symbol: String,
    /// The attributes added, in the order written: those of `constructor`, `functional` and
    /// `injective` the declaration lacked, always `constructor` first. Each follows from the
    /// hypothesis alone (see [`FREE_CONSTRUCTOR_HYPOTHESIS`]).
    pub marks: Vec<&'static str>,
    /// The hypothesis the marks take: always [`FREE_CONSTRUCTOR_HYPOTHESIS`].
    pub hypothesis: &'static str,
}

/// One symbol declaration [`mark_free_constructors`] found unmarked and left as it is, because a
/// mark of its own shows its applications are evaluated, so it is no free constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolLeft {
    /// The module holding the declaration.
    pub module: String,
    /// The declaration's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The symbol's name.
    pub symbol: String,
    /// What shows it: `hooked-symbol` (the keyword), or the attribute's name (`hook`,
    /// `sortInjection`, `anywhere`, `assoc`, `comm`, `idem`, `unit`, `macro`, `macro-rec`,
    /// `alias`, `alias-rec`).
    pub mark: String,
}

/// What [`mark_free_constructors`] wrote and reached.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HypothesisRewritten {
    /// The definition's text after the rewrite; the input's own bytes where nothing changed.
    pub text: String,
    /// [`FREE_CONSTRUCTOR_HYPOTHESIS`] exactly when `applied` is not empty: an answer on `text`
    /// holds under this hypothesis, and `None` means `text` is the input and takes none.
    pub hypothesis: Option<&'static str>,
    /// Each declaration marked a free constructor, in module and sentence order.
    pub applied: Vec<ConstructorMarked>,
    /// Each declaration marked neither function nor constructor and left so, in module and
    /// sentence order. A backend that runs only marked symbols may still refuse the text there.
    pub left: Vec<SymbolLeft>,
}

/// The attributes of a symbol declaration that show its applications are evaluated rather than
/// free: `hook` (the hook gives the symbol's interpretation), `sortInjection` (an injection's
/// composition law equates applications at different sorts), `anywhere` (the text's rules rewrite
/// its applications wherever they occur), `assoc`, `comm`, `idem` and `unit` (each a law equating
/// distinct applications), and `macro`, `macro-rec`, `alias` and `alias-rec` (applications stand
/// for their expansion).
const EVALUATED_MARKS: [&str; 11] = [
    "hook",
    "sortInjection",
    "anywhere",
    "assoc",
    "comm",
    "idem",
    "unit",
    "macro",
    "macro-rec",
    "alias",
    "alias-rec",
];

/// The attributes of a symbol declaration a free constructor is consistent with: `total` and
/// `functional` (each application denotes one element, as a constructor's does), `injective`
/// (which freeness implies), and attributes that say how the symbol is written or where it came
/// from and state nothing of its interpretation.
const CONSTRUCTOR_CONSISTENT_MARKS: [&str; 17] = [
    "total",
    "functional",
    "injective",
    "klabel",
    "symbol'Kywd'",
    "format",
    "color",
    "colors",
    "terminals",
    "priorities",
    "left",
    "right",
    "latex",
    "Source",
    "Location",
    "org'Stop'kframework'Stop'attributes'Stop'Source",
    "org'Stop'kframework'Stop'attributes'Stop'Location",
];

/// `text`, a KORE definition, with `constructor{}()`, `functional{}()` and `injective{}()`, those
/// of them it lacks and in that order, added at the end of the attribute list of each symbol
/// declaration that carries neither `function{}()` nor `constructor{}()` and that no mark of its
/// own shows to be evaluated, and every other byte unchanged. This takes the hypothesis
/// [`FREE_CONSTRUCTOR_HYPOTHESIS`]; it does not keep the text's meaning (module documentation).
/// The three marks state that one hypothesis: a free constructor's application denotes exactly
/// one element, and distinct argument tuples give distinct elements. A declaration already marked
/// `constructor{}()` or `function{}()` is not touched, so a second call changes nothing.
///
/// A declaration marked neither way is classified by its own keyword and attributes alone:
///
/// - the `hooked-symbol` keyword, or an attribute of [`EVALUATED_MARKS`]: left as it is and
///   reported in `left`, since its applications are evaluated and it is no free constructor;
/// - otherwise, where every attribute is one a free constructor is consistent with (`total`,
///   `functional`, `injective`, and attributes about how the symbol is written): marked.
///
/// # Errors
///
/// A text that does not parse; [`FormRewriteError::Refused`], for the whole text, naming the
/// declaration, where an unmarked declaration carries an attribute this classification does not
/// know (whether it makes the symbol evaluated is not determined), or where a symbol it would mark
/// is an operand's head of an `\equals` on the spine of an axiom (the axiom's pattern, the right
/// operand of an `\implies` on it, an operand of an `\and` on it), which the reason names: there
/// the text equates the symbol's applications with other patterns, so it treats the symbol as
/// evaluated, and marking it free would contradict the text. An equation whose other operand is
/// headed by a symbol marked `function`, or left for a mark of evaluation, is about that symbol's
/// value and is not refused. And [`FormRewriteError::Unfaithful`].
pub fn mark_free_constructors(text: &str) -> Result<HypothesisRewritten, FormRewriteError> {
    let (definition, spans) =
        parse_definition_with_attribute_spans(text).map_err(FormRewriteError::Parse)?;
    let mut expected = definition.clone();
    let mut insertions = Vec::new();
    let mut applied = Vec::new();
    let mut left = Vec::new();
    // The symbols marked `function`, and those left for a mark of evaluation.
    let mut evaluated_symbols: Vec<&str> = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::SymbolDeclaration {
                hooked,
                symbol,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if attribute(attributes, FUNCTION).is_some() {
                evaluated_symbols.push(symbol.name.as_str());
                continue;
            }
            if attribute(attributes, CONSTRUCTOR).is_some() {
                continue;
            }
            let evaluated = if *hooked {
                Some("hooked-symbol".to_owned())
            } else {
                attribute_names(attributes)
                    .find(|name| EVALUATED_MARKS.contains(name))
                    .map(str::to_owned)
            };
            if let Some(mark) = evaluated {
                evaluated_symbols.push(symbol.name.as_str());
                left.push(SymbolLeft {
                    module: module.name.clone(),
                    sentence: index,
                    symbol: symbol.name.clone(),
                    mark,
                });
                continue;
            }
            let unknown: Vec<String> = attributes
                .0
                .iter()
                .filter(|pattern| match pattern {
                    Pattern::Application { symbol, .. } => {
                        !CONSTRUCTOR_CONSISTENT_MARKS.contains(&symbol.name.as_str())
                    }
                    _ => true,
                })
                .map(ToString::to_string)
                .collect();
            if !unknown.is_empty() {
                return Err(FormRewriteError::Refused {
                    module: module.name.clone(),
                    sentence: index,
                    reason: format!(
                        "symbol {} is marked neither function nor constructor and carries {}, \
                         which this classification does not know, so whether it is evaluated or \
                         a free constructor is not determined",
                        symbol.name,
                        unknown.join(", ")
                    ),
                });
            }
            let list = spans
                .modules
                .get(module_position)
                .and_then(|module| module.sentences.get(index))
                .ok_or_else(|| unfaithful("no attribute span for a parsed sentence"))?;
            if list.is_empty() || !text[list.clone()].ends_with(']') {
                return Err(unfaithful("an attribute span does not end with ']'"));
            }
            let marks: Vec<&'static str> = FREE_CONSTRUCTOR_MARKS
                .into_iter()
                .filter(|mark| attribute(attributes, mark).is_none())
                .collect();
            let written: Vec<String> = marks.iter().map(|mark| format!("{mark}{{}}()")).collect();
            let separator = if attributes.0.is_empty() { "" } else { ", " };
            insertions.push((list.end - 1, format!("{separator}{}", written.join(", "))));
            let Sentence::SymbolDeclaration {
                attributes: expected_attributes,
                ..
            } = &mut expected.modules[module_position].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            expected_attributes
                .0
                .extend(marks.iter().map(|mark| Pattern::Application {
                    symbol: Symbol {
                        name: (*mark).to_owned(),
                        sort_parameters: Vec::new(),
                    },
                    arguments: Vec::new(),
                }));
            applied.push(ConstructorMarked {
                module: module.name.clone(),
                sentence: index,
                symbol: symbol.name.clone(),
                marks,
                hypothesis: FREE_CONSTRUCTOR_HYPOTHESIS,
            });
        }
    }
    refuse_equated(&definition, &applied, &evaluated_symbols)?;
    let text = write_checked(text, insertions, &expected)?;
    let hypothesis = (!applied.is_empty()).then_some(FREE_CONSTRUCTOR_HYPOTHESIS);
    Ok(HypothesisRewritten {
        text,
        hypothesis,
        applied,
        left,
    })
}

const FUNCTION: &str = "function";
const CONSTRUCTOR: &str = "constructor";

/// The attributes stating that a symbol is a free constructor, in the order
/// [`mark_free_constructors`] writes those a declaration lacks: a constructor, whose application
/// denotes exactly one element, and whose distinct argument tuples give distinct elements.
const FREE_CONSTRUCTOR_MARKS: [&str; 3] = [CONSTRUCTOR, "functional", "injective"];

/// The names of the attributes of `attributes` written as applications.
fn attribute_names(attributes: &Attributes) -> impl Iterator<Item = &str> {
    attributes.0.iter().filter_map(|pattern| match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        _ => None,
    })
}

/// Refuses the text where a symbol of `marked` heads an operand of an `\equals` on the spine of
/// one of its axioms, naming the axiom and the declaration. An equation one operand of which is
/// headed by a symbol of `evaluated` (marked `function`, or left for a mark of evaluation) is
/// about that symbol's value, which a constructor application may be, and is not refused.
fn refuse_equated(
    definition: &Definition,
    marked: &[ConstructorMarked],
    evaluated: &[&str],
) -> Result<(), FormRewriteError> {
    if marked.is_empty() {
        return Ok(());
    }
    for module in &definition.modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let mut work: Vec<&Pattern> = vec![pattern];
            while let Some(node) = work.pop() {
                match node {
                    Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
                    Pattern::Implies { right, .. } => work.push(&**right),
                    Pattern::Equals { left, right, .. } => {
                        let headed_by_evaluated = |operand: &Pattern| {
                            matches!(operand, Pattern::Application { symbol, .. }
                                if evaluated.contains(&symbol.name.as_str()))
                        };
                        if headed_by_evaluated(left) || headed_by_evaluated(right) {
                            continue;
                        }
                        for operand in [left, right] {
                            let Pattern::Application { symbol, .. } = &**operand else {
                                continue;
                            };
                            if let Some(declared) =
                                marked.iter().find(|mark| mark.symbol == symbol.name)
                            {
                                return Err(FormRewriteError::Refused {
                                    module: module.name.clone(),
                                    sentence: index,
                                    reason: format!(
                                        "it equates applications of {} (declared at sentence {} \
                                         of module {:?}, marked neither function nor \
                                         constructor) with another pattern, so the text treats \
                                         the symbol as evaluated, and marking it a free \
                                         constructor would contradict the text",
                                        symbol.name, declared.sentence, declared.module
                                    ),
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

const HAS_DOMAIN_VALUES: &str = "hasDomainValues";

fn unfaithful(message: &str) -> FormRewriteError {
    FormRewriteError::Unfaithful {
        message: message.to_owned(),
    }
}

/// `\and{sort}(\top{sort}(), inner)`.
fn and_top(sort: &Sort, inner: Pattern) -> Pattern {
    Pattern::And {
        sort: sort.clone(),
        arguments: vec![Pattern::Top { sort: sort.clone() }, inner],
    }
}

/// Whether `side` is `\and{sort}(\top{sort}(), φ)`, with exactly two operands.
fn is_wrapped(side: &Pattern, sort: &Sort) -> bool {
    match side {
        Pattern::And {
            sort: and_sort,
            arguments,
        } => {
            and_sort == sort
                && arguments.len() == 2
                && matches!(&arguments[0], Pattern::Top { sort: top_sort } if top_sort == sort)
        }
        _ => false,
    }
}

/// The rewrites on the spine of an axiom's pattern, each as the path of operand positions from
/// the pattern to it, in written order; or why the axiom is refused: a `\rewrites` off the spine.
fn spine_rewrites(pattern: &Pattern) -> Result<Vec<Vec<usize>>, String> {
    let mut found = Vec::new();
    // Each entry: a node, its path when it is on the spine (`None` off it).
    let mut work: Vec<(&Pattern, Option<Vec<usize>>)> = vec![(pattern, Some(Vec::new()))];
    while let Some((node, path)) = work.pop() {
        let mut push_children = |on_spine: &dyn Fn(usize) -> bool, path: Option<&Vec<usize>>| {
            let nodes = children(node);
            // Reversed, so the stack visits operands in written order.
            for (position, child) in nodes.into_iter().enumerate().rev() {
                let child_path = match path {
                    Some(path) if on_spine(position) => {
                        let mut child_path = path.clone();
                        child_path.push(position);
                        Some(child_path)
                    }
                    _ => None,
                };
                work.push((child, child_path));
            }
        };
        match (node, path) {
            (Pattern::Rewrites { .. }, Some(path)) => {
                push_children(&|_| false, None);
                found.push(path);
            }
            (Pattern::Rewrites { .. }, None) => {
                return Err(
                    "it holds a \\rewrites that is not the axiom's pattern, the right operand \
                     of an \\implies, or an operand of an \\and on that spine (here inside a \
                     rewrite's side, an \\implies' left operand, or under another connective, \
                     application or binder), so which patterns are a rule's sides is not \
                     determined"
                        .to_owned(),
                );
            }
            (Pattern::Implies { .. }, Some(path)) => {
                push_children(&|position| position == 1, Some(&path));
            }
            (Pattern::And { .. }, Some(path)) => push_children(&|_| true, Some(&path)),
            (_, _) => push_children(&|_| false, None),
        }
    }
    Ok(found)
}

/// The node of `pattern` at `path`, a path [`spine_rewrites`] gave.
fn node_mut<'a>(
    pattern: &'a mut Pattern,
    path: &[usize],
) -> Result<&'a mut Pattern, FormRewriteError> {
    let mut node = pattern;
    for &position in path {
        node = match node {
            Pattern::And { arguments, .. } => arguments
                .get_mut(position)
                .ok_or_else(|| unfaithful("an \\and has fewer operands than the path"))?,
            Pattern::Implies { right, .. } if position == 1 => right,
            _ => return Err(unfaithful("the path leaves the spine")),
        };
    }
    Ok(node)
}

/// The sort of the rewrite at `path` in `pattern`, and the byte ranges of its two sides in the
/// text, found by walking the tokens from `start`, the axiom pattern's first token, beside the
/// parsed pattern.
fn rewrite_sides(
    pattern: &Pattern,
    path: &[usize],
    tokens: &[Token<'_>],
    start: usize,
) -> Result<(Sort, [Range<usize>; 2]), FormRewriteError> {
    let mut node = pattern;
    let mut head = start;
    for &position in path {
        let (kind, child) = match node {
            Pattern::And { arguments, .. } => (TokenKind::MlAnd, arguments.get(position)),
            Pattern::Implies { right, .. } if position == 1 => {
                (TokenKind::MlImplies, Some(&**right))
            }
            _ => (TokenKind::MlAnd, None),
        };
        let child = child.ok_or_else(|| unfaithful("the path leaves the spine"))?;
        let operands = operand_tokens(tokens, head, kind, children(node).len())?;
        head = operands[position].0;
        node = child;
    }
    let Pattern::Rewrites { sort, .. } = node else {
        return Err(unfaithful("the path does not end at a rewrite"));
    };
    let operands = operand_tokens(tokens, head, TokenKind::MlRewrites, 2)?;
    let range = |(first, last): (usize, usize)| {
        tokens[first].offset..tokens[last].offset + tokens[last].text.len()
    };
    Ok((sort.clone(), [range(operands[0]), range(operands[1])]))
}

/// The index of the first token of the pattern of the axiom whose `axiom` keyword is token
/// `first`: the token after the `}` closing its sort parameters.
fn axiom_pattern_start(tokens: &[Token<'_>], first: usize) -> Result<usize, FormRewriteError> {
    if tokens.get(first).map(|token| token.kind) != Some(TokenKind::Axiom)
        || tokens.get(first + 1).map(|token| token.kind) != Some(TokenKind::LBrace)
    {
        return Err(unfaithful("an axiom's span does not start with 'axiom {'"));
    }
    let close = tokens[first + 1..]
        .iter()
        .position(|token| token.kind == TokenKind::RBrace)
        .ok_or_else(|| unfaithful("an axiom's sort parameters are not closed"))?;
    Ok(first + 1 + close + 1)
}

/// The first and last token of each operand of the connective whose head token, of `kind`, is
/// token `head`: `head {…} ( operand , … )`. There must be `arity` operands.
fn operand_tokens(
    tokens: &[Token<'_>],
    head: usize,
    kind: TokenKind,
    arity: usize,
) -> Result<Vec<(usize, usize)>, FormRewriteError> {
    let kind_at = |index: usize| tokens.get(index).map(|token| token.kind);
    if kind_at(head) != Some(kind) || kind_at(head + 1) != Some(TokenKind::LBrace) {
        return Err(unfaithful(
            "a connective's tokens do not match the parsed pattern",
        ));
    }
    let mut cursor = after_group(tokens, head + 1)?;
    if kind_at(cursor) != Some(TokenKind::LParen) {
        return Err(unfaithful(
            "a connective's operands do not follow its sorts",
        ));
    }
    cursor += 1;
    let mut operands = Vec::new();
    if kind_at(cursor) == Some(TokenKind::RParen) {
        cursor = usize::MAX;
    }
    while cursor != usize::MAX {
        let first = cursor;
        let mut depth = 0usize;
        loop {
            let kind =
                kind_at(cursor).ok_or_else(|| unfaithful("an operand list is not closed"))?;
            match kind {
                TokenKind::Comma | TokenKind::RParen if depth == 0 => break,
                TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
                TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                    depth = depth
                        .checked_sub(1)
                        .ok_or_else(|| unfaithful("unbalanced brackets in an operand"))?;
                }
                _ => {}
            }
            cursor += 1;
        }
        if cursor == first {
            return Err(unfaithful("an empty operand"));
        }
        operands.push((first, cursor - 1));
        cursor = if kind_at(cursor) == Some(TokenKind::Comma) {
            cursor + 1
        } else {
            usize::MAX
        };
    }
    if operands.len() != arity {
        return Err(unfaithful(
            "a connective's operand count does not match the parsed pattern",
        ));
    }
    Ok(operands)
}

/// The index after the bracket that closes the one opened at token `open`.
fn after_group(tokens: &[Token<'_>], open: usize) -> Result<usize, FormRewriteError> {
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate().skip(open) {
        match token.kind {
            TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
            TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                depth -= 1;
                if depth == 0 {
                    return Ok(index + 1);
                }
            }
            _ => {}
        }
    }
    Err(unfaithful("a bracket is not closed"))
}

/// `text` with each insertion's string written before the byte at its offset (insertions at one
/// offset in the order given), checked to parse as `expected`.
fn write_checked(
    text: &str,
    mut insertions: Vec<(usize, String)>,
    expected: &Definition,
) -> Result<String, FormRewriteError> {
    if insertions.is_empty() {
        return Ok(text.to_owned());
    }
    insertions.sort_by_key(|(offset, _)| *offset);
    let extra: usize = insertions.iter().map(|(_, inserted)| inserted.len()).sum();
    let mut output = String::with_capacity(text.len() + extra);
    let mut cursor = 0;
    for (offset, inserted) in &insertions {
        output.push_str(&text[cursor..*offset]);
        output.push_str(inserted);
        cursor = *offset;
    }
    output.push_str(&text[cursor..]);
    let reread = parse_definition(&output).map_err(|error| FormRewriteError::Unfaithful {
        message: format!("the text written does not parse: {error}"),
    })?;
    if &reread != expected {
        return Err(unfaithful(
            "the text written reads back as another definition",
        ));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(body: &str) -> String {
        format!("[]\nmodule M\n{body}\nendmodule []\n")
    }

    const SORTS: &str = "  sort S{} []\n  symbol a{}() : S{} []\n  symbol b{}() : S{} []\n";

    fn wrapped(text: &str) -> Rewritten<RewriteWrap> {
        wrap_rewrite_sides(text).unwrap_or_else(|error| panic!("{error}"))
    }

    fn outcomes(result: &Rewritten<RewriteWrap>) -> Vec<(usize, usize, SideOutcome, SideOutcome)> {
        result
            .applied
            .iter()
            .map(|wrap| (wrap.sentence, wrap.rewrite, wrap.left, wrap.right))
            .collect()
    }

    #[test]
    fn a_rule_without_requires_gets_both_sides_wrapped_and_nothing_else_changes() {
        let text = module(&format!(
            "{SORTS}  // the rule\n  axiom {{}} \\rewrites{{S{{}}}}(a{{}}(),  b{{}}()) [priority{{}}(\"50\")]\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{SORTS}  // the rule\n  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\top{{S{{}}}}(), a{{}}()),  \\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}())) [priority{{}}(\"50\")]\n"
            ))
        );
        assert_eq!(
            outcomes(&result),
            [(3, 0, SideOutcome::Wrapped, SideOutcome::Wrapped)]
        );
        assert_eq!(result.applied[0].module, "M");
        assert_eq!(result.applied[0].sort, "S{}");
    }

    #[test]
    fn a_requires_clause_in_the_left_side_is_part_of_the_side() {
        let text = module(&format!(
            "{SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(a{{}}(), \\equals{{S{{}}, S{{}}}}(a{{}}(), a{{}}())), b{{}}()) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\top{{S{{}}}}(), \\and{{S{{}}}}(a{{}}(), \\equals{{S{{}}, S{{}}}}(a{{}}(), a{{}}()))), \\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}())) []\n"
            ))
        );
        assert_eq!(
            outcomes(&result),
            [(3, 0, SideOutcome::Wrapped, SideOutcome::Wrapped)]
        );
    }

    #[test]
    fn an_already_wrapped_side_is_not_wrapped_twice_and_a_second_run_changes_nothing() {
        let text = module(&format!(
            "{SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\top{{S{{}}}}(), a{{}}()), b{{}}()) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            outcomes(&result),
            [(3, 0, SideOutcome::AlreadyWrapped, SideOutcome::Wrapped)]
        );
        let again = wrapped(&result.text);
        assert_eq!(again.text, result.text);
        assert_eq!(
            outcomes(&again),
            [(
                3,
                0,
                SideOutcome::AlreadyWrapped,
                SideOutcome::AlreadyWrapped
            )]
        );
    }

    #[test]
    fn a_top_at_another_sort_or_a_third_operand_is_not_the_wrapped_form() {
        let text = module(&format!(
            "{SORTS}  sort T{{}} []\n  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\top{{T{{}}}}(), a{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}(), a{{}}())) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            outcomes(&result),
            [(4, 0, SideOutcome::Wrapped, SideOutcome::Wrapped)]
        );
    }

    #[test]
    fn claims_and_axioms_with_no_rewrite_are_left_alone() {
        let text = module(&format!(
            "{SORTS}  axiom {{R}} \\equals{{S{{}}, R}}(a{{}}(), b{{}}()) []\n  claim {{}} \\implies{{S{{}}}}(a{{}}(), b{{}}()) []\n  claim {{}} \\rewrites{{S{{}}}}(a{{}}(), b{{}}()) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(result.text, text);
        assert!(result.applied.is_empty());
    }

    #[test]
    fn rewrites_under_implies_and_and_on_the_spine_are_wrapped_in_written_order() {
        let text = module(&format!(
            "{SORTS}  axiom {{}} \\implies{{S{{}}}}(\\top{{S{{}}}}(), \\and{{S{{}}}}(\\rewrites{{S{{}}}}(a{{}}(), b{{}}()), \\rewrites{{S{{}}}}(b{{}}(), a{{}}()))) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            outcomes(&result),
            [
                (3, 0, SideOutcome::Wrapped, SideOutcome::Wrapped),
                (3, 1, SideOutcome::Wrapped, SideOutcome::Wrapped),
            ]
        );
        let reread = parse_definition(&result.text).unwrap();
        let Sentence::Axiom { pattern, .. } = &reread.modules[0].sentences[3] else {
            panic!("not an axiom");
        };
        let Pattern::Implies { right, .. } = &**pattern else {
            panic!("not an implication");
        };
        let Pattern::And { arguments, .. } = &**right else {
            panic!("not a conjunction");
        };
        let sort = Sort::Application {
            name: "S".to_owned(),
            arguments: Vec::new(),
        };
        for rewrite in arguments {
            let Pattern::Rewrites { left, right, .. } = rewrite else {
                panic!("not a rewrite");
            };
            assert!(is_wrapped(left, &sort) && is_wrapped(right, &sort));
        }
    }

    #[test]
    fn a_rewrite_off_the_spine_is_refused_naming_the_axiom() {
        let text = module(&format!(
            "{SORTS}  axiom {{}} \\rewrites{{S{{}}}}(a{{}}(), b{{}}()) []\n  axiom {{}} \\not{{S{{}}}}(\\rewrites{{S{{}}}}(a{{}}(), b{{}}())) []\n"
        ));
        match wrap_rewrite_sides(&text) {
            Err(FormRewriteError::Refused {
                module, sentence, ..
            }) => assert_eq!((module.as_str(), sentence), ("M", 4)),
            other => panic!("expected a refusal, got {other:?}"),
        }
        let in_requires = module(&format!(
            "{SORTS}  axiom {{}} \\implies{{S{{}}}}(\\rewrites{{S{{}}}}(a{{}}(), b{{}}()), \\rewrites{{S{{}}}}(a{{}}(), b{{}}())) []\n"
        ));
        assert!(matches!(
            wrap_rewrite_sides(&in_requires),
            Err(FormRewriteError::Refused { sentence: 3, .. })
        ));
    }

    #[test]
    fn a_text_that_does_not_parse_is_refused() {
        assert!(matches!(
            wrap_rewrite_sides("module M"),
            Err(FormRewriteError::Parse(_))
        ));
        assert!(matches!(
            add_has_domain_values("module M"),
            Err(FormRewriteError::Parse(_))
        ));
    }

    #[test]
    fn hooked_sorts_get_the_attribute_once_and_hookless_sorts_never() {
        let text = module(
            "  hooked-sort SortInt{} [hook{}(\"INT.Int\")]\n  sort SortBool{} [hook{}(\"BOOL.Bool\"), hasDomainValues{}()]\n  sort SortMap{} [hook{}(\"MAP.Map\") /* kept */ ]\n  sort SortId{} [hasDomainValues{}()]\n  sort SortK{} []\n  hooked-sort SortBare{} []\n",
        );
        let result = add_has_domain_values(&text).unwrap();
        assert_eq!(
            result.text,
            module(
                "  hooked-sort SortInt{} [hook{}(\"INT.Int\"), hasDomainValues{}()]\n  sort SortBool{} [hook{}(\"BOOL.Bool\"), hasDomainValues{}()]\n  sort SortMap{} [hook{}(\"MAP.Map\") /* kept */ , hasDomainValues{}()]\n  sort SortId{} [hasDomainValues{}()]\n  sort SortK{} []\n  hooked-sort SortBare{} []\n",
            )
        );
        let added: Vec<(usize, &str)> = result
            .applied
            .iter()
            .map(|added| (added.sentence, added.sort.as_str()))
            .collect();
        assert_eq!(added, [(0, "SortInt"), (2, "SortMap")]);
        let again = add_has_domain_values(&result.text).unwrap();
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty());
    }

    #[test]
    fn prepended_sentences_open_the_module_and_every_other_byte_is_kept() {
        let text = "[]\nmodule M // the case\n  sort S{} []\nendmodule []\n";
        let added = [
            super::super::parser::parse_sentence("sort T{} []").unwrap(),
            super::super::parser::parse_sentence("axiom {R} \\top{R}() []").unwrap(),
        ];
        let result = prepend_sentences(text, &added, &["T"]).unwrap();
        assert_eq!(
            result.text,
            "[]\nmodule M // the case\n  sort T{} []\n  axiom{R} \\top{R}() []\n  sort S{} []\nendmodule []\n"
        );
        let empty = prepend_sentences("[]\nmodule M\nendmodule []\n", &added, &[]).unwrap();
        assert_eq!(
            empty.text,
            "[]\nmodule M\n  sort T{} []\n  axiom{R} \\top{R}() []\nendmodule []\n"
        );
        let applied: Vec<(usize, &str, Option<&str>)> = result
            .applied
            .iter()
            .map(|added| (added.sentence, added.kind, added.name.as_deref()))
            .collect();
        assert_eq!(applied, [(0, "sort", Some("T")), (1, "axiom", None)]);
        assert_eq!(result.applied[0].module, "M");
    }

    #[test]
    fn prepending_is_refused_at_a_reserved_name_and_off_one_module() {
        let added = [super::super::parser::parse_sentence("sort T{} []").unwrap()];
        let clash = module(
            "  sort S{} []\n  symbol T{}() : S{} []\n  alias U{}() : S{} where U{}() := T{}() []\n",
        );
        match prepend_sentences(&clash, &added, &["T", "U", "V"]) {
            Err(FormRewriteError::RefusedText { reason }) => assert_eq!(
                reason,
                "it already declares T (sentence 1 of module \"M\"), U (sentence 2 of module \"M\")"
            ),
            other => panic!("expected a refusal, got {other:?}"),
        }
        let two = "[]\nmodule A\nendmodule []\nmodule B\nendmodule []\n";
        assert!(matches!(
            prepend_sentences(two, &added, &[]),
            Err(FormRewriteError::RefusedText { .. })
        ));
    }

    #[test]
    fn a_list_over_several_lines_keeps_its_lines_and_the_attribute_goes_before_its_bracket() {
        let text = module("  sort SortInt{} [\n    hook{}(\"INT.Int\")\n  ]\n  sort SortE{} [ ]\n");
        let result = add_has_domain_values(&text).unwrap();
        assert_eq!(
            result.text,
            module(
                "  sort SortInt{} [\n    hook{}(\"INT.Int\")\n  , hasDomainValues{}()]\n  sort SortE{} [ ]\n"
            )
        );
    }

    fn marked(text: &str) -> HypothesisRewritten {
        mark_free_constructors(text).unwrap_or_else(|error| panic!("{error}"))
    }

    #[test]
    fn unmarked_symbols_are_marked_under_the_named_hypothesis_and_marked_ones_are_not() {
        let text = module(concat!(
            "  sort S{} []\n",
            "  symbol a{}() : S{} []\n",
            "  symbol b{}(S{}) : S{} [ ]\n",
            "  symbol c{}() : S{} [functional{}(), injective{}()]\n",
            "  symbol f{}(S{}) : S{} [function{}()]\n",
            "  symbol k{}() : S{} [constructor{}()]\n",
            "  axiom {} \\rewrites{S{}}(a{}(), c{}()) []\n",
        ));
        let result = marked(&text);
        assert_eq!(
            result.text,
            module(concat!(
                "  sort S{} []\n",
                "  symbol a{}() : S{} [constructor{}(), functional{}(), injective{}()]\n",
                "  symbol b{}(S{}) : S{} [ constructor{}(), functional{}(), injective{}()]\n",
                "  symbol c{}() : S{} [functional{}(), injective{}(), constructor{}()]\n",
                "  symbol f{}(S{}) : S{} [function{}()]\n",
                "  symbol k{}() : S{} [constructor{}()]\n",
                "  axiom {} \\rewrites{S{}}(a{}(), c{}()) []\n",
            ))
        );
        assert_eq!(result.hypothesis, Some(FREE_CONSTRUCTOR_HYPOTHESIS));
        let applied: Vec<_> = result
            .applied
            .iter()
            .map(|mark| {
                (
                    mark.module.as_str(),
                    mark.sentence,
                    mark.symbol.as_str(),
                    mark.marks.clone(),
                    mark.hypothesis,
                )
            })
            .collect();
        let all = vec!["constructor", "functional", "injective"];
        assert_eq!(
            applied,
            [
                ("M", 1, "a", all.clone(), FREE_CONSTRUCTOR_HYPOTHESIS),
                ("M", 2, "b", all, FREE_CONSTRUCTOR_HYPOTHESIS),
                (
                    "M",
                    3,
                    "c",
                    vec!["constructor"],
                    FREE_CONSTRUCTOR_HYPOTHESIS
                ),
            ]
        );
        assert!(result.left.is_empty());
    }

    #[test]
    fn only_the_free_constructor_marks_a_declaration_lacks_are_added_and_a_second_call_adds_none() {
        let text = module(concat!(
            "  sort S{} []\n",
            "  symbol a{}(S{}) : S{} [functional{}()]\n",
            "  symbol b{}() : S{} [injective{}(), format{}(\"b\")]\n",
            "  symbol c{}() : S{} [total{}()]\n",
            "  symbol k{}() : S{} [constructor{}()]\n",
            "  symbol f{}(S{}) : S{} [function{}()]\n",
        ));
        let first = marked(&text);
        assert_eq!(
            first.text,
            module(concat!(
                "  sort S{} []\n",
                "  symbol a{}(S{}) : S{} [functional{}(), constructor{}(), injective{}()]\n",
                "  symbol b{}() : S{} [injective{}(), format{}(\"b\"), constructor{}(), functional{}()]\n",
                "  symbol c{}() : S{} [total{}(), constructor{}(), functional{}(), injective{}()]\n",
                "  symbol k{}() : S{} [constructor{}()]\n",
                "  symbol f{}(S{}) : S{} [function{}()]\n",
            ))
        );
        let marks: Vec<_> = first
            .applied
            .iter()
            .map(|mark| (mark.symbol.as_str(), mark.marks.clone()))
            .collect();
        assert_eq!(
            marks,
            [
                ("a", vec!["constructor", "injective"]),
                ("b", vec!["constructor", "functional"]),
                ("c", vec!["constructor", "functional", "injective"]),
            ]
        );
        assert_eq!(first.hypothesis, Some(FREE_CONSTRUCTOR_HYPOTHESIS));
        let second = marked(&first.text);
        assert_eq!(second.text, first.text);
        assert!(second.applied.is_empty());
        assert_eq!(second.hypothesis, None);
        assert!(second.left.is_empty());
    }

    #[test]
    fn evaluated_symbols_are_left_and_reported_and_a_second_call_takes_no_hypothesis() {
        let text = module(concat!(
            "  sort S{} []\n",
            "  hooked-symbol h{}(S{}) : S{} []\n",
            "  symbol g{}(S{}) : S{} [hook{}(\"X.g\")]\n",
            "  symbol inj{From, To}(From) : To [sortInjection{}()]\n",
            "  symbol d{}() : S{} [anywhere{}(), total{}()]\n",
            "  symbol e{}() : S{} [idem{}()]\n",
            "  symbol a{}() : S{} []\n",
        ));
        let first = marked(&text);
        let left: Vec<_> = first
            .left
            .iter()
            .map(|left| (left.sentence, left.symbol.as_str(), left.mark.as_str()))
            .collect();
        assert_eq!(
            left,
            [
                (1, "h", "hooked-symbol"),
                (2, "g", "hook"),
                (3, "inj", "sortInjection"),
                (4, "d", "anywhere"),
                (5, "e", "idem"),
            ]
        );
        assert_eq!(first.applied.len(), 1);
        let second = marked(&first.text);
        assert_eq!(second.text, first.text);
        assert!(second.applied.is_empty());
        assert_eq!(second.hypothesis, None);
        assert_eq!(second.left, first.left);
    }

    #[test]
    fn an_equated_symbol_or_an_unknown_mark_refuses_the_whole_text() {
        let equated = module(concat!(
            "  sort S{} []\n",
            "  symbol a{}() : S{} []\n",
            "  symbol f{}(S{}) : S{} []\n",
            "  axiom {R} \\implies{R}(\\top{R}(), \\and{R}(\\equals{S{}, R}(f{}(X:S{}), a{}()), \\top{R}())) []\n",
        ));
        match mark_free_constructors(&equated) {
            Err(FormRewriteError::Refused {
                module,
                sentence,
                reason,
            }) => {
                assert_eq!((module.as_str(), sentence), ("M", 3));
                assert!(
                    reason.contains("applications of f (declared at sentence 2"),
                    "{reason}"
                );
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
        // Under a \not the equation is no statement that equates the symbol's applications.
        let apart = module(concat!(
            "  sort S{} []\n",
            "  symbol a{}() : S{} []\n",
            "  symbol b{}() : S{} []\n",
            "  axiom {R} \\not{R}(\\equals{S{}, R}(a{}(), b{}())) []\n",
        ));
        assert_eq!(marked(&apart).applied.len(), 2);
        // An equation defining a function's value at a constructor application refuses nothing.
        let defined = module(concat!(
            "  sort S{} []\n",
            "  symbol a{}() : S{} []\n",
            "  symbol f{}(S{}) : S{} [function{}()]\n",
            "  axiom {R} \\equals{S{}, R}(f{}(X:S{}), a{}()) []\n",
            "  axiom {R} \\equals{S{}, R}(a{}(), f{}(a{}())) []\n",
        ));
        let defined = marked(&defined);
        assert_eq!(defined.applied.len(), 1);
        assert_eq!(defined.applied[0].symbol, "a");
        let unknown = module("  sort S{} []\n  symbol m{}() : S{} [memo{}()]\n");
        match mark_free_constructors(&unknown) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => {
                assert_eq!(sentence, 1);
                assert!(reason.contains("carries memo{}()"), "{reason}");
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
    }
}
