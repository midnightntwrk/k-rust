//! Rewrites of a KORE definition's text, every byte outside the change kept: two that change its
//! form and not its meaning, the mechanics of a third, and one that takes a named hypothesis.
//!
//! - [`wrap_rewrite_sides`]: each side `φ` of a rewrite axiom `\rewrites{S}(φ, ψ)` becomes
//!   `\and{S}(\top{S}(), φ)`. In every model `\top{S}()` denotes the whole carrier of `S`, and
//!   `\and{S}` denotes intersection, so `\and{S}(\top{S}(), φ)` and `φ` denote the same set under
//!   every valuation. Replacing a subpattern by one of the same denotation under every valuation
//!   leaves the denotation of every pattern around it unchanged (each connective's denotation is a
//!   function of its operands' denotations), so the axiom states what it stated. No hypothesis on
//!   the models is taken. A left side that holds a requires clause, `\and{S}(L, Q)` with `Q` an
//!   `\equals{T,S}(c, \dv{T}("true"))`, is not wrapped but written `\and{S}(Q, L)`, its two
//!   operands exchanged: intersection is commutative, so the two denote the same set under every
//!   valuation, and the same argument applies. A left side already `\and{S}(Q, L)` is left as is.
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
//! each symbol declaration the text leaves unmarked as a free constructor (except one whose own
//! marks show it evaluated, and one whose result sort carries a sort hook, which it reports
//! left), and so takes the named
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
//! [`kompile_shape`] is a conversion: it writes a new control, the one kompile writes for the
//! same declarations as far as their constructors and sort injections go (each constructor's
//! marks, and its functional, injectivity, no-confusion and no-junk axioms; the injection
//! composition axiom, and no-junk disjuncts over the subsort relation). The text written states
//! these itself, so answers on it rest on no hypothesis beyond the one default reading below,
//! which its report records in `readings` wherever it is taken; they are answers about the new
//! control, and its report lists every mark and axiom added, so the change from the input is
//! visible. What it writes for a symbol it leaves at a hooked sort is that symbol's own
//! `functional{}()` read as its functional axiom. The readings it takes, each by its catalogue id:
//!
//! - [`FUNCTIONAL_ATTRIBUTE_READING`], `kk:t397-functional-attribute-alone#functional-axiom`:
//!   functional{}() read as its functional axiom (t397 default), the entry's default reading.
//!
//! [`name_left_side_tops`], [`terminate_equation_arguments`], [`bind_membership_variables`] and
//! [`drop_unapplied_aliases`] keep the text's meaning by named matching-logic identities
//! ([`Identity`]), each argued at its variant and named in each report entry.
//!
//! Each edits the text by inserting bytes at offsets the crate's parser and lexer give, and never
//! reprint a sentence. The text written is checked rather than assumed: it is parsed again and
//! must be the definition read from the input with exactly the reported changes made.

use std::fmt;
use std::ops::Range;

use super::ast::{
    Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use super::lexer::{Token, TokenKind, lex};
use super::parser::{
    ParseError, parse_definition, parse_definition_with_attribute_spans,
    parse_definition_with_spans,
};
use super::query::{attribute, sentence_patterns};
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
    /// A left side `\and{S}(L, Q)` (two operands, at the rewrite's sort `S`), `Q` a requires
    /// clause `\equals{T,S}(c, \dv{T}("true"))` and `L` not one, was written `\and{S}(Q, L)`: the
    /// operands' bytes exchanged, nothing added. Only a left side gets this outcome.
    RequiresMovedFirst,
    /// A left side was already `\and{S}(Q, L)`, `Q` a requires clause as above and `L` not one, so
    /// it was left as it is. Only a left side gets this outcome.
    RequiresFirst,
}

impl SideOutcome {
    /// The outcome's name in reports: `wrapped`, `already-wrapped`, `requires-moved-first` or
    /// `requires-first`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Wrapped => "wrapped",
            Self::AlreadyWrapped => "already-wrapped",
            Self::RequiresMovedFirst => "requires-moved-first",
            Self::RequiresFirst => "requires-first",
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
/// of an `\implies` on the spine, and each operand of an `\and` on the spine. A side already
/// `\and{S}(\top{S}(), φ)` (two operands, the first `\top` at the rewrite's sort) is left as is and
/// reported [`SideOutcome::AlreadyWrapped`]. Claims, and axioms with no rewrite, are not touched.
///
/// A left side that holds a requires clause is not wrapped. Such a side is `\and{S}(L, Q)` or
/// `\and{S}(Q, L)`: two operands at the rewrite's sort, exactly one of them, `Q`, an
/// `\equals{T,S}(c, \dv{T}("true"))`. The first form is written `\and{S}(Q, L)`, the two operands'
/// own bytes exchanged ([`SideOutcome::RequiresMovedFirst`]). The second is left as is
/// ([`SideOutcome::RequiresFirst`]). Its right side is wrapped as any other.
///
/// Why this keeps the axiom's meaning: `\and{S}` denotes intersection, which is commutative and
/// associative, and `\top{S}()` denotes the whole carrier of `S`, its unit. So reordering or
/// regrouping conjuncts, and adding or removing a `\top{S}()` conjunct, give a pattern of the same
/// denotation under every valuation. Replacing a subpattern by one of the same denotation leaves
/// the axiom's denotation unchanged.
///
/// Why this shape: it is a choice among forms of equal meaning, and the choice is the form the
/// backends' rule readers take. The rewrite is
/// `\rewrites{S}(\and{S}(Q, L), \and{S}(\top{S}(), ψ))`, and its parts are read as follows.
/// - The LLVM backend reads `Q` as the requires clause and `L` as the pattern matched. That is
///   llvm-kompile's matching compiler, `splitTop` with a leading `\equals`, and the C++
///   `get_left_hand_side`, `get_requires` and `get_right_hand_side`.
/// - The Haskell backend reads `Q` as the requires clause too.
/// - Both read `ψ` as the result.
///
/// The insertion-only alternative fails. That alternative keeps `\and{S}(L, Q)` and writes the
/// right side `\and{S}(ψ, \top{S}())`. By the llvm-backend 0.1.140 source (C++ `get_builtin`; read,
/// not run), the LLVM backend reads that right side as `ψ` only where `ψ` is an application of a
/// declared symbol. A connective such as `\bottom` or `\dv` gives `\top`, and a variable gives no
/// right side. Wrapping the whole
/// conjunction, `\and{S}(\top{S}(), \and{S}(L, Q))`, makes llvm-kompile read `\and{S}(L, Q)` as the
/// pattern, and it aborts there. Other shapes of a left-side conjunction, such as two `\equals`
/// operands, an `\equals` to another value, or a `\not` operand, are wrapped as a whole, as before.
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
    // Each edit replaces a byte range of the text: a wrap is two empty ranges (insertions), an
    // exchange of a left side's two operands is their two ranges.
    let mut edits: Vec<(Range<usize>, String)> = Vec::new();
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
                for (slot, (side, operand)) in [left, right].into_iter().zip(sides).enumerate() {
                    if is_wrapped(side, &sort) {
                        continue;
                    }
                    if slot == 0 {
                        match requires_operand(side, &sort) {
                            Some(0) => {
                                outcome[slot] = SideOutcome::RequiresFirst;
                                continue;
                            }
                            Some(_) => {
                                let conjuncts =
                                    operand_tokens(&tokens, operand.0, TokenKind::MlAnd, 2)
                                        .map_err(located)?;
                                let first = byte_range(&tokens, conjuncts[0]);
                                let second = byte_range(&tokens, conjuncts[1]);
                                edits.push((first.clone(), text[second.clone()].to_owned()));
                                edits.push((second, text[first].to_owned()));
                                let Pattern::And { arguments, .. } = &mut **side else {
                                    return Err(unfaithful("a requires side is no conjunction"));
                                };
                                arguments.swap(0, 1);
                                outcome[slot] = SideOutcome::RequiresMovedFirst;
                                continue;
                            }
                            None => {}
                        }
                    }
                    let range = byte_range(&tokens, operand);
                    outcome[slot] = SideOutcome::Wrapped;
                    edits.push((
                        range.start..range.start,
                        format!("\\and{{{sort}}}(\\top{{{sort}}}(), "),
                    ));
                    edits.push((range.end..range.end, ")".to_owned()));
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
    let text = write_edits_checked(text, edits, &expected)?;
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

/// One symbol declaration [`mark_free_constructors`] found unmarked and left as it is: either a
/// mark of its own shows its applications are evaluated, so it is no free constructor, or its
/// result sort carries a sort hook, where the hypothesis would make it a generator of a sort whose
/// elements the hook already fixes. [`kompile_shape`] reports the latter kind too, and also an
/// anywhere symbol at such a sort, whose constructor axioms would make it a generator likewise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolLeft {
    /// The module holding the declaration.
    pub module: String,
    /// The declaration's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The symbol's name.
    pub symbol: String,
    /// What shows it: `hooked-symbol` (the keyword), the name of an attribute of its own (`hook`,
    /// `sortInjection`, `anywhere`, `assoc`, `comm`, `idem`, `unit`, `macro`, `macro-rec`,
    /// `alias`, `alias-rec`), or [`RESULT_SORT_HOOK`] (its result sort's `hook` attribute).
    pub mark: String,
    /// Why it is left, in words, naming the symbol (and, for [`RESULT_SORT_HOOK`], the sort and
    /// its hook).
    pub reason: String,
}

/// The [`SymbolLeft::mark`] of a declaration that would otherwise be marked a constructor whose
/// result sort carries a `hook` attribute ([`mark_free_constructors`], [`kompile_shape`]), or of
/// an anywhere symbol at such a sort that [`kompile_shape`] would otherwise give a constructor's
/// axioms.
pub const RESULT_SORT_HOOK: &str = "result-sort-hook";

/// Each sort whose declaration, in any module of `definition`, carries a `hook` attribute, with
/// that attribute. Whether a sort is hooked is read from the attribute, not from the
/// `hooked-sort` keyword.
fn sort_hooks(definition: &Definition) -> Vec<(&str, &Pattern)> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name, attributes, ..
            } => attribute(attributes, "hook").map(|hook| (name.as_str(), hook)),
            _ => None,
        })
        .collect()
}

/// The `hook` attribute of `result_sort`'s declaration, among `hooked_sorts` ([`sort_hooks`]).
fn result_sort_hook<'a>(
    hooked_sorts: &[(&str, &'a Pattern)],
    result_sort: &Sort,
) -> Option<&'a Pattern> {
    match result_sort {
        Sort::Application { name, .. } => hooked_sorts
            .iter()
            .find(|(sort, _)| sort == name)
            .map(|(_, hook)| *hook),
        Sort::Variable(_) => None,
    }
}

/// The [`SymbolLeft`] of `symbol`, declared at `sentence` of `module` marked neither function nor
/// constructor, whose result sort `result_sort` carries `hook`: the hook fixes the sort's
/// elements, and a constructor mark would make the symbol a generator of the sort, which the text
/// does not state (see [`mark_free_constructors`]).
fn left_at_hooked_sort(
    module: &str,
    sentence: usize,
    symbol: &str,
    result_sort: &Sort,
    hook: &Pattern,
) -> SymbolLeft {
    SymbolLeft {
        module: module.to_owned(),
        sentence,
        symbol: symbol.to_owned(),
        mark: RESULT_SORT_HOOK.to_owned(),
        reason: format!(
            "symbol {symbol} is marked neither function nor constructor and its result sort \
             {result_sort} carries {hook}, which fixes the sort's elements; marking {symbol} a \
             free constructor would make it a generator of that sort, which the text does not \
             state"
        ),
    }
}

/// The [`SymbolLeft`] of `symbol`, an anywhere symbol declared at `sentence` of `module` as
/// [`kompile_shape`] reads one, whose result sort `result_sort` carries `hook`: the hook fixes the
/// sort's elements, and the injectivity and no-confusion axioms and the no-junk disjunct a
/// constructor gets would make the symbol a generator of the sort, which the text does not state.
fn anywhere_left_at_hooked_sort(
    module: &str,
    sentence: usize,
    symbol: &str,
    result_sort: &Sort,
    hook: &Pattern,
) -> SymbolLeft {
    SymbolLeft {
        module: module.to_owned(),
        sentence,
        symbol: symbol.to_owned(),
        mark: RESULT_SORT_HOOK.to_owned(),
        reason: format!(
            "anywhere symbol {symbol} has result sort {result_sort}, which carries {hook}, which \
             fixes the sort's elements; a constructor's injectivity and no-confusion axioms and \
             its disjunct in the sort's no-junk axiom would make {symbol} a generator of that \
             sort, which the text does not state"
        ),
    }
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
///
/// `cell` is among the latter: it marks the symbol as that of a configuration's cell and states
/// no sentence of the theory; what a cell symbol is, a constructor or otherwise, is stated by its
/// other attributes and the text's axioms (kk:t759-cell-attribute [ruling]). It carries the
/// cell-collection convention, which is keyed on the mark's presence alone
/// (kk:t405-hook-attribute [ruling.kore] (5)'s reader's test, kk:t446-cell-collection-nojunk-erratum
/// [ruling.kore] (1)); a rewrite here adds marks and removes none, so the convention reads the
/// text written as it read the input.
const CONSTRUCTOR_CONSISTENT_MARKS: [&str; 18] = [
    "total",
    "functional",
    "injective",
    CELL,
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
///   `functional`, `injective`, `cell`, and attributes about how the symbol is written), or there
///   is none: left as it is and reported in `left` with mark [`RESULT_SORT_HOOK`] where its
///   result sort's declaration carries a `hook` attribute, whichever of those attributes it
///   carries (below); marked at any other sort.
///
/// A sort hook fixes the sort's elements: the sort is the domain its hook names
/// (kk:t405-hook-attribute, the ruling's D, reasons (6) and (12); the collections' values at a
/// collection hook). `constructor{}()` makes a symbol one of its result sort's generators, its
/// terms beside the domain values in that sort's no junk (kk:t396-ctor-attribute-alone, the
/// statement and reason (13)). At a sort with no hook the text leaves what the sort's elements
/// are to its constructors, and the hypothesis decides only what it leaves open of the symbol;
/// at a hooked sort the mark would also restate what the sort's elements are, which the hook has
/// already fixed, from a symbol of which the text does not state that it generates any. None of
/// the attributes a free constructor is consistent with states that either: `functional{}()`
/// says each application denotes one element, `total{}()` at least one, `injective{}()` that
/// distinct arguments give distinct elements, and each such element may be one the hook already
/// fixes. The argument does not turn on the attributes, so neither does the rule: a declaration
/// the hypothesis would mark is left unmarked at a hooked sort whatever attributes of that kind
/// it carries. Whether a sort carries a hook is read from its
/// `hook` attribute, not from the `hooked-sort` keyword, as in [`add_has_domain_values`]. Such a
/// symbol is not evaluated either, so an equation about it is still checked as any other.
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
    // The symbols marked `function`, and those left for a mark of evaluation. A symbol left at a
    // hooked sort is not among them: it is not evaluated, only not made a generator.
    let mut evaluated_symbols: Vec<&str> = Vec::new();
    let hooked_sorts = sort_hooks(&definition);
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::SymbolDeclaration {
                hooked,
                symbol,
                result_sort,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            match symbol_class(*hooked, attributes) {
                SymbolClass::Function => {
                    evaluated_symbols.push(symbol.name.as_str());
                    continue;
                }
                SymbolClass::Constructor { marked: true } => continue,
                SymbolClass::Evaluated(mark) => {
                    evaluated_symbols.push(symbol.name.as_str());
                    left.push(SymbolLeft {
                        module: module.name.clone(),
                        sentence: index,
                        symbol: symbol.name.clone(),
                        reason: format!(
                            "symbol {} carries {mark}, which shows its applications are \
                             evaluated, so it is no free constructor",
                            symbol.name
                        ),
                        mark,
                    });
                    continue;
                }
                SymbolClass::Unknown(unknown) => {
                    return Err(unknown_marks(&module.name, index, &symbol.name, &unknown));
                }
                SymbolClass::Constructor { marked: false } => {}
            }
            if let Some(hook) = result_sort_hook(&hooked_sorts, result_sort) {
                left.push(left_at_hooked_sort(
                    &module.name,
                    index,
                    &symbol.name,
                    result_sort,
                    hook,
                ));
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
    let marked: Vec<(&str, usize, &str)> = applied
        .iter()
        .map(|mark| (mark.module.as_str(), mark.sentence, mark.symbol.as_str()))
        .collect();
    refuse_equated(
        &definition,
        &marked,
        &evaluated_symbols,
        &[],
        "marked neither function nor constructor",
        "marking it a free constructor would contradict the text",
    )?;
    let text = write_checked(text, insertions, &expected)?;
    let hypothesis = (!applied.is_empty()).then_some(FREE_CONSTRUCTOR_HYPOTHESIS);
    Ok(HypothesisRewritten {
        text,
        hypothesis,
        applied,
        left,
    })
}

/// What [`kompile_shape`] added at one place.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShapeAddition {
    /// `constructor{}()` at the end of a constructor's declaration.
    ConstructorMark,
    /// `functional{}()` at the end of a constructor's or a total function's declaration.
    FunctionalMark,
    /// `injective{}()` at the end of a constructor's declaration.
    InjectiveMark,
    /// A new axiom: the constructor's or total function's applications each denote one element.
    FunctionalAxiom,
    /// A new axiom: equal applications of the constructor have equal arguments.
    InjectivityAxiom,
    /// A new axiom: applications of two constructors of one sort denote different elements.
    NoConfusionAxiom,
    /// A new axiom: every element of the sort is an application of one of its constructors.
    NoJunkAxiom,
    /// `functional{}()` at the end of an axiom of the text that states a functional axiom.
    FunctionalAttribute,
    /// `constructor{}()` at the end of an axiom of the text that states an injectivity,
    /// no-confusion or no-junk axiom.
    ConstructorAttribute,
    /// A new axiom: an injection into a sort of an injection into its subsort is the injection
    /// into the sort, `inj{S2, S3}(inj{S1, S2}(T)) = inj{S1, S3}(T)`.
    InjectionCompositionAxiom,
    /// `simplification{}()` at the end of an axiom of the text that states the injection
    /// composition axiom.
    SimplificationAttribute,
    /// A new axiom: a function marked `assoc{}()` is associative,
    /// `f(f(K1, K2), K3) = f(K1, f(K2, K3))`.
    AssocAxiom,
    /// A new axiom: a function marked `idem{}()` is idempotent, `f(K, K) = K`.
    IdemAxiom,
    /// A new axiom: the unit `u` of a function marked `unit{}(u())` is its right unit,
    /// `f(K, u()) = K`, or its left unit, `f(u(), K) = K`.
    UnitAxiom,
    /// `assoc{}()` at the end of an axiom of the text that states an associativity axiom.
    AssocAttribute,
    /// `idem{}()` at the end of an axiom of the text that states an idempotence axiom.
    IdemAttribute,
    /// `unit{}()` at the end of an axiom of the text that states a unit axiom.
    UnitAttribute,
}

impl ShapeAddition {
    /// The addition's name in reports.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ConstructorMark => "constructor-mark",
            Self::FunctionalMark => "functional-mark",
            Self::InjectiveMark => "injective-mark",
            Self::FunctionalAxiom => "functional-axiom",
            Self::InjectivityAxiom => "injectivity-axiom",
            Self::NoConfusionAxiom => "no-confusion-axiom",
            Self::NoJunkAxiom => "no-junk-axiom",
            Self::FunctionalAttribute => "functional-attribute",
            Self::ConstructorAttribute => "constructor-attribute",
            Self::InjectionCompositionAxiom => "injection-composition-axiom",
            Self::SimplificationAttribute => "simplification-attribute",
            Self::AssocAxiom => "assoc-axiom",
            Self::IdemAxiom => "idem-axiom",
            Self::UnitAxiom => "unit-axiom",
            Self::AssocAttribute => "assoc-attribute",
            Self::IdemAttribute => "idem-attribute",
            Self::UnitAttribute => "unit-attribute",
        }
    }
}

/// One mark or axiom [`kompile_shape`] added.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ShapeAdded {
    /// The module holding it.
    pub module: String,
    /// The position, from 0 and every kind counted, of the sentence it is in or is, in the text
    /// written. Marks and attributes are added to sentences of the input, which keep their
    /// positions; new axioms follow the module's last sentence.
    pub sentence: usize,
    /// The constructor or function it is about, `inj` for the injection composition axiom;
    /// `None` for a no-junk axiom, which is about a sort.
    pub symbol: Option<String>,
    /// For a no-confusion axiom, the other constructor; otherwise `None`.
    pub other: Option<String>,
    /// The constructor's or total function's sort, or the no-junk axiom's; `S3`, its result
    /// sort, for the injection composition axiom.
    pub sort: String,
    pub added: ShapeAddition,
}

/// A sort with constructors or subsorts that [`kompile_shape`] gave no no-junk axiom, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NoJunkSkipped {
    pub module: String,
    pub sort: String,
    /// `domain-values`: the sort is declared `hooked-sort` or carries `hook`, `hasDomainValues`
    /// or `token`, so its elements need not be constructor applications; `dv-in-text`: the text
    /// writes a domain value of the sort; `not-declared`: the module does not declare the sort.
    pub reason: &'static str,
}

/// Two axioms of the control [`kompile_shape`] wrote that contradict each other wherever the sorts
/// they quantify over are inhabited, reported so that the control is not taken as consistent
/// before it is ruled on.
///
/// The one kind, `overload-vs-no-confusion`: the text keeps the overload equation
/// `f(K0, inj(K1), …) = g(K0, K1, …)` of an anywhere symbol `f` and its overload `g`, and `g` is a
/// constructor of `f`'s sort, so the control also holds the no-confusion axiom
/// `\not(\and(f(X0, …), g(Y0, …)))` between them (written, or already stated by the text: the
/// declaration-order run writes it for every pair of constructors of one sort, whichever is
/// declared first). Instantiating the no-confusion axiom at `X = (K0, inj(K1), …)` and
/// `Y = (K0, K1, …)` denies the equation at every value of the `Ki`, so the two contradict as
/// soon as each of `g`'s argument sorts has an element; with no argument they contradict
/// outright. The report over-approximates: inhabitation is not tested. Where `g`'s sort differs
/// from `f`'s, no no-confusion axiom is written between them and nothing is reported (overload
/// OVERLOAD's commaExps and commaIds).
///
/// It is reported on every run, the run on the function's own output included: the
/// contradiction is a property of the control, not of what the run added, so it is not among
/// `applied`, which a run on its own output leaves empty.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ShapeContradiction {
    pub module: String,
    /// The overload equation's position among the module's sentences, the same in the input and
    /// in the text written: marks go inside existing attribute lists and new axioms after the
    /// last sentence.
    pub sentence: usize,
    /// `f`, the anywhere symbol.
    pub symbol: String,
    /// `g`, its overload, a constructor of `f`'s sort.
    pub other: String,
    /// `f`'s sort as KORE writes it (`SortE{}`), as in [`ShapeAdded`].
    pub sort: String,
    /// `overload-vs-no-confusion`.
    pub kind: &'static str,
}

/// The one kind of [`ShapeContradiction`]: an overload equation beside the no-confusion axiom
/// of its two symbols. The boundary checker (`super::boundary`) reports the same contradiction
/// under this name.
pub const OVERLOAD_VS_NO_CONFUSION: &str = "overload-vs-no-confusion";

/// What [`kompile_shape`] wrote and added.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KompileShaped {
    /// The control written; the input's own bytes where nothing was added.
    pub text: String,
    /// Each mark and axiom added: marks and attributes in sentence order, then new axioms in the
    /// order written.
    pub applied: Vec<ShapeAdded>,
    /// Each sort with constructors or subsorts left without a no-junk axiom, in sort-name order.
    pub skipped: Vec<NoJunkSkipped>,
    /// Each symbol declaration marked neither function nor constructor that is left unmarked
    /// because its result sort carries a sort hook (mark [`RESULT_SORT_HOOK`]), in sentence
    /// order, with no axiom written for it but its functional axiom where its declaration carries
    /// `functional{}()`. Anywhere symbols at such a sort are among them.
    pub left: Vec<SymbolLeft>,
    /// Each pair of axioms of the control written that contradict each other where the sorts
    /// they quantify over are inhabited, in sentence order; reported on every run, whatever was
    /// added (see [`ShapeContradiction`]).
    pub contradictions: Vec<ShapeContradiction>,
    /// The readings of the input's attributes the conversion took in what it added, each a
    /// catalogue reading id `kk:<entry>#<reading>`: [`FUNCTIONAL_ATTRIBUTE_READING`] exactly when
    /// `applied` names a symbol of `left` (its functional axiom, or that axiom's attribute), else
    /// empty, as on a run on the function's own output.
    pub readings: Vec<&'static str>,
}

/// The catalogue id of the reading [`kompile_shape`] takes where it writes the functional axiom
/// of a symbol it leaves at a hooked sort: functional{}() read as its functional axiom (t397
/// default), kk:t397-functional-attribute-alone's default reading `functional-axiom` (its
/// `[default]`, and statement (1): under it a symbol carrying the attribute has exactly one value
/// at every argument). The axiom says each application denotes one element of the sort; that
/// element may be one the sort's hook already fixes, so it adds no generator.
pub const FUNCTIONAL_ATTRIBUTE_READING: &str =
    "kk:t397-functional-attribute-alone#functional-axiom";

const FUNCTIONAL: &str = "functional";
const TOTAL: &str = "total";
const INJECTIVE: &str = "injective";
const INJ: &str = "inj";
const SORT_INJECTION: &str = "sortInjection";
const SUBSORT: &str = "subsort";
const SIMPLIFICATION: &str = "simplification";
const SYMBOL_OVERLOAD: &str = "symbol-overload";
const ANYWHERE: &str = "anywhere";
const UNIT: &str = "unit";
const IDEM: &str = "idem";
const ASSOC: &str = "assoc";
const CELL: &str = "cell";

/// `text`, a one-module KORE definition, converted into the control kompile writes for the same
/// declarations, as far as its constructors and total functions go: every byte of the input kept,
/// and added
///
/// - to each constructor's declaration, the marks of kompile's constructor declarations it
///   lacks, `constructor{}()`, `functional{}()` and `injective{}()`, at the end of its list;
/// - to each total function's declaration (marked `function{}()` and `total{}()`, hooked or
///   not), `functional{}()` where it lacks it: kompile marks a total function `function`,
///   `functional` and `total` (k2lean/tests/fixtures/peano, module PEANO, sentences 26 and 84);
/// - after the module's last sentence, the axioms kompile writes for constructors and total
///   functions, in its order: per constructor or total function in declaration order, its
///   functional axiom
///   `axiom{R} \exists{R}(Val:S, \equals{S, R}(Val:S, c(K0:S0, …))) [functional{}()]` (for a
///   total function with sort parameters `P…`, `axiom{R, P…}` and `c{P…}(…)`; a symbol left at a
///   hooked sort that carries `functional{}()` gets it too, below); for a constructor
///   of arity > 0 its injectivity axiom
///   `axiom{} \implies{S}(\and{S}(c(X0, …), c(Y0, …)), c(\and{S0}(X0, Y0), …)) [constructor{}()]`,
///   and with each constructor `d` of its sort declared after it the no-confusion axiom
///   `axiom{} \not{S}(\and{S}(c(X0, …), d(Y0, …))) [constructor{}()]`; then per sort with
///   constructors or subsorts, in sort-name order, the no-junk axiom
///   `axiom{} \or{S}(c(), \exists{S}(X0:S0, d(X0:S0)), …, \exists{S}(Val:A, inj{A, S}(Val:A)),
///   …, \bottom{S}()) [constructor{}()]`, its constructors in declaration order, then its
///   subsorts, those of the transitive closure of the subsort relation, in sort-name order;
/// - where the text declares the sort injection, before them the injection composition axiom
///   `axiom{S1, S2, S3, R} \equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1))
///   [simplification{}()]`.
///
/// In a no-junk axiom a bound variable's name is its base name (`X0`, `X1`, `Val`) the first time
/// the base is bound at a sort and `{base}V2`, `{base}V3`, … at each further sort, the name and
/// sort pair reused where it recurs: kompile's names (k2lean/tests/fixtures/contract, module
/// CONTRACT: `X0:SortId{}` then `X0V2:SortExpr{}` in `SortExpr`'s, `Val`, `ValV2`, … over its
/// subsorts). The names change nothing a no-junk axiom states: each binder binds its own variable.
///
/// A constructor is a symbol marked `constructor{}()`, or marked neither function nor constructor
/// and carrying only attributes a free constructor is consistent with, at a result sort with no
/// `hook` attribute: exactly the symbols [`mark_free_constructors`] would mark. One marked neither
/// way at a sort carrying a `hook` attribute is left as it is, whatever those attributes, and
/// reported in `left` with mark [`RESULT_SORT_HOOK`]: the hook fixes the sort's elements
/// (kk:t405-hook-attribute, the ruling's D, reasons (6) and (12)), and the constructor mark,
/// with the no-confusion axioms that set its applications apart from every other constructor's,
/// would make it one of the sort's generators (kk:t396-ctor-attribute-alone, the statement and
/// reason (13)), which the text does not state; no axiom is written for it but its functional
/// axiom where its declaration carries `functional{}()` (below), and it is not evaluated, so an equation between it and a constructor is refused as any other. A symbol the
/// text marks `constructor{}()` at a hooked sort is shaped as the text marks it. Each axiom
/// states what `constructor{}()` means of a sort with no
/// domain values: each application denotes one element (functional), distinct arguments give
/// distinct elements (injectivity), two constructors' applications are disjoint (no confusion),
/// and the sort's elements are its constructors' applications and its subsorts' elements (no
/// junk). A sort that may have other elements, domain values or elements the module does not
/// describe, gets no no-junk axiom and is reported in `skipped`.
///
/// A total function is a symbol marked `function{}()` and `total{}()`. `total{}()` states that
/// each application of the function denotes exactly one element, at every argument: its
/// functional axiom says that sentence (`\exists Val. Val = f(K0, …)`, with `Val` an element
/// variable). Kompile writes it in its declaration-order run with the constructors' axioms
/// (peano PEANO 180-187: `plus`, `double`, then `tt`'s and `ff`'s, then `even`, `odd`, `pick`),
/// for hooked total functions as well (PEANO 126 for 26, `_List_`), and for no function lacking
/// `total{}()`; a total function takes part in no injectivity, no-confusion or no-junk axiom (its
/// applications are values of the sort, not further elements, PEANO 226 for `SortNat{}` names `z`
/// and `s` alone). A function without `total{}()` gets no functional axiom.
///
/// A function marked `idem{}()` or `unit{}(u())`, total or not, gets the law axioms those marks
/// state, each `axiom{R}` over `K:S` at its sort `S`: `\equals{S, R}(f(K, K), K) [idem{}()]`, then
/// `\equals{S, R}(f(K, u()), K) [unit{}()]` and `\equals{S, R}(f(u(), K), K) [unit{}()]`, at its
/// place in the declaration-order run, before its functional axiom where it is total (peano PEANO
/// 124-126 for 26, `_List_`, total; 137-139 for 45, `_Set_`, not total). Kompile also writes the
/// associativity axiom `\equals{S, R}(f(f(K1, K2), K3), f(K1, f(K2, K3))) [assoc{}()]` before them
/// (PEANO 123, 136) but no `assoc{}()` mark on the declaration (PEANO 26, 45), so whether a function
/// is associative cannot be read off a text kompile writes: the axiom is written here only for a
/// function the text marks `assoc{}()`, never inferred. Nor is a commutativity axiom written for
/// `comm{}()`: kompile writes none in any fixture. Each law is that `u` is a unit of `f`, or that
/// `f` is idempotent or associative, as its mark states; kompile writes the marks and laws on the
/// hooked concatenations of collections.
///
/// Kompile also writes `unit{}(u())` on a constructor: for a production `Exp "+" Exp [unit(.E)]`
/// with no assoc and no function mark, it declares `plus` marked `constructor{}()`,
/// `functional{}()`, `injective{}()` and `unit{}(Lbl'Stop'E{}())`, and writes for it exactly a
/// constructor's axioms (functional, injectivity, no-confusion with `.E` and `x`, its disjunct in
/// the no-junk axiom) and no unit axiom (t100-ctor-unit kore.txt:8, 16-32). So a symbol marked
/// `constructor{}()` that carries `unit{}(u())`, is of one sort `S × S → S` with no sort parameter,
/// with `u()` a constant the module declares at `S`, and carries no other mark of
/// [`EVALUATED_MARKS`], is shaped as a constructor, its `unit` mark kept and stating no axiom here.
/// The no-confusion axioms written for it contradict the unit law the mark states, as kompile's
/// do (t100's errata, its ruling (4)); this conversion writes kompile's text, errata included,
/// and reports no contradiction for them.
///
/// The sort injection is the declaration `symbol inj{From, To}(From) : To [sortInjection{}()]`,
/// which kompile writes. The subsort relation is the one the text states, as kompile states it: an
/// axiom `axiom{R} \exists{R}(Val:B, \equals{B, R}(Val:B, inj{A, B}(From:A))) [subsort{A, B}()]`
/// makes `A` a subsort of `B` (kompile writes one per declared subsort, none for the pairs of the
/// closure: contract states `SortInt{}` below `SortValue{}` below `SortExpr{}` and no axiom of
/// `SortInt{}` below `SortExpr{}`). Its marks mean that `inj{A, B}` takes `A`'s elements into
/// `B`'s, each to one element, so `A` is read as part of `B`; a composite of injections along a
/// chain is then the injection along it (composition axiom), and the elements of a sort include
/// those of every sort below it in the closure (no-junk disjuncts). Kompile writes no other axiom
/// for injections: no injectivity axiom for `inj`, and no no-confusion axiom between a constructor
/// and an injection (contract's axioms applying `inj` are the composition axiom, the subsort
/// axioms, no-junk axioms and rules), so none is written here.
///
/// An anywhere symbol is one declared as kompile declares the overloading symbol of an overload
/// family: `anywhere{}()`, `functional{}()` and `injective{}()`, no `constructor{}()` or
/// `total{}()`, and otherwise only attributes about how it is written (t197-overload-ctor
/// sentence 135; overload OVERLOAD 284 and 285). Kompile writes for it every axiom it writes for a
/// constructor, in the same declaration-order run and no-junk axiom: its functional and
/// injectivity axioms, no-confusion with each later constructor of its sort, its overloads
/// among them (t197 246-248), and its disjunct in its sort's no-junk axiom (OVERLOAD 2958-2960,
/// 3002); its declaration gets no mark. So it is shaped here as a constructor whose declaration
/// keeps its own marks. Kompile writes, beside these, the overload equation of each more specific
/// overload `g` of it, `f(K0, inj(K1), …) = g(K0, K1, …)` (t197 264, OVERLOAD 3022, 3023), whose
/// attribute `symbol-overload{}(f(), g())` is the text's only record of the overload; an axiom
/// carrying it is that equation or is refused, and it is not refused as an equation of
/// constructor applications. This is kompile's shape, not a consequence of the marks: where `g`
/// is a constructor of `f`'s sort and its argument sorts are inhabited, the overload equation
/// equates applications of `f` and `g` that their no-confusion axiom states disjoint, and kompile
/// writes both (t197 248 and 264). Each such pair is reported in `contradictions`, on every run,
/// without testing inhabitation (see [`ShapeContradiction`]); a downstream conversion must not
/// take such a control as consistent before it is ruled on.
///
/// An anywhere symbol whose result sort carries a `hook` attribute is left, as a symbol marked
/// neither way at such a sort is: reported in `left` with mark [`RESULT_SORT_HOOK`], and no axiom
/// written for it but its functional axiom (below): neither its injectivity axiom, nor a
/// no-confusion axiom with it on either side, nor its disjunct in a no-junk axiom (the sort gets
/// none: it may have domain values). The hook fixes the sort's elements (kk:t405-hook-attribute,
/// the ruling's D, reasons (6) and (12)); the injectivity and no-confusion axioms would set the
/// symbol's applications apart as the sort's generators do (kk:t396-ctor-attribute-alone, the
/// statement and reason (13)), restating elements the hook already fixes. Its declaration keeps
/// its own marks, `functional{}()` among them. Its overload equations the text writes are read and kept as for any
/// anywhere symbol: each relates the values of two symbols and adds no generator. With no
/// no-confusion axiom between it and its overload, none of them is reported in `contradictions`.
/// An equation of its applications that is no overload equation is refused only where the other
/// operand is headed by a constructor, as for any symbol left.
///
/// A symbol left at a hooked sort, of either kind, whose declaration carries `functional{}()` gets
/// its functional axiom, written as a total function's (with `axiom{R, P…}` over its sort
/// parameters `P…`, `R` the axiom's own binder for its result sort, renamed `R0`, `R1`, … where a
/// parameter is named `R`), at its place in the declaration-order run; one without it gets none,
/// and no mark is added to it. The axiom is the symbol's own attribute read by
/// [`FUNCTIONAL_ATTRIBUTE_READING`], kk:t397-functional-attribute-alone's default reading
/// `functional-axiom`, under which a symbol carrying `functional{}()` has exactly one value at every
/// argument (its statement (1)); it is no constructor claim. It says each application denotes one
/// element of the sort, which may be one the hook already fixes, so it adds no generator and
/// restates none of the sort's elements; leaving it out would make the control weaker than the
/// declaration's own default reading. The run lists that reading in `readings` wherever it writes
/// such an axiom or its attribute.
///
/// This is a conversion, not a meaning-preserving rewrite: the text written is a new control that
/// states these marks and axioms itself, whether or not the input did. Every one it adds is
/// listed in `applied`. An axiom of the text equal to one it would add (same parameters and
/// pattern, whatever its attributes and spacing) is not written again; it is given the attribute
/// kompile writes on it, `functional{}()`, `constructor{}()` or `simplification{}()`, where it
/// lacks it. A text already in this shape, as the function's own output is, is returned unchanged
/// with nothing applied, and with the same `contradictions`: they are the control's, not the
/// run's.
///
/// # Errors
///
/// A text that does not parse; [`FormRewriteError::RefusedText`] for one with other than one
/// module; and [`FormRewriteError::Refused`], naming the declaration or axiom, where the text
/// declares a symbol of another class than function, constructor, anywhere symbol or the sort
/// injection (`hooked-symbol`, or a mark of [`EVALUATED_MARKS`]: its class's kompile shape is not
/// built here), a symbol carrying `sortInjection` or `anywhere` declared otherwise than kompile
/// declares the sort injection or an anywhere symbol, an axiom with a `symbol-overload` attribute
/// naming an anywhere symbol that is not kompile's overload equation for the pair, a symbol not
/// marked function carrying `idem`, or carrying `unit` and not marked constructor (its law,
/// `f(K, K) = K` or `f(K, u) = K`, equates applications of a symbol that would be shaped a free
/// constructor, which its injectivity and no-confusion axioms deny; no kompiled text here shows
/// `idem` on another symbol than a function, the hooked concatenations of collections, or `unit`
/// on a symbol marked neither function nor constructor, so kompile's shape for it is not
/// established), a constructor carrying `unit` beside another mark of
/// [`EVALUATED_MARKS`], a function marked with a law, or a constructor marked `unit`, that is not
/// of one sort `S × S → S` with no sort parameter, or whose unit is not a constant the module
/// declares at `S`, a symbol carrying an attribute the classification does not know, a constructor with
/// sort parameters or a sort holding a sort variable, a total function with a sort parameter named
/// `R` (the variable its functional axiom binds for the result sort), a symbol left at a hooked
/// sort that carries `functional{}()` with a sort parameter that is no sort variable, or an axiom
/// with an `\equals` on its spine an operand of which is headed by a constructor, neither being headed by a function or an
/// evaluated symbol: the text equates constructor applications, which the injectivity or
/// no-confusion axioms would contradict. Refused as well, for the subsort relation is then not
/// the one kompile's axioms would state: a `subsort{A, B}()` attribute on another axiom than the
/// subsort axiom for `A` and `B`, or with no sort injection declared; a relation with a cycle; an
/// application of `inj` at a pair of sorts not in the relation's transitive closure (`inj{S, S}`
/// among them); and a `symbol-overload` attribute naming a constructor as the overloading symbol,
/// whose applications kompile equates with the overloaded symbol's (it marks that symbol
/// `anywhere`, not `constructor`). And [`FormRewriteError::Unfaithful`].
pub fn kompile_shape(text: &str) -> Result<KompileShaped, FormRewriteError> {
    let (definition, attribute_spans) =
        parse_definition_with_attribute_spans(text).map_err(FormRewriteError::Parse)?;
    let (_, sentence_spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let [module] = definition.modules.as_slice() else {
        return Err(FormRewriteError::RefusedText {
            reason: format!(
                "it has {} modules, not one, so which module's constructors make up a sort is \
                 not determined",
                definition.modules.len()
            ),
        });
    };
    let list_of = |index: usize| -> Result<Range<usize>, FormRewriteError> {
        let list = attribute_spans
            .modules
            .first()
            .and_then(|module| module.sentences.get(index))
            .ok_or_else(|| unfaithful("no attribute span for a parsed sentence"))?;
        if list.is_empty() || !text[list.clone()].ends_with(']') {
            return Err(unfaithful("an attribute span does not end with ']'"));
        }
        Ok(list.clone())
    };
    let mut expected = definition.clone();
    let mut insertions = Vec::new();
    let mut applied = Vec::new();
    // The symbols left unmarked at a hooked sort. They are not evaluated either, so an equation
    // between one of them and a constructor is refused as any other.
    let mut left = Vec::new();
    let hooked_sorts = sort_hooks(&definition);
    let mut evaluated: Vec<&str> = Vec::new();
    // Each constructor: its declaration's position, name, argument sorts and sort.
    let mut constructors: Vec<(usize, &str, &[Sort], &Sort)> = Vec::new();
    // The constructors and total functions, in declaration order: kompile's order of their axioms.
    let mut declared: Vec<Declared<'_>> = Vec::new();
    // The anywhere symbols, declared as kompile declares them, whose overload equations are read:
    // each is among the constructors, except one left at a hooked sort.
    let mut anywhere_symbols: Vec<&str> = Vec::new();
    // Whether the text declares the sort injection as kompile does.
    let mut injection = false;
    for (index, sentence) in module.sentences.iter().enumerate() {
        let Sentence::SymbolDeclaration {
            hooked,
            symbol,
            argument_sorts,
            result_sort,
            attributes,
        } = sentence
        else {
            continue;
        };
        if attribute(attributes, SORT_INJECTION).is_some() {
            if is_kompile_injection(*hooked, symbol, argument_sorts, result_sort, attributes) {
                injection = true;
                continue;
            }
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "symbol {} carries sortInjection but is not declared as kompile declares the \
                     sort injection, `symbol inj{{From, To}}(From) : To [sortInjection{{}}()]`, \
                     so what its applications denote is not determined",
                    symbol.name
                ),
            });
        }
        // An anywhere symbol declared as kompile declares one gets a constructor's axioms and no
        // constructor mark, except at a hooked sort, where it is left; one declared otherwise is
        // refused.
        let anywhere = attribute(attributes, ANYWHERE).is_some();
        if anywhere && !is_kompile_anywhere(*hooked, attributes) {
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "symbol {} carries anywhere but is not declared as kompile declares an \
                     anywhere symbol, with anywhere{{}}(), functional{{}}() and injective{{}}() \
                     and no function{{}}(), constructor{{}}(), total{{}}() or other mark of its \
                     class, so the axioms kompile writes for it are not determined",
                    symbol.name
                ),
            });
        }
        // A symbol marked `constructor{}()` that also carries a mark of evaluation is refused as
        // well: the axioms written here would contradict that mark. The one exception is the
        // `unit` mark on a constructor, which kompile writes beside a constructor's axioms.
        let class = if anywhere {
            SymbolClass::Constructor { marked: false }
        } else {
            symbol_class(*hooked, attributes)
        };
        // A constructor carrying `unit{}(u())` and no other mark of evaluation, of one sort
        // `S × S → S` with `u()` a constant declared at `S`: kompile writes exactly that
        // declaration and a constructor's axioms for it, and no unit axiom (t100-ctor-unit
        // kore.txt:8, 16-32). Its `unit` mark is kept on the declaration and states no axiom here.
        let unit_constructor = matches!(class, SymbolClass::Constructor { marked: true })
            && !anywhere
            && attribute(attributes, UNIT).is_some()
            && attribute(attributes, IDEM).is_none();
        if unit_constructor && function_laws(module, index, sentence).is_err() {
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "constructor {} carries unit, which kompile writes on a constructor of one \
                     sort, S × S → S with no sort parameter, with a unit a constant declared at \
                     S, so the axioms kompile writes for it are not determined",
                    symbol.name
                ),
            });
        }
        // Any other unit or idem mark on a symbol not marked function is refused with its own
        // reason.
        if !matches!(class, SymbolClass::Function)
            && !unit_constructor
            && let Some((law, stated, written)) = [
                (
                    UNIT,
                    "f(K, u) = K and f(u, K) = K",
                    "kompile writes unit on a function, with its law axioms, and on a symbol \
                     marked constructor, with a constructor's axioms and no law axiom, and no \
                     kompiled text here shows it on a symbol marked neither",
                ),
                (
                    IDEM,
                    "f(K, K) = K",
                    "no kompiled text here shows idem on another symbol than a function, the \
                     hooked concatenations of collections",
                ),
            ]
            .into_iter()
            .rev()
            .find(|(law, _, _)| attribute(attributes, law).is_some())
        {
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "symbol {} is not marked function and carries {law}, whose law ({stated}) \
                     equates the symbol's applications with other patterns, which the \
                     injectivity and no-confusion axioms kompile writes for a free constructor \
                     deny; {written}, so kompile's shape for it is not established",
                    symbol.name
                ),
            });
        }
        let missing: Vec<(&str, ShapeAddition)> = if let SymbolClass::Function = class {
            evaluated.push(symbol.name.as_str());
            // The laws its attributes state, written for any function, total or not (PEANO
            // 136-139 for `_Set_`, not marked total).
            if let Some(laws) = function_laws(module, index, sentence)? {
                declared.push(laws);
            }
            // A function with no `total{}()` gets nothing: kompile writes the functional axiom
            // for the functions it marks total and for no other (KSEQ's `append`, marked
            // `function` and `functional` alone, has none in every fixture).
            if attribute(attributes, TOTAL).is_none() {
                continue;
            }
            if symbol
                .sort_parameters
                .iter()
                .any(|parameter| !matches!(parameter, Sort::Variable(name) if name != "R"))
            {
                return Err(FormRewriteError::Refused {
                    module: module.name.clone(),
                    sentence: index,
                    reason: format!(
                        "total function {} has a sort parameter that is no sort variable or is \
                         named R, the variable kompile's functional axiom binds for its result \
                         sort, so its functional axiom is not determined",
                        symbol.name
                    ),
                });
            }
            declared.push(Declared::Functional {
                name: symbol.name.as_str(),
                parameters: &symbol.sort_parameters,
                arguments: argument_sorts,
                sort: result_sort,
            });
            [(FUNCTIONAL, ShapeAddition::FunctionalMark)]
                .into_iter()
                .filter(|(name, _)| attribute(attributes, name).is_none())
                .collect()
        } else {
            let unmarked = !anywhere && matches!(class, SymbolClass::Constructor { marked: false });
            let evaluated_mark = match class {
                SymbolClass::Function => None,
                SymbolClass::Evaluated(mark) => Some(mark),
                SymbolClass::Unknown(unknown) => {
                    return Err(unknown_marks(&module.name, index, &symbol.name, &unknown));
                }
                SymbolClass::Constructor { .. } if anywhere => None,
                SymbolClass::Constructor { .. } if *hooked => Some("hooked-symbol".to_owned()),
                // A unit constructor's `unit` mark states no axiom; any other mark is refused.
                SymbolClass::Constructor { .. } => attribute_names(attributes)
                    .find(|name| {
                        EVALUATED_MARKS.contains(name) && !(unit_constructor && *name == UNIT)
                    })
                    .map(str::to_owned),
            };
            if let Some(mark) = evaluated_mark {
                return Err(FormRewriteError::Refused {
                    module: module.name.clone(),
                    sentence: index,
                    reason: format!(
                        "symbol {} is not marked function and carries {mark}, which shows its \
                         applications evaluated, so it is no free constructor, and kompile's \
                         shape for its class is not written here",
                        symbol.name
                    ),
                });
            }
            // A symbol the text marks neither way at a sort carrying a sort hook is left: the hook
            // fixes the sort's elements, and a constructor's mark and axioms would make the symbol
            // one of the sort's generators, apart from every other (see the documentation).
            if unmarked && let Some(hook) = result_sort_hook(&hooked_sorts, result_sort) {
                left.push(left_at_hooked_sort(
                    &module.name,
                    index,
                    &symbol.name,
                    result_sort,
                    hook,
                ));
                declared.extend(left_functional(module, index, sentence)?);
                continue;
            }
            if anywhere {
                // Its overload equations are read whether it is shaped or left.
                anywhere_symbols.push(symbol.name.as_str());
            }
            // An anywhere symbol at a sort carrying a sort hook is left as well: its injectivity,
            // no-confusion and no-junk disjunct would make it one of the sort's generators.
            if anywhere && let Some(hook) = result_sort_hook(&hooked_sorts, result_sort) {
                left.push(anywhere_left_at_hooked_sort(
                    &module.name,
                    index,
                    &symbol.name,
                    result_sort,
                    hook,
                ));
                // Kompile's anywhere declaration carries `functional{}()`, so it gets its
                // functional axiom.
                declared.extend(left_functional(module, index, sentence)?);
                continue;
            }
            if !symbol.sort_parameters.is_empty()
                || !is_ground(result_sort)
                || !argument_sorts.iter().all(is_ground)
            {
                return Err(FormRewriteError::Refused {
                    module: module.name.clone(),
                    sentence: index,
                    reason: format!(
                        "constructor {} has sort parameters or a sort holding a sort variable, \
                         and its axioms are written here only for sorts with no variable",
                        symbol.name
                    ),
                });
            }
            declared.push(Declared::Constructor(constructors.len()));
            constructors.push((index, symbol.name.as_str(), argument_sorts, result_sort));
            if anywhere {
                // Kompile's anywhere declaration carries functional and injective, and no
                // constructor mark (t197 sentence 135, overload OVERLOAD 284 and 285).
                continue;
            }
            [
                (CONSTRUCTOR, ShapeAddition::ConstructorMark),
                (FUNCTIONAL, ShapeAddition::FunctionalMark),
                (INJECTIVE, ShapeAddition::InjectiveMark),
            ]
            .into_iter()
            .filter(|(name, _)| attribute(attributes, name).is_none())
            .collect()
        };
        if missing.is_empty() {
            continue;
        }
        let list = list_of(index)?;
        let mut written = String::new();
        let Sentence::SymbolDeclaration {
            attributes: expected_attributes,
            ..
        } = &mut expected.modules[0].sentences[index]
        else {
            return Err(unfaithful("the copied definition has another sentence"));
        };
        for (name, added) in missing {
            if !(attributes.0.is_empty() && written.is_empty()) {
                written.push_str(", ");
            }
            written.push_str(&format!("{name}{{}}()"));
            expected_attributes.0.push(mark(name));
            applied.push(ShapeAdded {
                module: module.name.clone(),
                sentence: index,
                symbol: Some(symbol.name.clone()),
                other: None,
                sort: result_sort.to_string(),
                added,
            });
        }
        insertions.push((list.end - 1, written));
    }
    let overloads = overload_equations(module, &constructors, &anywhere_symbols)?;
    let exempt: Vec<(&str, usize)> = overloads
        .iter()
        .map(|(index, _, _)| (module.name.as_str(), *index))
        .collect();
    // Each kept overload equation whose overload is a constructor of the anywhere symbol's sort:
    // the declaration-order run below writes their no-confusion axiom, which denies the equation
    // wherever the overload's argument sorts are inhabited.
    let sort_of = |name: &str| {
        constructors
            .iter()
            .find(|(_, constructor, _, _)| *constructor == name)
            .map(|(_, _, _, sort)| *sort)
    };
    let contradictions: Vec<ShapeContradiction> = overloads
        .iter()
        .filter_map(|&(index, overloading, overloaded)| {
            let sort = sort_of(overloading)?;
            (sort_of(overloaded)? == sort).then(|| ShapeContradiction {
                module: module.name.clone(),
                sentence: index,
                symbol: overloading.to_owned(),
                other: overloaded.to_owned(),
                sort: sort.to_string(),
                kind: OVERLOAD_VS_NO_CONFUSION,
            })
        })
        .collect();
    let marked: Vec<(&str, usize, &str)> = constructors
        .iter()
        .map(|(index, name, _, _)| (module.name.as_str(), *index, *name))
        .collect();
    refuse_equated(
        &definition,
        &marked,
        &evaluated,
        &exempt,
        "a constructor",
        "the injectivity and no-confusion axioms kompile writes for a constructor would \
         contradict the text",
    )?;
    let below = subsort_closure(module, injection)?;

    // The axioms, in kompile's order, each with what it adds and the attribute it carries.
    let mut axioms: Vec<(Sentence, ShapeAdded, &str)> = Vec::new();
    let entry = |symbol: Option<&str>, other: Option<&str>, sort: &Sort, added| ShapeAdded {
        module: module.name.clone(),
        sentence: 0,
        symbol: symbol.map(str::to_owned),
        other: other.map(str::to_owned),
        sort: sort.to_string(),
        added,
    };
    if injection {
        axioms.push((
            composition_axiom(),
            entry(
                Some(INJ),
                None,
                &Sort::Variable("S3".to_owned()),
                ShapeAddition::InjectionCompositionAxiom,
            ),
            SIMPLIFICATION,
        ));
    }
    for declaration in &declared {
        let position = match *declaration {
            Declared::Laws {
                name,
                sort,
                assoc,
                idem,
                unit,
            } => {
                for (axiom, added) in law_axioms(name, sort, assoc, idem, unit) {
                    let attribute_name = match added {
                        ShapeAddition::AssocAxiom => ASSOC,
                        ShapeAddition::IdemAxiom => IDEM,
                        _ => UNIT,
                    };
                    axioms.push((axiom, entry(Some(name), None, sort, added), attribute_name));
                }
                continue;
            }
            Declared::Functional {
                name,
                parameters,
                arguments,
                sort,
            } => {
                axioms.push((
                    functional_axiom(name, parameters, arguments, sort),
                    entry(Some(name), None, sort, ShapeAddition::FunctionalAxiom),
                    FUNCTIONAL,
                ));
                continue;
            }
            Declared::Constructor(position) => position,
        };
        let (_, name, arguments, sort) = constructors[position];
        axioms.push((
            functional_axiom(name, &[], arguments, sort),
            entry(Some(name), None, sort, ShapeAddition::FunctionalAxiom),
            FUNCTIONAL,
        ));
        if !arguments.is_empty() {
            axioms.push((
                injectivity_axiom(name, arguments, sort),
                entry(Some(name), None, sort, ShapeAddition::InjectivityAxiom),
                CONSTRUCTOR,
            ));
        }
        for &(_, other, other_arguments, other_sort) in &constructors[position + 1..] {
            if other_sort == sort {
                axioms.push((
                    no_confusion_axiom((name, arguments), (other, other_arguments), sort),
                    entry(
                        Some(name),
                        Some(other),
                        sort,
                        ShapeAddition::NoConfusionAxiom,
                    ),
                    CONSTRUCTOR,
                ));
            }
        }
    }
    let mut sorts: Vec<&Sort> = constructors.iter().map(|(_, _, _, sort)| *sort).collect();
    sorts.extend(below.iter().map(|(_, sort)| sort));
    sorts.sort_by_key(|sort| sort_key(sort));
    sorts.dedup();
    let domain_values = domain_value_sorts(&definition);
    let mut skipped = Vec::new();
    for sort in sorts {
        let Sort::Application {
            name: sort_name, ..
        } = sort
        else {
            continue;
        };
        let declaration = module.sentences.iter().find_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                attributes,
                ..
            } if name == sort_name => Some((*hooked, attributes)),
            _ => None,
        });
        let reason = match declaration {
            None => Some("not-declared"),
            Some((hooked, attributes))
                if hooked
                    || ["hook", HAS_DOMAIN_VALUES, "token"]
                        .iter()
                        .any(|name| attribute(attributes, name).is_some()) =>
            {
                Some("domain-values")
            }
            Some(_) if domain_values.contains(&sort_name.as_str()) => Some("dv-in-text"),
            Some(_) => None,
        };
        if let Some(reason) = reason {
            skipped.push(NoJunkSkipped {
                module: module.name.clone(),
                sort: sort_name.clone(),
                reason,
            });
            continue;
        }
        let of_sort: Vec<(&str, &[Sort])> = constructors
            .iter()
            .filter(|(_, _, _, other)| *other == sort)
            .map(|(_, name, arguments, _)| (*name, *arguments))
            .collect();
        let mut subsorts: Vec<&Sort> = below
            .iter()
            .filter(|(_, above)| above == sort)
            .map(|(subsort, _)| subsort)
            .collect();
        subsorts.sort_by_key(|sort| sort_key(sort));
        axioms.push((
            no_junk_axiom(&of_sort, &subsorts, sort),
            entry(None, None, sort, ShapeAddition::NoJunkAxiom),
            CONSTRUCTOR,
        ));
    }

    // Each axiom the module already states is given its attribute; the others follow the
    // module's last sentence.
    let mut written = String::new();
    let mut appended = Vec::new();
    let count = module.sentences.len();
    let indentation = match sentence_spans.get(0, 0) {
        Some(first) => {
            let line_start = text[..first.start]
                .rfind('\n')
                .map_or(0, |offset| offset + 1);
            let indentation = &text[line_start..first.start];
            if indentation.trim().is_empty() {
                indentation
            } else {
                "  "
            }
        }
        None => "  ",
    };
    for (axiom, mut added, attribute_name) in axioms {
        let Sentence::Axiom {
            parameters,
            pattern,
            ..
        } = &axiom
        else {
            return Err(unfaithful("a written axiom is another sentence"));
        };
        let present = module.sentences.iter().position(|sentence| {
            matches!(sentence, Sentence::Axiom { parameters: p, pattern: q, .. }
                if p == parameters && q == pattern)
        });
        if let Some(index) = present {
            let Sentence::Axiom { attributes, .. } = &module.sentences[index] else {
                return Err(unfaithful("a found axiom is another sentence"));
            };
            if attribute(attributes, attribute_name).is_some() {
                continue;
            }
            let list = list_of(index)?;
            let separator = if attributes.0.is_empty() { "" } else { ", " };
            insertions.push((list.end - 1, format!("{separator}{attribute_name}{{}}()")));
            let Sentence::Axiom {
                attributes: expected_attributes,
                ..
            } = &mut expected.modules[0].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            expected_attributes.0.push(mark(attribute_name));
            added.sentence = index;
            added.added = match attribute_name {
                FUNCTIONAL => ShapeAddition::FunctionalAttribute,
                SIMPLIFICATION => ShapeAddition::SimplificationAttribute,
                ASSOC => ShapeAddition::AssocAttribute,
                IDEM => ShapeAddition::IdemAttribute,
                UNIT => ShapeAddition::UnitAttribute,
                _ => ShapeAddition::ConstructorAttribute,
            };
            applied.push(added);
            continue;
        }
        added.sentence = count + appended.len();
        written.push_str(&format!("\n{indentation}{axiom}"));
        expected.modules[0].sentences.push(axiom.clone());
        appended.push(added);
    }
    if !appended.is_empty() {
        let last = sentence_spans
            .get(0, count.wrapping_sub(1))
            .ok_or_else(|| unfaithful("axioms to write after a module with no sentence"))?;
        insertions.push((last.end, written));
    }
    applied.sort_by_key(|added| added.sentence);
    applied.extend(appended);
    let text = write_checked(text, insertions, &expected)?;
    // Every axiom naming a symbol left is its functional axiom, its `functional{}()` read.
    let readings = applied
        .iter()
        .any(|added| {
            left.iter()
                .any(|left: &SymbolLeft| added.symbol.as_deref() == Some(left.symbol.as_str()))
        })
        .then_some(FUNCTIONAL_ATTRIBUTE_READING)
        .into_iter()
        .collect();
    Ok(KompileShaped {
        text,
        applied,
        skipped,
        left,
        contradictions,
        readings,
    })
}

/// Whether `sort` holds no sort variable.
fn is_ground(sort: &Sort) -> bool {
    let mut work = vec![sort];
    while let Some(sort) = work.pop() {
        match sort {
            Sort::Variable(_) => return false,
            Sort::Application { arguments, .. } => work.extend(arguments),
        }
    }
    true
}

/// The attribute `name{}()`.
fn mark(name: &str) -> Pattern {
    application(name, Vec::new())
}

fn application(name: &str, arguments: Vec<Pattern>) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: name.to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments,
    }
}

fn element(name: String, sort: &Sort) -> Pattern {
    Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name,
        sort: sort.clone(),
    })
}

/// `name(P0:S0, P1:S1, …)` over `arguments`, `P` the prefix.
fn applied_to(name: &str, arguments: &[Sort], prefix: &str) -> Pattern {
    application(
        name,
        arguments
            .iter()
            .enumerate()
            .map(|(position, sort)| element(format!("{prefix}{position}"), sort))
            .collect(),
    )
}

fn axiom(parameters: &[&str], pattern: Pattern, attribute_name: &str) -> Sentence {
    Sentence::Axiom {
        parameters: parameters.iter().map(|name| (*name).to_owned()).collect(),
        pattern: Box::new(pattern),
        attributes: Attributes(vec![mark(attribute_name)]),
    }
}

/// A symbol [`kompile_shape`] writes axioms for, in declaration order.
enum Declared<'a> {
    /// The constructor at this position of the constructors.
    Constructor(usize),
    /// A symbol given its functional axiom alone, with its sort parameters (sort variables; none
    /// named `R` for a total function): a function marked `total{}()`, or a symbol left at a
    /// hooked sort whose declaration carries `functional{}()`, whose axiom is that mark read by
    /// [`FUNCTIONAL_ATTRIBUTE_READING`].
    Functional {
        name: &'a str,
        parameters: &'a [Sort],
        arguments: &'a [Sort],
        sort: &'a Sort,
    },
    /// A function of `sort` marked `assoc{}()`, `idem{}()` or `unit{}(u())` (`unit` its unit
    /// `u()`): the law axioms its marks state, before its functional axiom if it is total.
    Laws {
        name: &'a str,
        sort: &'a Sort,
        assoc: bool,
        idem: bool,
        unit: Option<&'a Pattern>,
    },
}

/// The functional axiom of a symbol [`kompile_shape`] leaves at a hooked sort, the declaration at
/// `index` of `module`, where it carries `functional{}()`; `None` where it does not, and no mark
/// is added for it. The axiom is the mark itself read by [`FUNCTIONAL_ATTRIBUTE_READING`].
///
/// # Errors
///
/// [`FormRewriteError::Refused`], naming the declaration, where it carries `functional{}()` and
/// has a sort parameter that is no sort variable: the axiom binds its sort parameters, so it is
/// then not determined. A parameter named `R` is no obstacle: [`functional_axiom`] binds the
/// result sort with a name fresh against the parameters.
fn left_functional<'a>(
    module: &Module,
    index: usize,
    sentence: &'a Sentence,
) -> Result<Option<Declared<'a>>, FormRewriteError> {
    let Sentence::SymbolDeclaration {
        symbol,
        argument_sorts,
        result_sort,
        attributes,
        ..
    } = sentence
    else {
        return Err(unfaithful("a left symbol is no symbol declaration"));
    };
    if attribute(attributes, FUNCTIONAL).is_none() {
        return Ok(None);
    }
    if symbol
        .sort_parameters
        .iter()
        .any(|parameter| !matches!(parameter, Sort::Variable(_)))
    {
        return Err(FormRewriteError::Refused {
            module: module.name.clone(),
            sentence: index,
            reason: format!(
                "symbol {} is left at its hooked result sort and carries functional{{}}(), and \
                 one of its sort parameters is no sort variable, which its functional axiom \
                 cannot bind, so its functional axiom is not determined",
                symbol.name
            ),
        });
    }
    Ok(Some(Declared::Functional {
        name: symbol.name.as_str(),
        parameters: &symbol.sort_parameters,
        arguments: argument_sorts,
        sort: result_sort,
    }))
}

/// The laws a function's declaration, the sentence at `index` of `module`, states with its marks
/// `assoc{}()`, `idem{}()` and `unit{}(u())`; `None` where it carries none of them.
///
/// # Errors
///
/// [`FormRewriteError::Refused`], naming the declaration, where it carries one and is not of one
/// sort, `S × S → S` with no sort parameter, or where its unit is not `u()`, a constant the module
/// declares at `S` with no sort parameter: the law axioms kompile writes are then not determined.
fn function_laws<'a>(
    module: &'a Module,
    index: usize,
    sentence: &'a Sentence,
) -> Result<Option<Declared<'a>>, FormRewriteError> {
    let Sentence::SymbolDeclaration {
        symbol,
        argument_sorts,
        result_sort,
        attributes,
        ..
    } = sentence
    else {
        return Ok(None);
    };
    let assoc = attribute(attributes, ASSOC).is_some();
    let idem = attribute(attributes, IDEM).is_some();
    let unit = attribute(attributes, UNIT);
    if !(assoc || idem || unit.is_some()) {
        return Ok(None);
    }
    let refused = || {
        let laws: Vec<&str> = [(ASSOC, assoc), (IDEM, idem), (UNIT, unit.is_some())]
            .iter()
            .filter(|(_, carried)| *carried)
            .map(|(law, _)| *law)
            .collect();
        FormRewriteError::Refused {
            module: module.name.clone(),
            sentence: index,
            reason: format!(
                "function {} carries {}, whose law axioms kompile writes for a function of one \
                 sort, S × S → S with no sort parameter, and with a unit a constant declared at \
                 S, so its law axioms are not determined",
                symbol.name,
                laws.join(" and ")
            ),
        }
    };
    if !symbol.sort_parameters.is_empty()
        || !is_ground(result_sort)
        || *argument_sorts != [result_sort.clone(), result_sort.clone()]
    {
        return Err(refused());
    }
    let laws = |unit| {
        Ok(Some(Declared::Laws {
            name: symbol.name.as_str(),
            sort: result_sort,
            assoc,
            idem,
            unit,
        }))
    };
    let Some(unit) = unit else {
        return laws(None);
    };
    let Pattern::Application { arguments, .. } = unit else {
        return Err(refused());
    };
    let [
        constant @ Pattern::Application {
            symbol: constant_symbol,
            arguments: constant_arguments,
        },
    ] = arguments.as_slice()
    else {
        return Err(refused());
    };
    let declared = module.sentences.iter().any(|sentence| {
        matches!(sentence, Sentence::SymbolDeclaration {
                symbol: declared, argument_sorts, result_sort: sort, ..
            } if declared.name == constant_symbol.name
                && declared.sort_parameters.is_empty()
                && argument_sorts.is_empty()
                && sort == result_sort)
    });
    if !declared || !constant_symbol.sort_parameters.is_empty() || !constant_arguments.is_empty() {
        return Err(refused());
    }
    laws(Some(constant))
}

/// `axiom{R} \equals{S, R}(left, right) [attribute_name{}()]`.
fn equation(sort: &Sort, left: Pattern, right: Pattern, attribute_name: &str) -> Sentence {
    axiom(
        &["R"],
        Pattern::Equals {
            operand_sort: Box::new(sort.clone()),
            result_sort: Sort::Variable("R".to_owned()),
            left: Box::new(left),
            right: Box::new(right),
        },
        attribute_name,
    )
}

/// The law axioms of the function `name` of `sort`, in kompile's order (peano PEANO 123-125 for
/// `_List_`, 136-139 for `_Set_`):
///
/// - for `assoc`, `\equals{S, R}(f(f(K1, K2), K3), f(K1, f(K2, K3))) [assoc{}()]`;
/// - for `idem`, `\equals{S, R}(f(K, K), K) [idem{}()]`;
/// - for `unit` `u()`, `\equals{S, R}(f(K, u()), K) [unit{}()]`, then
///   `\equals{S, R}(f(u(), K), K) [unit{}()]`;
///
/// each `axiom{R}`, every variable at `S`.
fn law_axioms(
    name: &str,
    sort: &Sort,
    assoc: bool,
    idem: bool,
    unit: Option<&Pattern>,
) -> Vec<(Sentence, ShapeAddition)> {
    let k = |suffix: &str| element(format!("K{suffix}"), sort);
    let f = |left: Pattern, right: Pattern| application(name, vec![left, right]);
    let mut axioms = Vec::new();
    if assoc {
        axioms.push((
            equation(
                sort,
                f(f(k("1"), k("2")), k("3")),
                f(k("1"), f(k("2"), k("3"))),
                ASSOC,
            ),
            ShapeAddition::AssocAxiom,
        ));
    }
    if idem {
        axioms.push((
            equation(sort, f(k(""), k("")), k(""), IDEM),
            ShapeAddition::IdemAxiom,
        ));
    }
    if let Some(unit) = unit {
        axioms.push((
            equation(sort, f(k(""), unit.clone()), k(""), UNIT),
            ShapeAddition::UnitAxiom,
        ));
        axioms.push((
            equation(sort, f(unit.clone(), k("")), k(""), UNIT),
            ShapeAddition::UnitAxiom,
        ));
    }
    axioms
}

/// `axiom{R, P…} \exists{R}(Val:S, \equals{S, R}(Val:S, c{P…}(K0:S0, …))) [functional{}()]`, `P…`
/// the symbol's sort parameters, each a sort variable (k2lean/tests/fixtures/alias, module ALIAS,
/// sentence 263: `axiom{R, SortSort}` for `Lblite{SortSort}`). `R` is the axiom's own binder for
/// the result sort of `\exists` and `\equals`, which may be any sort; it is renamed `R0`, `R1`, …,
/// the first name no parameter has, where a parameter is named `R`, so it captures none.
fn functional_axiom(name: &str, parameters: &[Sort], arguments: &[Sort], sort: &Sort) -> Sentence {
    let variables: Vec<&str> = parameters
        .iter()
        .filter_map(|parameter| match parameter {
            Sort::Variable(name) => Some(name.as_str()),
            Sort::Application { .. } => None,
        })
        .collect();
    let binder = std::iter::once("R".to_owned())
        .chain((0..).map(|suffix| format!("R{suffix}")))
        .find(|candidate| !variables.contains(&candidate.as_str()))
        .expect("finitely many parameters leave a fresh name");
    let r = Sort::Variable(binder.clone());
    let value = Variable {
        kind: VariableKind::Element,
        name: "Val".to_owned(),
        sort: sort.clone(),
    };
    let mut bound = vec![binder.as_str()];
    bound.extend(variables);
    let mut applied = applied_to(name, arguments, "K");
    if let Pattern::Application { symbol, .. } = &mut applied {
        symbol.sort_parameters = parameters.to_vec();
    }
    axiom(
        &bound,
        Pattern::Exists {
            sort: r.clone(),
            variable: Box::new(value.clone()),
            body: Box::new(Pattern::Equals {
                operand_sort: Box::new(sort.clone()),
                result_sort: r,
                left: Box::new(Pattern::Variable(value)),
                right: Box::new(applied),
            }),
        },
        FUNCTIONAL,
    )
}

/// `axiom{} \implies{S}(\and{S}(c(X0, …), c(Y0, …)), c(\and{S0}(X0, Y0), …)) [constructor{}()]`.
fn injectivity_axiom(name: &str, arguments: &[Sort], sort: &Sort) -> Sentence {
    let meets = arguments
        .iter()
        .enumerate()
        .map(|(position, argument)| Pattern::And {
            sort: argument.clone(),
            arguments: vec![
                element(format!("X{position}"), argument),
                element(format!("Y{position}"), argument),
            ],
        })
        .collect();
    axiom(
        &[],
        Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(Pattern::And {
                sort: sort.clone(),
                arguments: vec![
                    applied_to(name, arguments, "X"),
                    applied_to(name, arguments, "Y"),
                ],
            }),
            right: Box::new(application(name, meets)),
        },
        CONSTRUCTOR,
    )
}

/// `axiom{} \not{S}(\and{S}(c(X0, …), d(Y0, …))) [constructor{}()]`.
fn no_confusion_axiom(first: (&str, &[Sort]), second: (&str, &[Sort]), sort: &Sort) -> Sentence {
    axiom(
        &[],
        Pattern::Not {
            sort: sort.clone(),
            argument: Box::new(Pattern::And {
                sort: sort.clone(),
                arguments: vec![
                    applied_to(first.0, first.1, "X"),
                    applied_to(second.0, second.1, "Y"),
                ],
            }),
        },
        CONSTRUCTOR,
    )
}

/// The names of one axiom's bound variables, as kompile gives them: a base name the first time it
/// is bound at a sort, `{base}V2`, `{base}V3`, … at each further sort, and the same name where a
/// base recurs at a sort it was bound at.
#[derive(Default)]
struct BoundNames {
    given: Vec<(String, Sort, String)>,
}

impl BoundNames {
    fn variable(&mut self, base: &str, sort: &Sort) -> Variable {
        let name = match self
            .given
            .iter()
            .find(|(given_base, given_sort, _)| given_base == base && given_sort == sort)
        {
            Some((_, _, name)) => name.clone(),
            None => {
                let earlier = self
                    .given
                    .iter()
                    .filter(|(given_base, _, _)| given_base == base)
                    .count();
                let name = if earlier == 0 {
                    base.to_owned()
                } else {
                    format!("{base}V{}", earlier + 1)
                };
                self.given
                    .push((base.to_owned(), sort.clone(), name.clone()));
                name
            }
        };
        Variable {
            kind: VariableKind::Element,
            name,
            sort: sort.clone(),
        }
    }
}

/// `axiom{} \or{S}(c(), \exists{S}(X0:S0, \exists{S}(X1:S1, d(X0, X1))), …,
/// \exists{S}(Val:A, inj{A, S}(Val:A)), …, \bottom{S}()) [constructor{}()]`, the variables named
/// by [`BoundNames`].
fn no_junk_axiom(constructors: &[(&str, &[Sort])], subsorts: &[&Sort], sort: &Sort) -> Sentence {
    let mut names = BoundNames::default();
    let mut disjuncts: Vec<Pattern> = Vec::new();
    for (name, arguments) in constructors {
        let variables: Vec<Variable> = arguments
            .iter()
            .enumerate()
            .map(|(position, argument)| names.variable(&format!("X{position}"), argument))
            .collect();
        let mut body = application(
            name,
            variables.iter().cloned().map(Pattern::Variable).collect(),
        );
        for variable in variables.into_iter().rev() {
            body = Pattern::Exists {
                sort: sort.clone(),
                variable: Box::new(variable),
                body: Box::new(body),
            };
        }
        disjuncts.push(body);
    }
    for subsort in subsorts {
        let variable = names.variable("Val", subsort);
        disjuncts.push(Pattern::Exists {
            sort: sort.clone(),
            variable: Box::new(variable.clone()),
            body: Box::new(injection(subsort, sort, Pattern::Variable(variable))),
        });
    }
    disjuncts.push(Pattern::Bottom { sort: sort.clone() });
    axiom(
        &[],
        Pattern::Or {
            sort: sort.clone(),
            arguments: disjuncts,
        },
        CONSTRUCTOR,
    )
}

/// The order kompile writes sorts in: by name (`SortB` before `SortBool`), then by arguments.
fn sort_key(sort: &Sort) -> (String, String) {
    let name = match sort {
        Sort::Application { name, .. } | Sort::Variable(name) => name.clone(),
    };
    (name, sort.to_string())
}

/// `inj{from, to}(argument)`.
fn injection(from: &Sort, to: &Sort, argument: Pattern) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: INJ.to_owned(),
            sort_parameters: vec![from.clone(), to.clone()],
        },
        arguments: vec![argument],
    }
}

/// Whether a declaration is kompile's sort injection, `symbol inj{From, To}(From) : To
/// [sortInjection{}()]` (its two sort parameters named as the text names them).
fn is_kompile_injection(
    hooked: bool,
    symbol: &Symbol,
    argument_sorts: &[Sort],
    result_sort: &Sort,
    attributes: &Attributes,
) -> bool {
    let [from @ Sort::Variable(first), to @ Sort::Variable(second)] =
        symbol.sort_parameters.as_slice()
    else {
        return false;
    };
    !hooked
        && symbol.name == INJ
        && first != second
        && argument_sorts == std::slice::from_ref(from)
        && result_sort == to
        && attributes.0 == [mark(SORT_INJECTION)]
}

/// `axiom{R} \exists{R}(Val:B, \equals{B, R}(Val:B, inj{A, B}(From:A))) [subsort{A, B}()]`.
fn subsort_axiom(subsort: &Sort, sort: &Sort) -> Sentence {
    let r = Sort::Variable("R".to_owned());
    let value = Variable {
        kind: VariableKind::Element,
        name: "Val".to_owned(),
        sort: sort.clone(),
    };
    Sentence::Axiom {
        parameters: vec!["R".to_owned()],
        pattern: Box::new(Pattern::Exists {
            sort: r.clone(),
            variable: Box::new(value.clone()),
            body: Box::new(Pattern::Equals {
                operand_sort: Box::new(sort.clone()),
                result_sort: r,
                left: Box::new(Pattern::Variable(value)),
                right: Box::new(injection(
                    subsort,
                    sort,
                    element("From".to_owned(), subsort),
                )),
            }),
        }),
        attributes: Attributes(vec![Pattern::Application {
            symbol: Symbol {
                name: SUBSORT.to_owned(),
                sort_parameters: vec![subsort.clone(), sort.clone()],
            },
            arguments: Vec::new(),
        }]),
    }
}

/// `axiom{S1, S2, S3, R} \equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1))
/// [simplification{}()]`, as kompile writes it in its module `INJ`
/// (k2lean/tests/fixtures/peano/definition.kore).
fn composition_axiom() -> Sentence {
    let [s1, s2, s3] = ["S1", "S2", "S3"].map(|name| Sort::Variable(name.to_owned()));
    let t = || element("T".to_owned(), &s1);
    axiom(
        &["S1", "S2", "S3", "R"],
        Pattern::Equals {
            operand_sort: Box::new(s3.clone()),
            result_sort: Sort::Variable("R".to_owned()),
            left: Box::new(injection(&s2, &s3, injection(&s1, &s2, t()))),
            right: Box::new(injection(&s1, &s3, t())),
        },
        SIMPLIFICATION,
    )
}

/// The strict subsort relation `module` states, closed under transitivity: each pair (subsort,
/// sort). `injection` is whether the module declares the sort injection as kompile does.
///
/// # Errors
///
/// [`FormRewriteError::Refused`], naming the axiom, where a `subsort{A, B}()` attribute is written
/// with no sort injection declared, on another axiom than the subsort axiom for `A` and `B`, or
/// with `A` and `B` not two sorts with no variable; where the relation has a cycle; or, with the
/// sort injection declared, where an axiom other than the composition axiom applies `inj` at a
/// pair of sorts not in the closure.
fn subsort_closure(
    module: &Module,
    injection: bool,
) -> Result<Vec<(Sort, Sort)>, FormRewriteError> {
    let refused = |sentence: usize, reason: String| FormRewriteError::Refused {
        module: module.name.clone(),
        sentence,
        reason,
    };
    let mut stated: Vec<(usize, Sort, Sort)> = Vec::new();
    for (index, sentence) in module.sentences.iter().enumerate() {
        let Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } = sentence
        else {
            continue;
        };
        for written in &attributes.0 {
            let Pattern::Application { symbol, arguments } = written else {
                continue;
            };
            if symbol.name != SUBSORT {
                continue;
            }
            let [subsort, sort] = symbol.sort_parameters.as_slice() else {
                return Err(refused(
                    index,
                    format!("its attribute {written} does not name two sorts"),
                ));
            };
            if !injection {
                return Err(refused(
                    index,
                    format!(
                        "it carries {written} but the text does not declare the sort injection \
                         as kompile does, so the subsort relation is not determined"
                    ),
                ));
            }
            if !arguments.is_empty() || !is_ground(subsort) || !is_ground(sort) || subsort == sort {
                return Err(refused(
                    index,
                    format!(
                        "its attribute {written} does not name two distinct sorts with no \
                         variable, so the subsort relation is not determined"
                    ),
                ));
            }
            let Sentence::Axiom {
                parameters: expected_parameters,
                pattern: expected_pattern,
                ..
            } = subsort_axiom(subsort, sort)
            else {
                return Err(unfaithful("a subsort axiom is another sentence"));
            };
            if *parameters != expected_parameters || *pattern != expected_pattern {
                return Err(refused(
                    index,
                    format!(
                        "it carries {written} but is not the subsort axiom kompile writes for \
                         it, `axiom{{R}} \\exists{{R}}(Val:B, \\equals{{B, R}}(Val:B, inj{{A, \
                         B}}(From:A)))`, so the subsort relation is not determined"
                    ),
                ));
            }
            stated.push((index, subsort.clone(), sort.clone()));
        }
    }
    let mut below: Vec<(Sort, Sort)> = Vec::new();
    for (_, subsort, sort) in &stated {
        if !below.contains(&(subsort.clone(), sort.clone())) {
            below.push((subsort.clone(), sort.clone()));
        }
    }
    loop {
        let mut through: Vec<(Sort, Sort)> = Vec::new();
        for (lower, middle) in &below {
            for (other, upper) in &below {
                let pair = (lower.clone(), upper.clone());
                if middle == other && !below.contains(&pair) && !through.contains(&pair) {
                    through.push(pair);
                }
            }
        }
        if through.is_empty() {
            break;
        }
        below.extend(through);
    }
    if let Some((index, subsort, _)) = stated
        .iter()
        .find(|(_, subsort, _)| below.contains(&(subsort.clone(), subsort.clone())))
    {
        return Err(refused(
            *index,
            format!(
                "the subsort axioms state a cycle through {subsort}, which no subsort relation \
                 kompile writes has"
            ),
        ));
    }
    if !injection {
        return Ok(below);
    }
    let Sentence::Axiom {
        parameters: composition_parameters,
        pattern: composition_pattern,
        ..
    } = composition_axiom()
    else {
        return Err(unfaithful("the composition axiom is another sentence"));
    };
    for (index, sentence) in module.sentences.iter().enumerate() {
        if matches!(sentence, Sentence::Axiom { parameters, pattern, .. }
            if *parameters == composition_parameters && *pattern == composition_pattern)
        {
            continue;
        }
        let mut work = sentence_patterns(sentence);
        while let Some(node) = work.pop() {
            if let Pattern::Application { symbol, .. } = node
                && symbol.name == INJ
            {
                let in_closure = match symbol.sort_parameters.as_slice() {
                    [subsort, sort] => below.contains(&(subsort.clone(), sort.clone())),
                    _ => false,
                };
                if !in_closure {
                    return Err(refused(
                        index,
                        format!(
                            "it applies {INJ}{{{}}} at a pair of sorts outside the subsort \
                             relation the text's subsort axioms state (closed under \
                             transitivity), so what the application denotes is not determined",
                            symbol
                                .sort_parameters
                                .iter()
                                .map(ToString::to_string)
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                    ));
                }
            }
            work.extend(children(node));
        }
    }
    Ok(below)
}

/// Whether a declaration is an anywhere symbol as kompile declares one: not hooked, marked
/// `anywhere{}()`, `functional{}()` and `injective{}()`, and carrying no other attribute but those
/// about how the symbol is written or where it came from (t197-overload-ctor sentence 135;
/// k2lean/tests/fixtures/overload, module OVERLOAD, sentences 284 and 285). So neither
/// `constructor{}()` nor `total{}()`, which kompile does not write on one, nor `function{}()` or
/// another mark of evaluation. Nor `cell{}()`: no text read here declares an anywhere symbol a
/// cell's, so that declaration is not one kompile is shown to write.
fn is_kompile_anywhere(hooked: bool, attributes: &Attributes) -> bool {
    !hooked
        && [ANYWHERE, FUNCTIONAL, INJECTIVE]
            .iter()
            .all(|name| attribute(attributes, name).is_some())
        && attributes.0.iter().all(|pattern| match pattern {
            Pattern::Application { symbol, .. } => {
                let name = symbol.name.as_str();
                name == ANYWHERE
                    || (name != TOTAL
                        && name != CELL
                        && CONSTRUCTOR_CONSISTENT_MARKS.contains(&name))
            }
            _ => false,
        })
}

/// The overload equation kompile writes where `overloading`, an anywhere symbol, is overloaded by
/// `overloaded`, as its parameters and pattern: `axiom{R} \equals{S, R}(f(A0, …), B)`, `S` the
/// sort of `f`, each `Ai` the variable `Ki` at the sort of `g`'s argument `i`, injected
/// `inj{Gi, Fi}(Ki:Gi)` where it differs from `f`'s, and `B` the application `g(K0, …)`, injected
/// into `S` where `g`'s sort differs (t197-overload-ctor sentence 264; k2lean/tests/fixtures/
/// overload, module OVERLOAD, sentences 3022 and 3023). `None` where the module does not declare
/// both with no sort parameter and the same arity.
fn overload_equation(
    module: &Module,
    overloading: &str,
    overloaded: &str,
) -> Option<(Vec<String>, Pattern)> {
    let declared = |name: &str| {
        module.sentences.iter().find_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                ..
            } if symbol.name == name && symbol.sort_parameters.is_empty() => {
                Some((argument_sorts.as_slice(), result_sort))
            }
            _ => None,
        })
    };
    overload_equation_declared(declared, overloading, overloaded)
}

/// [`overload_equation`], with each symbol's argument sorts and result sort read through
/// `declared`, which answers only for a symbol declared with no sort parameter: for a reader
/// whose declarations are spread over several modules (the boundary checker,
/// `super::boundary`).
pub(crate) fn overload_equation_declared<'d>(
    declared: impl Fn(&str) -> Option<(&'d [Sort], &'d Sort)>,
    overloading: &str,
    overloaded: &str,
) -> Option<(Vec<String>, Pattern)> {
    let (f_arguments, f_sort) = declared(overloading)?;
    let (g_arguments, g_sort) = declared(overloaded)?;
    if f_arguments.len() != g_arguments.len() {
        return None;
    }
    let arguments = f_arguments
        .iter()
        .zip(g_arguments)
        .enumerate()
        .map(|(position, (f_argument, g_argument))| {
            let variable = element(format!("K{position}"), g_argument);
            if f_argument == g_argument {
                variable
            } else {
                injection(g_argument, f_argument, variable)
            }
        })
        .collect();
    let applied = applied_to(overloaded, g_arguments, "K");
    let right = if f_sort == g_sort {
        applied
    } else {
        injection(g_sort, f_sort, applied)
    };
    Some((
        vec!["R".to_owned()],
        Pattern::Equals {
            operand_sort: Box::new(f_sort.clone()),
            result_sort: Sort::Variable("R".to_owned()),
            left: Box::new(application(overloading, arguments)),
            right: Box::new(right),
        },
    ))
}

/// `module`'s overload equations, each as its position, `f` and `g`: the axioms whose
/// `symbol-overload{}(f(), g())` attribute names an anywhere symbol of `anywhere` as `f`, the
/// overloading symbol, each the equation [`overload_equation`] gives for `f` and `g`, in sentence
/// order. Kompile writes that equation beside the
/// constructor axioms of `f` (t197-overload-ctor sentences 246-248 and 264), so it is not refused
/// as an equation of constructor applications.
///
/// # Errors
///
/// [`FormRewriteError::Refused`], naming the axiom, where an attribute names an anywhere symbol and
/// the axiom is not that equation; or where it names a constructor of `constructors` not marked
/// anywhere as `f`: the overload equates `f`'s applications at arguments of subsorts with `g`'s,
/// so `f` is evaluated (kompile marks it `anywhere`), and the text is not kompile's.
fn overload_equations<'a>(
    module: &'a Module,
    constructors: &[(usize, &str, &[Sort], &Sort)],
    anywhere: &[&str],
) -> Result<Vec<(usize, &'a str, &'a str)>, FormRewriteError> {
    let mut equations = Vec::new();
    for (index, sentence) in module.sentences.iter().enumerate() {
        let Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } = sentence
        else {
            continue;
        };
        let Some(Pattern::Application { arguments, .. }) = attribute(attributes, SYMBOL_OVERLOAD)
        else {
            continue;
        };
        let Some(Pattern::Application { symbol, .. }) = arguments.first() else {
            continue;
        };
        if anywhere.contains(&symbol.name.as_str()) {
            let overloaded = match arguments.get(1) {
                Some(Pattern::Application {
                    symbol: overloaded, ..
                }) => Some(overloaded.name.as_str()),
                _ => None,
            };
            if let Some(overloaded) = overloaded
                && overload_equation(module, &symbol.name, overloaded)
                    .is_some_and(|(p, q)| &p == parameters && q == **pattern)
            {
                equations.push((index, symbol.name.as_str(), overloaded));
                continue;
            }
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "its symbol-overload attribute names anywhere symbol {} as overloaded by \
                     another symbol, but its pattern is not the overload equation kompile writes \
                     for the pair, `axiom{{R}} \\equals{{S, R}}(f(K0, …), g(K0, …))` with inj on \
                     each argument and on g's application whose sort differs from f's, so what \
                     it states of {} is not determined",
                    symbol.name, symbol.name
                ),
            });
        }
        if constructors
            .iter()
            .any(|(_, name, _, _)| *name == symbol.name)
        {
            return Err(FormRewriteError::Refused {
                module: module.name.clone(),
                sentence: index,
                reason: format!(
                    "its symbol-overload attribute names constructor {} as the overloading \
                     symbol, whose applications an overload equates with another symbol's, \
                     which the constructor axioms kompile writes would contradict",
                    symbol.name
                ),
            });
        }
    }
    Ok(equations)
}

/// The names of the sorts of the domain values `\dv{S}(…)` the definition writes anywhere.
fn domain_value_sorts(definition: &Definition) -> Vec<&str> {
    let mut found = Vec::new();
    for module in &definition.modules {
        for sentence in &module.sentences {
            let mut work = sentence_patterns(sentence);
            while let Some(node) = work.pop() {
                if let Pattern::DomainValue {
                    sort: Sort::Application { name, .. },
                    ..
                } = node
                {
                    found.push(name.as_str());
                }
                work.extend(children(node));
            }
        }
    }
    found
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

/// How a symbol declaration's own keyword and attributes classify it.
enum SymbolClass {
    /// Marked `function{}()`.
    Function,
    /// Marked `constructor{}()` (`marked`), or carrying only attributes a free constructor is
    /// consistent with.
    Constructor { marked: bool },
    /// Neither, and a mark of its own (named) shows its applications are evaluated.
    Evaluated(String),
    /// Neither, and carrying the attributes listed, which the classification does not know.
    Unknown(Vec<String>),
}

/// The class of a symbol declaration with keyword `hooked-symbol` (when `hooked`) and
/// `attributes`, as [`mark_free_constructors`] documents it.
fn symbol_class(hooked: bool, attributes: &Attributes) -> SymbolClass {
    if attribute(attributes, FUNCTION).is_some() {
        return SymbolClass::Function;
    }
    if attribute(attributes, CONSTRUCTOR).is_some() {
        return SymbolClass::Constructor { marked: true };
    }
    let evaluated = if hooked {
        Some("hooked-symbol".to_owned())
    } else {
        attribute_names(attributes)
            .find(|name| EVALUATED_MARKS.contains(name))
            .map(str::to_owned)
    };
    if let Some(mark) = evaluated {
        return SymbolClass::Evaluated(mark);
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
    if unknown.is_empty() {
        SymbolClass::Constructor { marked: false }
    } else {
        SymbolClass::Unknown(unknown)
    }
}

/// The refusal of a declaration marked neither function nor constructor that carries `unknown`.
fn unknown_marks(
    module: &str,
    sentence: usize,
    symbol: &str,
    unknown: &[String],
) -> FormRewriteError {
    FormRewriteError::Refused {
        module: module.to_owned(),
        sentence,
        reason: format!(
            "symbol {symbol} is marked neither function nor constructor and carries {}, which \
             this classification does not know, so whether it is evaluated or a free constructor \
             is not determined",
            unknown.join(", ")
        ),
    }
}

/// Refuses the text where a symbol of `marked` (each with its declaration's module and position)
/// heads an operand of an `\equals` on the spine of one of its axioms, naming the axiom and the
/// declaration; the reason describes the symbol as `class` and ends with `consequence`. An
/// equation one operand of which is headed by a symbol of `evaluated` (marked `function`, or left
/// for a mark of evaluation) is about that symbol's value, which a constructor application may
/// be, and is not refused. Nor is an axiom of `exempt` (its module's name and its position).
fn refuse_equated(
    definition: &Definition,
    marked: &[(&str, usize, &str)],
    evaluated: &[&str],
    exempt: &[(&str, usize)],
    class: &str,
    consequence: &str,
) -> Result<(), FormRewriteError> {
    if marked.is_empty() {
        return Ok(());
    }
    let first = equated_sites(
        &definition.modules,
        |name| marked.iter().any(|(_, _, marked)| *marked == name),
        |name| evaluated.contains(&name),
        |module, index| exempt.contains(&(module, index)),
    )
    .into_iter()
    .next();
    let Some(site) = first else {
        return Ok(());
    };
    let (declared_module, declared_sentence, _) = marked
        .iter()
        .find(|(_, _, name)| *name == site.symbol)
        .ok_or_else(|| unfaithful("an equated site names a symbol not marked"))?;
    Err(FormRewriteError::Refused {
        module: site.module.to_owned(),
        sentence: site.sentence,
        reason: format!(
            "it equates applications of {} (declared at sentence {declared_sentence} of module \
             {declared_module:?}, {class}) with another pattern, so the text treats the symbol as \
             evaluated, and {consequence}",
            site.symbol
        ),
    })
}

/// One operand of an `\equals` on an axiom's spine headed by a marked symbol ([`equated_sites`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct EquatedSite<'a> {
    /// The module holding the axiom.
    pub module: &'a str,
    /// The axiom's position among the module's sentences, from 0, every kind counted.
    pub sentence: usize,
    /// The marked symbol heading the operand.
    pub symbol: &'a str,
}

/// Each place an axiom of `modules` equates an application of a symbol `marked` selects with
/// another pattern, in module order, sentence order and, within an axiom, the order the spine is
/// walked: an operand of an `\equals` reached from the axiom's pattern through the operands of
/// `\and` and the right side of `\implies`, headed by a marked symbol. An `\equals` one operand
/// of which is headed by a symbol `evaluated` selects is about that symbol's value, which an
/// application of a marked symbol may be, and gives no site. Nor does an axiom `exempt` selects
/// (its module's name and its position). Shared by [`refuse_equated`] (its first site) and the
/// boundary checker (`super::boundary`, every site).
pub(crate) fn equated_sites<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    marked: impl Fn(&str) -> bool,
    evaluated: impl Fn(&str) -> bool,
    exempt: impl Fn(&str, usize) -> bool,
) -> Vec<EquatedSite<'a>> {
    let mut sites = Vec::new();
    for module in modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if exempt(module.name.as_str(), index) {
                continue;
            }
            let mut work: Vec<&Pattern> = vec![pattern];
            while let Some(node) = work.pop() {
                match node {
                    Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
                    Pattern::Implies { right, .. } => work.push(&**right),
                    Pattern::Equals { left, right, .. } => {
                        let headed_by_evaluated = |operand: &Pattern| {
                            matches!(operand, Pattern::Application { symbol, .. }
                                if evaluated(symbol.name.as_str()))
                        };
                        if headed_by_evaluated(left) || headed_by_evaluated(right) {
                            continue;
                        }
                        for operand in [left, right] {
                            let Pattern::Application { symbol, .. } = &**operand else {
                                continue;
                            };
                            if marked(symbol.name.as_str()) {
                                sites.push(EquatedSite {
                                    module: module.name.as_str(),
                                    sentence: index,
                                    symbol: symbol.name.as_str(),
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    sites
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

/// Whether `pattern` is a requires clause at `sort`: `\equals{T,sort}(c, \dv{T}("true"))`.
fn is_requires_clause(pattern: &Pattern, sort: &Sort) -> bool {
    match pattern {
        Pattern::Equals {
            result_sort, right, ..
        } => {
            result_sort == sort
                && matches!(&**right, Pattern::DomainValue { value, .. } if value.as_bytes() == b"true")
        }
        _ => false,
    }
}

/// Where `side`'s requires clause is, if `side` is `\and{sort}(φ0, φ1)` (two operands) of which
/// exactly one is a requires clause ([`is_requires_clause`]): its position, 0 or 1.
fn requires_operand(side: &Pattern, sort: &Sort) -> Option<usize> {
    let Pattern::And {
        sort: and_sort,
        arguments,
    } = side
    else {
        return None;
    };
    if and_sort != sort || arguments.len() != 2 {
        return None;
    }
    match (
        is_requires_clause(&arguments[0], sort),
        is_requires_clause(&arguments[1], sort),
    ) {
        (true, false) => Some(0),
        (false, true) => Some(1),
        _ => None,
    }
}

/// The byte range of the text from the start of token `first` to the end of token `last`.
fn byte_range(tokens: &[Token<'_>], (first, last): (usize, usize)) -> Range<usize> {
    tokens[first].offset..tokens[last].offset + tokens[last].text.len()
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

/// The sort of the rewrite at `path` in `pattern`, and the first and last token of each of its two
/// sides, found by walking the tokens from `start`, the axiom pattern's first token, beside the
/// parsed pattern.
fn rewrite_sides(
    pattern: &Pattern,
    path: &[usize],
    tokens: &[Token<'_>],
    start: usize,
) -> Result<(Sort, [(usize, usize); 2]), FormRewriteError> {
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
    Ok((sort.clone(), [operands[0], operands[1]]))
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
    insertions: Vec<(usize, String)>,
    expected: &Definition,
) -> Result<String, FormRewriteError> {
    let edits = insertions
        .into_iter()
        .map(|(offset, inserted)| (offset..offset, inserted))
        .collect();
    write_edits_checked(text, edits, expected)
}

/// `text` with each edit's byte range replaced by its string, checked to parse as `expected`. The
/// ranges must not overlap. Edits with one start are written in the order given, an empty range
/// (an insertion) before a range it begins.
fn write_edits_checked(
    text: &str,
    mut edits: Vec<(Range<usize>, String)>,
    expected: &Definition,
) -> Result<String, FormRewriteError> {
    if edits.is_empty() {
        return Ok(text.to_owned());
    }
    edits.sort_by_key(|(range, _)| (range.start, range.end));
    let extra: usize = edits.iter().map(|(_, written)| written.len()).sum();
    let mut output = String::with_capacity(text.len() + extra);
    let mut cursor = 0;
    for (range, written) in &edits {
        if range.start < cursor || range.end < range.start || range.end > text.len() {
            return Err(unfaithful("two edits of the text overlap"));
        }
        output.push_str(&text[cursor..range.start]);
        output.push_str(written);
        cursor = range.end;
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

// ---------------------------------------------------------------------------------------------
// Named identities.
//
// Each rewrite below changes a text's form by one or two named matching-logic identities, and
// only there: [`name_left_side_tops`], [`terminate_equation_arguments`],
// [`bind_membership_variables`] and [`drop_unapplied_aliases`]. Each identity is an equality of
// denotations under every valuation in every model (or, for the fresh variable and the dropped
// alias, an equality of the models an axiom or a text has), argued at its [`Identity`] variant.
// Replacing a subpattern by one of the same denotation under every valuation leaves every
// pattern around it denoting what it denoted (each connective's denotation is a function of its
// operands'), so the text states what it stated. Each reports every place it applied an identity,
// naming the identity, and, as the rewrites above, writes only the bytes of the change and checks
// that the text written reads back as the input with exactly those changes.

/// A matching-logic identity a rewrite of this section applies, by name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Identity {
    /// `c(…, \top{S}(), …)` ≡ `∃V:S. c(…, V, …)`, `V` a fresh element variable, written on a
    /// rule's left side as the free variable `V`.
    ///
    /// The identity: an application denotes the union of its symbol's values over the elements its
    /// arguments denote, so `c(…, \top{S}(), …)`, whose argument denotes every element of `S`
    /// (kk:t124-rule-lhs-top, settled), denotes the union over every element `v` of `S` of
    /// `c(…, v, …)`, which is what `∃V:S. c(…, V, …)` denotes when `V` is free nowhere else.
    /// An enclosing application and an enclosing `\and` with an operand in which `V` is not free
    /// each distribute over that union, so a left side `L[\top{S}()]` denotes what `∃V. L[V]`
    /// denotes.
    ///
    /// The step to the free variable, which takes care: `\rewrites{S}(φ, ψ)` reads `φ → \next ψ`,
    /// and `(∃V. φ) → χ` denotes what `∀V. (φ → χ)` denotes where `V` is not free in `χ` (an
    /// implication's complement of a union is the intersection of the complements). `V` occurs
    /// nowhere else in the axiom, so the `∀V` moves out through the spine's `\and` operands and the
    /// right operand of its `\implies`, to the axiom's whole pattern. An axiom holds in a model
    /// where its pattern denotes the whole carrier under every valuation, and `∀V. α` does so
    /// exactly where `α` does under every value of `V`. So the axiom with `\rewrites{S}(L[V], ψ)`,
    /// `V` free and occurring once, holds in exactly the models where the axiom with
    /// `\rewrites{S}(L[\top{S}()], ψ)` holds, with no explicit `∃` written. This holds on a left
    /// side only: on a right side `V` would stand free beside `\next`, and the ∃ would not move.
    TopArgumentFreshVariable,
    /// `\and{S}(\top{S}(), φ)` ≡ `φ`: `\top{S}()` denotes the whole carrier of `S`, `\and{S}`
    /// intersection, and the carrier intersected with what `φ` denotes is what `φ` denotes.
    AndTopLeftUnit,
    /// `\and{S}(φ, \top{S}())` ≡ `φ`, by the same argument with the operands exchanged.
    AndTopRightUnit,
    /// `\in{S, R}(X, P)` ≡ `\in{S, R}(X, \and{S}(P, X))`, `X` an element variable. Under a
    /// valuation `X` denotes one element `x`; `\in{S, R}(X, Q)` denotes the whole carrier of `R`
    /// where `x` is in what `Q` denotes and nothing otherwise; and `x` is in what `\and{S}(P, X)`
    /// denotes (what `P` denotes, intersected with `{x}`) exactly where it is in what `P` denotes.
    MembershipAsPattern,
    /// An alias declaration that no pattern applies, dropped. An alias declares a name whose
    /// every use is an application, which abbreviates the alias's right side at the arguments
    /// given; it states nothing of the theory's symbols. Where no pattern of the text applies it
    /// (every sentence's patterns and attributes, other aliases' sides, the modules' and the
    /// definition's attributes, and the patterns the caller names, such as a start), every
    /// pattern reads as it read, and the text without the declaration has the models it had.
    UnappliedAliasDropped,
}

impl Identity {
    /// The identity's name in reports.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::TopArgumentFreshVariable => "top-argument-fresh-variable",
            Self::AndTopLeftUnit => "and-top-left-unit",
            Self::AndTopRightUnit => "and-top-right-unit",
            Self::MembershipAsPattern => "membership-as-pattern",
            Self::UnappliedAliasDropped => "unapplied-alias-dropped",
        }
    }

    /// The identity as an equation, for reports.
    #[must_use]
    pub fn statement(self) -> &'static str {
        match self {
            Self::TopArgumentFreshVariable => {
                "c(..., \\top{S}(), ...) = \\exists V:S. c(..., V, ...), V fresh; on a rule's left side V is written free"
            }
            Self::AndTopLeftUnit => "\\and{S}(\\top{S}(), P) = P",
            Self::AndTopRightUnit => "\\and{S}(P, \\top{S}()) = P",
            Self::MembershipAsPattern => {
                "\\in{S, R}(X, P) = \\in{S, R}(X, \\and{S}(P, X)), X an element variable"
            }
            Self::UnappliedAliasDropped => "an alias that no pattern applies is dropped",
        }
    }
}

/// One place a rewrite of this section applied an [`Identity`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IdentityApplied {
    /// The module holding the sentence.
    pub module: String,
    /// The sentence's position among the module's sentences in the input, from 0, every kind
    /// counted.
    pub sentence: usize,
    pub identity: Identity,
    /// The sort at which it applied, as KORE writes it: the `\top`'s, the `\and`'s, the `\in`'s
    /// operand sort, or the alias's result sort.
    pub sort: String,
    /// The variable it wrote (`V:S`, `X:S`, as KORE writes it) or the alias it dropped; `None`
    /// for a unit law.
    pub name: Option<String>,
}

/// `text`, a KORE definition, with each `\top{S}()` that is an argument of an application on the
/// left side of a rewrite written as a fresh element variable `V:S`
/// ([`Identity::TopArgumentFreshVariable`]), and each two-operand `\and{S}` with a `\top{S}()`
/// operand that is such an argument written as its other operand ([`Identity::AndTopLeftUnit`],
/// [`Identity::AndTopRightUnit`]), every other byte unchanged.
///
/// The rewrites are those [`wrap_rewrite_sides`] reaches (the spine of each axiom). From a left
/// side, the walk goes through the operands of an `\and` and the arguments of an application, and
/// nowhere else: a union distributes over those two and over no `\not`, binder or predicate. An
/// `\and` that is a side or an operand of a side's `\and` (a requires clause, the wrap's own
/// `\and{S}(\top{S}(), φ)`) is not an argument and is never touched. Each `\top` gets its own
/// variable, named `VarTop` and a number, absent from the axiom, bound or free: `c(\top, \top)` is
/// `∃V. ∃W. c(V, W)`, never `c(V, V)`. Right sides, equations and claims are not touched, and an
/// axiom with a `\rewrites` off its spine is left as it is (the wrap refuses it).
///
/// # Errors
///
/// A text that does not parse, and [`FormRewriteError::Unfaithful`].
pub fn name_left_side_tops(text: &str) -> Result<Rewritten<IdentityApplied>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let tokens = lex_parsed(text)?;
    let mut expected = definition.clone();
    let mut edits = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Ok(rewrites) = spine_rewrites(pattern) else {
                continue;
            };
            if rewrites.is_empty() {
                continue;
            }
            let start = pattern_start_token(&spans, &tokens, module_position, index)?;
            let mut tops = LeftSideTops {
                text,
                tokens: &tokens,
                used: pattern
                    .variables()
                    .into_iter()
                    .map(|variable| variable.name)
                    .collect(),
                next: 0,
                edits: &mut edits,
                applied: &mut applied,
                module: &module.name,
                sentence: index,
            };
            let Sentence::Axiom {
                pattern: expected_pattern,
                ..
            } = &mut expected.modules[module_position].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            for path in &rewrites {
                let (_, [(left_head, _), _]) = rewrite_sides(pattern, path, &tokens, start)?;
                let Pattern::Rewrites { left, .. } = node_mut(expected_pattern, path)? else {
                    return Err(unfaithful("the path does not end at a rewrite"));
                };
                let written = tops.side(left, left_head)?;
                **left = written;
            }
        }
    }
    let text = write_edited_checked(text, edits, &expected)?;
    Ok(Rewritten { text, applied })
}

/// The walk of one axiom's left sides for [`name_left_side_tops`].
struct LeftSideTops<'a, 't> {
    text: &'a str,
    tokens: &'a [Token<'t>],
    /// Every variable name of the axiom, and each one this walk wrote.
    used: std::collections::BTreeSet<String>,
    next: usize,
    edits: &'a mut Vec<(Range<usize>, String)>,
    applied: &'a mut Vec<IdentityApplied>,
    module: &'a str,
    sentence: usize,
}

impl LeftSideTops<'_, '_> {
    /// `node`, a side or an operand of a side's `\and`, whose first token is `head`, as written.
    fn side(&mut self, node: &Pattern, head: usize) -> Result<Pattern, FormRewriteError> {
        match node {
            Pattern::And { sort, arguments } => {
                let heads = child_heads(node, self.tokens, head)?;
                let mut written = Vec::with_capacity(arguments.len());
                for (argument, head) in arguments.iter().zip(heads) {
                    written.push(self.side(argument, head)?);
                }
                Ok(Pattern::And {
                    sort: sort.clone(),
                    arguments: written,
                })
            }
            Pattern::Application { .. } => self.application(node, head),
            _ => Ok(node.clone()),
        }
    }

    fn application(&mut self, node: &Pattern, head: usize) -> Result<Pattern, FormRewriteError> {
        let Pattern::Application { symbol, arguments } = node else {
            return Err(unfaithful("not an application"));
        };
        let heads = child_heads(node, self.tokens, head)?;
        let mut written = Vec::with_capacity(arguments.len());
        for (argument, head) in arguments.iter().zip(heads) {
            written.push(self.argument(argument, head)?);
        }
        Ok(Pattern::Application {
            symbol: symbol.clone(),
            arguments: written,
        })
    }

    /// `node`, an argument of an application, whose first token is `head`, as written.
    fn argument(&mut self, node: &Pattern, head: usize) -> Result<Pattern, FormRewriteError> {
        match node {
            Pattern::And { sort, arguments }
                if arguments.len() == 2
                    && (is_top_at(&arguments[0], sort) || is_top_at(&arguments[1], sort)) =>
            {
                let (keep, identity) = if is_top_at(&arguments[0], sort) {
                    (1, Identity::AndTopLeftUnit)
                } else {
                    (0, Identity::AndTopRightUnit)
                };
                let operands = operand_tokens(self.tokens, head, TokenKind::MlAnd, 2)?;
                let last = pattern_last_token(self.tokens, head)?;
                let (kept_first, kept_last) = operands[keep];
                self.edits.push((
                    byte_start(self.tokens, head)..byte_start(self.tokens, kept_first),
                    String::new(),
                ));
                self.edits.push((
                    byte_end(self.tokens, kept_last)..byte_end(self.tokens, last),
                    String::new(),
                ));
                self.applied.push(IdentityApplied {
                    module: self.module.to_owned(),
                    sentence: self.sentence,
                    identity,
                    sort: sort.to_string(),
                    name: None,
                });
                self.argument(&arguments[keep], kept_first)
            }
            Pattern::Top { sort } => {
                let name = self.fresh();
                let last = pattern_last_token(self.tokens, head)?;
                // The sort's own bytes, as the `\top` wrote them between its braces.
                let sort_bytes =
                    &self.text[byte_end(self.tokens, head + 1)..byte_start(self.tokens, last - 2)];
                let written = format!("{name}:{sort_bytes}");
                self.edits.push((
                    byte_start(self.tokens, head)..byte_end(self.tokens, last),
                    written.clone(),
                ));
                self.applied.push(IdentityApplied {
                    module: self.module.to_owned(),
                    sentence: self.sentence,
                    identity: Identity::TopArgumentFreshVariable,
                    sort: sort.to_string(),
                    name: Some(written),
                });
                Ok(Pattern::Variable(Variable {
                    kind: VariableKind::Element,
                    name,
                    sort: sort.clone(),
                }))
            }
            Pattern::Application { .. } => self.application(node, head),
            _ => Ok(node.clone()),
        }
    }

    fn fresh(&mut self) -> String {
        loop {
            let name = format!("VarTop{}", self.next);
            self.next += 1;
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }
}

/// `text`, a KORE definition, with the argument conjunction of each function equation ended by
/// `\top`: where the conjunction's last conjunct is a bare `\in{S, R}(…)`, it is written
/// `\and{R}(\in{S, R}(…), \top{R}())` ([`Identity::AndTopRightUnit`], read right to left), every
/// other byte unchanged.
///
/// A function equation here is an axiom whose pattern is `\implies{R}(premise, \equals{S, R}(c(…),
/// ψ))`, and its argument conjunction is the second operand of `premise` where `premise` is a
/// two-operand `\and`, or of that operand's second operand where `premise`'s first operand is a
/// `\not` and its second a two-operand `\and` (the premise of an `owise` equation). The
/// conjunction's conjuncts are found along the right operands of two-operand `\and`s whose left
/// operand is an `\in`.
///
/// # Errors
///
/// A text that does not parse, and [`FormRewriteError::Unfaithful`].
pub fn terminate_equation_arguments(
    text: &str,
) -> Result<Rewritten<IdentityApplied>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let tokens = lex_parsed(text)?;
    let mut expected = definition.clone();
    let mut edits = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Some(equation) = equation_parts(pattern) else {
                continue;
            };
            let Some(tail) = equation.tail else {
                continue;
            };
            let Pattern::In { result_sort, .. } = node_at(pattern, &tail)? else {
                return Err(unfaithful("the chain's tail is no \\in"));
            };
            let start = pattern_start_token(&spans, &tokens, module_position, index)?;
            let head = head_at(pattern, &tail, &tokens, start)?;
            let last = pattern_last_token(&tokens, head)?;
            edits.push((
                byte_start(&tokens, head)..byte_start(&tokens, head),
                format!("\\and{{{result_sort}}}("),
            ));
            edits.push((
                byte_end(&tokens, last)..byte_end(&tokens, last),
                format!(", \\top{{{result_sort}}}())"),
            ));
            let Sentence::Axiom {
                pattern: expected_pattern,
                ..
            } = &mut expected.modules[module_position].sentences[index]
            else {
                return Err(unfaithful("the copied definition has another sentence"));
            };
            let target = node_at_mut(expected_pattern, &tail)?;
            let inner = std::mem::replace(
                target,
                Pattern::Top {
                    sort: result_sort.clone(),
                },
            );
            *target = Pattern::And {
                sort: result_sort.clone(),
                arguments: vec![
                    inner,
                    Pattern::Top {
                        sort: result_sort.clone(),
                    },
                ],
            };
            applied.push(IdentityApplied {
                module: module.name.clone(),
                sentence: index,
                identity: Identity::AndTopRightUnit,
                sort: result_sort.to_string(),
                name: None,
            });
        }
    }
    let text = write_edited_checked(text, edits, &expected)?;
    Ok(Rewritten { text, applied })
}

/// `text`, a KORE definition, with each conjunct `\in{S, R}(X, P)` of a function equation's
/// argument conjunction (as [`terminate_equation_arguments`] finds them, the tail included),
/// `X` an element variable that is free in the equation's right operand (`ψ` of
/// `\equals{S, R}(c(…), ψ)`) or in the premise's requires operand, written
/// `\in{S, R}(X, \and{S}(P, X))` ([`Identity::MembershipAsPattern`]), every other byte unchanged.
/// A `P` in which `X` is free (among them `P` that is `X`, and `\and{S}(P′, X)` written already)
/// is left as is. A use of `X` in the equation's left operand `c(…)` alone, or in the premise's
/// `\not` (an `owise` equation's), does not count.
///
/// The rewrite rests on the matching-logic law, not on a measurement. For an element variable
/// `X`, `\and{S}(P, X)` denotes `P ∩ {X}`, so `X ∈ P ∩ {X}` exactly where `X ∈ P`. The empirical
/// check a8's card asks for, a backend answering the original and the rewritten text alike, is
/// weak at the two controls it was made at (c24, c840; the controls this reaches now are pinned
/// in k-rust-napi's tests/form_rewrites.rs). The Haskell leg refuses both texts alike
/// (it cannot hold a constrained final), so the agreement compares two refusals. A comparison of
/// the raw solutions is owed once that leg can hold a constrained final.
///
/// # Errors
///
/// A text that does not parse, and [`FormRewriteError::Unfaithful`].
pub fn bind_membership_variables(
    text: &str,
) -> Result<Rewritten<IdentityApplied>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let tokens = lex_parsed(text)?;
    let mut expected = definition.clone();
    let mut edits = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Some(equation) = equation_parts(pattern) else {
                continue;
            };
            let mut needed = node_at(pattern, &equation.right)?.free_variables();
            needed.extend(node_at(pattern, &equation.requires)?.free_variables());
            let mut start = None;
            for path in equation.members.iter().chain(&equation.tail) {
                let Pattern::In {
                    operand_sort,
                    left,
                    right,
                    ..
                } = node_at(pattern, path)?
                else {
                    return Err(unfaithful("a chain's conjunct is no \\in"));
                };
                let Pattern::Variable(variable) = &**left else {
                    continue;
                };
                if variable.kind != VariableKind::Element
                    || !needed.contains(variable)
                    || right.free_variables().contains(variable)
                {
                    continue;
                }
                let start = match start {
                    Some(start) => start,
                    None => *start.insert(pattern_start_token(
                        &spans,
                        &tokens,
                        module_position,
                        index,
                    )?),
                };
                let head = head_at(pattern, path, &tokens, start)?;
                let operands = operand_tokens(&tokens, head, TokenKind::MlIn, 2)?;
                let (variable_first, variable_last) = operands[0];
                let (set_first, set_last) = operands[1];
                let variable_bytes =
                    &text[byte_start(&tokens, variable_first)..byte_end(&tokens, variable_last)];
                edits.push((
                    byte_start(&tokens, set_first)..byte_start(&tokens, set_first),
                    format!("\\and{{{operand_sort}}}("),
                ));
                edits.push((
                    byte_end(&tokens, set_last)..byte_end(&tokens, set_last),
                    format!(", {variable_bytes})"),
                ));
                let Sentence::Axiom {
                    pattern: expected_pattern,
                    ..
                } = &mut expected.modules[module_position].sentences[index]
                else {
                    return Err(unfaithful("the copied definition has another sentence"));
                };
                let Pattern::In {
                    right: expected_right,
                    ..
                } = node_at_mut(expected_pattern, path)?
                else {
                    return Err(unfaithful("a chain's conjunct is no \\in"));
                };
                let inner = std::mem::replace(
                    &mut **expected_right,
                    Pattern::Top {
                        sort: (**operand_sort).clone(),
                    },
                );
                **expected_right = Pattern::And {
                    sort: (**operand_sort).clone(),
                    arguments: vec![inner, Pattern::Variable(variable.clone())],
                };
                applied.push(IdentityApplied {
                    module: module.name.clone(),
                    sentence: index,
                    identity: Identity::MembershipAsPattern,
                    sort: operand_sort.to_string(),
                    name: Some(variable_bytes.to_owned()),
                });
            }
        }
    }
    let text = write_edited_checked(text, edits, &expected)?;
    Ok(Rewritten { text, applied })
}

/// `text`, a KORE definition, with each alias declaration dropped whose right side holds a
/// `\mu`, `\nu` or `\next` and which no pattern applies ([`Identity::UnappliedAliasDropped`]),
/// every other byte unchanged. `also` are pattern texts read with the definition, such as a
/// start: an alias one of them applies is kept.
///
/// Applied means: an application (plain or `\left-assoc`/`\right-assoc`) of the alias's name in
/// any pattern of the definition (every sentence's patterns and attributes, every other alias's
/// sides, its own right side, the modules' and the definition's attributes) or of `also`; only the
/// alias's own left side, which declares it, does not count. The sentence is removed with its
/// line where nothing else is written on that line, else its bytes alone; positions of the
/// module's later sentences are to be taken from the text written.
///
/// # Errors
///
/// A text that does not parse, a pattern of `also` that does not parse (named by its position),
/// and [`FormRewriteError::Unfaithful`].
pub fn drop_unapplied_aliases(
    text: &str,
    also: &[&str],
) -> Result<Rewritten<IdentityApplied>, FormRewriteError> {
    let (definition, spans) = parse_definition_with_spans(text).map_err(FormRewriteError::Parse)?;
    let mut extra = Vec::with_capacity(also.len());
    for (position, pattern) in also.iter().enumerate() {
        extra.push(super::parser::parse_pattern(pattern).map_err(|error| {
            FormRewriteError::RefusedText {
                reason: format!("pattern {position} given beside the definition: {error}"),
            }
        })?);
    }
    let mut applied_names = std::collections::BTreeSet::new();
    let mut note = |pattern: &Pattern| {
        super::walk::for_each_post_order(pattern, |node| match node {
            Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } => {
                applied_names.insert(symbol.name.clone());
            }
            _ => {}
        });
    };
    definition.attributes.0.iter().for_each(&mut note);
    for module in &definition.modules {
        module.attributes.0.iter().for_each(&mut note);
        for sentence in &module.sentences {
            let patterns = sentence_patterns(sentence);
            let own_left = matches!(sentence, Sentence::AliasDeclaration { .. });
            // An alias's left side is its first pattern: the declaration, not a use.
            for pattern in patterns.into_iter().skip(usize::from(own_left)) {
                note(pattern);
            }
        }
    }
    extra.iter().for_each(&mut note);
    let mut expected = definition.clone();
    let mut edits = Vec::new();
    let mut applied = Vec::new();
    for (module_position, module) in definition.modules.iter().enumerate() {
        let mut dropped = Vec::new();
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::AliasDeclaration {
                alias,
                result_sort,
                right,
                ..
            } = sentence
            else {
                continue;
            };
            if applied_names.contains(&alias.name) || !holds_fixpoint_or_next(right) {
                continue;
            }
            let span = spans
                .get(module_position, index)
                .ok_or_else(|| unfaithful("no span for a parsed sentence"))?;
            edits.push((sentence_line(text, span), String::new()));
            dropped.push(index);
            applied.push(IdentityApplied {
                module: module.name.clone(),
                sentence: index,
                identity: Identity::UnappliedAliasDropped,
                sort: result_sort.to_string(),
                name: Some(alias.name.clone()),
            });
        }
        for index in dropped.into_iter().rev() {
            expected.modules[module_position].sentences.remove(index);
        }
    }
    let text = write_edited_checked(text, edits, &expected)?;
    Ok(Rewritten { text, applied })
}

/// Whether `pattern` holds a `\mu`, `\nu` or `\next`.
fn holds_fixpoint_or_next(pattern: &Pattern) -> bool {
    let mut found = false;
    super::walk::for_each_post_order(pattern, |node| {
        found |= matches!(
            node,
            Pattern::Mu { .. } | Pattern::Nu { .. } | Pattern::Next { .. }
        );
    });
    found
}

/// `span`, a sentence's bytes, widened to its whole line (indentation and line end included)
/// where only whitespace stands beside it on that line.
fn sentence_line(text: &str, span: Range<usize>) -> Range<usize> {
    let before = &text[..span.start];
    let line_start = before.rfind('\n').map_or(0, |at| at + 1);
    let after = &text[span.end..];
    let line_end = after.find('\n').map_or(text.len(), |at| span.end + at + 1);
    let blank = |bytes: &str| {
        bytes
            .chars()
            .all(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n')
    };
    if blank(&text[line_start..span.start]) && blank(&text[span.end..line_end]) {
        line_start..line_end
    } else {
        span
    }
}

/// Whether `pattern` is `\top{sort}()`.
fn is_top_at(pattern: &Pattern, sort: &Sort) -> bool {
    matches!(pattern, Pattern::Top { sort: top_sort } if top_sort == sort)
}

/// The paths, from an axiom's pattern, of a function equation's parts (see
/// [`terminate_equation_arguments`]): its requires operand, the right operand of its `\equals`,
/// each `\in` conjunct of its argument conjunction that is a left operand of an `\and`, and the
/// conjunction's tail where that is a bare `\in`.
struct EquationParts {
    requires: Vec<usize>,
    right: Vec<usize>,
    members: Vec<Vec<usize>>,
    tail: Option<Vec<usize>>,
}

fn equation_parts(pattern: &Pattern) -> Option<EquationParts> {
    let Pattern::Implies { left, right, .. } = pattern else {
        return None;
    };
    let Pattern::Equals { left: called, .. } = &**right else {
        return None;
    };
    if !matches!(&**called, Pattern::Application { .. }) {
        return None;
    }
    let Pattern::And { arguments, .. } = &**left else {
        return None;
    };
    if arguments.len() != 2 {
        return None;
    }
    let (requires, mut chain, mut node) = match (&arguments[0], &arguments[1]) {
        (
            Pattern::Not { .. },
            Pattern::And {
                arguments: inner, ..
            },
        ) if inner.len() == 2 => (vec![0, 1, 0], vec![0, 1, 1], &inner[1]),
        (_, second) => (vec![0, 0], vec![0, 1], second),
    };
    let mut members = Vec::new();
    loop {
        match node {
            Pattern::And { arguments, .. }
                if arguments.len() == 2 && matches!(arguments[0], Pattern::In { .. }) =>
            {
                let mut member = chain.clone();
                member.push(0);
                members.push(member);
                chain.push(1);
                node = &arguments[1];
            }
            Pattern::In { .. } => {
                return Some(EquationParts {
                    requires,
                    right: vec![1, 1],
                    members,
                    tail: Some(chain),
                });
            }
            _ => {
                return Some(EquationParts {
                    requires,
                    right: vec![1, 1],
                    members,
                    tail: None,
                });
            }
        }
    }
}

/// The child of `node` at `position`, in [`children`]'s order, over the nodes this section walks.
fn child_at(node: &Pattern, position: usize) -> Option<&Pattern> {
    match node {
        Pattern::And { arguments, .. } | Pattern::Application { arguments, .. } => {
            arguments.get(position)
        }
        Pattern::Not { argument, .. } if position == 0 => Some(argument),
        Pattern::Implies { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => match position {
            0 => Some(left),
            1 => Some(right),
            _ => None,
        },
        _ => None,
    }
}

fn child_at_mut(node: &mut Pattern, position: usize) -> Option<&mut Pattern> {
    match node {
        Pattern::And { arguments, .. } | Pattern::Application { arguments, .. } => {
            arguments.get_mut(position)
        }
        Pattern::Not { argument, .. } if position == 0 => Some(argument),
        Pattern::Implies { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => match position {
            0 => Some(left),
            1 => Some(right),
            _ => None,
        },
        _ => None,
    }
}

fn node_at<'a>(pattern: &'a Pattern, path: &[usize]) -> Result<&'a Pattern, FormRewriteError> {
    let mut node = pattern;
    for &position in path {
        node = child_at(node, position).ok_or_else(|| unfaithful("a path leaves the walk"))?;
    }
    Ok(node)
}

fn node_at_mut<'a>(
    pattern: &'a mut Pattern,
    path: &[usize],
) -> Result<&'a mut Pattern, FormRewriteError> {
    let mut node = pattern;
    for &position in path {
        node = child_at_mut(node, position).ok_or_else(|| unfaithful("a path leaves the walk"))?;
    }
    Ok(node)
}

/// The first token of each child of `node`, whose first token is `head`, in [`children`]'s
/// order, over the nodes this section walks.
fn child_heads(
    node: &Pattern,
    tokens: &[Token<'_>],
    head: usize,
) -> Result<Vec<usize>, FormRewriteError> {
    let (kind, arity) = match node {
        Pattern::Application { arguments, .. } => (TokenKind::Id, arguments.len()),
        Pattern::And { arguments, .. } => (TokenKind::MlAnd, arguments.len()),
        Pattern::Not { .. } => (TokenKind::MlNot, 1),
        Pattern::Implies { .. } => (TokenKind::MlImplies, 2),
        Pattern::Equals { .. } => (TokenKind::MlEquals, 2),
        Pattern::In { .. } => (TokenKind::MlIn, 2),
        Pattern::Rewrites { .. } => (TokenKind::MlRewrites, 2),
        _ => return Err(unfaithful("a node this walk does not enter")),
    };
    Ok(operand_tokens(tokens, head, kind, arity)?
        .into_iter()
        .map(|(first, _)| first)
        .collect())
}

/// The first token of the node at `path` in `pattern`, whose first token is `start`.
fn head_at(
    pattern: &Pattern,
    path: &[usize],
    tokens: &[Token<'_>],
    start: usize,
) -> Result<usize, FormRewriteError> {
    let mut node = pattern;
    let mut head = start;
    for &position in path {
        head = *child_heads(node, tokens, head)?
            .get(position)
            .ok_or_else(|| unfaithful("a path leaves the walk"))?;
        node = child_at(node, position).ok_or_else(|| unfaithful("a path leaves the walk"))?;
    }
    Ok(head)
}

/// The last token of the pattern whose first token is `head`: a string literal; a variable
/// `name:sort`; or a head, its `{…}` and its `(…)`.
fn pattern_last_token(tokens: &[Token<'_>], head: usize) -> Result<usize, FormRewriteError> {
    let kind_at = |index: usize| tokens.get(index).map(|token| token.kind);
    match kind_at(head) {
        Some(TokenKind::String) => Ok(head),
        Some(TokenKind::Id | TokenKind::SetVarId)
            if kind_at(head + 1) == Some(TokenKind::Colon) =>
        {
            let sort = head + 2;
            if kind_at(sort) != Some(TokenKind::Id) {
                return Err(unfaithful("a variable's sort is not where it is expected"));
            }
            if kind_at(sort + 1) == Some(TokenKind::LBrace) {
                Ok(after_group(tokens, sort + 1)? - 1)
            } else {
                Ok(sort)
            }
        }
        Some(_) => {
            if kind_at(head + 1) != Some(TokenKind::LBrace) {
                return Err(unfaithful("a pattern's head is not followed by its sorts"));
            }
            let open = after_group(tokens, head + 1)?;
            if kind_at(open) != Some(TokenKind::LParen) {
                return Err(unfaithful(
                    "a pattern's sorts are not followed by its operands",
                ));
            }
            Ok(after_group(tokens, open)? - 1)
        }
        None => Err(unfaithful("a pattern starts past the text's end")),
    }
}

fn byte_start(tokens: &[Token<'_>], index: usize) -> usize {
    tokens[index].offset
}

fn byte_end(tokens: &[Token<'_>], index: usize) -> usize {
    tokens[index].offset + tokens[index].text.len()
}

fn lex_parsed<'t>(text: &'t str) -> Result<Vec<Token<'t>>, FormRewriteError> {
    lex(text).map_err(|error| FormRewriteError::Unfaithful {
        message: format!("the text parses but does not lex: {error}"),
    })
}

/// The first token of the pattern of the axiom at `index` of module `module_position`.
fn pattern_start_token(
    spans: &super::parser::SentenceSpans,
    tokens: &[Token<'_>],
    module_position: usize,
    index: usize,
) -> Result<usize, FormRewriteError> {
    let span = spans
        .get(module_position, index)
        .ok_or_else(|| unfaithful("no span for a parsed sentence"))?;
    let first = tokens.partition_point(|token| token.offset < span.start);
    axiom_pattern_start(tokens, first)
}

/// `text` with each edit's byte range replaced by its string (an empty range is an insertion;
/// edits at one offset in the order given), the ranges disjoint, checked to parse as `expected`.
fn write_edited_checked(
    text: &str,
    mut edits: Vec<(Range<usize>, String)>,
    expected: &Definition,
) -> Result<String, FormRewriteError> {
    if edits.is_empty() {
        return Ok(text.to_owned());
    }
    edits.sort_by_key(|(range, _)| (range.start, range.end));
    let mut output = String::with_capacity(text.len());
    let mut cursor = 0;
    for (range, replacement) in &edits {
        if range.start < cursor {
            return Err(unfaithful("two edits overlap"));
        }
        output.push_str(&text[cursor..range.start]);
        output.push_str(replacement);
        cursor = range.end;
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

    const REQUIRES_SORTS: &str = "  sort S{} []\n  sort B{} []\n  symbol a{}() : S{} []\n  symbol b{}() : S{} []\n  symbol p{}() : B{} []\n";

    #[test]
    fn a_requires_clause_after_the_left_pattern_is_moved_first_and_the_right_side_wrapped() {
        // The operands' own bytes, comments and spacing inside them included, are exchanged.
        let text = module(&format!(
            "{REQUIRES_SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}( a{{}}( /* l */ ) ,\n    \\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\"))), b{{}}()) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{REQUIRES_SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}( \\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\")) ,\n    a{{}}( /* l */ )), \\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}())) []\n"
            ))
        );
        assert_eq!(
            outcomes(&result),
            [(5, 0, SideOutcome::RequiresMovedFirst, SideOutcome::Wrapped)]
        );
        assert_eq!(result.applied[0].left.as_str(), "requires-moved-first");
        let again = wrapped(&result.text);
        assert_eq!(again.text, result.text);
        assert_eq!(
            outcomes(&again),
            [(
                5,
                0,
                SideOutcome::RequiresFirst,
                SideOutcome::AlreadyWrapped
            )]
        );
        assert_eq!(again.applied[0].left.as_str(), "requires-first");
    }

    #[test]
    fn a_requires_clause_already_first_is_left_and_only_the_right_side_wrapped() {
        let text = module(&format!(
            "{REQUIRES_SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\")), a{{}}()), X:S{{}}) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{REQUIRES_SORTS}  axiom {{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\")), a{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), X:S{{}})) []\n"
            ))
        );
        assert_eq!(
            outcomes(&result),
            [(5, 0, SideOutcome::RequiresFirst, SideOutcome::Wrapped)]
        );
    }

    #[test]
    fn a_requires_shaped_right_side_or_a_left_conjunction_of_another_shape_is_wrapped() {
        let requires = "\\equals{B{}, S{}}(p{}(), \\dv{B{}}(\"true\"))";
        let other = "\\equals{B{}, S{}}(p{}(), \\dv{B{}}(\"false\"))";
        let elsewhere = "\\equals{B{}, B{}}(p{}(), \\dv{B{}}(\"true\"))";
        for left in [
            format!("\\and{{S{{}}}}({requires}, {requires})"),
            format!("\\and{{S{{}}}}(a{{}}(), {other})"),
            format!("\\and{{S{{}}}}(a{{}}(), {requires}, b{{}}())"),
            "\\and{S{}}(a{}(), \\not{S{}}(b{}()))".to_owned(),
            format!("\\and{{S{{}}}}(a{{}}(), {elsewhere})"),
        ] {
            let text = module(&format!(
                "{REQUIRES_SORTS}  axiom {{}} \\rewrites{{S{{}}}}({left}, \\and{{S{{}}}}(a{{}}(), {requires})) []\n"
            ));
            let result = wrapped(&text);
            assert_eq!(
                outcomes(&result),
                [(5, 0, SideOutcome::Wrapped, SideOutcome::Wrapped)],
                "{left}"
            );
        }
    }

    #[test]
    fn a_requires_clause_of_a_rewrite_on_the_spine_is_moved_first_in_place() {
        let text = module(&format!(
            "{REQUIRES_SORTS}  axiom {{}} \\and{{S{{}}}}(\\rewrites{{S{{}}}}(\\and{{S{{}}}}(a{{}}(), \\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\"))), b{{}}()), \\rewrites{{S{{}}}}(b{{}}(), a{{}}())) []\n"
        ));
        let result = wrapped(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{REQUIRES_SORTS}  axiom {{}} \\and{{S{{}}}}(\\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\equals{{B{{}}, S{{}}}}(p{{}}(), \\dv{{B{{}}}}(\"true\")), a{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}())), \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\top{{S{{}}}}(), b{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), a{{}}()))) []\n"
            ))
        );
        assert_eq!(
            outcomes(&result),
            [
                (5, 0, SideOutcome::RequiresMovedFirst, SideOutcome::Wrapped),
                (5, 1, SideOutcome::Wrapped, SideOutcome::Wrapped),
            ]
        );
    }

    #[test]
    fn a_conjunction_with_an_equals_to_another_value_in_the_left_side_is_wrapped_as_a_whole() {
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

    /// A declaration the hypothesis would mark, at a sort carrying a `hook` attribute, is left with
    /// a reason naming it, the sort and the hook, whatever attributes a free constructor is
    /// consistent with it carries: none (`w`, `f`), `functional{}()` (`z`), or `total{}()` and
    /// `injective{}()` (`g`). The same declarations at the same sort without the hook are marked,
    /// the hook being the only difference. A declaration the text marks `constructor{}()` (`c`)
    /// is neither left nor marked at either sort. The sort is read after the symbols.
    #[test]
    fn a_symbol_at_a_hooked_sort_is_left_whatever_its_attributes_and_at_a_hookless_sort_is_marked()
    {
        let at = |hook: &str| {
            module(&format!(
                "  symbol w{{}}() : L{{}} []\n  symbol f{{}}(L{{}}) : L{{}} []\n  \
                 symbol z{{}}() : L{{}} [functional{{}}()]\n  \
                 symbol g{{}}(L{{}}) : L{{}} [total{{}}(), injective{{}}()]\n  \
                 symbol c{{}}() : L{{}} [constructor{{}}()]\n  hooked-sort L{{}} [{hook}]\n"
            ))
        };
        let hooked = at("hook{}(\"LIST.List\")");
        let first = marked(&hooked);
        assert_eq!(first.text, hooked);
        assert!(first.applied.is_empty());
        assert_eq!(first.hypothesis, None);
        let left: Vec<_> = first
            .left
            .iter()
            .map(|left| (left.sentence, left.symbol.as_str(), left.mark.as_str()))
            .collect();
        assert_eq!(
            left,
            [
                (0, "w", RESULT_SORT_HOOK),
                (1, "f", RESULT_SORT_HOOK),
                (2, "z", RESULT_SORT_HOOK),
                (3, "g", RESULT_SORT_HOOK),
            ]
        );
        for (left, symbol) in first.left.iter().zip(["w", "f", "z", "g"]) {
            let reason = &left.reason;
            assert!(
                reason.starts_with(&format!(
                    "symbol {symbol} is marked neither function nor constructor and its result \
                     sort L{{}} carries hook{{}}(\"LIST.List\"), which fixes the sort's elements"
                )),
                "{reason}"
            );
            assert!(
                reason.contains(&format!("marking {symbol} a free constructor")),
                "{reason}"
            );
        }
        let second = marked(&first.text);
        assert_eq!(second, first);
        // The keyword alone is no sort hook: the same sort without the attribute.
        let hookless = at("");
        let marks = marked(&hookless);
        assert!(marks.left.is_empty());
        let applied: Vec<_> = marks
            .applied
            .iter()
            .map(|m| (m.symbol.as_str(), m.marks.clone()))
            .collect();
        assert_eq!(
            applied,
            [
                ("w", vec!["constructor", "functional", "injective"]),
                ("f", vec!["constructor", "functional", "injective"]),
                ("z", vec!["constructor", "injective"]),
                ("g", vec!["constructor", "functional"]),
            ]
        );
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

    /// `cell{}()` states nothing of the symbol (kk:t759-cell-attribute): a symbol carrying it alone
    /// is marked, the mark kept; the same declaration with an attribute the classification does
    /// not know in its place is refused. An anywhere symbol carrying it is not kompile's.
    #[test]
    fn a_cell_mark_states_nothing_of_the_symbol_and_an_unknown_one_in_its_place_refuses() {
        let cell = module("  sort S{} []\n  symbol y{}(S{}) : S{} [cell{}()]\n");
        let first = marked(&cell);
        assert_eq!(
            first.text,
            module(
                "  sort S{} []\n  symbol y{}(S{}) : S{} [cell{}(), constructor{}(), \
                 functional{}(), injective{}()]\n"
            )
        );
        assert_eq!(first.hypothesis, Some(FREE_CONSTRUCTOR_HYPOTHESIS));
        assert!(first.left.is_empty());
        let other = module("  sort S{} []\n  symbol y{}(S{}) : S{} [cellName{}()]\n");
        match mark_free_constructors(&other) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => {
                assert_eq!(sentence, 1);
                assert!(reason.contains("carries cellName{}()"), "{reason}");
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
        // topcell{}() is refused only because the classification's list of attributes is closed:
        // the same declaration with cell{}() in its place is marked (above).
        let top = module("  sort S{} []\n  symbol y{}(S{}) : S{} [topcell{}()]\n");
        match mark_free_constructors(&top) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => {
                assert_eq!(sentence, 1);
                assert!(reason.contains("carries topcell{}()"), "{reason}");
                assert!(
                    reason.contains("this classification does not know"),
                    "{reason}"
                );
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
        let anywhere = |extra: &str| {
            module(&format!(
                "  sort S{{}} []\n  symbol g{{}}() : S{{}} [anywhere{{}}(), functional{{}}(), \
                 injective{{}}(){extra}]\n"
            ))
        };
        assert!(kompile_shape(&anywhere("")).is_ok());
        match kompile_shape(&anywhere(", cell{}()")) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => {
                assert_eq!(sentence, 1);
                assert!(reason.contains("not declared as kompile declares an anywhere symbol"));
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    fn shaped(text: &str) -> KompileShaped {
        kompile_shape(text).unwrap_or_else(|error| panic!("{error}"))
    }

    fn sentences(text: &str) -> Vec<Sentence> {
        parse_definition(text)
            .unwrap_or_else(|error| panic!("{error}"))
            .modules
            .remove(0)
            .sentences
    }

    fn kinds(result: &KompileShaped) -> Vec<(usize, Option<&str>, Option<&str>, &str)> {
        result
            .applied
            .iter()
            .map(|added| {
                (
                    added.sentence,
                    added.symbol.as_deref(),
                    added.other.as_deref(),
                    added.added.as_str(),
                )
            })
            .collect()
    }

    /// The peano fixture's `Nat` and `Pgm` sorts (k2lean/tests/fixtures/peano/peano.k), written
    /// by hand with no marks and no axioms, plus a function.
    const PEANO: &str = "  sort SortNat{} []\n  sort SortPgm{} []\n  \
        symbol Lblz{}() : SortNat{} []\n  symbol Lbls{}(SortNat{}) : SortNat{} []\n  \
        symbol Lblrun{}(SortNat{}) : SortPgm{} []\n  \
        symbol Lbldone{}(SortNat{}) : SortPgm{} []\n  \
        symbol Lblplus{}(SortNat{}, SortNat{}) : SortNat{} [function{}()]";

    /// The axioms kompile wrote for those constructors (k2lean/tests/fixtures/peano/
    /// definition.kore, module PEANO, sentences 167-175, 226 and 227), the labels shortened.
    const PEANO_KOMPILED: &str = r"[]
module M
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lblz{}())) [functional{}()]
  axiom{} \not{SortNat{}}(\and{SortNat{}}(Lblz{}(), Lbls{}(Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lbls{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortNat{}}(\and{SortNat{}}(Lbls{}(X0:SortNat{}), Lbls{}(Y0:SortNat{})), Lbls{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortPgm{}, \equals{SortPgm{}, R}(Val:SortPgm{}, Lblrun{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortPgm{}}(\and{SortPgm{}}(Lblrun{}(X0:SortNat{}), Lblrun{}(Y0:SortNat{})), Lblrun{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{} \not{SortPgm{}}(\and{SortPgm{}}(Lblrun{}(X0:SortNat{}), Lbldone{}(Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortPgm{}, \equals{SortPgm{}, R}(Val:SortPgm{}, Lbldone{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortPgm{}}(\and{SortPgm{}}(Lbldone{}(X0:SortNat{}), Lbldone{}(Y0:SortNat{})), Lbldone{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{} \or{SortNat{}}(Lblz{}(), \exists{SortNat{}}(X0:SortNat{}, Lbls{}(X0:SortNat{})), \bottom{SortNat{}}()) [constructor{}()]
  axiom{} \or{SortPgm{}}(\exists{SortPgm{}}(X0:SortNat{}, Lblrun{}(X0:SortNat{})), \exists{SortPgm{}}(X0:SortNat{}, Lbldone{}(X0:SortNat{})), \bottom{SortPgm{}}()) [constructor{}()]
endmodule []
";

    #[test]
    fn constructors_get_kompiles_marks_and_axioms_in_its_order_and_the_input_bytes_stay() {
        let text = module(PEANO);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        // The input's sentences keep their positions; only the constructors' lists grow.
        let marks = [mark(CONSTRUCTOR), mark(FUNCTIONAL), mark(INJECTIVE)];
        for (index, (was, now)) in input.iter().zip(&written).enumerate() {
            let mut expected = was.clone();
            if (2..6).contains(&index) {
                let Sentence::SymbolDeclaration { attributes, .. } = &mut expected else {
                    panic!("sentence {index} is no symbol");
                };
                attributes.0.extend(marks.iter().cloned());
            }
            assert_eq!(now, &expected, "sentence {index}");
        }
        // The axioms after them are those kompile wrote for peano, in its order.
        assert_eq!(written[input.len()..], sentences(PEANO_KOMPILED)[..]);
        // Every input byte is kept: the text written starts with the input's up to the first mark.
        assert!(
            result
                .text
                .starts_with("[]\nmodule M\n  sort SortNat{} []\n")
        );
        assert!(result.text.contains(
            "  symbol Lblz{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]\n"
        ));
        assert!(result.text.ends_with("\nendmodule []\n"));
        let mut expected_kinds = Vec::new();
        for (index, name) in [(2, "Lblz"), (3, "Lbls"), (4, "Lblrun"), (5, "Lbldone")] {
            for kind in ["constructor-mark", "functional-mark", "injective-mark"] {
                expected_kinds.push((index, Some(name), None, kind));
            }
        }
        expected_kinds.extend([
            (7, Some("Lblz"), None, "functional-axiom"),
            (8, Some("Lblz"), Some("Lbls"), "no-confusion-axiom"),
            (9, Some("Lbls"), None, "functional-axiom"),
            (10, Some("Lbls"), None, "injectivity-axiom"),
            (11, Some("Lblrun"), None, "functional-axiom"),
            (12, Some("Lblrun"), None, "injectivity-axiom"),
            (13, Some("Lblrun"), Some("Lbldone"), "no-confusion-axiom"),
            (14, Some("Lbldone"), None, "functional-axiom"),
            (15, Some("Lbldone"), None, "injectivity-axiom"),
            (16, None, None, "no-junk-axiom"),
            (17, None, None, "no-junk-axiom"),
        ]);
        assert_eq!(kinds(&result), expected_kinds);
        assert!(result.skipped.is_empty());
    }

    /// The peano fixture's `Nat`, `Pgm` and `B` sorts with their total functions
    /// (k2lean/tests/fixtures/peano/peano.k), written by hand: no constructor marks, `plus`
    /// lacking `functional{}()`, and two functions not marked total.
    const PEANO_TOTAL: &str = "  sort SortB{} []\n  sort SortNat{} []\n  sort SortPgm{} []\n  \
        symbol Lblz{}() : SortNat{} []\n  symbol Lbls{}(SortNat{}) : SortNat{} []\n  \
        symbol Lblrun{}(SortNat{}) : SortPgm{} []\n  \
        symbol Lbldone{}(SortNat{}) : SortPgm{} []\n  \
        symbol Lblplus{}(SortNat{}, SortNat{}) : SortNat{} [function{}(), total{}()]\n  \
        symbol Lbldouble{}(SortNat{}) : SortNat{} [function{}(), functional{}(), total{}()]\n  \
        symbol Lbltt{}() : SortB{} []\n  symbol Lblff{}() : SortB{} []\n  \
        symbol Lbleven{}(SortNat{}) : SortB{} [function{}(), functional{}(), total{}()]\n  \
        symbol Lblodd{}(SortNat{}) : SortB{} [function{}(), functional{}(), total{}()]\n  \
        symbol Lblpick{}(SortB{}, SortNat{}) : SortNat{} [function{}(), functional{}(), total{}()]\n  \
        symbol Lblproject{}(SortNat{}) : SortNat{} [function{}()]\n  \
        symbol Lblappend{}(SortNat{}, SortNat{}) : SortNat{} [function{}(), functional{}()]";

    /// What kompile wrote for them (k2lean/tests/fixtures/peano/definition.kore, module PEANO,
    /// sentences 167-175, 180-187, 215, 226 and 227), the labels shortened: the total functions'
    /// functional axioms in the constructors' declaration-order run, none for the others.
    const PEANO_TOTAL_KOMPILED: &str = r"[]
module M
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lblz{}())) [functional{}()]
  axiom{} \not{SortNat{}}(\and{SortNat{}}(Lblz{}(), Lbls{}(Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lbls{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortNat{}}(\and{SortNat{}}(Lbls{}(X0:SortNat{}), Lbls{}(Y0:SortNat{})), Lbls{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortPgm{}, \equals{SortPgm{}, R}(Val:SortPgm{}, Lblrun{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortPgm{}}(\and{SortPgm{}}(Lblrun{}(X0:SortNat{}), Lblrun{}(Y0:SortNat{})), Lblrun{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{} \not{SortPgm{}}(\and{SortPgm{}}(Lblrun{}(X0:SortNat{}), Lbldone{}(Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortPgm{}, \equals{SortPgm{}, R}(Val:SortPgm{}, Lbldone{}(K0:SortNat{}))) [functional{}()]
  axiom{} \implies{SortPgm{}}(\and{SortPgm{}}(Lbldone{}(X0:SortNat{}), Lbldone{}(Y0:SortNat{})), Lbldone{}(\and{SortNat{}}(X0:SortNat{}, Y0:SortNat{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lblplus{}(K0:SortNat{}, K1:SortNat{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lbldouble{}(K0:SortNat{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbltt{}())) [functional{}()]
  axiom{} \not{SortB{}}(\and{SortB{}}(Lbltt{}(), Lblff{}())) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lblff{}())) [functional{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbleven{}(K0:SortNat{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lblodd{}(K0:SortNat{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, Lblpick{}(K0:SortB{}, K1:SortNat{}))) [functional{}()]
  axiom{} \or{SortB{}}(Lbltt{}(), Lblff{}(), \bottom{SortB{}}()) [constructor{}()]
  axiom{} \or{SortNat{}}(Lblz{}(), \exists{SortNat{}}(X0:SortNat{}, Lbls{}(X0:SortNat{})), \bottom{SortNat{}}()) [constructor{}()]
  axiom{} \or{SortPgm{}}(\exists{SortPgm{}}(X0:SortNat{}, Lblrun{}(X0:SortNat{})), \exists{SortPgm{}}(X0:SortNat{}, Lbldone{}(X0:SortNat{})), \bottom{SortPgm{}}()) [constructor{}()]
endmodule []
";

    #[test]
    fn total_functions_get_kompiles_functional_axiom_in_declaration_order_and_others_nothing() {
        let text = module(PEANO_TOTAL);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        assert_eq!(written[input.len()..], sentences(PEANO_TOTAL_KOMPILED)[..]);
        // `plus` gains `functional{}()`; the functions not marked total are kept as they are.
        assert!(result.text.contains(
            "symbol Lblplus{}(SortNat{}, SortNat{}) : SortNat{} [function{}(), total{}(), \
             functional{}()]\n"
        ));
        assert_eq!(written[14..16], input[14..16]);
        let added = kinds(&result);
        assert!(added.contains(&(7, Some("Lblplus"), None, "functional-mark")));
        assert!(
            !added
                .iter()
                .any(|(index, ..)| *index == 8 || (11..16).contains(index))
        );
        let axioms: Vec<_> = added.iter().filter(|(index, ..)| *index >= 16).collect();
        assert_eq!(axioms.len(), 20);
        assert_eq!(*axioms[9], (25, Some("Lblplus"), None, "functional-axiom"));
        assert_eq!(*axioms[16], (32, Some("Lblpick"), None, "functional-axiom"));
        assert_eq!(shaped(&result.text).text, result.text);
        assert!(shaped(&result.text).applied.is_empty());
    }

    /// Hooked and parametric total functions as kompile declares them (peano PEANO 39 and
    /// alias ALIAS 124, their locations dropped), and their functional axioms (PEANO 131,
    /// ALIAS 263).
    #[test]
    fn hooked_and_parametric_total_functions_get_the_functional_axiom() {
        let text = module(
            "  hooked-symbol LblsizeList{}(SortList{}) : SortInt{} [function{}(), functional{}(), \
             hook{}(\"LIST.size\"), smtlib{}(\"smt_seq_len\"), symbol'Kywd'{}(\"sizeList\"), \
             total{}()]\n  \
             hooked-symbol Lblite{SortSort}(SortBool{}, SortSort, SortSort) : SortSort \
             [function{}(), functional{}(), hook{}(\"KEQUAL.ite\"), smt-hook{}(\"ite\"), \
             symbol'Kywd'{}(\"ite\"), total{}()]",
        );
        let result = shaped(&text);
        let expected = sentences(
            r"[]
module M
  axiom{R} \exists{R}(Val:SortInt{}, \equals{SortInt{}, R}(Val:SortInt{}, LblsizeList{}(K0:SortList{}))) [functional{}()]
  axiom{R, SortSort} \exists{R}(Val:SortSort, \equals{SortSort, R}(Val:SortSort, Lblite{SortSort}(K0:SortBool{}, K1:SortSort, K2:SortSort))) [functional{}()]
endmodule []
",
        );
        assert_eq!(sentences(&result.text)[2..], expected[..]);
        assert_eq!(
            kinds(&result),
            [
                (2, Some("LblsizeList"), None, "functional-axiom"),
                (3, Some("Lblite"), None, "functional-axiom"),
            ]
        );
        let refused = kompile_shape(&module("  symbol f{R}(R) : R [function{}(), total{}()]"));
        assert!(
            matches!(&refused, Err(FormRewriteError::Refused { sentence: 0, reason, .. })
                if reason.contains("named R")),
            "{refused:?}"
        );
    }

    #[test]
    fn a_second_conversion_changes_nothing() {
        let first = shaped(&module(PEANO));
        let second = shaped(&first.text);
        assert_eq!(second.text, first.text);
        assert!(second.applied.is_empty(), "{:?}", second.applied);
    }

    /// As c707-req-true-applies writes them: kompile's functional and no-confusion axioms by
    /// hand, with no attributes, spaced otherwise.
    #[test]
    fn an_axiom_the_text_states_is_given_its_attribute_and_not_written_again() {
        let text = module(
            "  sort S{} []\n  symbol b{}() : S{} [constructor{}(), functional{}(), injective{}()]\n  \
             symbol c{}() : S{} []\n  \
             axiom{R} \\exists{R} (Val:S{}, \\equals{S{}, R} (Val:S{}, b{}())) []\n  \
             axiom{} \\not{S{}} (\\and{S{}} (b{}(), c{}())) [constructor{}()]",
        );
        let result = shaped(&text);
        assert_eq!(
            kinds(&result),
            [
                (2, Some("c"), None, "constructor-mark"),
                (2, Some("c"), None, "functional-mark"),
                (2, Some("c"), None, "injective-mark"),
                (3, Some("b"), None, "functional-attribute"),
                (5, Some("c"), None, "functional-axiom"),
                (6, None, None, "no-junk-axiom"),
            ]
        );
        assert!(result.text.contains(
            "axiom{R} \\exists{R} (Val:S{}, \\equals{S{}, R} (Val:S{}, b{}())) [functional{}()]\n"
        ));
        assert_eq!(shaped(&result.text).text, result.text);
    }

    /// `h` is marked `constructor{}()` by the text itself: one marked neither way at the hooked
    /// `H` would be left, and `H` would have no constructor to skip.
    #[test]
    fn sorts_that_may_hold_other_elements_get_no_no_junk_axiom() {
        let text = module(
            "  hooked-sort H{} [hook{}(\"INT.Int\")]\n  sort T{} []\n  sort U{} []\n  \
             symbol h{}() : H{} [constructor{}()]\n  symbol t{}() : T{} []\n  \
             symbol u{}() : U{} []\n  \
             axiom{} \\rewrites{T{}} (t{}(), \\dv{T{}}(\"1\")) []",
        );
        let result = shaped(&text);
        let skipped: Vec<(&str, &str)> = result
            .skipped
            .iter()
            .map(|skip| (skip.sort.as_str(), skip.reason))
            .collect();
        assert_eq!(skipped, [("H", "domain-values"), ("T", "dv-in-text")]);
        assert!(result.left.is_empty());
        let no_junk: Vec<&str> = result
            .applied
            .iter()
            .filter(|added| added.added == ShapeAddition::NoJunkAxiom)
            .map(|added| added.sort.as_str())
            .collect();
        assert_eq!(no_junk, ["U{}"]);
    }

    /// Symbols marked neither way at a sort carrying a `hook` attribute (c2251's shape: constants
    /// at a sort hooked BOOL.Bool), one bare, one `functional{}()`, one `total{}()` and
    /// `injective{}()`: none is made a constructor, no axiom but `b`'s functional axiom is written
    /// for any (its own `functional{}()` read, no no-confusion axiom sets them apart), and each is
    /// in `left` with its reason. The same text with the sort's hook dropped, the only difference,
    /// makes all three constructors, pairwise apart.
    #[test]
    fn kompile_shape_leaves_the_symbols_at_a_hooked_sort_and_shapes_them_at_a_hookless_one() {
        let at = |hook: &str| {
            module(&format!(
                "  hooked-sort B{{}} [{hook}]\n  symbol a{{}}() : B{{}} []\n  \
                 symbol b{{}}() : B{{}} [functional{{}}()]\n  \
                 symbol c{{}}(B{{}}) : B{{}} [total{{}}(), injective{{}}()]\n"
            ))
        };
        let hooked = at("hook{}(\"BOOL.Bool\")");
        let result = shaped(&hooked);
        assert_eq!(
            kinds(&result),
            [(4, Some("b"), None, "functional-axiom")],
            "{}",
            result.text
        );
        assert_eq!(result.readings, [FUNCTIONAL_ATTRIBUTE_READING]);
        // The input's sentences are kept, the axiom follows them.
        assert_eq!(sentences(&result.text)[..4], sentences(&hooked)[..]);
        assert!(result.skipped.is_empty());
        let left: Vec<_> = result
            .left
            .iter()
            .map(|left| (left.sentence, left.symbol.as_str(), left.mark.as_str()))
            .collect();
        assert_eq!(
            left,
            [
                (1, "a", RESULT_SORT_HOOK),
                (2, "b", RESULT_SORT_HOOK),
                (3, "c", RESULT_SORT_HOOK),
            ]
        );
        for left in &result.left {
            assert!(
                left.reason.starts_with(&format!(
                    "symbol {} is marked neither function nor constructor and its result sort \
                     B{{}} carries hook{{}}(\"BOOL.Bool\"), which fixes the sort's elements",
                    left.symbol
                )),
                "{}",
                left.reason
            );
        }
        // Step 0c leaves the same declarations with the same reports, and writes no axiom.
        let free = marked(&hooked);
        assert_eq!(free.left, result.left);
        assert_eq!(free.text, hooked);
        // A second run adds nothing, takes no reading, and leaves the same symbols.
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
        assert!(again.readings.is_empty());
        assert_eq!(again.left, result.left);

        let hookless = at("");
        let result = shaped(&hookless);
        assert!(result.left.is_empty());
        assert!(result.readings.is_empty());
        let marks: Vec<_> = kinds(&result)
            .into_iter()
            .filter(|(_, _, _, added)| *added == "constructor-mark")
            .map(|(_, symbol, _, _)| symbol.unwrap())
            .collect();
        assert_eq!(marks, ["a", "b", "c"]);
        let apart: Vec<_> = kinds(&result)
            .into_iter()
            .filter(|(_, _, _, added)| *added == "no-confusion-axiom")
            .map(|(_, symbol, other, _)| (symbol.unwrap(), other.unwrap()))
            .collect();
        assert_eq!(apart, [("a", "b"), ("a", "c"), ("b", "c")]);
    }

    /// A symbol marked neither way at a sort hooked INT.Int, one text with `functional{}()` on its
    /// declaration and one without, the only difference: both leave it with the same report and
    /// add no mark to it; only the first writes its functional axiom, its own attribute read by
    /// kk:t397-functional-attribute-alone's default, and lists that reading. A parametric one
    /// gets `axiom{R, P}`; one with a sort parameter named `R` gets its axiom with a binder fresh
    /// against its parameters (`axiom{R0, R}`, or `axiom{R1, R, R0}`).
    #[test]
    fn a_symbol_left_at_a_hooked_sort_gets_its_functional_axiom_where_it_carries_functional() {
        let hooked = "  hooked-sort I{} [hook{}(\"INT.Int\")]\n";
        let at = |attributes: &str| {
            module(&format!(
                "{hooked}  symbol f{{}}(I{{}}) : I{{}} [{attributes}]\n"
            ))
        };
        let axiom = "  axiom{R} \\exists{R}(Val:I{}, \\equals{I{}, R}(Val:I{}, f{}(K0:I{}))) \
                     [functional{}()]\n";
        let with = at("functional{}()");
        let result = shaped(&with);
        assert_eq!(
            sentences(&result.text),
            sentences(&module(&format!(
                "{hooked}  symbol f{{}}(I{{}}) : I{{}} [functional{{}}()]\n{axiom}"
            )))
        );
        assert_eq!(kinds(&result), [(2, Some("f"), None, "functional-axiom")]);
        assert_eq!(result.readings, [FUNCTIONAL_ATTRIBUTE_READING]);
        let without = at("");
        let bare = shaped(&without);
        assert_eq!(bare.text, without);
        assert!(bare.applied.is_empty());
        assert!(bare.readings.is_empty());
        assert_eq!(bare.left, result.left);
        assert_eq!(result.left[0].mark, RESULT_SORT_HOOK);
        // The axiom already written is kept, and only given its attribute where it lacks it.
        let unattributed = module(&format!(
            "{hooked}  symbol f{{}}(I{{}}) : I{{}} [functional{{}}()]\n  axiom{{R}} \
             \\exists{{R}}(Val:I{{}}, \\equals{{I{{}}, R}}(Val:I{{}}, f{{}}(K0:I{{}}))) []\n"
        ));
        let attributed = shaped(&unattributed);
        assert_eq!(
            kinds(&attributed),
            [(2, Some("f"), None, "functional-attribute")]
        );
        assert_eq!(attributed.readings, [FUNCTIONAL_ATTRIBUTE_READING]);

        let parametric = module(&format!(
            "{hooked}  symbol g{{P}}(P) : I{{}} [functional{{}}()]\n"
        ));
        let result = shaped(&parametric);
        assert_eq!(
            sentences(&result.text)[2],
            sentences(&module(
                "  axiom{R, P} \\exists{R}(Val:I{}, \\equals{I{}, R}(Val:I{}, g{P}(K0:P))) \
                 [functional{}()]\n"
            ))[0]
        );
        // A sort parameter named `R` is bound as written; the axiom's own binder for its result
        // sort is the first of `R`, `R0`, `R1`, … no parameter has, so it captures none.
        for (parameters, binder) in [("R", "R0"), ("R, R0", "R1")] {
            let named_r = module(&format!(
                "{hooked}  symbol g{{{parameters}}}(R) : I{{}} [functional{{}}()]\n"
            ));
            let result = shaped(&named_r);
            assert_eq!(
                sentences(&result.text)[2],
                sentences(&module(&format!(
                    "  axiom{{{binder}, {parameters}}} \\exists{{{binder}}}(Val:I{{}}, \
                     \\equals{{I{{}}, {binder}}}(Val:I{{}}, g{{{parameters}}}(K0:R))) \
                     [functional{{}}()]\n"
                )))[0],
                "{parameters}"
            );
            assert_eq!(kinds(&result), [(2, Some("g"), None, "functional-axiom")]);
            assert_eq!(result.readings, [FUNCTIONAL_ATTRIBUTE_READING]);
            // A second run finds that axiom written and adds nothing.
            let again = shaped(&result.text);
            assert_eq!(again.text, result.text, "{parameters}");
            assert!(again.applied.is_empty(), "{:?}", again.applied);
        }
    }

    /// The reading `kompile_shape` records is a catalogue reading id: the entry
    /// t397-functional-attribute-alone's default reading `functional-axiom`.
    #[test]
    fn the_functional_attribute_reading_is_the_t397_default_reading_id() {
        assert_eq!(
            FUNCTIONAL_ATTRIBUTE_READING,
            "kk:t397-functional-attribute-alone#functional-axiom"
        );
    }

    #[test]
    fn what_this_class_cannot_shape_is_refused_naming_the_reason() {
        let refusal = |body: &str| match kompile_shape(&module(body)) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => (sentence, reason),
            other => panic!("expected a refusal, got {other:?}"),
        };
        // c113's shape: an axiom equates applications of a constructor.
        let (sentence, reason) = refusal(
            "  sort S{} []\n  symbol q{}(S{}) : S{} [constructor{}()]\n  symbol a{}() : S{} []\n  \
             axiom{R} \\equals{S{}, R} (q{}(a{}()), a{}()) []",
        );
        assert_eq!(sentence, 3);
        assert!(reason.contains("equates applications of q"), "{reason}");
        let (sentence, reason) =
            refusal("  sort S{} []\n  symbol inj{A}(A) : A [sortInjection{}()]");
        assert_eq!(sentence, 1);
        assert!(reason.contains("carries sortInjection but"), "{reason}");
        let (sentence, reason) =
            refusal("  sort S{} []\n  symbol p{}(S{}, S{}) : S{} [constructor{}(), assoc{}()]");
        assert_eq!(sentence, 1);
        assert!(reason.contains("carries assoc"), "{reason}");
        let (_, reason) = refusal("  sort S{} []\n  symbol g{}(S{}) : S{} [anywhere{}()]");
        assert!(reason.contains("carries anywhere"), "{reason}");
        let (_, reason) = refusal("  sort L{X} []\n  symbol n{X}() : L{X} []");
        assert!(reason.contains("sort parameters"), "{reason}");
        assert!(matches!(
            kompile_shape("[]\nmodule A\nendmodule []\nmodule B\nendmodule []\n"),
            Err(FormRewriteError::RefusedText { .. })
        ));
        // A function's equation whose right side is a constructor application is not refused.
        let fine = module(
            "  sort S{} []\n  symbol a{}() : S{} []\n  symbol f{}() : S{} [function{}()]\n  \
             axiom{R} \\equals{S{}, R} (f{}(), a{}()) []",
        );
        assert!(kompile_shape(&fine).is_ok());
    }

    /// The contract fixture's `Expr`, `Value` and `KResult` sorts
    /// (k2lean/tests/fixtures/contract/contract.k), written by hand with kompile's sort
    /// injection and subsort axioms and no other mark or axiom, the labels shortened.
    const CONTRACT: &str = "  hooked-sort SortBool{} [hasDomainValues{}(), hook{}(\"BOOL.Bool\")]\n  \
        sort SortExpr{} []\n  sort SortId{} [hasDomainValues{}(), token{}()]\n  \
        hooked-sort SortInt{} [hasDomainValues{}(), hook{}(\"INT.Int\")]\n  \
        sort SortKResult{} []\n  sort SortValue{} []\n  \
        symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
        symbol Lblwitness{}() : SortExpr{} []\n  symbol Lblread{}(SortId{}) : SortExpr{} []\n  \
        symbol Lbldisclose{}(SortExpr{}) : SortExpr{} []\n  \
        symbol Lblplus{}(SortExpr{}, SortExpr{}) : SortExpr{} []\n  \
        symbol Lbllt{}(SortExpr{}, SortExpr{}) : SortExpr{} []\n  \
        axiom{R} \\exists{R}(Val:SortValue{}, \\equals{SortValue{}, R}(Val:SortValue{}, inj{SortInt{}, SortValue{}}(From:SortInt{}))) [subsort{SortInt{}, SortValue{}}()]\n  \
        axiom{R} \\exists{R}(Val:SortValue{}, \\equals{SortValue{}, R}(Val:SortValue{}, inj{SortBool{}, SortValue{}}(From:SortBool{}))) [subsort{SortBool{}, SortValue{}}()]\n  \
        axiom{R} \\exists{R}(Val:SortKResult{}, \\equals{SortKResult{}, R}(Val:SortKResult{}, inj{SortValue{}, SortKResult{}}(From:SortValue{}))) [subsort{SortValue{}, SortKResult{}}()]\n  \
        axiom{R} \\exists{R}(Val:SortExpr{}, \\equals{SortExpr{}, R}(Val:SortExpr{}, inj{SortValue{}, SortExpr{}}(From:SortValue{}))) [subsort{SortValue{}, SortExpr{}}()]\n  \
        axiom{R} \\exists{R}(Val:SortExpr{}, \\equals{SortExpr{}, R}(Val:SortExpr{}, inj{SortId{}, SortExpr{}}(From:SortId{}))) [subsort{SortId{}, SortExpr{}}()]";

    /// What kompile wrote for them: the composition axiom of its module INJ
    /// (k2lean/tests/fixtures/contract/definition.kore, as in peano's), and the no-junk axioms of
    /// module CONTRACT, sentences 524, 534 and 540, the labels shortened.
    const CONTRACT_KOMPILED: &str = r"[]
module M
  axiom{S1, S2, S3, R} \equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1)) [simplification{}()]
  axiom{} \or{SortExpr{}}(Lblwitness{}(), \exists{SortExpr{}}(X0:SortId{}, Lblread{}(X0:SortId{})), \exists{SortExpr{}}(X0V2:SortExpr{}, Lbldisclose{}(X0V2:SortExpr{})), \exists{SortExpr{}}(X0V2:SortExpr{}, \exists{SortExpr{}}(X1:SortExpr{}, Lblplus{}(X0V2:SortExpr{}, X1:SortExpr{}))), \exists{SortExpr{}}(X0V2:SortExpr{}, \exists{SortExpr{}}(X1:SortExpr{}, Lbllt{}(X0V2:SortExpr{}, X1:SortExpr{}))), \exists{SortExpr{}}(Val:SortBool{}, inj{SortBool{}, SortExpr{}}(Val:SortBool{})), \exists{SortExpr{}}(ValV2:SortId{}, inj{SortId{}, SortExpr{}}(ValV2:SortId{})), \exists{SortExpr{}}(ValV3:SortInt{}, inj{SortInt{}, SortExpr{}}(ValV3:SortInt{})), \exists{SortExpr{}}(ValV4:SortValue{}, inj{SortValue{}, SortExpr{}}(ValV4:SortValue{})), \bottom{SortExpr{}}()) [constructor{}()]
  axiom{} \or{SortKResult{}}(\exists{SortKResult{}}(Val:SortBool{}, inj{SortBool{}, SortKResult{}}(Val:SortBool{})), \exists{SortKResult{}}(ValV2:SortInt{}, inj{SortInt{}, SortKResult{}}(ValV2:SortInt{})), \exists{SortKResult{}}(ValV3:SortValue{}, inj{SortValue{}, SortKResult{}}(ValV3:SortValue{})), \bottom{SortKResult{}}()) [constructor{}()]
  axiom{} \or{SortValue{}}(\exists{SortValue{}}(Val:SortBool{}, inj{SortBool{}, SortValue{}}(Val:SortBool{})), \exists{SortValue{}}(ValV2:SortInt{}, inj{SortInt{}, SortValue{}}(ValV2:SortInt{})), \bottom{SortValue{}}()) [constructor{}()]
endmodule []
";

    #[test]
    fn subsorts_get_kompiles_composition_axiom_and_no_junk_disjuncts_over_the_closure() {
        let text = module(CONTRACT);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        // The injection's declaration and the subsort axioms are kept as they are.
        assert_eq!(written[6], input[6]);
        assert_eq!(written[12..17], input[12..17]);
        let picked: Vec<Sentence> = result
            .applied
            .iter()
            .filter(|added| {
                matches!(
                    added.added,
                    ShapeAddition::InjectionCompositionAxiom | ShapeAddition::NoJunkAxiom
                )
            })
            .map(|added| written[added.sentence].clone())
            .collect();
        assert_eq!(picked, sentences(CONTRACT_KOMPILED));
        // The composition axiom is the first written, as kompile's module INJ precedes the others.
        let composition = result
            .applied
            .iter()
            .find(|added| added.added == ShapeAddition::InjectionCompositionAxiom)
            .unwrap();
        assert_eq!(
            (
                composition.sentence,
                composition.symbol.as_deref(),
                composition.sort.as_str()
            ),
            (input.len(), Some("inj"), "S3")
        );
        assert!(result.skipped.is_empty(), "{:?}", result.skipped);
        // Kompile writes no axiom of an injection besides these: no marks on `inj`, no
        // injectivity or no-confusion axiom naming it.
        assert!(result.applied.iter().all(|added| {
            added.symbol.as_deref() != Some("inj")
                || added.added == ShapeAddition::InjectionCompositionAxiom
        }));
        assert!(
            result
                .applied
                .iter()
                .all(|added| added.other.as_deref() != Some("inj"))
        );
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
    }

    /// As c448-inj-ctor-chain writes them: a chain of two subsort axioms, and a rule applying the
    /// injection along the chain, a pair of the closure kompile states no axiom for.
    #[test]
    fn an_injection_along_a_chain_is_in_the_closure_and_a_stated_composition_axiom_stays() {
        let text = module(
            "  sort SortA{} []\n  sort SortB{} []\n  sort SortM{} []\n  \
             symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
             symbol Lbla{}() : SortA{} []\n  symbol Lblc{}() : SortM{} []\n  \
             axiom{R} \\exists{R}(Val:SortB{}, \\equals{SortB{}, R}(Val:SortB{}, inj{SortA{}, SortB{}}(From:SortA{}))) [subsort{SortA{}, SortB{}}()]\n  \
             axiom{R} \\exists{R}(Val:SortM{}, \\equals{SortM{}, R}(Val:SortM{}, inj{SortB{}, SortM{}}(From:SortB{}))) [subsort{SortB{}, SortM{}}()]\n  \
             axiom{S1, S2, S3, R} \\equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1)) []\n  \
             axiom{} \\rewrites{SortM{}}(inj{SortA{}, SortM{}}(Lbla{}()), Lblc{}()) []",
        );
        let result = shaped(&text);
        let kinds = kinds(&result);
        assert!(kinds.contains(&(8, Some("inj"), None, "simplification-attribute")));
        let no_junk: Vec<&str> = result
            .applied
            .iter()
            .filter(|added| added.added == ShapeAddition::NoJunkAxiom)
            .map(|added| added.sort.as_str())
            .collect();
        assert_eq!(no_junk, ["SortA{}", "SortB{}", "SortM{}"]);
        let written = sentences(&result.text);
        let m = result
            .applied
            .iter()
            .find(|added| added.added == ShapeAddition::NoJunkAxiom && added.sort == "SortM{}")
            .map(|added| &written[added.sentence])
            .unwrap();
        assert_eq!(
            m,
            &sentences(
                "[]\nmodule M\n  axiom{} \\or{SortM{}}(Lblc{}(), \\exists{SortM{}}(Val:SortA{}, \
                 inj{SortA{}, SortM{}}(Val:SortA{})), \\exists{SortM{}}(ValV2:SortB{}, \
                 inj{SortB{}, SortM{}}(ValV2:SortB{})), \\bottom{SortM{}}()) [constructor{}()]\n\
                 endmodule []\n"
            )[0]
        );
        assert_eq!(shaped(&result.text).text, result.text);
    }

    #[test]
    fn a_subsort_relation_kompile_would_not_state_is_refused_naming_the_reason() {
        let refusal = |body: &str| match kompile_shape(&module(body)) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => (sentence, reason),
            other => panic!("expected a refusal, got {other:?}"),
        };
        let head = "  sort SortS{} []\n  sort SortT{} []\n  \
                    symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
                    symbol Lbla{}() : SortS{} []\n";
        let subsort = |a: &str, b: &str| {
            format!(
                "  axiom{{R}} \\exists{{R}}(Val:{b}, \\equals{{{b}, R}}(Val:{b}, \
                 inj{{{a}, {b}}}(From:{a}))) [subsort{{{a}, {b}}}()]\n"
            )
        };
        // c442's shape: an injection at a pair no subsort axiom states.
        let (sentence, reason) = refusal(&format!(
            "{head}  axiom{{}} \\rewrites{{SortT{{}}}}(inj{{SortS{{}}, SortT{{}}}}(Lbla{{}}()), inj{{SortS{{}}, SortT{{}}}}(Lbla{{}}())) []"
        ));
        assert_eq!(sentence, 4);
        assert!(reason.contains("outside the subsort relation"), "{reason}");
        // c470's shape: an injection of a sort into itself.
        let (_, reason) = refusal(&format!(
            "{head}  axiom{{R}} \\exists{{R}}(Val:SortS{{}}, \\equals{{SortS{{}}, R}}(Val:SortS{{}}, inj{{SortS{{}}, SortS{{}}}}(From:SortS{{}}))) []"
        ));
        assert!(reason.contains("outside the subsort relation"), "{reason}");
        // c445's shape: a cycle.
        let (sentence, reason) = refusal(&format!(
            "{head}{}{}",
            subsort("SortS{}", "SortT{}"),
            subsort("SortT{}", "SortS{}")
        ));
        assert_eq!(sentence, 4);
        assert!(reason.contains("cycle"), "{reason}");
        // A subsort attribute on another pattern.
        let (sentence, reason) = refusal(&format!(
            "{head}  axiom{{R}} \\top{{R}}() [subsort{{SortS{{}}, SortT{{}}}}()]"
        ));
        assert_eq!(sentence, 4);
        assert!(reason.contains("not the subsort axiom"), "{reason}");
        // A subsort attribute with no sort injection declared.
        let (_, reason) = refusal(&format!(
            "  sort SortS{{}} []\n  sort SortT{{}} []\n{}",
            subsort("SortS{}", "SortT{}")
        ));
        assert!(
            reason.contains("does not declare the sort injection"),
            "{reason}"
        );
        // c446's shape: a constructor named as the overloading symbol.
        let (sentence, reason) = refusal(&format!(
            "{head}  symbol Lblc{{}}() : SortT{{}} []\n  symbol Lble{{}}() : SortT{{}} []\n{}  \
             axiom{{R}} \\top{{R}}() [symbol-overload{{}}(Lblc{{}}(), Lble{{}}())]",
            subsort("SortS{}", "SortT{}")
        ));
        assert_eq!(sentence, 7);
        assert!(reason.contains("overloading symbol"), "{reason}");
    }

    /// The overload fixture's `Ids` and `Exps` lists (k2lean/tests/fixtures/overload, module
    /// OVERLOAD, sentences 282-285, 3022 and 3023), the labels shortened: `Exps`'s productions
    /// overload `Ids`'s, so kompile declares them anywhere symbols; the overload equations kept,
    /// no other axiom.
    const OVERLOAD: &str = "  sort SortExp{} []\n  sort SortExps{} []\n  \
        sort SortId{} [hasDomainValues{}(), token{}()]\n  sort SortIds{} []\n  \
        symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
        symbol LblcommaIds{}(SortId{}, SortIds{}) : SortIds{} [constructor{}(), functional{}(), injective{}()]\n  \
        symbol LblnilIds{}() : SortIds{} [constructor{}(), functional{}(), injective{}()]\n  \
        symbol LblcommaExps{}(SortExp{}, SortExps{}) : SortExps{} [anywhere{}(), functional{}(), injective{}()]\n  \
        symbol LblnilExps{}() : SortExps{} [anywhere{}(), functional{}(), injective{}(), symbol'Kywd'{}(\".List{Exps}\")]\n  \
        axiom{R} \\exists{R}(Val:SortExp{}, \\equals{SortExp{}, R}(Val:SortExp{}, inj{SortId{}, SortExp{}}(From:SortId{}))) [subsort{SortId{}, SortExp{}}()]\n  \
        axiom{R} \\exists{R}(Val:SortExps{}, \\equals{SortExps{}, R}(Val:SortExps{}, inj{SortIds{}, SortExps{}}(From:SortIds{}))) [subsort{SortIds{}, SortExps{}}()]\n  \
        axiom{R} \\equals{SortExps{}, R}(LblcommaExps{}(inj{SortId{}, SortExp{}}(K0:SortId{}), inj{SortIds{}, SortExps{}}(K1:SortIds{})), inj{SortIds{}, SortExps{}}(LblcommaIds{}(K0:SortId{}, K1:SortIds{}))) [symbol-overload{}(LblcommaExps{}(), LblcommaIds{}())]\n  \
        axiom{R} \\equals{SortExps{}, R}(LblnilExps{}(), inj{SortIds{}, SortExps{}}(LblnilIds{}())) [symbol-overload{}(LblnilExps{}(), LblnilIds{}())]";

    /// What kompile wrote for them (OVERLOAD sentences 2954-2961 and 3002), the labels shortened:
    /// the anywhere symbols' axioms are a constructor's, in the one declaration-order run.
    const OVERLOAD_KOMPILED: &str = r"[]
module M
  axiom{R} \exists{R}(Val:SortIds{}, \equals{SortIds{}, R}(Val:SortIds{}, LblcommaIds{}(K0:SortId{}, K1:SortIds{}))) [functional{}()]
  axiom{} \implies{SortIds{}}(\and{SortIds{}}(LblcommaIds{}(X0:SortId{}, X1:SortIds{}), LblcommaIds{}(Y0:SortId{}, Y1:SortIds{})), LblcommaIds{}(\and{SortId{}}(X0:SortId{}, Y0:SortId{}), \and{SortIds{}}(X1:SortIds{}, Y1:SortIds{}))) [constructor{}()]
  axiom{} \not{SortIds{}}(\and{SortIds{}}(LblcommaIds{}(X0:SortId{}, X1:SortIds{}), LblnilIds{}())) [constructor{}()]
  axiom{R} \exists{R}(Val:SortIds{}, \equals{SortIds{}, R}(Val:SortIds{}, LblnilIds{}())) [functional{}()]
  axiom{R} \exists{R}(Val:SortExps{}, \equals{SortExps{}, R}(Val:SortExps{}, LblcommaExps{}(K0:SortExp{}, K1:SortExps{}))) [functional{}()]
  axiom{} \implies{SortExps{}}(\and{SortExps{}}(LblcommaExps{}(X0:SortExp{}, X1:SortExps{}), LblcommaExps{}(Y0:SortExp{}, Y1:SortExps{})), LblcommaExps{}(\and{SortExp{}}(X0:SortExp{}, Y0:SortExp{}), \and{SortExps{}}(X1:SortExps{}, Y1:SortExps{}))) [constructor{}()]
  axiom{} \not{SortExps{}}(\and{SortExps{}}(LblcommaExps{}(X0:SortExp{}, X1:SortExps{}), LblnilExps{}())) [constructor{}()]
  axiom{R} \exists{R}(Val:SortExps{}, \equals{SortExps{}, R}(Val:SortExps{}, LblnilExps{}())) [functional{}()]
  axiom{} \or{SortExps{}}(\exists{SortExps{}}(X0:SortExp{}, \exists{SortExps{}}(X1:SortExps{}, LblcommaExps{}(X0:SortExp{}, X1:SortExps{}))), LblnilExps{}(), \exists{SortExps{}}(Val:SortIds{}, inj{SortIds{}, SortExps{}}(Val:SortIds{})), \bottom{SortExps{}}()) [constructor{}()]
endmodule []
";

    #[test]
    fn anywhere_symbols_get_a_constructors_axioms_and_no_mark_and_their_overloads_stay() {
        let text = module(OVERLOAD);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        // The anywhere declarations and the overload equations are kept as they are; the
        // constructors already carry their marks.
        assert_eq!(written[..input.len()], input[..]);
        let picked: Vec<Sentence> = result
            .applied
            .iter()
            .filter(|added| {
                added.sort.starts_with("SortIds") && added.added != ShapeAddition::NoJunkAxiom
                    || added.sort.starts_with("SortExps")
            })
            .map(|added| written[added.sentence].clone())
            .collect();
        assert_eq!(picked, sentences(OVERLOAD_KOMPILED));
        let added = kinds(&result);
        assert!(!added.iter().any(|(_, _, _, kind)| kind.ends_with("-mark")));
        // After the composition axiom and the four axioms of `Ids`'s constructors.
        assert!(added.contains(&(
            input.len() + 7,
            Some("LblcommaExps"),
            Some("LblnilExps"),
            "no-confusion-axiom"
        )));
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
        // The overloads are of another sort than the anywhere symbols (`Ids` below `Exps`), so no
        // no-confusion axiom is written between a pair and nothing contradicts.
        assert!(
            result.contradictions.is_empty(),
            "{:?}",
            result.contradictions
        );
        assert!(
            again.contradictions.is_empty(),
            "{:?}",
            again.contradictions
        );
    }

    /// The t197-overload-ctor family as c380-ovl-covered-lower writes it: `sumEE` anywhere,
    /// `sumEI` its overload at a subsort, and kompile's axioms of t197 sentences 246-250, the
    /// sorts renamed.
    #[test]
    fn an_anywhere_symbol_is_confused_with_no_constructor_its_overload_included() {
        let text = module(
            "  sort SortE{} []\n  sort SortV{} []\n  \
             symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
             symbol Lblv{}() : SortV{} []\n  \
             symbol LblsumEE{}(SortE{}, SortE{}) : SortE{} [anywhere{}(), functional{}(), injective{}()]\n  \
             symbol LblsumEI{}(SortE{}, SortV{}) : SortE{} [constructor{}(), functional{}(), injective{}()]\n  \
             axiom{R} \\exists{R}(Val:SortE{}, \\equals{SortE{}, R}(Val:SortE{}, inj{SortV{}, SortE{}}(From:SortV{}))) [subsort{SortV{}, SortE{}}()]\n  \
             axiom{R} \\equals{SortE{}, R}(LblsumEE{}(K0:SortE{}, inj{SortV{}, SortE{}}(K1:SortV{})), LblsumEI{}(K0:SortE{}, K1:SortV{})) [symbol-overload{}(LblsumEE{}(), LblsumEI{}())]",
        );
        let result = shaped(&text);
        let written = sentences(&result.text);
        let run: Vec<Sentence> = result
            .applied
            .iter()
            .filter(|added| {
                added
                    .symbol
                    .as_deref()
                    .is_some_and(|name| name.starts_with("Lblsum"))
            })
            .map(|added| written[added.sentence].clone())
            .collect();
        let expected = sentences(
            r"[]
module M
  axiom{R} \exists{R}(Val:SortE{}, \equals{SortE{}, R}(Val:SortE{}, LblsumEE{}(K0:SortE{}, K1:SortE{}))) [functional{}()]
  axiom{} \implies{SortE{}}(\and{SortE{}}(LblsumEE{}(X0:SortE{}, X1:SortE{}), LblsumEE{}(Y0:SortE{}, Y1:SortE{})), LblsumEE{}(\and{SortE{}}(X0:SortE{}, Y0:SortE{}), \and{SortE{}}(X1:SortE{}, Y1:SortE{}))) [constructor{}()]
  axiom{} \not{SortE{}}(\and{SortE{}}(LblsumEE{}(X0:SortE{}, X1:SortE{}), LblsumEI{}(Y0:SortE{}, Y1:SortV{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortE{}, \equals{SortE{}, R}(Val:SortE{}, LblsumEI{}(K0:SortE{}, K1:SortV{}))) [functional{}()]
  axiom{} \implies{SortE{}}(\and{SortE{}}(LblsumEI{}(X0:SortE{}, X1:SortV{}), LblsumEI{}(Y0:SortE{}, Y1:SortV{})), LblsumEI{}(\and{SortE{}}(X0:SortE{}, Y0:SortE{}), \and{SortV{}}(X1:SortV{}, Y1:SortV{}))) [constructor{}()]
endmodule []
",
        );
        assert_eq!(run, expected);
        // The overload equation (sentence 7) and the no-confusion axiom between `sumEE` and
        // `sumEI` (the third axiom above) contradict where `SortE` and `SortV` are inhabited
        // (`Lblv` inhabits `SortV`): reported, and reported again on the output, which adds
        // nothing.
        let contradiction = ShapeContradiction {
            module: "M".to_owned(),
            sentence: 7,
            symbol: "LblsumEE".to_owned(),
            other: "LblsumEI".to_owned(),
            sort: "SortE{}".to_owned(),
            kind: "overload-vs-no-confusion",
        };
        assert_eq!(result.contradictions, std::slice::from_ref(&contradiction));
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
        assert_eq!(again.contradictions, [contradiction]);
    }

    /// An anywhere symbol `f` between two constructors at a sort carrying a LIST or INT hook: `f`
    /// is left with its reason, its declaration as written, and no axiom names it but its
    /// functional axiom, its own `functional{}()` read (no injectivity axiom, no no-confusion
    /// axiom on either side; the sort gets no no-junk axiom at all), while `p` and `q` are shaped
    /// and set apart. The same text with the sort's hook
    /// dropped, the only difference, gives `f` every axiom a constructor gets, its disjunct in the
    /// sort's no-junk axiom among them.
    #[test]
    fn an_anywhere_symbol_at_a_hooked_sort_is_left_and_at_a_hookless_one_is_shaped() {
        let at = |attributes: &str| {
            module(&format!(
                "  sort L{{}} [{attributes}]\n  symbol p{{}}() : L{{}} [constructor{{}}()]\n  \
                 symbol f{{}}(L{{}}) : L{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]\n  \
                 symbol q{{}}() : L{{}} [constructor{{}}()]\n"
            ))
        };
        fn names_f(result: &KompileShaped) -> Vec<(Option<&str>, Option<&str>, &str)> {
            kinds(result)
                .into_iter()
                .filter(|(_, symbol, other, _)| *symbol == Some("f") || *other == Some("f"))
                .map(|(_, symbol, other, added)| (symbol, other, added))
                .collect()
        }
        for hook in ["hook{}(\"LIST.List\")", "hook{}(\"INT.Int\")"] {
            let hooked = at(hook);
            let result = shaped(&hooked);
            let left: Vec<_> = result
                .left
                .iter()
                .map(|left| (left.sentence, left.symbol.as_str(), left.mark.as_str()))
                .collect();
            assert_eq!(left, [(2, "f", RESULT_SORT_HOOK)], "{hook}");
            assert!(
                result.left[0].reason.starts_with(&format!(
                    "anywhere symbol f has result sort L{{}}, which carries {hook}, which fixes \
                     the sort's elements"
                )),
                "{}",
                result.left[0].reason
            );
            // Its own `functional{}()` read as its functional axiom is the one axiom naming it.
            assert_eq!(
                names_f(&result),
                [(Some("f"), None, "functional-axiom")],
                "{hook}"
            );
            assert_eq!(result.readings, [FUNCTIONAL_ATTRIBUTE_READING]);
            assert!(kinds(&result).iter().any(|&(_, symbol, other, added)| {
                (symbol, other, added) == (Some("p"), Some("q"), "no-confusion-axiom")
            }));
            assert_eq!(
                result.skipped,
                [NoJunkSkipped {
                    module: "M".to_owned(),
                    sort: "L".to_owned(),
                    reason: "domain-values",
                }]
            );
            // `f`'s declaration is the input's.
            assert_eq!(sentences(&result.text)[2], sentences(&hooked)[2]);
            assert!(result.contradictions.is_empty());
            // A second run adds nothing and leaves `f` again.
            let again = shaped(&result.text);
            assert!(again.applied.is_empty(), "{:?}", again.applied);
            assert_eq!(again.left, result.left);
            // Step 0c leaves `f` for its own `anywhere` mark, whatever its sort.
            let free: Vec<_> = marked(&hooked)
                .left
                .into_iter()
                .map(|left| (left.symbol, left.mark))
                .collect();
            assert_eq!(free, [("f".to_owned(), ANYWHERE.to_owned())]);
        }

        let hookless = at("");
        let result = shaped(&hookless);
        assert!(result.left.is_empty());
        assert!(result.skipped.is_empty());
        let named: Vec<_> = kinds(&result)
            .into_iter()
            .filter(|(_, symbol, other, _)| *symbol == Some("f") || *other == Some("f"))
            .map(|(_, symbol, other, added)| (symbol, other, added))
            .collect();
        assert_eq!(
            named,
            [
                (Some("p"), Some("f"), "no-confusion-axiom"),
                (Some("f"), None, "functional-axiom"),
                (Some("f"), None, "injectivity-axiom"),
                (Some("f"), Some("q"), "no-confusion-axiom"),
            ]
        );
        let sort = Sort::Application {
            name: "L".to_owned(),
            arguments: Vec::new(),
        };
        let (none, l): (&[Sort], &[Sort]) = (&[], std::slice::from_ref(&sort));
        let no_junk = no_junk_axiom(&[("p", none), ("f", l), ("q", none)], &[], &sort);
        assert!(sentences(&result.text).contains(&no_junk));
    }

    /// The t197-overload-ctor family of the test above with `SortE` hooked: `sumEE` is left, its
    /// overload equation is kept as the text writes it, and with no no-confusion axiom between
    /// `sumEE` and `sumEI` none contradicts it. An equation of `sumEE`'s applications that is no
    /// overload equation is accepted where the other operand is a symbol left too, and refused
    /// where it is a constructor, the only difference. The same text with `SortE`'s hook dropped,
    /// the only difference, shapes `sumEE` and reports the overload contradicting its no-confusion
    /// axiom with `sumEI`.
    #[test]
    fn an_anywhere_symbol_at_a_hooked_sort_keeps_its_overload_equation_and_contradicts_nothing() {
        let family_at = |sort_attributes: &str, constant: &str| {
            format!(
                "  sort SortE{{}} [{sort_attributes}]\n  sort SortV{{}} []\n  \
                 symbol inj{{From, To}}(From) : To [sortInjection{{}}()]\n  \
                 symbol Lblv{{}}() : SortV{{}} []\n  \
                 symbol LblsumEE{{}}(SortE{{}}, SortE{{}}) : SortE{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]\n  \
                 symbol LblsumEI{{}}(SortE{{}}, SortV{{}}) : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n  \
                 symbol Lblc{{}}() : SortE{{}} [{constant}]\n  \
                 axiom{{R}} \\exists{{R}}(Val:SortE{{}}, \\equals{{SortE{{}}, R}}(Val:SortE{{}}, inj{{SortV{{}}, SortE{{}}}}(From:SortV{{}}))) [subsort{{SortV{{}}, SortE{{}}}}()]\n  \
                 axiom{{R}} \\equals{{SortE{{}}, R}}(LblsumEE{{}}(K0:SortE{{}}, inj{{SortV{{}}, SortE{{}}}}(K1:SortV{{}})), LblsumEI{{}}(K0:SortE{{}}, K1:SortV{{}})) [symbol-overload{{}}(LblsumEE{{}}(), LblsumEI{{}}())]\n"
            )
        };
        let family = |constant: &str| family_at("hook{}(\"LIST.List\")", constant);
        let text = module(&family(""));
        let result = shaped(&text);
        let left: Vec<_> = result
            .left
            .iter()
            .map(|left| (left.sentence, left.symbol.as_str()))
            .collect();
        assert_eq!(left, [(4, "LblsumEE"), (6, "Lblc")]);
        // `sumEE`'s declaration and the overload equation (sentence 8) are kept as written; only
        // `Lblv`'s declaration (sentence 3) gains marks.
        let written = sentences(&result.text);
        let input = sentences(&text);
        for index in (0..input.len()).filter(|index| *index != 3) {
            assert_eq!(written[index], input[index], "sentence {index}");
        }
        // The one axiom naming `sumEE` is its functional axiom, its own `functional{}()` read;
        // `Lblc`, which carries no `functional{}()`, gets none.
        let named: Vec<_> = kinds(&result)
            .into_iter()
            .filter(|(_, symbol, other, _)| {
                [*symbol, *other]
                    .iter()
                    .any(|name| matches!(name, Some("LblsumEE" | "Lblc")))
            })
            .map(|(_, symbol, other, added)| (symbol, other, added))
            .collect();
        assert_eq!(named, [(Some("LblsumEE"), None, "functional-axiom")]);
        assert_eq!(result.readings, [FUNCTIONAL_ATTRIBUTE_READING]);
        assert!(
            result.contradictions.is_empty(),
            "{:?}",
            result.contradictions
        );
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.contradictions.is_empty());

        let hookless = shaped(&module(&family_at("", "")));
        assert!(hookless.left.is_empty());
        assert_eq!(
            hookless.contradictions,
            [ShapeContradiction {
                module: "M".to_owned(),
                sentence: 8,
                symbol: "LblsumEE".to_owned(),
                other: "LblsumEI".to_owned(),
                sort: "SortE{}".to_owned(),
                kind: "overload-vs-no-confusion",
            }]
        );

        let equated = |constant: &str| {
            kompile_shape(&module(&format!(
                "{}  axiom{{R}} \\equals{{SortE{{}}, R}}(LblsumEE{{}}(K0:SortE{{}}, K1:SortE{{}}), Lblc{{}}()) []",
                family(constant)
            )))
        };
        assert!(equated("").is_ok());
        match equated("constructor{}()") {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => {
                assert_eq!(sentence, 9);
                assert!(reason.contains("equates applications of Lblc"), "{reason}");
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    #[test]
    fn an_anywhere_symbol_or_overload_kompile_would_not_write_is_refused_naming_the_reason() {
        let refusal = |body: &str| match kompile_shape(&module(body)) {
            Err(FormRewriteError::Refused {
                sentence, reason, ..
            }) => (sentence, reason),
            other => panic!("expected a refusal, got {other:?}"),
        };
        // c131, c132, c134, c135 and c173's shapes: anywhere declared otherwise than kompile does.
        for marks in [
            "anywhere{}(), functional{}()",
            "anywhere{}(), injective{}()",
            "anywhere{}(), total{}()",
            "anywhere{}()",
            "anywhere{}(), constructor{}(), functional{}(), injective{}()",
            "anywhere{}(), functional{}(), injective{}(), total{}()",
            "anywhere{}(), function{}(), functional{}(), injective{}()",
        ] {
            let (sentence, reason) = refusal(&format!(
                "  sort S{{}} []\n  symbol k{{}}(S{{}}) : S{{}} [{marks}]"
            ));
            assert_eq!(sentence, 1, "{marks}");
            assert!(reason.contains("carries anywhere but"), "{marks}: {reason}");
        }
        let family = "  sort SortE{} []\n  sort SortV{} []\n  \
             symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
             symbol LblsumEE{}(SortE{}, SortE{}) : SortE{} [anywhere{}(), functional{}(), injective{}()]\n  \
             symbol LblsumEI{}(SortE{}, SortV{}) : SortE{} [constructor{}(), functional{}(), injective{}()]\n  \
             symbol Lblc{}() : SortE{} []\n  \
             axiom{R} \\exists{R}(Val:SortE{}, \\equals{SortE{}, R}(Val:SortE{}, inj{SortV{}, SortE{}}(From:SortV{}))) [subsort{SortV{}, SortE{}}()]\n";
        // c173's shape: anywhere, constructor and unit on one symbol; the anywhere reason first.
        let (_, reason) = refusal(
            "  sort S{} []\n  symbol e{}() : S{} [functional{}()]\n  \
             symbol c{}(S{}, S{}) : S{} [anywhere{}(), constructor{}(), unit{}(e{}())]",
        );
        assert!(reason.contains("carries anywhere but"), "{reason}");
        // An overload attribute naming the anywhere symbol on another pattern than kompile's
        // equation for the pair.
        let (sentence, reason) = refusal(&format!(
            "{family}  axiom{{R}} \\top{{R}}() [symbol-overload{{}}(LblsumEE{{}}(), LblsumEI{{}}())]"
        ));
        assert_eq!(sentence, 7);
        assert!(reason.contains("not the overload equation"), "{reason}");
        let (_, reason) = refusal(&format!(
            "{family}  axiom{{R}} \\equals{{SortE{{}}, R}}(LblsumEE{{}}(K0:SortE{{}}, K1:SortE{{}}), LblsumEI{{}}(K0:SortE{{}}, K1:SortV{{}})) [symbol-overload{{}}(LblsumEE{{}}(), LblsumEI{{}}())]"
        ));
        assert!(reason.contains("not the overload equation"), "{reason}");
        // Another equation of the anywhere symbol's applications is refused as a constructor's.
        let (sentence, reason) = refusal(&format!(
            "{family}  axiom{{R}} \\equals{{SortE{{}}, R}}(LblsumEE{{}}(K0:SortE{{}}, K1:SortE{{}}), Lblc{{}}()) []"
        ));
        assert_eq!(sentence, 7);
        assert!(
            reason.contains("equates applications of LblsumEE"),
            "{reason}"
        );
    }

    /// The marks no kompiled text here shows: c97's shape (`plus` with `unit` and no function or
    /// constructor mark), c447's (`c` with `idem` alone), `idem` on a constructor, alone or beside
    /// `unit`, `unit` on a constructor beside `assoc`, and a unit constructor not of t100's shape
    /// (another argument sort, a unit not a declared constant of its sort).
    #[test]
    fn a_unit_or_idem_mark_no_kompiled_text_shows_is_refused_naming_the_mark() {
        for (marks, law) in [
            (
                "unit{}(e{}())",
                "carries unit, whose law (f(K, u) = K and f(u, K) = K)",
            ),
            ("idem{}()", "carries idem, whose law (f(K, K) = K)"),
            ("constructor{}(), functional{}(), idem{}()", "carries idem"),
            ("constructor{}(), idem{}(), unit{}(e{}())", "carries idem"),
            ("constructor{}(), assoc{}(), unit{}(e{}())", "carries assoc"),
            (
                "constructor{}(), unit{}(d{}())",
                "constructor c carries unit, which kompile writes",
            ),
        ] {
            let text = module(&format!(
                "  sort S{{}} []\n  symbol e{{}}() : S{{}} []\n  \
                 symbol c{{}}(S{{}}, S{{}}) : S{{}} [{marks}]"
            ));
            match kompile_shape(&text) {
                Err(FormRewriteError::Refused {
                    sentence, reason, ..
                }) => {
                    assert_eq!(sentence, 2, "{marks}");
                    assert!(reason.contains(law), "{marks}: {reason}");
                }
                other => panic!("{marks}: expected a refusal, got {other:?}"),
            }
        }
        let text = module(
            "  sort S{} []\n  sort T{} []\n  symbol e{}() : S{} []\n  \
             symbol c{}(S{}, T{}) : S{} [constructor{}(), unit{}(e{}())]",
        );
        let Err(FormRewriteError::Refused { reason, .. }) = kompile_shape(&text) else {
            panic!("a unit constructor of S × T → S is refused");
        };
        assert!(reason.contains("S × S → S"), "{reason}");
    }

    /// t100-ctor-unit's declarations of `SortExp{}`'s symbols, as kompile 7.1.337 writes them
    /// (kore.txt:2, 4, 8, 12): `plus` a constructor carrying `unit{}(Lbl'Stop'E{}())`, no assoc.
    const T100_DECLARATIONS: &str = "  sort SortExp{} []\n  \
        symbol Lbl'Stop'E{}() : SortExp{} [constructor{}(), functional{}(), injective{}(), symbol'Kywd'{}(\".E\")]\n  \
        symbol Lblplus{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), functional{}(), injective{}(), symbol'Kywd'{}(\"plus\"), unit{}(Lbl'Stop'E{}())]\n  \
        symbol Lblx{}() : SortExp{} [constructor{}(), functional{}(), injective{}(), symbol'Kywd'{}(\"x\")]\n";

    /// The axioms kompile wrote for them, in its order (kore.txt:16, 18, 20, 24, 26, 28, 30, 32):
    /// a constructor's, no unit axiom; the no-confusion axioms of `plus` are t100's errata.
    const T100_AXIOMS: &str = r"  axiom{R} \exists{R} (Val:SortExp{}, \equals{SortExp{}, R} (Val:SortExp{}, Lbl'Stop'E{}())) [functional{}()]
  axiom{}\not{SortExp{}} (\and{SortExp{}} (Lbl'Stop'E{}(), Lblplus{}(Y0:SortExp{}, Y1:SortExp{}))) [constructor{}()]
  axiom{}\not{SortExp{}} (\and{SortExp{}} (Lbl'Stop'E{}(), Lblx{}())) [constructor{}()]
  axiom{R} \exists{R} (Val:SortExp{}, \equals{SortExp{}, R} (Val:SortExp{}, Lblplus{}(K0:SortExp{}, K1:SortExp{}))) [functional{}()]
  axiom{}\implies{SortExp{}} (\and{SortExp{}} (Lblplus{}(X0:SortExp{}, X1:SortExp{}), Lblplus{}(Y0:SortExp{}, Y1:SortExp{})), Lblplus{}(\and{SortExp{}} (X0:SortExp{}, Y0:SortExp{}), \and{SortExp{}} (X1:SortExp{}, Y1:SortExp{}))) [constructor{}()]
  axiom{}\not{SortExp{}} (\and{SortExp{}} (Lblplus{}(X0:SortExp{}, X1:SortExp{}), Lblx{}())) [constructor{}()]
  axiom{R} \exists{R} (Val:SortExp{}, \equals{SortExp{}, R} (Val:SortExp{}, Lblx{}())) [functional{}()]
  axiom{} \or{SortExp{}} (Lbl'Stop'E{}(), \exists{SortExp{}} (X0:SortExp{}, \exists{SortExp{}} (X1:SortExp{}, Lblplus{}(X0:SortExp{}, X1:SortExp{}))), Lblx{}(), \bottom{SortExp{}}()) [constructor{}()]
";

    /// A constructor carrying `unit` and no assoc gets exactly the axioms kompile writes for it,
    /// a constructor's and no unit axiom; kompile's own text (c2155's sentences) is unchanged.
    #[test]
    fn a_constructor_marked_unit_gets_kompiles_constructor_axioms_and_no_unit_axiom() {
        let text = module(T100_DECLARATIONS);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        assert_eq!(written[..input.len()], input[..]);
        assert_eq!(written[input.len()..], sentences(&module(T100_AXIOMS))[..]);
        assert!(
            kinds(&result)
                .iter()
                .all(|(_, _, _, kind)| !kind.starts_with("unit")),
            "{:?}",
            result.applied
        );
        assert!(
            result.contradictions.is_empty(),
            "{:?}",
            result.contradictions
        );
        // c2155's text: kompile's sentences and the rewrite axiom x => .E.
        let kompiled = module(&format!(
            "{T100_DECLARATIONS}{T100_AXIOMS}  axiom{{}} \\rewrites{{SortExp{{}}}} (Lblx{{}}(), Lbl'Stop'E{{}}()) []\n"
        ));
        let again = shaped(&kompiled);
        assert_eq!(again.text, kompiled);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
        // c170's shape, `e` and `c` hand-written: `c` keeps its unit mark and gets a
        // constructor's marks and axioms.
        let c170 = shaped(&module(
            "  sort SortS{} []\n  symbol Lble{}() : SortS{} [constructor{}()]\n  \
             symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}())]\n",
        ));
        assert_eq!(
            sentences(&c170.text)[2],
            sentences(&module(
                "  symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}()), functional{}(), injective{}()]\n"
            ))[0]
        );
    }

    /// The peano fixture's list and set concatenations and their units, as kompile declares them
    /// (PEANO 26 and 45; the units' declarations shortened), the labels shortened.
    const PEANO_LAWS: &str = "  hooked-sort SortList{} [hook{}(\"LIST.List\")]\n  \
        hooked-sort SortSet{} [hook{}(\"SET.Set\")]\n  \
        hooked-symbol LblList{}(SortList{}, SortList{}) : SortList{} [element{}(LblListItem{}()), function{}(), functional{}(), hook{}(\"LIST.concat\"), total{}(), unit{}(LbldotList{}())]\n  \
        hooked-symbol LbldotList{}() : SortList{} [function{}(), functional{}(), hook{}(\"LIST.unit\"), total{}()]\n  \
        hooked-symbol LblSet{}(SortSet{}, SortSet{}) : SortSet{} [element{}(LblSetItem{}()), function{}(), hook{}(\"SET.concat\"), idem{}(), unit{}(LbldotSet{}())]\n  \
        hooked-symbol LbldotSet{}() : SortSet{} [function{}(), functional{}(), hook{}(\"SET.unit\"), total{}()]";

    /// What kompile wrote for them (PEANO 124-127 and 137-140), the labels shortened: no
    /// associativity axiom, as no declaration is marked assoc, and no functional axiom for the set
    /// concatenation, not marked total.
    const PEANO_LAWS_KOMPILED: &str = r"[]
module M
  axiom{R} \equals{SortList{}, R}(LblList{}(K:SortList{}, LbldotList{}()), K:SortList{}) [unit{}()]
  axiom{R} \equals{SortList{}, R}(LblList{}(LbldotList{}(), K:SortList{}), K:SortList{}) [unit{}()]
  axiom{R} \exists{R}(Val:SortList{}, \equals{SortList{}, R}(Val:SortList{}, LblList{}(K0:SortList{}, K1:SortList{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortList{}, \equals{SortList{}, R}(Val:SortList{}, LbldotList{}())) [functional{}()]
  axiom{R} \equals{SortSet{}, R}(LblSet{}(K:SortSet{}, K:SortSet{}), K:SortSet{}) [idem{}()]
  axiom{R} \equals{SortSet{}, R}(LblSet{}(K:SortSet{}, LbldotSet{}()), K:SortSet{}) [unit{}()]
  axiom{R} \equals{SortSet{}, R}(LblSet{}(LbldotSet{}(), K:SortSet{}), K:SortSet{}) [unit{}()]
  axiom{R} \exists{R}(Val:SortSet{}, \equals{SortSet{}, R}(Val:SortSet{}, LbldotSet{}())) [functional{}()]
endmodule []
";

    #[test]
    fn functions_marked_unit_or_idem_get_kompiles_law_axioms_before_their_functional_axiom() {
        let text = module(PEANO_LAWS);
        let result = shaped(&text);
        let written = sentences(&result.text);
        let input = sentences(&text);
        assert_eq!(written[..input.len()], input[..]);
        assert_eq!(written[input.len()..], sentences(PEANO_LAWS_KOMPILED)[..]);
        let added: Vec<_> = kinds(&result)
            .into_iter()
            .map(|(_, symbol, _, kind)| (symbol, kind))
            .collect();
        assert_eq!(
            added,
            [
                (Some("LblList"), "unit-axiom"),
                (Some("LblList"), "unit-axiom"),
                (Some("LblList"), "functional-axiom"),
                (Some("LbldotList"), "functional-axiom"),
                (Some("LblSet"), "idem-axiom"),
                (Some("LblSet"), "unit-axiom"),
                (Some("LblSet"), "unit-axiom"),
                (Some("LbldotSet"), "functional-axiom"),
            ]
        );
        let again = shaped(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty(), "{:?}", again.applied);
    }

    /// A function the text marks assoc gets PEANO 123's associativity axiom before its other laws;
    /// a law the text states without its attribute gets the attribute (c101 states its idem axiom
    /// with it, and is unchanged).
    #[test]
    fn a_function_marked_assoc_gets_the_associativity_axiom_and_a_stated_law_its_attribute() {
        let text = module(
            "  sort SortList{} []\n  symbol LbldotList{}() : SortList{} []\n  \
             symbol LblList{}(SortList{}, SortList{}) : SortList{} [function{}(), assoc{}(), idem{}(), unit{}(LbldotList{}())]\n  \
             axiom{R} \\equals{SortList{}, R}(LblList{}(K:SortList{}, K:SortList{}), K:SortList{}) []",
        );
        let result = shaped(&text);
        let written = sentences(&result.text);
        let laws: Vec<Sentence> = result
            .applied
            .iter()
            .filter(|added| added.symbol.as_deref() == Some("LblList"))
            .map(|added| written[added.sentence].clone())
            .collect();
        let expected = sentences(
            r"[]
module M
  axiom{R} \equals{SortList{}, R}(LblList{}(K:SortList{}, K:SortList{}), K:SortList{}) [idem{}()]
  axiom{R} \equals{SortList{}, R}(LblList{}(LblList{}(K1:SortList{}, K2:SortList{}), K3:SortList{}), LblList{}(K1:SortList{}, LblList{}(K2:SortList{}, K3:SortList{}))) [assoc{}()]
  axiom{R} \equals{SortList{}, R}(LblList{}(K:SortList{}, LbldotList{}()), K:SortList{}) [unit{}()]
  axiom{R} \equals{SortList{}, R}(LblList{}(LbldotList{}(), K:SortList{}), K:SortList{}) [unit{}()]
endmodule []
",
        );
        assert_eq!(laws, expected);
        let added = kinds(&result);
        assert!(added.contains(&(3, Some("LblList"), None, "idem-attribute")));
        // After the input's four sentences and the unit constant's functional axiom.
        assert!(added.contains(&(4 + 1, Some("LblList"), None, "assoc-axiom")));
        assert_eq!(shaped(&result.text).text, result.text);
    }

    #[test]
    fn a_law_on_a_function_kompile_would_not_write_it_for_is_refused_naming_the_reason() {
        let head =
            "  sort S{} []\n  sort T{} []\n  symbol e{}() : S{} []\n  symbol t{}() : T{} []\n";
        for declaration in [
            "symbol f{}(S{}, T{}) : S{} [function{}(), idem{}()]",
            "symbol f{}(S{}) : S{} [function{}(), assoc{}()]",
            "symbol f{}(S{}, S{}) : S{} [function{}(), unit{}(u{}())]",
            "symbol f{}(S{}, S{}) : S{} [function{}(), unit{}(t{}())]",
            "symbol f{}(S{}, S{}) : S{} [function{}(), unit{}()]",
            "symbol f{X}(X, X) : X [function{}(), idem{}()]",
        ] {
            match kompile_shape(&module(&format!("{head}  {declaration}"))) {
                Err(FormRewriteError::Refused {
                    sentence, reason, ..
                }) => {
                    assert_eq!(sentence, 4, "{declaration}");
                    assert!(
                        reason.contains("whose law axioms kompile writes for a function of one"),
                        "{declaration}: {reason}"
                    );
                }
                other => panic!("{declaration}: expected a refusal, got {other:?}"),
            }
        }
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;

    fn module(body: &str) -> String {
        format!("[]\nmodule M\n{body}endmodule []\n")
    }

    const DECLARATIONS: &str = "  sort E{} []\n  sort S{} []\n  symbol a{}() : E{} []\n  symbol c{}(E{}) : S{} []\n  symbol d{}(E{}, E{}) : S{} []\n  symbol r{}() : S{} []\n";

    fn named(
        result: &Rewritten<IdentityApplied>,
    ) -> Vec<(usize, &'static str, String, Option<String>)> {
        result
            .applied
            .iter()
            .map(|entry| {
                (
                    entry.sentence,
                    entry.identity.as_str(),
                    entry.sort.clone(),
                    entry.name.clone(),
                )
            })
            .collect()
    }

    fn tops(text: &str) -> Rewritten<IdentityApplied> {
        name_left_side_tops(text).unwrap_or_else(|error| panic!("{error}"))
    }

    #[test]
    fn a_top_argument_on_a_left_side_becomes_a_fresh_variable_and_nothing_else_changes() {
        let text = module(&format!(
            "{DECLARATIONS}  // r1\n  axiom{{}} \\rewrites{{S{{}}}} (c{{}}(\\top{{E{{}}}}()), r{{}}()) []\n"
        ));
        let result = tops(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{DECLARATIONS}  // r1\n  axiom{{}} \\rewrites{{S{{}}}} (c{{}}(VarTop0:E{{}}), r{{}}()) []\n"
            ))
        );
        assert_eq!(
            named(&result),
            [(
                6,
                "top-argument-fresh-variable",
                "E{}".to_owned(),
                Some("VarTop0:E{}".to_owned())
            )]
        );
        let again = tops(&result.text);
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty());
        // The wrap then takes the text as any other.
        let wrapped = wrap_rewrite_sides(&result.text).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(wrapped.applied.len(), 1);
    }

    #[test]
    fn each_top_gets_its_own_variable_absent_from_the_axiom() {
        let text = module(&format!(
            "{DECLARATIONS}  axiom{{}} \\rewrites{{S{{}}}} (\\and{{S{{}}}}(d{{}}(\\top{{E{{}}}}(), \\top{{E{{}}}}()), \\exists{{S{{}}}}(VarTop0:E{{}}, c{{}}(VarTop0:E{{}}))), \\and{{S{{}}}}(\\top{{S{{}}}}(), c{{}}(VarTop2:E{{}}))) []\n"
        ));
        let result = tops(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{DECLARATIONS}  axiom{{}} \\rewrites{{S{{}}}} (\\and{{S{{}}}}(d{{}}(VarTop1:E{{}}, VarTop3:E{{}}), \\exists{{S{{}}}}(VarTop0:E{{}}, c{{}}(VarTop0:E{{}}))), \\and{{S{{}}}}(\\top{{S{{}}}}(), c{{}}(VarTop2:E{{}}))) []\n"
            ))
        );
        assert_eq!(result.applied.len(), 2);
    }

    #[test]
    fn a_top_unit_at_an_argument_is_dropped_and_a_side_or_right_side_is_not_touched() {
        let text = module(&format!(
            "{DECLARATIONS}  axiom{{}} \\rewrites{{S{{}}}} (c{{}}(\\and{{E{{}}}} (\\top{{E{{}}}}(), a{{}}())), r{{}}()) []\n  axiom{{}} \\rewrites{{S{{}}}} (d{{}}(\\and{{E{{}}}}(a{{}}(), \\top{{E{{}}}}()), \\and{{E{{}}}}(\\top{{E{{}}}}(), \\top{{E{{}}}}())), c{{}}(\\top{{E{{}}}}())) []\n  axiom{{}} \\rewrites{{S{{}}}} (\\and{{S{{}}}}(\\top{{S{{}}}}(), r{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), r{{}}())) []\n"
        ));
        let result = tops(&text);
        assert_eq!(
            result.text,
            module(&format!(
                "{DECLARATIONS}  axiom{{}} \\rewrites{{S{{}}}} (c{{}}(a{{}}()), r{{}}()) []\n  axiom{{}} \\rewrites{{S{{}}}} (d{{}}(a{{}}(), VarTop0:E{{}}), c{{}}(\\top{{E{{}}}}())) []\n  axiom{{}} \\rewrites{{S{{}}}} (\\and{{S{{}}}}(\\top{{S{{}}}}(), r{{}}()), \\and{{S{{}}}}(\\top{{S{{}}}}(), r{{}}())) []\n"
            ))
        );
        assert_eq!(
            named(&result),
            [
                (6, "and-top-left-unit", "E{}".to_owned(), None),
                (7, "and-top-right-unit", "E{}".to_owned(), None),
                (7, "and-top-left-unit", "E{}".to_owned(), None),
                (
                    7,
                    "top-argument-fresh-variable",
                    "E{}".to_owned(),
                    Some("VarTop0:E{}".to_owned())
                ),
            ]
        );
    }

    #[test]
    fn a_top_under_a_predicate_or_in_an_equation_is_not_touched() {
        let text = module(&format!(
            "{DECLARATIONS}  axiom{{}} \\rewrites{{S{{}}}} (\\and{{S{{}}}}(r{{}}(), \\equals{{S{{}}, S{{}}}}(c{{}}(\\top{{E{{}}}}()), r{{}}())), r{{}}()) []\n  axiom{{R}} \\equals{{S{{}}, R}} (c{{}}(\\top{{E{{}}}}()), r{{}}()) []\n  claim{{}} \\rewrites{{S{{}}}} (c{{}}(\\top{{E{{}}}}()), r{{}}()) []\n"
        ));
        let result = tops(&text);
        assert_eq!(result.text, text);
        assert!(result.applied.is_empty());
    }

    const FUNCTION: &str = "  sort S{} []\n  symbol a{}() : S{} []\n  symbol b{}() : S{} []\n  symbol f{}(S{}) : S{} [function{}()]\n";

    #[test]
    fn a_bare_membership_ending_an_equation_argument_conjunction_gets_its_top() {
        let owise = "  axiom{R} \\implies{R} (\\and{R} (\\not{R} (\\exists{R} (Y:S{}, \\and{R} (\\in{S{}, R} (X0:S{}, Y:S{}), \\in{S{}, R} (Y:S{}, a{}())))), \\and{R} (\\top{R} (), \\in{S{}, R} (X0:S{}, Z:S{}))), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) [owise{}()]\n";
        let kompiled = "  axiom{R} \\implies{R} (\\and{R} (\\top{R} (), \\and{R} (\\in{S{}, R} (X0:S{}, a{}()), \\top{R} ())), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) []\n";
        let text = module(&format!("{FUNCTION}{kompiled}{owise}"));
        let result = terminate_equation_arguments(&text).unwrap_or_else(|error| panic!("{error}"));
        let terminated = "  axiom{R} \\implies{R} (\\and{R} (\\not{R} (\\exists{R} (Y:S{}, \\and{R} (\\in{S{}, R} (X0:S{}, Y:S{}), \\in{S{}, R} (Y:S{}, a{}())))), \\and{R} (\\top{R} (), \\and{R}(\\in{S{}, R} (X0:S{}, Z:S{}), \\top{R}()))), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) [owise{}()]\n";
        assert_eq!(
            result.text,
            module(&format!("{FUNCTION}{kompiled}{terminated}"))
        );
        assert_eq!(
            named(&result),
            [(5, "and-top-right-unit", "R".to_owned(), None)]
        );
        let again =
            terminate_equation_arguments(&result.text).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty());
        // A kompiled equation alone is not touched.
        let kompiled_only = module(&format!("{FUNCTION}{kompiled}"));
        let untouched =
            terminate_equation_arguments(&kompiled_only).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(untouched.text, kompiled_only);
    }

    #[test]
    fn a_membership_variable_named_on_the_right_becomes_an_as_pattern() {
        let named_right = "  axiom{R} \\implies{R} (\\and{R} (\\top{R} (), \\and{R} (\\in{S{}, R} (X0:S{}, a{}()), \\top{R} ())), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (f{}(X0:S{}), \\top{S{}} ()))) []\n";
        let unnamed = "  axiom{R} \\implies{R} (\\and{R} (\\top{R} (), \\and{R} (\\in{S{}, R} (X0:S{}, Y:S{}), \\top{R} ())), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) [owise{}()]\n";
        let in_requires = "  axiom{R} \\implies{R} (\\and{R} (\\equals{S{}, R} (X1:S{}, a{}()), \\and{R} (\\in{S{}, R} (X1:S{}, b{}()), \\top{R} ())), \\equals{S{}, R} (f{}(X1:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) []\n";
        let text = module(&format!("{FUNCTION}{named_right}{unnamed}{in_requires}"));
        let result = bind_membership_variables(&text).unwrap_or_else(|error| panic!("{error}"));
        let bound_right = "  axiom{R} \\implies{R} (\\and{R} (\\top{R} (), \\and{R} (\\in{S{}, R} (X0:S{}, \\and{S{}}(a{}(), X0:S{})), \\top{R} ())), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (f{}(X0:S{}), \\top{S{}} ()))) []\n";
        let bound_requires = "  axiom{R} \\implies{R} (\\and{R} (\\equals{S{}, R} (X1:S{}, a{}()), \\and{R} (\\in{S{}, R} (X1:S{}, \\and{S{}}(b{}(), X1:S{})), \\top{R} ())), \\equals{S{}, R} (f{}(X1:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) []\n";
        assert_eq!(
            result.text,
            module(&format!("{FUNCTION}{bound_right}{unnamed}{bound_requires}"))
        );
        assert_eq!(
            named(&result),
            [
                (
                    4,
                    "membership-as-pattern",
                    "S{}".to_owned(),
                    Some("X0:S{}".to_owned())
                ),
                (
                    6,
                    "membership-as-pattern",
                    "S{}".to_owned(),
                    Some("X1:S{}".to_owned())
                ),
            ]
        );
        let again =
            bind_membership_variables(&result.text).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(again.text, result.text);
        assert!(again.applied.is_empty());
    }

    #[test]
    fn a_membership_variable_used_only_in_an_owise_negation_or_the_left_is_not_touched() {
        let owise = "  axiom{R} \\implies{R} (\\and{R} (\\not{R} (\\exists{R} (Y:S{}, \\and{R} (\\in{S{}, R} (X0:S{}, Y:S{}), \\in{S{}, R} (Y:S{}, a{}())))), \\and{R} (\\top{R} (), \\in{S{}, R} (X0:S{}, Z:S{}))), \\equals{S{}, R} (f{}(X0:S{}), \\and{S{}} (b{}(), \\top{S{}} ()))) [owise{}()]\n";
        let text = module(&format!("{FUNCTION}{owise}"));
        let result = bind_membership_variables(&text).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(result.text, text);
        assert!(result.applied.is_empty());
    }

    const ALIAS: &str =
        "  alias fix{}(S{}) : S{} where fix{}(X:S{}) := \\mu{} (@Z:S{}, X:S{}) []\n";

    #[test]
    fn an_alias_nothing_applies_is_dropped_with_its_line() {
        let text = module(&format!(
            "{FUNCTION}  // fix\n{ALIAS}  axiom{{}} \\rewrites{{S{{}}}} (a{{}}(), b{{}}()) []\n"
        ));
        let result =
            drop_unapplied_aliases(&text, &["a{}()"]).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(
            result.text,
            module(&format!(
                "{FUNCTION}  // fix\n  axiom{{}} \\rewrites{{S{{}}}} (a{{}}(), b{{}}()) []\n"
            ))
        );
        assert_eq!(
            named(&result),
            [(
                4,
                "unapplied-alias-dropped",
                "S{}".to_owned(),
                Some("fix".to_owned())
            )]
        );
    }

    #[test]
    fn an_alias_any_pattern_applies_is_kept() {
        let uses = [
            "  axiom{} \\rewrites{S{}} (fix{}(a{}()), b{}()) []\n".to_owned(),
            "  axiom{} \\rewrites{S{}} (a{}(), b{}()) [label{}(fix{}(a{}()))]\n".to_owned(),
            "  alias g{}() : S{} where g{}() := fix{}(a{}()) []\n".to_owned(),
        ];
        for using in &uses {
            let text = module(&format!("{FUNCTION}{ALIAS}{using}"));
            let result =
                drop_unapplied_aliases(&text, &[]).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(result.text, text, "{using}");
            assert!(result.applied.is_empty(), "{using}");
        }
        let in_module_attributes =
            format!("[]\nmodule M\n{FUNCTION}{ALIAS}endmodule [fix{{}}(a{{}}())]\n");
        let result = drop_unapplied_aliases(&in_module_attributes, &[])
            .unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(result.text, in_module_attributes);
        let text = module(&format!("{FUNCTION}{ALIAS}"));
        let in_start = drop_unapplied_aliases(&text, &["fix{}(a{}())"])
            .unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(in_start.text, text);
        let recursive =
            "  alias rec{}(S{}) : S{} where rec{}(X:S{}) := \\mu{} (@Z:S{}, rec{}(X:S{})) []\n";
        let text = module(&format!("{FUNCTION}{recursive}"));
        let kept = drop_unapplied_aliases(&text, &[]).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(kept.text, text);
        // An unapplied alias with no fixpoint or \next is not this rewrite's to drop.
        let plain = "  alias p{}() : S{} where p{}() := a{}() []\n";
        let text = module(&format!("{FUNCTION}{plain}"));
        let plain_kept =
            drop_unapplied_aliases(&text, &[]).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(plain_kept.text, text);
    }

    #[test]
    fn a_start_that_does_not_parse_is_refused() {
        let text = module(&format!("{FUNCTION}{ALIAS}"));
        let error = drop_unapplied_aliases(&text, &["a{}("]).expect_err("refused");
        assert!(
            matches!(error, FormRewriteError::RefusedText { .. }),
            "{error}"
        );
    }
}
