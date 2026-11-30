//! ```toml algorithm-site
//! id = "kompile.sort_injections.insert"
//! role = "part"
//! sites = ["compile_search_pattern"]
//! ```
//!
//! ```toml algorithm-site
//! id = "kompile.kore.convert_term"
//! role = "part"
//! sites = ["compile_search_pattern"]
//! ```
//!
//! Search-pattern compilation applies sort injection and term-to-KORE conversion to one pattern.
//! Complexity: the sort-injection and term-conversion cards state the cost of the enclosed algorithms.
//! It adds no worklist of its own; the enclosed algorithms determine its cost.
//!
//! Compilation of one surface K search pattern into a verified-shape KORE target.

use std::collections::BTreeSet;
use std::fmt;

use crate::definition::{AttributeKey, Attributes, LabelHead, ResolvedDefinition, Sentence};
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::inner::{RuleError, parse_rule_content};
use crate::kast::binding::{Reservation, bound_names, rename_apart_in_sentence_beside};
use crate::kast::{Sort, Term, TermParts, identifier};
use crate::kore::ast::{Pattern, VariableKind};
use crate::names::BuiltinSort;

use super::ConcretizeCellsError;
use super::fresh_names::GeneratedVariableIdentity;
use super::passes::concretize_cells_in_sentence_splitting;
use super::passes::{
    ResolveSemanticCastsError, expand_macros_in_terms_from_resolved,
    rename_bound_apart_in_sentence, resolve_anon_vars_in_sentence,
    resolve_semantic_casts_with_pending_predicates_in_sentence,
};
use super::sort_injections::{GroundInput, SortInjectionError, SortInjector, rewrite_projection};
use super::term_to_kore::{TermConversionError, TermConverter};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct KoreVariableIdentity {
    pub kind: VariableKind,
    pub name: String,
}

impl KoreVariableIdentity {
    pub fn element(name: impl Into<String>) -> Self {
        Self {
            kind: VariableKind::Element,
            name: name.into(),
        }
    }

    pub fn set(name: impl Into<String>) -> Self {
        Self {
            kind: VariableKind::Set,
            name: name.into(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledSearchPattern {
    pub pattern: Pattern,
    pub generated_anonymous_variables: BTreeSet<KoreVariableIdentity>,
    /// Each named variable of the pattern text whose name is a whole token of a sort at or below
    /// a sort it stands at, in order of first occurrence (the check of `VariableShadowsToken`,
    /// over the pattern's module view). K's own `#UpperId` lexeme outranks a module's token
    /// regex, so such a name reads as a variable, which matches every term where it stands,
    /// though the author may have meant the token. The tokens are the module view's and those of
    /// its program grammar (the `-PROGRAM-PARSING` companions of its modules, such as `Id`'s
    /// regex), with which a program's tokens are read. At `K` or `KItem`, where a term of every
    /// sort stands, every sort the name is a token of is reported. A variable with a written sort cast
    /// (`X:Name`, `Rest:K`) states a variable and is not reported, nor is a generated, anonymous
    /// or set variable; one occurrence is reported as several are.
    pub token_shadowing_variables: Vec<TokenShadowingVariable>,
    /// The readings of registry rows the pattern text's own parse took
    /// (`inner::listed_parse_readings` of the parsed sentence), then those the parses of the
    /// macro rules the pattern's expansion instantiated took (`ExpandedProgram::readings`), each
    /// once: the pattern is the one its text gives only under them, so a match against it rests
    /// on them, and whatever matches
    /// with it takes them (krun's match target, `BackendMatchTarget::readings`) or refuses it.
    pub readings: Vec<k_rust_backend::open_point::ParameterReading>,
}

/// A variable of a search pattern spelled as a token of a sort where it stands
/// ([`CompiledSearchPattern::token_shadowing_variables`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TokenShadowingVariable {
    /// The name as written.
    pub name: String,
    /// The K sort the variable stands at, after sort inference.
    pub place: String,
    /// The K sorts at or below `place` of which `name` is a whole token.
    pub token_sorts: Vec<String>,
    /// The `#token` literals that write the token instead, such as `#token("Other", "Name")`.
    pub spellings: String,
}

/// What cell completion did to the cell fragments of a compiled search pattern
/// ([`compile_search_pattern_with_splits`]). A fragment is a variable that stands for children of
/// one cell (the frame `...`, an anonymous or a named variable among a cell's children, or the
/// omitted siblings of the cells a pattern names); one that stands for several children is
/// replaced by one variable minted per child, and occurs nowhere in the target.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CellFragmentSplits {
    /// The variables minted for those children that occur in the target. They are generated as
    /// the anonymous variables are, and
    /// [`CompiledSearchPattern::generated_anonymous_variables`] does not list them.
    pub parts: BTreeSet<KoreVariableIdentity>,
    /// The variables the pattern's text names that were so replaced: what such a variable
    /// stands for is the tuple of its parts, which no single variable of the target binds.
    pub written: BTreeSet<KoreVariableIdentity>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompileSearchPatternError {
    Rule(RuleError),
    MissingExecutionModule(String),
    CellConcretization(ConcretizeCellsError),
    SemanticCasts(ResolveSemanticCastsError),
    MacroExpansion(String),
    SortInjection(SortInjectionError),
    TermConversion(TermConversionError),
    ExpectedGeneratedTopCell {
        actual: Sort,
    },
    /// The pattern writes text that takes no part in what it denotes (a named variable that
    /// occurs only on a rewrite's right side, or an `ensures` other than `true`), or a construct
    /// at a position where it states no meaning the route reads (the matching-logic position
    /// walk of the definition checks, applied to the pattern: its body is matched as a rule's
    /// left side is, its `requires` is a condition)
    /// ([`DiagnosticCode::InvalidSearchPattern`](crate::diagnostic::DiagnosticCode)), or a
    /// quantifier whose binder is no element variable (the binder check of the definitions'
    /// rules, `InvalidBinder`). The first refusal is reported, a binder's before a position's.
    Denotation(Box<Diagnostic>),
}

impl fmt::Display for CompileSearchPatternError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rule(error) => error.fmt(formatter),
            Self::MissingExecutionModule(module) => {
                write!(
                    formatter,
                    "compiled execution module {module:?} was not found"
                )
            }
            Self::CellConcretization(error) => error.fmt(formatter),
            Self::SemanticCasts(error) => error.fmt(formatter),
            Self::MacroExpansion(message) => {
                write!(
                    formatter,
                    "search-pattern macro expansion failed: {message}"
                )
            }
            Self::SortInjection(error @ SortInjectionError::UndeterminedInstance(_)) => write!(
                formatter,
                "search pattern has an undetermined instance: {error}"
            ),
            Self::SortInjection(error) => error.fmt(formatter),
            Self::TermConversion(error) => error.fmt(formatter),
            Self::ExpectedGeneratedTopCell { actual } => write!(
                formatter,
                "search pattern body has sort {actual}; expected GeneratedTopCell"
            ),
            Self::Denotation(diagnostic) => {
                match (&diagnostic.source, diagnostic.location) {
                    (Some(source), Some(location)) => write!(
                        formatter,
                        "{source}:{}:{}: ",
                        location.start_line, location.start_column
                    )?,
                    (Some(source), None) => write!(formatter, "{source}: ")?,
                    _ => {}
                }
                formatter.write_str(&diagnostic.message)
            }
        }
    }
}

impl std::error::Error for CompileSearchPatternError {}

impl From<RuleError> for CompileSearchPatternError {
    fn from(error: RuleError) -> Self {
        Self::Rule(error)
    }
}

impl From<ConcretizeCellsError> for CompileSearchPatternError {
    fn from(error: ConcretizeCellsError) -> Self {
        Self::CellConcretization(error)
    }
}

impl From<ResolveSemanticCastsError> for CompileSearchPatternError {
    fn from(error: ResolveSemanticCastsError) -> Self {
        Self::SemanticCasts(error)
    }
}

impl From<SortInjectionError> for CompileSearchPatternError {
    fn from(error: SortInjectionError) -> Self {
        Self::SortInjection(error)
    }
}

impl From<TermConversionError> for CompileSearchPatternError {
    fn from(error: TermConversionError) -> Self {
        Self::TermConversion(error)
    }
}

/// The attributes of a search pattern given as text rather than read from a file: `source` names
/// where the text came from (source id 0), and the location covers the whole text, whose content
/// starts at line 1, column 1.
pub fn inline_pattern_attributes(source: &str, contents: &str) -> Attributes {
    let mut end_line = 1_u32;
    let mut end_column = 1_u32;
    for character in contents.chars() {
        if character == '\n' {
            end_line += 1;
            end_column = 1;
        } else {
            end_column += 1;
        }
    }
    let mut attributes = Attributes::default();
    attributes.set(AttributeKey::Source, serde_json::json!(source));
    attributes.set(AttributeKey::SourceId, serde_json::json!(0));
    attributes.set(
        AttributeKey::Location,
        serde_json::json!([1, 1, end_line, end_column]),
    );
    attributes.set(AttributeKey::ContentStartOffset, serde_json::json!(0));
    attributes.set(AttributeKey::ContentStartLine, serde_json::json!(1));
    attributes.set(AttributeKey::ContentStartColumn, serde_json::json!(1));
    attributes
}

/// Compile a complete `#RuleContent` surface pattern in the parsing and execution contexts
/// produced by one definition compilation.
pub fn compile_search_pattern(
    parsing_definition: &ResolvedDefinition,
    execution_definition: &ResolvedDefinition,
    module: &str,
    contents: &str,
    attributes: Attributes,
) -> Result<CompiledSearchPattern, CompileSearchPatternError> {
    compile_search_pattern_with_splits(
        parsing_definition,
        execution_definition,
        module,
        contents,
        attributes,
    )
    .map(|(compiled, _)| compiled)
}

/// [`compile_search_pattern`], with the [`CellFragmentSplits`] of the compiled pattern.
pub fn compile_search_pattern_with_splits(
    parsing_definition: &ResolvedDefinition,
    execution_definition: &ResolvedDefinition,
    module: &str,
    contents: &str,
    attributes: Attributes,
) -> Result<(CompiledSearchPattern, CellFragmentSplits), CompileSearchPatternError> {
    let sentence = parse_rule_content(parsing_definition, module, contents, attributes)?;
    reject_undenoted_text(&sentence)?;
    // The pattern is the term its text gives only under the readings its parse took, read from
    // the parsed sentence before any pass rebuilds it.
    let mut readings = crate::inner::listed_parse_readings(sentence.attributes());
    let module_id = execution_definition
        .module_id(module)
        .ok_or_else(|| CompileSearchPatternError::MissingExecutionModule(module.to_owned()))?;
    let views = execution_definition.views();
    let subsorts = views.subsorts(module_id).map_err(|cycle| {
        CompileSearchPatternError::SemanticCasts(ResolveSemanticCastsError {
            diagnostics: vec![crate::diagnostic::Diagnostic::error(
                crate::diagnostic::DiagnosticCode::InvalidSemanticCast,
                format!("cannot determine subsorts for module {module}: {cycle}"),
                &sentence,
            )],
        })
    })?;

    // The pattern's bound variables are renamed apart before any pass maps names across it, as
    // every sentence of the definition is, so the sort test a cast of a bound variable adds
    // never reads a free variable of the same spelling.
    let mut sentence = sentence;
    rename_bound_apart_in_sentence(&mut sentence);
    let (sentence, mut generated) = resolve_anon_vars_in_sentence(sentence);
    // A variable written with a sort cast, read before the casts are resolved into the
    // variables they type.
    let cast_variables = written_cast_variables(&sentence);
    let sentence = resolve_semantic_casts_with_pending_predicates_in_sentence(subsorts, sentence)?;
    // After sort inference, which gives every variable the sort it stands at.
    let token_shadowing_variables = token_shadowing_variables(
        parsing_definition,
        module,
        subsorts,
        &sentence,
        &generated,
        &cast_variables,
    );
    let (sentence, cell_generated, fragment_splits) =
        concretize_cells_in_sentence_splitting(execution_definition, module, sentence)?;
    generated.extend(cell_generated);
    // A fragment the passes so far minted (an anonymous variable, the frame `...`, an omitted
    // sibling) is generated; any other was written.
    let written_fragments = fragment_splits
        .keys()
        .filter(|name| !generated.contains(&GeneratedVariableIdentity::element((*name).clone())))
        .cloned()
        .collect::<BTreeSet<_>>();
    let fragment_parts = fragment_splits
        .into_values()
        .flatten()
        .collect::<BTreeSet<_>>();

    let Sentence::Rule {
        body,
        requires,
        ensures,
        attributes,
    } = sentence
    else {
        unreachable!("parse_rule_content always returns a Rule sentence")
    };
    let body = rewrite_projection(&body, false, subsorts);
    let top = Sort::builtin(BuiltinSort::GeneratedTopCell);
    let bool_sort = Sort::builtin(BuiltinSort::Bool);
    let expanded = expand_macros_in_terms_from_resolved(
        execution_definition,
        module,
        vec![(body, top.clone()), (requires, bool_sort.clone())],
    )
    .map_err(CompileSearchPatternError::MacroExpansion)?;
    generated.extend(expanded.generated_variables);
    for reading in expanded.readings {
        if !readings.contains(&reading) {
            readings.push(reading);
        }
    }
    let [mut body, mut requires]: [Term; 2] = expanded
        .terms
        .try_into()
        .expect("two input roots produce two expanded roots");
    // A macro parameter that occurs more than once copies its argument, and a copy of a
    // quantifier binds its name again: the copies are renamed apart by the shared rule. Only
    // names bound more than once are renamed; a bound name the pattern's sort tests also read
    // free is FU-54's, and renaming it would change no meaning.
    let mut seen = BTreeSet::new();
    let copied: BTreeSet<String> = [&body, &requires]
        .into_iter()
        .flat_map(bound_names)
        .filter(|name| !seen.insert(name.clone()))
        .collect();
    if !copied.is_empty() {
        rename_apart_in_sentence_beside(
            [&mut body, &mut requires],
            &BTreeSet::new(),
            |name| !copied.contains(name),
            &mut Reservation::new(),
        );
    }
    // The sort tests were conjoined with the condition before its macros were expanded; the
    // conjunction is chosen now, on the condition as the backend reads it.
    let requires = crate::kompile::ml_constructs::resolve_condition_conjunctions(requires);
    // The pattern as the backend reads it, macros expanded and its rewrites projected to their
    // left sides: a matched body and a condition, judged position by position as a rule's left
    // side and condition are.
    let judged = Sentence::Rule {
        body,
        requires,
        ensures,
        attributes,
    };
    let value_effects = std::cell::OnceCell::new();
    let affects_value = |label: &crate::kast::Label| {
        value_effects
            .get_or_init(|| {
                crate::kompile::ml_constructs::value_effect_labels(|| {
                    execution_definition.modules().flat_map(|(_, module)| {
                        module.local_sentences.iter().map(std::sync::Arc::as_ref)
                    })
                })
            })
            .contains(&label.name)
    };
    if let Some(refusal) = crate::definition::checks::search_pattern_binder_diagnostics(&judged)
        .into_iter()
        .chain(
            crate::definition::checks::search_pattern_position_diagnostics(&judged, &affects_value),
        )
        .next()
    {
        return Err(CompileSearchPatternError::Denotation(Box::new(refusal)));
    }
    let Sentence::Rule { body, requires, .. } = judged else {
        unreachable!("the judged pattern is a Rule sentence")
    };

    let injector = SortInjector::new(execution_definition, module)?;
    let actual = injector.term_sort(&body, None)?;
    if actual != top {
        return Err(CompileSearchPatternError::ExpectedGeneratedTopCell { actual });
    }
    // The pattern is matched against states, as a rule's left side is, so it is injected as one.
    // A key it is given names only the item it matches, so it is anonymous like the variables
    // generated above.
    let (body, minted) = injector.inject_pattern(&body, &top, [&requires])?;
    generated.extend(minted.into_iter().map(GeneratedVariableIdentity::element));
    injector.require_ground(&body, GroundInput::SearchPattern)?;
    // The condition is a predicate over the match, emitted as a rule's condition is
    // (`predicate_at`): the matching-logic connectives on its spine are predicate connectives at
    // the pattern's sort, and each Bool term below them holds when it equals `true`. Cast and
    // cell-fragment resolution conjoin the Bool sort tests they add with `_andBool_`, which the
    // module declares only when it sees `BOOL`. Without it, every `_andBool_` on the condition's
    // spine was generated (the user's condition could not have parsed with one), and
    // `#Equals(A andBool B, true)` holds exactly when both `#Equals(A, true)` and
    // `#Equals(B, true)` do, so each conjunct becomes its own condition.
    let and_bool = LabelHead::new(AND_BOOL);
    let conjuncts = if views
        .production_catalog(module_id)
        .productions_for(&and_bool)
        .is_empty()
    {
        let mut conjuncts = Vec::new();
        split_conjunction(requires, &mut conjuncts);
        conjuncts
    } else {
        vec![requires]
    };
    let requires = conjuncts
        .into_iter()
        .filter(|conjunct| !is_true(conjunct))
        .map(|conjunct| {
            let conjunct = injector.inject(&conjunct, &bool_sort)?;
            injector.require_ground(&conjunct, GroundInput::SearchPattern)?;
            Ok(conjunct)
        })
        .collect::<Result<Vec<_>, CompileSearchPatternError>>()?;

    // A quantifier binds exactly its own variable, so the converter needs no record of which
    // variables were minted; `generated` serves only to hide those variables from the results.
    let converter = TermConverter::new(execution_definition, module)?;
    let body = converter.convert(&body)?;
    let top_kore = converter.convert_sort(&top)?;
    let bool_kore = converter.convert_sort(&bool_sort)?;
    let mut arguments = vec![body];
    // Invariant: `arguments` holds the body and the predicate of every conjunct of `requires`
    // before `conjunct`; each iteration converts one conjunct.
    for conjunct in &requires {
        arguments.push(super::module_to_kore::predicate_at(
            &converter.convert(conjunct)?,
            &top_kore,
            &bool_kore,
        ));
    }
    if requires.is_empty() {
        arguments.push(Pattern::Top {
            sort: top_kore.clone(),
        });
    }
    let pattern = Pattern::And {
        sort: top_kore,
        arguments,
    };

    let occurring = variable_identities(&pattern);
    let generated_anonymous_variables = generated
        .into_iter()
        .map(encode_generated_identity)
        .filter(|identity| occurring.contains(identity))
        .collect();
    let splits = CellFragmentSplits {
        parts: fragment_parts
            .into_iter()
            .map(encode_generated_identity)
            .filter(|identity| occurring.contains(identity))
            .collect(),
        written: written_fragments
            .into_iter()
            .map(|name| encode_generated_identity(GeneratedVariableIdentity::element(name)))
            .collect(),
    };
    Ok((
        CompiledSearchPattern {
            pattern,
            generated_anonymous_variables,
            token_shadowing_variables,
            readings,
        },
        splits,
    ))
}

/// The variables of `sentence` the text writes a sort cast on (`X:Name`), which states a variable.
fn written_cast_variables(sentence: &Sentence) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for (_, root) in sentence.terms() {
        root.visit_preorder(&mut |term| {
            if let Term::Variable { name, .. } = term.unannotated() {
                names.insert(name.clone());
            }
        });
    }
    names.retain(|name| crate::definition::checks::token_shadows::has_written_cast(sentence, name));
    names
}

/// [`CompiledSearchPattern::token_shadowing_variables`] of `sentence`, the pattern after sort
/// inference: over the token productions of `module`'s view in `parsing_definition`, whose
/// grammar read the text, and `subsorts`. A variable the passes minted (`generated`) or an
/// anonymous one is no author's spelling.
fn token_shadowing_variables(
    parsing_definition: &ResolvedDefinition,
    module: &str,
    subsorts: &crate::definition::partial_order::PartialOrder<Sort>,
    sentence: &Sentence,
    generated: &BTreeSet<GeneratedVariableIdentity>,
    cast_variables: &BTreeSet<String>,
) -> Vec<TokenShadowingVariable> {
    use crate::definition::checks::token_shadows::{
        TokenShadows, shadowing_variables, token_spellings,
    };
    let Some(module_id) = parsing_definition.module_id(module) else {
        return Vec::new();
    };
    // The view's token productions, and those of the program grammar's companions of the
    // view's modules (`ID-SYNTAX-PROGRAM-PARSING` beside `ID-SYNTAX`): a program's tokens are
    // read with them, so a pattern over a program's configuration meets them, though the rule
    // grammar that reads the pattern does not declare them (`syntax Id [token]` has no regex).
    let mut sentences = parsing_definition.sentences(module_id);
    let mut modules = parsing_definition.transitive_imports(module_id);
    modules.push(module_id);
    for visible in modules {
        let companion = format!(
            "{}{}",
            parsing_definition.module(visible).name,
            crate::kast::names::PROGRAM_PARSING_POSTFIX
        );
        if let Some(companion) = parsing_definition.module_id(&companion) {
            sentences.extend(parsing_definition.sentences(companion));
        }
    }
    let shadows = TokenShadows::new(&sentences, subsorts);
    shadowing_variables(&shadows, sentence, |name| {
        crate::kast::binding::is_unresolved_anonymous(name)
            || name.starts_with('_')
            || name.starts_with("?_")
            || name.starts_with("!_")
            || generated.contains(&GeneratedVariableIdentity::element(name.to_owned()))
            || cast_variables.contains(name)
    })
    .into_iter()
    .map(|(name, place, sorts)| TokenShadowingVariable {
        spellings: token_spellings(&name, &sorts),
        place: place.to_string(),
        token_sorts: sorts.iter().map(ToString::to_string).collect(),
        name,
    })
    .collect()
}

/// Reject a pattern that writes text taking no part in what it denotes.
///
/// A search pattern denotes the configurations its body's left side matches, under its
/// `requires`: a rewrite in it denotes its left side, and nothing describes a later state.
/// So a named variable that occurs only on a rewrite's right side is constrained by nothing the
/// pattern denotes, and a test of it (such as the sort test its cast adds) holds whenever it is
/// satisfiable at all: `<k> X => Y:Bool </k>` and `<k> X => Y:Int </k>` would find the same
/// configurations. An `ensures` states what holds after a step, which a pattern does not
/// describe. A variable that occurs in `requires` and not in the body is an existential that
/// constrains the body (`<k> X </k> requires X ==Int Y +Int 1 andBool Y >Int 0`), so it stays
/// legal; anonymous variables name nothing.
fn reject_undenoted_text(sentence: &Sentence) -> Result<(), CompileSearchPatternError> {
    let Sentence::Rule {
        body,
        requires,
        ensures,
        ..
    } = sentence
    else {
        unreachable!("parse_rule_content always returns a Rule sentence")
    };
    if !is_true(ensures) {
        return Err(CompileSearchPatternError::Denotation(Box::new(
            Diagnostic::error(
                DiagnosticCode::InvalidSearchPattern,
                "a search pattern cannot have an `ensures` clause: it denotes the configurations its left side matches under its `requires`, and describes no later state",
                sentence,
            ),
        )));
    }
    let mut denoted = BTreeSet::new();
    let mut right_only = BTreeSet::new();
    collect_named_variables(body, false, &mut denoted, &mut right_only);
    collect_named_variables(requires, false, &mut denoted, &mut right_only);
    let unbound = right_only
        .difference(&denoted)
        .map(String::as_str)
        .collect::<Vec<_>>();
    if unbound.is_empty() {
        return Ok(());
    }
    Err(CompileSearchPatternError::Denotation(Box::new(
        Diagnostic::error(
            DiagnosticCode::InvalidSearchPattern,
            format!(
                "variable{} {} of the search pattern occur{} only on the right side of a rewrite; a search pattern denotes the left side of its rewrites, so nothing it denotes constrains {}",
                if unbound.len() == 1 { "" } else { "s" },
                unbound.join(", "),
                if unbound.len() == 1 { "s" } else { "" },
                if unbound.len() == 1 { "it" } else { "them" },
            ),
            sentence,
        ),
    )))
}

/// Add the named variables of `term` to `right_only` when they stand on the right side of a
/// rewrite (`right` says whether `term` does), and to `denoted` otherwise.
fn collect_named_variables(
    term: &Term,
    right: bool,
    denoted: &mut BTreeSet<String>,
    right_only: &mut BTreeSet<String>,
) {
    let mut pending = vec![(term, right)];
    // Invariant: every variable of the visited subterms is in `denoted` or `right_only`, as its
    // position says, and `pending` holds the unvisited subterms with their positions; each step
    // replaces one subterm by its direct subterms.
    while let Some((term, right)) = pending.pop() {
        match term.unannotated() {
            Term::Variable { name, .. } => {
                if !matches!(name.as_str(), "_" | "?_" | "!_" | "@_") {
                    if right {
                        right_only.insert(name.clone());
                    } else {
                        denoted.insert(name.clone());
                    }
                }
            }
            Term::Rewrite { left, right: built } => {
                pending.push((left, right));
                pending.push((built, true));
            }
            Term::As { pattern, alias } => {
                pending.push((pattern, right));
                pending.push((alias, right));
            }
            Term::Apply { arguments, .. } => {
                pending.extend(arguments.iter().map(|argument| (argument, right)));
            }
            Term::Sequence(items) => pending.extend(items.iter().map(|item| (item, right))),
            Term::Token { .. } | Term::InjectedLabel(_) => {}
            Term::Annotated { .. } => unreachable!("unannotated strips metadata"),
        }
    }
}

/// The label of `BOOL`'s conjunction, with which generated sort tests are conjoined.
const AND_BOOL: &str = "_andBool_";

/// Push onto `conjuncts`, left to right, the operands of the `_andBool_` applications on the
/// spine of `term`, or `term` itself when it is no conjunction.
fn split_conjunction(term: Term, conjuncts: &mut Vec<Term>) {
    let conjunction = matches!(
        term.unannotated(),
        Term::Apply { label, arguments } if label.name == AND_BOOL && arguments.len() == 2
    );
    if !conjunction {
        conjuncts.push(term);
        return;
    }
    let TermParts::Apply { arguments, .. } = term.into_unannotated().into_parts() else {
        unreachable!("a conjunction is an application")
    };
    for argument in arguments {
        split_conjunction(argument, conjuncts);
    }
}

fn is_true(term: &Term) -> bool {
    matches!(
        term.unannotated(),
        Term::Token { token, sort } if token == "true" && sort.is_builtin(BuiltinSort::Bool)
    )
}

fn encode_generated_identity(identity: GeneratedVariableIdentity) -> KoreVariableIdentity {
    match identity.kind {
        VariableKind::Element => KoreVariableIdentity::element(identifier::encode_variable(
            &identity.name,
            VariableKind::Element,
        )),
        VariableKind::Set => {
            let name = identity.name.strip_prefix('@').unwrap_or(&identity.name);
            KoreVariableIdentity::set(identifier::encode_variable(name, VariableKind::Set))
        }
    }
}

fn variable_identities(pattern: &Pattern) -> BTreeSet<KoreVariableIdentity> {
    // stack-accepted(search-pattern-variables): one level per level of the search pattern a user writes on the command line, which is shallow. See docs/backend-port.md#stack-bounds.
    // Invariant: each call visits one node of `pattern` and recurses only into its direct subpatterns, so the finite `pattern` bounds the calls; `output` holds every free or bound variable identity met so far.
    fn collect(pattern: &Pattern, output: &mut BTreeSet<KoreVariableIdentity>) {
        match pattern {
            Pattern::Variable(variable) => {
                output.insert(KoreVariableIdentity {
                    kind: variable.kind,
                    name: variable.name.clone(),
                });
            }
            Pattern::Application { arguments, .. }
            | Pattern::And { arguments, .. }
            | Pattern::Or { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. } => {
                for argument in arguments {
                    collect(argument, output);
                }
            }
            Pattern::Not { argument, .. }
            | Pattern::Next { argument, .. }
            | Pattern::Ceil { argument, .. }
            | Pattern::Floor { argument, .. } => collect(argument, output),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Rewrites { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. } => {
                collect(left, output);
                collect(right, output);
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                output.insert(KoreVariableIdentity {
                    kind: variable.kind,
                    name: variable.name.clone(),
                });
                collect(body, output);
            }
            Pattern::String(_)
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::DomainValue { .. } => {}
        }
    }

    let mut output = BTreeSet::new();
    collect(pattern, &mut output);
    output
}
