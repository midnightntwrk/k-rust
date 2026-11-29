//! Syntactic verification of KORE sentences before backend classification: one pass per
//! sentence; a responsibility, not an algorithm; no counter, no worklist.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

use k_rust_kore::kore::ast as kore;
use k_rust_kore::kore::validity::Condition;
use k_rust_kore::names::{BuiltinSort, KoreAttribute};

use crate::{
    alias::AliasDefinition,
    definition::{DefinitionError, SortInfo, internalize_sort, substitute_sort},
    term::{Name, Sort, SortNode, Symbol},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerificationError {
    pub module: String,
    pub sentence: SentenceContext,
    pub context: Vec<String>,
    pub message: String,
    /// The condition of a text's validity the error is, where it is one, whose entry the message
    /// names (`Condition::entry`); never for a request's own pattern
    /// ([`SentenceContext::Standalone`]), which is no text's.
    pub condition: Option<k_rust_kore::kore::validity::Condition>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SentenceContext {
    Axiom { index: usize },
    Claim { index: usize },
    Sort(String),
    Symbol(String),
    Alias(String),
    Standalone,
}

impl fmt::Display for VerificationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.module.is_empty() {
            write!(formatter, "module '{}': ", self.module)?;
        }
        match &self.sentence {
            SentenceContext::Axiom { .. } => write!(formatter, "axiom declaration")?,
            SentenceContext::Claim { .. } => write!(formatter, "claim declaration")?,
            SentenceContext::Sort(name) => write!(formatter, "sort declaration '{name}'")?,
            SentenceContext::Symbol(name) => write!(formatter, "symbol declaration '{name}'")?,
            SentenceContext::Alias(name) => write!(formatter, "alias declaration '{name}'")?,
            SentenceContext::Standalone => {}
        }
        for context in &self.context {
            if !matches!(self.sentence, SentenceContext::Standalone) || !self.context.is_empty() {
                write!(formatter, ": {context}")?;
            }
        }
        if matches!(self.sentence, SentenceContext::Standalone) && self.context.is_empty() {
            write!(formatter, "{}", self.message)?;
        } else {
            write!(formatter, ": {}", self.message)?;
        }
        if let Some(condition) = self.condition {
            write!(formatter, " ({})", condition.entry())?;
        }
        Ok(())
    }
}

struct VerifyContext<'a> {
    module: &'a str,
    sentence: SentenceContext,
    sorts: &'a BTreeMap<Name, SortInfo>,
    symbols: &'a BTreeMap<Name, Arc<Symbol>>,
    aliases: &'a BTreeMap<String, AliasDefinition>,
    sort_variables: BTreeSet<Name>,
    free: BTreeMap<(kore::VariableKind, String), Sort>,
    bound: Vec<((kore::VariableKind, String), Sort)>,
    context: Vec<String>,
    /// Whether the check is inside a pattern, not a declaration's signature: it decides which
    /// entry rules an undeclared sort (kk:t417 in a pattern, kk:t416 in a signature).
    in_pattern: bool,
}

impl<'a> VerifyContext<'a> {
    fn new(
        module: &'a str,
        sentence: SentenceContext,
        sorts: &'a BTreeMap<Name, SortInfo>,
        symbols: &'a BTreeMap<Name, Arc<Symbol>>,
        aliases: &'a BTreeMap<String, AliasDefinition>,
        sort_variables: impl IntoIterator<Item = Name>,
    ) -> Self {
        Self {
            module,
            sentence,
            sorts,
            symbols,
            aliases,
            sort_variables: sort_variables.into_iter().collect(),
            free: BTreeMap::new(),
            bound: Vec::new(),
            context: Vec::new(),
            in_pattern: false,
        }
    }

    fn error(&self, message: impl Into<String>) -> VerificationError {
        VerificationError {
            module: self.module.into(),
            sentence: self.sentence.clone(),
            context: self.context.clone(),
            message: message.into(),
            condition: None,
        }
    }

    /// [`Self::error`] for `condition` of a text's validity, naming its entry after the message;
    /// a request's own pattern ([`SentenceContext::Standalone`]) is no text, and its errors name
    /// none.
    fn invalid(&self, condition: Condition, message: impl Into<String>) -> VerificationError {
        let mut error = self.error(message);
        if !matches!(self.sentence, SentenceContext::Standalone) {
            error.condition = Some(condition);
        }
        error
    }

    /// [`Self::invalid`] for an ill-sorted application or connective (pattern conditions 1a, 1b
    /// and 4, kk:t412-ill-sorted-application).
    fn ill_sorted(&self, message: impl Into<String>) -> VerificationError {
        self.invalid(Condition::ArgumentSort, message)
    }

    fn with_context<T>(
        &mut self,
        name: impl Into<String>,
        action: impl FnOnce(&mut Self) -> Result<T, VerificationError>,
    ) -> Result<T, VerificationError> {
        self.context.push(name.into());
        let result = action(self);
        self.context.pop();
        result
    }

    fn sort(&self, sort: &kore::Sort) -> Result<Sort, VerificationError> {
        if let kore::Sort::Variable(name) = sort
            && !self.sort_variables.contains(name.as_str())
        {
            return Err(self.invalid(
                Condition::UnlistedSortVariable,
                format!("Sort variable {name} not declared."),
            ));
        }
        internalize_sort(sort, self.sorts, &self.sort_variables).map_err(|error| match error {
            DefinitionError::UnknownSort(name) => self.invalid(
                if self.in_pattern {
                    Condition::UndeclaredSort
                } else {
                    Condition::DeclarationSortNotInScope
                },
                format!("Sort '{name}' not defined."),
            ),
            DefinitionError::WrongSortArity {
                expected, actual, ..
            } => self.invalid(
                if self.in_pattern {
                    Condition::SortArity
                } else {
                    Condition::DeclarationSortNotInScope
                },
                format!("Expected {expected} sort arguments, but got {actual}."),
            ),
            _ => self.error(format!("{error}")),
        })
    }

    fn expect_sort(&self, expected: &Sort, actual: Sort) -> Result<(), VerificationError> {
        if expected == &actual {
            Ok(())
        } else {
            Err(self.ill_sorted(format!(
                "Expecting sort {} but got {}.",
                render_sort(expected),
                render_sort(&actual)
            )))
        }
    }

    /// The sort of an application of `symbol` to `arguments`, written plainly when
    /// `associativity` is `None` and as an associative application otherwise.
    /// Constructor-schema instances are checked here for located sentence diagnostics;
    /// internalization enforces the condition after alias expansion.
    fn application(
        &mut self,
        symbol: &kore::Symbol,
        arguments: &[kore::Pattern],
        associativity: Option<kore::Associativity>,
    ) -> Result<Sort, VerificationError> {
        self.with_context(format!("symbol or alias '{}'", symbol.name), |ctx| {
            let sort_arguments = symbol
                .sort_parameters
                .iter()
                .map(|sort| ctx.sort(sort))
                .collect::<Result<Vec<_>, _>>()?;
            let (parameters, expected_arguments, result, constructor_schema) =
                if let Some(declaration) = ctx.symbols.get(symbol.name.as_str()) {
                    (
                        declaration.sort_variables.clone(),
                        declaration.argument_sorts.clone(),
                        declaration.result_sort,
                        declaration.attributes.declares_constructor()
                            && matches!(declaration.result_sort.node(), SortNode::Variable(_)),
                    )
                } else if let Some(alias) = ctx.aliases.get(&symbol.name) {
                    let parameters = alias
                        .sort_parameters
                        .iter()
                        .map(|name| Name::from(name.as_str()))
                        .collect::<Vec<_>>();
                    let known = alias
                        .sort_parameters
                        .iter()
                        .cloned()
                        .map(Name::from)
                        .collect::<BTreeSet<_>>();
                    (
                        parameters,
                        alias
                            .argument_sorts
                            .iter()
                            .map(|sort| internalize_sort(sort, ctx.sorts, &known))
                            .collect::<Result<Vec<_>, _>>()
                            .map_err(|error| ctx.error(format!("{error}")))?,
                        internalize_sort(&alias.result_sort, ctx.sorts, &known)
                            .map_err(|error| ctx.error(format!("{error}")))?,
                        false,
                    )
                } else {
                    return Err(ctx.invalid(
                        Condition::UndeclaredHead,
                        format!("Head '{}' not defined.", symbol.name),
                    ));
                };
            if parameters.len() != sort_arguments.len() {
                return Err(ctx.ill_sorted(format!(
                    "Expected {} sort parameters, but got {}.",
                    parameters.len(),
                    sort_arguments.len()
                )));
            }
            let substitution = parameters
                .into_iter()
                .zip(sort_arguments)
                .collect::<BTreeMap<_, _>>();
            let expected_arguments = expected_arguments
                .iter()
                .map(|expected| substitute_sort(expected, &substitution))
                .collect::<Vec<_>>();
            let result = substitute_sort(&result, &substitution);
            if constructor_schema
                && let SortNode::Application { name, .. } = result.node()
                && ctx
                    .sorts
                    .get(name)
                    .is_some_and(|info| info.hook.is_some() || info.has_domain_values)
            {
                return Err(ctx.error(format!(
                    "Constructor {} is applied at sort {}, which is hooked or has domain values.",
                    symbol.name,
                    render_sort(&result)
                )));
            }
            let Some(associativity) = associativity else {
                if expected_arguments.len() != arguments.len() {
                    return Err(ctx.ill_sorted(format!(
                        "Expected {} operands, but got {}.",
                        expected_arguments.len(),
                        arguments.len()
                    )));
                }
                for (argument, expected) in arguments.iter().zip(&expected_arguments) {
                    let actual = ctx.pattern(argument)?;
                    ctx.expect_sort(expected, actual)?;
                }
                return Ok(result);
            };
            // `\left-assoc{}(f(a1, ..., an))` denotes `f(...f(f(a1, a2), a3)..., an)` and
            // `\right-assoc{}(f(a1, ..., an))` denotes `f(a1, f(a2, ...f(an-1, an)...))`:
            // a fold of a binary head over one or more operands, whose single-operand case
            // is the operand itself. It is well formed when every application of the fold
            // is. With no operand there is no fold: the form is no pattern, whatever the head
            // (kk:t691-assoc-chain (1)(f)).
            if arguments.is_empty() {
                return Err(ctx.error(
                    "An associative application with no operands is no pattern \
                     (kk:t691-assoc-chain (1)(f)).",
                ));
            }
            let [left, right] = expected_arguments.as_slice() else {
                return Err(ctx.error(format!(
                    "Associative application needs a binary head, but '{}' takes {} operands.",
                    symbol.name,
                    expected_arguments.len()
                )));
            };
            // The checks, and their order, of the nested applications the notation denotes:
            // each application checks its first argument, then reads and checks its second,
            // so the two forms report the same failure first.
            let Some((first, rest)) = arguments.split_first() else {
                unreachable!("an associative application with no operand returned above");
            };
            match associativity {
                // `f(…f(f(a1, a2), a3)…, an)`: each application reads its first argument, the
                // one below it, before its second.
                kore::Associativity::Left => {
                    let mut accumulated = ctx.pattern(first)?;
                    for operand in rest {
                        ctx.expect_sort(left, accumulated)?;
                        let operand = ctx.pattern(operand)?;
                        ctx.expect_sort(right, operand)?;
                        accumulated = result;
                    }
                    Ok(accumulated)
                }
                // `f(a1, f(a2, …f(an-1, an)…))`: each application reads and checks its first
                // argument before the application below it, the innermost one checks an, and
                // each application above it then checks the result below it.
                kore::Associativity::Right => {
                    let Some((last, init)) = arguments.split_last() else {
                        unreachable!("the arguments are not empty");
                    };
                    for operand in init {
                        let operand = ctx.pattern(operand)?;
                        ctx.expect_sort(left, operand)?;
                    }
                    let last = ctx.pattern(last)?;
                    if init.is_empty() {
                        return Ok(last);
                    }
                    ctx.expect_sort(right, last)?;
                    for _ in 1..init.len() {
                        ctx.expect_sort(right, result)?;
                    }
                    Ok(result)
                }
            }
        })
    }

    fn pattern(&mut self, pattern: &kore::Pattern) -> Result<Sort, VerificationError> {
        let outer = std::mem::replace(&mut self.in_pattern, true);
        let sort = self.pattern_node(pattern);
        self.in_pattern = outer;
        sort
    }

    fn pattern_node(&mut self, pattern: &kore::Pattern) -> Result<Sort, VerificationError> {
        use kore::Pattern;
        match pattern {
            Pattern::String(_) => Ok(Sort::builtin(BuiltinSort::String)),
            Pattern::Variable(variable) => {
                let sort = self.sort(&variable.sort)?;
                let key = (variable.kind, variable.name.clone());
                if let Some((_, bound_sort)) = self.bound.iter().rev().find(|(found, _)| found == &key)
                {
                    if bound_sort != &sort {
                        return Err(self.error("The declared sort is different."));
                    }
                } else if let Some(previous) = self.free.get(&key) {
                    if previous != &sort {
                        return Err(self.error(format!(
                            "Inconsistent free variable usage: {}:{} and {}:{}.",
                            variable.name,
                            render_sort(previous),
                            variable.name,
                            render_sort(&sort)
                        )));
                    }
                } else {
                    self.free.insert(key, sort);
                }
                Ok(sort)
            }
            Pattern::Application { symbol, arguments } => self.application(symbol, arguments, None),
            Pattern::AssociativeApplication {
                associativity,
                symbol,
                arguments,
            } => self.application(symbol, arguments, Some(*associativity)),
            Pattern::Top { sort } | Pattern::Bottom { sort } => self.sort(sort),
            Pattern::And { sort, arguments } | Pattern::Or { sort, arguments } => {
                let operator = if matches!(pattern, Pattern::And { .. }) {
                    "\\and"
                } else {
                    "\\or"
                };
                self.with_context(operator, |ctx| {
                    if arguments.len() < 2 {
                        return Err(ctx.error(format!(
                            "Cannot internalize {} with less than two children",
                            if operator == "\\and" { "And" } else { "Or" }
                        )));
                    }
                    let expected = ctx.sort(sort)?;
                    for argument in arguments {
                        let actual = ctx.pattern(argument)?;
                        ctx.expect_sort(&expected, actual)?;
                    }
                    Ok(expected)
                })
            }
            Pattern::Not { sort, argument } | Pattern::Next { sort, argument } => {
                let operator = if matches!(pattern, Pattern::Not { .. }) {
                    "\\not"
                } else {
                    "\\next"
                };
                self.with_context(operator, |ctx| {
                    let expected = ctx.sort(sort)?;
                    let actual = ctx.pattern(argument)?;
                    ctx.expect_sort(&expected, actual)?;
                    Ok(expected)
                })
            }
            Pattern::Implies { sort, left, right }
            | Pattern::Iff { sort, left, right }
            | Pattern::Rewrites { sort, left, right } => {
                let operator = match pattern {
                    Pattern::Implies { .. } => "\\implies",
                    Pattern::Iff { .. } => "\\iff",
                    Pattern::Rewrites { .. } => "\\rewrites",
                    _ => unreachable!(),
                };
                self.with_context(operator, |ctx| {
                    let expected = ctx.sort(sort)?;
                    let left = ctx.pattern(left)?;
                    ctx.expect_sort(&expected, left)?;
                    let right = ctx.pattern(right)?;
                    ctx.expect_sort(&expected, right)?;
                    Ok(expected)
                })
            }
            Pattern::Exists {
                sort,
                variable,
                body,
            }
            | Pattern::Forall {
                sort,
                variable,
                body,
            } => {
                let operator = if matches!(pattern, Pattern::Exists { .. }) {
                    "\\exists"
                } else {
                    "\\forall"
                };
                self.with_context(operator, |ctx| {
                    let result = ctx.sort(sort)?;
                    let variable_sort = ctx.sort(&variable.sort)?;
                    ctx.bound.push(((variable.kind, variable.name.clone()), variable_sort));
                    let body_sort = ctx.pattern(body)?;
                    ctx.bound.pop();
                    ctx.expect_sort(&result, body_sort)?;
                    Ok(result)
                })
            }
            Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
                let result = self.sort(&variable.sort)?;
                self.bound.push(((variable.kind, variable.name.clone()), result));
                let body_sort = self.pattern(body)?;
                self.bound.pop();
                self.expect_sort(&result, body_sort)?;
                Ok(result)
            }
            Pattern::Ceil {
                operand_sort,
                result_sort,
                argument,
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                argument,
            } => {
                let operator = if matches!(pattern, Pattern::Ceil { .. }) {
                    "\\ceil"
                } else {
                    "\\floor"
                };
                self.with_context(operator, |ctx| {
                    let operand = ctx.sort(operand_sort)?;
                    let result = ctx.sort(result_sort)?;
                    let actual = ctx.pattern(argument)?;
                    ctx.expect_sort(&operand, actual)?;
                    Ok(result)
                })
            }
            Pattern::Equals {
                operand_sort,
                result_sort,
                left,
                right,
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                left,
                right,
            } => {
                let operator = if matches!(pattern, Pattern::Equals { .. }) {
                    "\\equals"
                } else {
                    "\\in"
                };
                self.with_context(operator, |ctx| {
                    let operand = ctx.sort(operand_sort)?;
                    let result = ctx.sort(result_sort)?;
                    let left = ctx.pattern(left)?;
                    ctx.expect_sort(&operand, left)?;
                    let right = ctx.pattern(right)?;
                    ctx.expect_sort(&operand, right)?;
                    Ok(result)
                })
            }
            Pattern::DomainValue { sort, value } => self.with_context("\\dv", |ctx| {
                let sort = ctx.sort(sort)?;
                let SortNode::Application { name, .. } = sort.node() else {
                    return Err(ctx.error(
                        "Sorts used with domain value must have the hasDomainValues attribute.",
                    ));
                };
                let info = &ctx.sorts[name];
                // A sort declared with a builtin domain's hook is that domain whether or not it
                // carries hasDomainValues (kk:t405-hook-attribute [ruling.kore] (3), keyed on the
                // hook alone), so its \dv denotes the hook's value; any other sort's \dv is read
                // only where the sort declares domain values.
                if !info.has_domain_values
                    && !info
                        .hook
                        .as_deref()
                        .is_some_and(k_rust_domain::DomainKind::is_builtin_domain_hook)
                {
                    return Err(ctx.error(
                        "Sorts used with domain value must have the hasDomainValues attribute.",
                    ));
                }
                if info.hook.as_deref() == Some("BOOL.Bool")
                    && !matches!(value.as_utf8(), Ok("true" | "false"))
                {
                    return Err(ctx.error(format!(
                        "Verifying builtin sort 'BOOL.Bool': While parsing domain value: expecting \"false\" or \"true\", found {value:?}"
                    )));
                }
                Ok(sort)
            }),
        }
    }
}

/// Verify the modules of `ordered`, and that the names `all_modules` declare are unique.
///
/// The declarations of `ordered` are verified on the current stack, which must hold
/// `nesting::declarations_height` levels of them. Each axiom and claim is measured just before
/// it is verified, with the aliases of `unfolding` unfolded, and verified on a stack of that
/// many levels (`nesting::with_stack`). Returns the height of the deepest axiom or claim.
pub(crate) fn verify_definition(
    ordered: &[&kore::Module],
    all_modules: &[kore::Module],
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    aliases: &BTreeMap<String, AliasDefinition>,
    unfolding: &impl crate::nesting::Unfolding,
) -> Result<usize, DefinitionError> {
    verify_unique_names(all_modules)?;
    let mut deepest = 0;
    for module in ordered {
        let mut indices = SentenceIndices::default();
        for sentence in &module.sentences {
            let verify = |indices: &mut SentenceIndices| {
                verify_sentence(module, sentence, sorts, symbols, aliases, indices)
            };
            if crate::nesting::is_rule_or_claim(sentence) {
                let height = crate::nesting::sentence_height(sentence, unfolding);
                deepest = deepest.max(height);
                crate::nesting::with_stack(height, || verify(&mut indices))??;
            } else {
                verify(&mut indices)?;
            }
        }
    }
    Ok(deepest)
}

/// The positions of the next axiom and the next claim among those of their module.
#[derive(Default)]
struct SentenceIndices {
    axiom: usize,
    claim: usize,
}

fn verify_sentence(
    module: &kore::Module,
    sentence: &kore::Sentence,
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    aliases: &BTreeMap<String, AliasDefinition>,
    indices: &mut SentenceIndices,
) -> Result<(), DefinitionError> {
    verify_attributes(module, sentence, sorts, symbols, aliases)?;
    verify_declaration(module, sentence, sorts, symbols, aliases)?;
    match sentence {
        kore::Sentence::AliasDeclaration {
            alias,
            left,
            right,
            result_sort,
            ..
        } => {
            let variables = match left.as_ref() {
                kore::Pattern::Application { arguments, .. } => arguments
                    .iter()
                    .filter_map(|argument| match argument {
                        kore::Pattern::Variable(variable) => Some(variable.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            };
            let parameters = alias.sort_parameters.iter().filter_map(|sort| match sort {
                kore::Sort::Variable(name) => Some(Name::from(name.as_str())),
                _ => None,
            });
            let mut ctx = VerifyContext::new(
                &module.name,
                SentenceContext::Alias(alias.name.clone()),
                sorts,
                symbols,
                aliases,
                parameters,
            );
            for variable in variables {
                let sort = ctx
                    .sort(&variable.sort)
                    .map_err(DefinitionError::Verification)?;
                ctx.bound.push(((variable.kind, variable.name), sort));
            }
            let actual = ctx.pattern(right).map_err(DefinitionError::Verification)?;
            let expected = ctx
                .sort(result_sort)
                .map_err(DefinitionError::Verification)?;
            ctx.expect_sort(&expected, actual)
                .map_err(DefinitionError::Verification)?;
            if let Some((_, name)) = ctx.free.keys().next() {
                return Err(DefinitionError::Verification(
                    ctx.error(format!("Unquantified variable: {name}")),
                ));
            }
        }
        kore::Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } => {
            let mut ctx = VerifyContext::new(
                &module.name,
                SentenceContext::Axiom {
                    index: indices.axiom,
                },
                sorts,
                symbols,
                aliases,
                parameters.iter().map(|name| Name::from(name.as_str())),
            );
            ctx.pattern(pattern)
                .map_err(DefinitionError::Verification)?;
            verify_subsort_super(attributes, sorts, &ctx)?;
            verify_function_head(pattern, attributes, symbols, &ctx)?;
            indices.axiom += 1;
        }
        kore::Sentence::Claim {
            parameters,
            pattern,
            ..
        } => {
            let mut ctx = VerifyContext::new(
                &module.name,
                SentenceContext::Claim {
                    index: indices.claim,
                },
                sorts,
                symbols,
                aliases,
                parameters.iter().map(|name| Name::from(name.as_str())),
            );
            ctx.pattern(pattern)
                .map_err(DefinitionError::Verification)?;
            verify_claim_variables(pattern, &ctx)?;
            indices.claim += 1;
        }
        kore::Sentence::SortDeclaration { .. } => {}
        kore::Sentence::SymbolDeclaration { .. } => {}
        kore::Sentence::Import { .. } => {}
    }
    Ok(())
}

/// Verify declaration attributes and concrete constructor result sorts.
/// A constructor at a sort variable is a schema whose instances are checked where applied.
#[deny(clippy::wildcard_enum_match_arm)]
fn verify_declaration(
    module: &kore::Module,
    sentence: &kore::Sentence,
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    aliases: &BTreeMap<String, AliasDefinition>,
) -> Result<(), DefinitionError> {
    match sentence {
        kore::Sentence::SortDeclaration {
            hooked,
            name,
            attributes,
            ..
        } => {
            let ctx = VerifyContext::new(
                &module.name,
                SentenceContext::Sort(name.clone()),
                sorts,
                symbols,
                aliases,
                Vec::new(),
            );
            verify_hook_attribute(*hooked, attributes, &ctx)
        }
        kore::Sentence::SymbolDeclaration {
            hooked,
            symbol,
            result_sort,
            attributes,
            ..
        } => {
            let ctx = VerifyContext::new(
                &module.name,
                SentenceContext::Symbol(symbol.name.clone()),
                sorts,
                symbols,
                aliases,
                symbol.sort_parameters.iter().filter_map(|sort| match sort {
                    kore::Sort::Variable(name) => Some(Name::from(name.as_str())),
                    _ => None,
                }),
            );
            verify_hook_attribute(*hooked, attributes, &ctx)?;
            if attributes.has(KoreAttribute::Constructor) {
                let result = ctx
                    .sort(result_sort)
                    .map_err(DefinitionError::Verification)?;
                match result.node() {
                    // The variable denotes an instance sort, not a fixed result head.
                    SortNode::Variable(_) => Ok(()),
                    SortNode::Application { name, .. }
                        if sorts
                            .get(name)
                            .is_some_and(|info| info.hook.is_some() || info.has_domain_values) =>
                    {
                        Err(DefinitionError::Verification(ctx.error(
                            "Constructor result sort must not be hooked or have domain values.",
                        )))
                    }
                    SortNode::Application { .. } => Ok(()),
                }
            } else {
                Ok(())
            }
        }
        kore::Sentence::Import { .. }
        | kore::Sentence::AliasDeclaration { .. }
        | kore::Sentence::Axiom { .. }
        | kore::Sentence::Claim { .. } => Ok(()),
    }
}

fn verify_hook_attribute(
    hooked: bool,
    attributes: &kore::Attributes,
    ctx: &VerifyContext<'_>,
) -> Result<(), DefinitionError> {
    match (hooked, attributes.has(KoreAttribute::Hook)) {
        (true, false) => Err(DefinitionError::Verification(
            ctx.error("Missing hook attribute."),
        )),
        (false, true) => Err(DefinitionError::Verification(
            ctx.error("Unexpected 'hook' attribute."),
        )),
        _ => Ok(()),
    }
}

pub(crate) fn verify_standalone(
    module: &str,
    pattern: &kore::Pattern,
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    aliases: &BTreeMap<String, AliasDefinition>,
    sort_variables: &[Name],
) -> Result<Sort, VerificationError> {
    let mut ctx = VerifyContext::new(
        module,
        SentenceContext::Standalone,
        sorts,
        symbols,
        aliases,
        sort_variables.iter().cloned(),
    );
    ctx.pattern(pattern)
}

#[deny(clippy::wildcard_enum_match_arm)]
fn verify_unique_names(modules: &[kore::Module]) -> Result<(), DefinitionError> {
    let mut names = BTreeMap::<String, String>::new();
    for module in modules {
        for sentence in &module.sentences {
            let name = match sentence {
                kore::Sentence::SortDeclaration { name, .. } => Some(name),
                kore::Sentence::SymbolDeclaration { symbol, .. }
                | kore::Sentence::AliasDeclaration { alias: symbol, .. } => Some(&symbol.name),
                kore::Sentence::Import { .. }
                | kore::Sentence::Axiom { .. }
                | kore::Sentence::Claim { .. } => None,
            };
            if let Some(name) = name
                && let Some(first_module) = names.insert(name.clone(), module.name.clone())
            {
                return Err(DefinitionError::DuplicateName {
                    name: name.clone(),
                    first_module,
                    second_module: module.name.clone(),
                });
            }
        }
    }
    Ok(())
}

fn verify_attributes(
    module: &kore::Module,
    sentence: &kore::Sentence,
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    aliases: &BTreeMap<String, AliasDefinition>,
) -> Result<(), DefinitionError> {
    let (attributes, context) = match sentence {
        kore::Sentence::Import { attributes, module } => {
            (attributes, SentenceContext::Symbol(module.clone()))
        }
        kore::Sentence::SortDeclaration {
            attributes, name, ..
        } => (attributes, SentenceContext::Sort(name.clone())),
        kore::Sentence::SymbolDeclaration {
            attributes, symbol, ..
        } => (attributes, SentenceContext::Symbol(symbol.name.clone())),
        kore::Sentence::AliasDeclaration {
            attributes, alias, ..
        } => (attributes, SentenceContext::Alias(alias.name.clone())),
        kore::Sentence::Axiom { attributes, .. } => {
            (attributes, SentenceContext::Axiom { index: 0 })
        }
        kore::Sentence::Claim { attributes, .. } => {
            (attributes, SentenceContext::Claim { index: 0 })
        }
    };
    if attributes
        .0
        .iter()
        .all(|attribute| matches!(attribute, kore::Pattern::Application { .. }))
    {
        Ok(())
    } else {
        let ctx = VerifyContext::new(&module.name, context, sorts, symbols, aliases, Vec::new());
        Err(DefinitionError::Verification(
            ctx.error("Non-application attributes are not supported"),
        ))
    }
}

fn verify_subsort_super(
    attributes: &kore::Attributes,
    sorts: &BTreeMap<Name, SortInfo>,
    ctx: &VerifyContext<'_>,
) -> Result<(), DefinitionError> {
    let Some((symbol, _)) = attributes.application(KoreAttribute::Subsort) else {
        return Ok(());
    };
    let Some(kore::Sort::Application { name, .. }) = symbol.sort_parameters.get(1) else {
        return Ok(());
    };
    if sorts
        .get(name.as_str())
        .is_some_and(|info| info.has_domain_values)
    {
        Err(DefinitionError::Verification(
            ctx.error("Hooked sorts may not have subsorts."),
        ))
    } else {
        Ok(())
    }
}

fn verify_function_head(
    pattern: &kore::Pattern,
    attributes: &kore::Attributes,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    ctx: &VerifyContext<'_>,
) -> Result<(), DefinitionError> {
    if [
        KoreAttribute::Simplification,
        KoreAttribute::Assoc,
        KoreAttribute::Comm,
        KoreAttribute::Unit,
        KoreAttribute::Idem,
        KoreAttribute::SymbolOverload,
        KoreAttribute::Overload,
    ]
    .into_iter()
    .any(|attribute| attributes.has(attribute))
    {
        return Ok(());
    }
    let kore::Pattern::Implies { right, .. } = pattern else {
        return Ok(());
    };
    let kore::Pattern::Equals { left, .. } = right.as_ref() else {
        return Ok(());
    };
    let kore::Pattern::Application { symbol, arguments } = left.as_ref() else {
        return Ok(());
    };
    if !arguments
        .iter()
        .all(|argument| matches!(argument, kore::Pattern::Variable(_)))
    {
        return Err(DefinitionError::Verification(
            ctx.error("Found invalid subterm in argument of function equation:"),
        ));
    }
    if symbols
        .get(symbol.name.as_str())
        .is_some_and(|symbol| symbol.attributes.is_constructed())
    {
        return Err(DefinitionError::Verification(
            ctx.error("Expected function symbol, but found constructor symbol:"),
        ));
    }
    Ok(())
}

fn verify_claim_variables(
    pattern: &kore::Pattern,
    ctx: &VerifyContext<'_>,
) -> Result<(), DefinitionError> {
    let kore::Pattern::Implies { left, right, .. } = pattern else {
        return Ok(());
    };
    let kore::Pattern::Application { symbol, .. } = right.as_ref() else {
        return Ok(());
    };
    if !matches!(
        symbol.name.as_str(),
        "weakExistsFinally" | "weakAlwaysFinally"
    ) {
        return Ok(());
    }
    let lhs = free_variables(left, &mut Vec::new());
    let rhs = free_variables(right, &mut Vec::new());
    if rhs.difference(&lhs).next().is_some() {
        Err(DefinitionError::Verification(ctx.error(
            "Found claim with universally-quantified variables appearing only on the right-hand side",
        )))
    } else {
        Ok(())
    }
}

fn free_variables(
    pattern: &kore::Pattern,
    bound: &mut Vec<(kore::VariableKind, String)>,
) -> BTreeSet<(kore::VariableKind, String)> {
    use kore::Pattern;
    match pattern {
        Pattern::Variable(variable) => {
            let key = (variable.kind, variable.name.clone());
            if bound.contains(&key) {
                BTreeSet::new()
            } else {
                BTreeSet::from([key])
            }
        }
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => arguments
            .iter()
            .flat_map(|argument| free_variables(argument, bound))
            .collect(),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => free_variables(argument, bound),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            let mut result = free_variables(left, bound);
            result.extend(free_variables(right, bound));
            result
        }
        Pattern::Exists { variable, body, .. }
        | Pattern::Forall { variable, body, .. }
        | Pattern::Mu { variable, body }
        | Pattern::Nu { variable, body } => {
            bound.push((variable.kind, variable.name.clone()));
            let result = free_variables(body, bound);
            bound.pop();
            result
        }
        Pattern::String(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => BTreeSet::new(),
    }
}

fn render_sort(sort: &Sort) -> String {
    match sort.node() {
        SortNode::Variable(name) => name.to_string(),
        SortNode::Application { name, arguments } => format!(
            "{}{{{}}}",
            name,
            arguments
                .iter()
                .map(render_sort)
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}
