//! Backend capability requirements of a definition (V8).
//!
//! The compiler derives a deterministic list of [`CapabilityRequirement`]s
//! from Definition IR. Each backend route states which features it lacks in
//! one table (`krs_k_rust::ROUTE_CAPABILITIES`); a route that lacks a required
//! feature refuses the definition with `krs::capability::unavailable` before
//! any compilation, and never weakens it. `krs emit-k` still writes the
//! faithful `.k`, marks each affected sentence with a `// krs-capability:`
//! comment, and records the requirements in `symbols.json`.
//!
//! Features are appended at the tail of [`CapabilityFeature`] and of the
//! derivation in [`sentence_features`].

use krs_diagnostic::{Diagnostic, Location, Severity, codes};
use krs_ir::{
    ApplicationRef, BuiltinOperation, BuiltinSort, CellAttribute, FixedCell, FixedCellContent,
    SentenceKind, SourceMapKey,
};
use krs_ir_levels::{
    DefinitionIr, DefinitionSentence, DefinitionSortRef, DefinitionTerm, DefinitionTermKind,
    RuleBodyRef, RuleSentence,
};
use serde::{Deserialize, Serialize};

/// One language feature that some backend route cannot run.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[non_exhaustive]
pub enum CapabilityFeature {
    /// A rule with K's `anywhere` attribute (`#[k::rule(anywhere)]`).
    AnywhereRule,
    /// A `FLOAT`-hooked application whose arguments are all tokens, which the
    /// native frontend folds at compile time through k-rust's backend.
    GroundFloatFolding,
    /// A Float token, or a `round`, `max_value`, or `from_int` format argument
    /// pair, whose precision is neither binary32 (`p24x8`) nor binary64 (`p53x11`).
    FloatPrecisionBeyondBinary64,
    /// A `stream` cell or an `io::` operation: console input and output.
    ConsoleIO,
    /// A transition whose result introduces a symbolic value (`#[k::exists]`, K's `?X`).
    RuleExistential,
    /// An equation of a parametric function (K's `syntax {S} S ::= .. [function]`, KF-027).
    ParametricFunctionEquations,
    /// A parametric constructor, a value-building production schema (KF-027).
    ParametricConstructorSchema,
    /// Matching modulo a production's `assoc`, `comm`, `idem`, or `unit`
    /// axioms (KF-019). Reserved: KRS has no surface for these axioms yet, so
    /// nothing derives this feature, and every route lacks it.
    UserAlgebraicMatching,
    /// A direct console write, `io::write` or `io::putc` (K's `#write` and
    /// `#putc`), which only a backend with console state performs.
    ConsoleWriteHook,
    /// A function's equation restricted by `concrete` or `symbolic` where
    /// not every equation of the function is restricted by the bare key:
    /// the key names some binders only (`concrete(x)`), or another equation
    /// of the function lacks it (`partial_restrictions`).
    PartialEquationRestriction,
    /// A function a package's hooks crate computes (`hook = my_hooks::f`), which only a route
    /// that loads the package's hook module runs.
    ProjectHook,
    /// A token regex spelled like one of K's own token regexes (`kast.md`'s
    /// `#LowerId`, `#UpperId`, `#CellName`, ...) at another `prec`. Each token
    /// production keeps its own `prec` (kk:t429-token-two-prec-int-syntax), so
    /// the text is valid K; a frontend that keys a regex token by its text
    /// refuses it.
    KTokenRegexOtherPrecedence,
    /// A token, lexical, or layout regex using a curated Unicode property escape
    /// (`\p{...}` / `\P{...}`, pinned to Unicode 16.0.0), a `k-rust` extension
    /// over Java K's regex syntax.
    UnicodeRegexProperty,
    /// A token or layout regex using the byte-0 start-of-input anchor (`\A`),
    /// a `k-rust` extension over Java K's regex syntax.
    StartOfInputRegexAnchor,
}

impl CapabilityFeature {
    /// Every feature, in catalog order.
    pub const ALL: &'static [Self] = &[
        Self::AnywhereRule,
        Self::GroundFloatFolding,
        Self::FloatPrecisionBeyondBinary64,
        Self::ConsoleIO,
        Self::RuleExistential,
        Self::ParametricFunctionEquations,
        Self::ParametricConstructorSchema,
        Self::UserAlgebraicMatching,
        Self::ConsoleWriteHook,
        Self::PartialEquationRestriction,
        Self::ProjectHook,
        Self::KTokenRegexOtherPrecedence,
        Self::UnicodeRegexProperty,
        Self::StartOfInputRegexAnchor,
    ];

    /// The stable feature name used in sidecars, comments, and route tables.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::AnywhereRule => "AnywhereRule",
            Self::GroundFloatFolding => "GroundFloatFolding",
            Self::FloatPrecisionBeyondBinary64 => "FloatPrecisionBeyondBinary64",
            Self::ConsoleIO => "ConsoleIO",
            Self::RuleExistential => "RuleExistential",
            Self::ParametricFunctionEquations => "ParametricFunctionEquations",
            Self::ParametricConstructorSchema => "ParametricConstructorSchema",
            Self::UserAlgebraicMatching => "UserAlgebraicMatching",
            Self::ConsoleWriteHook => "ConsoleWriteHook",
            Self::PartialEquationRestriction => "PartialEquationRestriction",
            Self::ProjectHook => "ProjectHook",
            Self::KTokenRegexOtherPrecedence => "KTokenRegexOtherPrecedence",
            Self::UnicodeRegexProperty => "UnicodeRegexProperty",
            Self::StartOfInputRegexAnchor => "StartOfInputRegexAnchor",
        }
    }

    /// The noun phrase a refusal uses for the sentences that need the feature.
    #[must_use]
    pub const fn description(self) -> &'static str {
        match self {
            Self::AnywhereRule => "anywhere rules",
            Self::GroundFloatFolding => "Float applications to tokens only",
            Self::FloatPrecisionBeyondBinary64 => "Float formats other than f32 and f64",
            Self::ConsoleIO => "console input or output",
            Self::RuleExistential => "rules that introduce symbolic values",
            Self::ParametricFunctionEquations => "equations of parametric functions",
            Self::ParametricConstructorSchema => "parametric constructors",
            Self::UserAlgebraicMatching => "productions matched modulo user axioms",
            Self::ConsoleWriteHook => "direct console writes (`io::write`, `io::putc`)",
            Self::PartialEquationRestriction => {
                "equations restricted by `concrete` or `symbolic` on some binders only, or beside equations of their function the bare key does not restrict"
            }
            Self::ProjectHook => "functions a package's hooks crate computes (`hook = path`)",
            Self::KTokenRegexOtherPrecedence => {
                "token regexes spelled like one of K's own token regexes at another `prec`"
            }
            Self::UnicodeRegexProperty => {
                "token, lexical, or layout regexes using Unicode property escapes (`\\p{...}` / `\\P{...}`)"
            }
            Self::StartOfInputRegexAnchor => {
                "token or layout regexes using the start-of-input anchor (`\\A`)"
            }
        }
    }
}

/// One sentence that needs a capability.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapabilityRequirement {
    feature: CapabilityFeature,
    /// Emitted name of the sentence (its K label); for a token production, whose
    /// own name is generated, the emitted name of its token sort.
    symbol: String,
    origin: SourceMapKey,
}

impl CapabilityRequirement {
    /// The required feature.
    #[must_use]
    pub const fn feature(&self) -> CapabilityFeature {
        self.feature
    }

    /// The emitted name of the sentence that needs it.
    #[must_use]
    pub fn symbol(&self) -> &str {
        &self.symbol
    }

    /// The source-map key of that sentence.
    #[must_use]
    pub const fn origin(&self) -> &SourceMapKey {
        &self.origin
    }
}

/// The features one rule sentence needs, in catalog order.
#[must_use]
pub fn sentence_features(sentence: &RuleSentence) -> Vec<CapabilityFeature> {
    let mut features = Vec::new();
    if sentence.anywhere().is_some() {
        features.push(CapabilityFeature::AnywhereRule);
    }
    let mut floats = TermUse::default();
    for term in sentence_terms(sentence) {
        floats.term(term);
    }
    if floats.ground {
        features.push(CapabilityFeature::GroundFloatFolding);
    }
    if floats.beyond_binary64 {
        features.push(CapabilityFeature::FloatPrecisionBeyondBinary64);
    }
    if floats.console {
        features.push(CapabilityFeature::ConsoleIO);
    }
    if sentence.kind() == SentenceKind::Transition && !sentence.existentials().is_empty() {
        features.push(CapabilityFeature::RuleExistential);
    }
    if sentence.kind() == SentenceKind::Equation
        && let RuleBodyRef::Term(rewrite) = sentence.relational_body()
        && matches!(
            rewrite.from().kind(),
            DefinitionTermKind::Application {
                head_instance_fixed: true,
                ..
            }
        )
    {
        features.push(CapabilityFeature::ParametricFunctionEquations);
    }
    if floats.console_write {
        features.push(CapabilityFeature::ConsoleWriteHook);
    }
    features
}

/// Every term of a rule, equation, or claim sentence.
pub(crate) fn sentence_terms(sentence: &RuleSentence) -> Vec<&DefinitionTerm> {
    let mut terms = Vec::new();
    match sentence.relational_body() {
        RuleBodyRef::Term(rewrite) => {
            terms.push(rewrite.from());
            terms.push(rewrite.to());
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                terms.extend(part.terms());
            }
        }
        RuleBodyRef::Predicate(body) => {
            terms.extend(body.lhs().terms());
            terms.extend(body.rhs().terms());
        }
    }
    if let Some(context) = sentence.function_context() {
        terms.extend(
            context
                .cells()
                .cells()
                .iter()
                .map(krs_ir::FixedCellPattern::pattern),
        );
    }
    for condition in sentence.requires().into_iter().chain(sentence.ensures()) {
        terms.extend(condition.terms());
    }
    terms
}

fn token(term: &DefinitionTerm) -> Option<&str> {
    match term.kind() {
        DefinitionTermKind::Token { value } => Some(value),
        _ => None,
    }
}

/// The Float and console capabilities one sentence's terms need.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is one independent capability of the walked terms"
)]
struct TermUse {
    ground: bool,
    beyond_binary64: bool,
    console: bool,
    console_write: bool,
}

impl TermUse {
    fn term(&mut self, term: &DefinitionTerm) {
        match term.kind() {
            DefinitionTermKind::Variable { .. } => {}
            DefinitionTermKind::Token { value } => {
                if matches!(term.sort(), DefinitionSortRef::Builtin(BuiltinSort::Float))
                    && krs_ir::float_token::validate(value)
                        .is_ok_and(|format| !format.is_binary32_or_binary64())
                {
                    self.beyond_binary64 = true;
                }
            }
            DefinitionTermKind::Application {
                application,
                arguments,
                ..
            } => {
                if let ApplicationRef::Builtin(operation) = application {
                    self.operation(*operation, arguments);
                }
                for argument in arguments {
                    self.term(argument);
                }
            }
            DefinitionTermKind::KSequence { items, .. } => {
                for item in items {
                    self.term(item);
                }
            }
            DefinitionTermKind::Map(operands) => {
                for operand in operands.operands() {
                    self.term(operand);
                }
            }
            DefinitionTermKind::List(operands) => {
                for operand in operands.operands() {
                    self.term(operand);
                }
            }
            DefinitionTermKind::Set(operands) => {
                for operand in operands.operands() {
                    self.term(operand);
                }
            }
            DefinitionTermKind::Rewrite { from, to } => {
                self.term(from);
                self.term(to);
            }
            DefinitionTermKind::Cell { children, .. } => {
                for child in children {
                    self.term(child);
                }
            }
            DefinitionTermKind::As { pattern, .. } => self.term(pattern),
            DefinitionTermKind::Or { alternatives } => {
                for alternative in alternatives {
                    self.term(alternative);
                }
            }
            DefinitionTermKind::Matches {
                subject, pattern, ..
            } => {
                self.term(subject);
                self.term(pattern);
            }
            DefinitionTermKind::Let {
                pattern,
                value,
                body,
                ..
            } => {
                self.term(pattern);
                self.term(value);
                self.term(body);
            }
        }
    }

    fn operation(&mut self, operation: BuiltinOperation, arguments: &[DefinitionTerm]) {
        if operation.spec().k_module == "K-IO" {
            self.console = true;
        }
        if matches!(
            operation,
            BuiltinOperation::IoWrite | BuiltinOperation::IoPutc
        ) {
            self.console_write = true;
        }
        // k-rust folds the hooked applications whose arguments are all tokens
        // that its backend evaluates (`constant_folding.rs`); a native run of a
        // folded FLOAT application is not gated yet, so the route row stays
        // conservative.
        if operation
            .spec()
            .k_hook
            .is_some_and(|hook| hook.starts_with("FLOAT."))
            && arguments.iter().all(|argument| token(argument).is_some())
        {
            self.ground = true;
        }
        let format = match operation {
            BuiltinOperation::FloatRound | BuiltinOperation::FloatFromInt => arguments.get(1..3),
            BuiltinOperation::FloatMaxValue => arguments.get(0..2),
            _ => None,
        };
        if let Some([precision, exponent_bits]) = format
            && let (Some(precision), Some(exponent_bits)) = (token(precision), token(exponent_bits))
            && !matches!((precision, exponent_bits), ("24", "8") | ("53", "11"))
        {
            self.beyond_binary64 = true;
        }
    }
}

/// Every capability requirement of a definition, ordered by feature, then sentence name.
#[must_use]
pub fn capability_requirements(definition: &DefinitionIr) -> Vec<CapabilityRequirement> {
    let mut requirements = Vec::new();
    // An equation of a parametric function is named by its function (KF-027).
    let production_names = definition
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(production) => Some((
                production.symbol().id().clone(),
                production.symbol().emitted_name().to_owned(),
            )),
            _ => None,
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    for module in definition.modules() {
        for sentence in module.sentences() {
            if let DefinitionSentence::Configuration(configuration) = sentence {
                for (name, origin) in stream_cells(configuration.cells()) {
                    requirements.push(CapabilityRequirement {
                        feature: CapabilityFeature::ConsoleIO,
                        symbol: name,
                        origin,
                    });
                }
            }
            if let DefinitionSentence::Production(production) = sentence
                && !production.parameters().is_empty()
                && !production.attributes().iter().any(|attribute| {
                    matches!(attribute, krs_ir::ProductionAttribute::Function { .. })
                })
            {
                requirements.push(CapabilityRequirement {
                    feature: CapabilityFeature::ParametricConstructorSchema,
                    symbol: production.symbol().emitted_name().to_owned(),
                    origin: production.origin().key().clone(),
                });
            }
            if let DefinitionSentence::Production(production) = sentence
                && production.attributes().iter().any(|attribute| {
                    matches!(attribute, krs_ir::ProductionAttribute::ProjectHook { .. })
                })
            {
                requirements.push(CapabilityRequirement {
                    feature: CapabilityFeature::ProjectHook,
                    symbol: production.symbol().emitted_name().to_owned(),
                    origin: production.origin().key().clone(),
                });
            }
            let DefinitionSentence::Rule(rule) = sentence else {
                continue;
            };
            for feature in sentence_features(rule) {
                let function = match (feature, rule.relational_body()) {
                    (
                        CapabilityFeature::ParametricFunctionEquations,
                        RuleBodyRef::Term(rewrite),
                    ) => match rewrite.from().kind() {
                        DefinitionTermKind::Application {
                            application: ApplicationRef::Declared(symbol),
                            ..
                        } => production_names.get(symbol).cloned(),
                        _ => None,
                    },
                    _ => None,
                };
                requirements.push(CapabilityRequirement {
                    feature,
                    symbol: function.unwrap_or_else(|| rule.label().emitted_name().to_owned()),
                    origin: rule.origin().key().clone(),
                });
            }
        }
    }
    requirements.extend(partial_restrictions(definition, &production_names));
    requirements.extend(k_token_regexes(definition));
    requirements.extend(k_rust_regex_extensions(definition));
    requirements.sort();
    requirements
}

/// The [`CapabilityFeature::UnicodeRegexProperty`] and
/// [`CapabilityFeature::StartOfInputRegexAnchor`] requirements of a definition:
/// one per token production, lexical declaration, or layout regex using
/// `\p{...}` / `\P{...}` or the leading byte-0 anchor `\A`.
fn k_rust_regex_extensions(definition: &DefinitionIr) -> Vec<CapabilityRequirement> {
    let sentences = || {
        definition
            .modules()
            .iter()
            .flat_map(krs_ir_levels::DefinitionModule::sentences)
    };
    let sort_names = sentences()
        .filter_map(|sentence| match sentence {
            DefinitionSentence::SyntaxSort(sort) => {
                Some((sort.symbol().id(), sort.symbol().emitted_name()))
            }
            _ => None,
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let has_unicode_property = |regex: &str| match k_rust_regex::parse(regex) {
        Ok(parsed) => parsed.body.has_unicode_property(),
        // Defense in depth: if a regex arrives via transport JSON or hand-built IR that
        // `k_rust_regex::parse` rejects, still detect any unescaped `\p{` / `\P{` so it
        // cannot bypass Java-route capability gating.
        Err(_) => {
            let mut chars = regex.chars().peekable();
            let mut found = false;
            while let Some(ch) = chars.next() {
                if ch == '\\'
                    && let Some(escaped) = chars.next()
                    && matches!(escaped, 'p' | 'P')
                    && chars.peek() == Some(&'{')
                {
                    found = true;
                    break;
                }
            }
            found
        }
    };
    let has_start_of_input_anchor = |regex: &str| match k_rust_regex::parse(regex) {
        Ok(parsed) => parsed.start_of_input,
        // Defense in depth: if a regex arrives via transport JSON or hand-built IR that
        // `k_rust_regex::parse` rejects, still detect a leading `\A` so it cannot bypass
        // Java-route capability gating.
        Err(_) => regex.starts_with(r"\A"),
    };
    let mut out = Vec::new();
    for sentence in sentences() {
        match sentence {
            DefinitionSentence::Production(production) => {
                let mut uses_unicode = false;
                let mut uses_start_of_input = false;
                for item in production.items() {
                    if let krs_ir::GrammarProductionItemKind::RegexTerminal {
                        precede_regex,
                        regex,
                        follow_regex,
                    } = item.kind()
                    {
                        for pattern in precede_regex.iter().chain([regex]).chain(follow_regex) {
                            uses_unicode |= has_unicode_property(pattern);
                            uses_start_of_input |= has_start_of_input_anchor(pattern);
                        }
                    }
                }
                if uses_unicode || uses_start_of_input {
                    let sort = match production.result_sort() {
                        DefinitionSortRef::Declared(id) => sort_names.get(id).copied(),
                        DefinitionSortRef::Builtin(sort) => Some(sort.k_name()),
                        _ => None,
                    };
                    let symbol = sort
                        .unwrap_or_else(|| production.symbol().emitted_name())
                        .to_owned();
                    if uses_unicode {
                        out.push(CapabilityRequirement {
                            feature: CapabilityFeature::UnicodeRegexProperty,
                            symbol: symbol.clone(),
                            origin: production.origin().key().clone(),
                        });
                    }
                    if uses_start_of_input {
                        out.push(CapabilityRequirement {
                            feature: CapabilityFeature::StartOfInputRegexAnchor,
                            symbol,
                            origin: production.origin().key().clone(),
                        });
                    }
                }
            }
            DefinitionSentence::Lexical(lexical) => {
                if has_unicode_property(lexical.regex()) {
                    out.push(CapabilityRequirement {
                        feature: CapabilityFeature::UnicodeRegexProperty,
                        symbol: lexical.name().to_owned(),
                        origin: lexical.origin().key().clone(),
                    });
                }
                if has_start_of_input_anchor(lexical.regex()) {
                    out.push(CapabilityRequirement {
                        feature: CapabilityFeature::StartOfInputRegexAnchor,
                        symbol: lexical.name().to_owned(),
                        origin: lexical.origin().key().clone(),
                    });
                }
            }
            DefinitionSentence::Layout(layout) => {
                if has_unicode_property(layout.regex()) {
                    out.push(CapabilityRequirement {
                        feature: CapabilityFeature::UnicodeRegexProperty,
                        symbol: "#Layout".to_owned(),
                        origin: layout.origin().key().clone(),
                    });
                }
                if has_start_of_input_anchor(layout.regex()) {
                    out.push(CapabilityRequirement {
                        feature: CapabilityFeature::StartOfInputRegexAnchor,
                        symbol: "#Layout".to_owned(),
                        origin: layout.origin().key().clone(),
                    });
                }
            }
            _ => {}
        }
    }
    out
}

/// The [`CapabilityFeature::KTokenRegexOtherPrecedence`] requirements of a
/// definition, one per such token production. A token production's own name
/// is generated, so a requirement names its token sort.
fn k_token_regexes(definition: &DefinitionIr) -> Vec<CapabilityRequirement> {
    let sentences = || {
        definition
            .modules()
            .iter()
            .flat_map(krs_ir_levels::DefinitionModule::sentences)
    };
    let sort_names = sentences()
        .filter_map(|sentence| match sentence {
            DefinitionSentence::SyntaxSort(sort) => {
                Some((sort.symbol().id(), sort.symbol().emitted_name()))
            }
            _ => None,
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    sentences()
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(production)
                if is_k_token_regex_at_other_precedence(
                    production.items(),
                    production.attributes(),
                ) =>
            {
                let sort = match production.result_sort() {
                    DefinitionSortRef::Declared(id) => sort_names.get(id).copied(),
                    DefinitionSortRef::Builtin(sort) => Some(sort.k_name()),
                    _ => None,
                };
                Some(CapabilityRequirement {
                    feature: CapabilityFeature::KTokenRegexOtherPrecedence,
                    symbol: sort
                        .unwrap_or_else(|| production.symbol().emitted_name())
                        .to_owned(),
                    origin: production.origin().key().clone(),
                })
            }
            _ => None,
        })
        .collect()
}

/// Whether a production is a regex token spelled like one of K's own token
/// regexes at another `prec` ([`CapabilityFeature::KTokenRegexOtherPrecedence`]).
fn is_k_token_regex_at_other_precedence<S, I>(
    items: &[krs_ir::GrammarProductionItem<S>],
    attributes: &[krs_ir::ProductionAttribute<S, I>],
) -> bool {
    crate::semantic::token_collisions::regex_token_of(items, attributes).is_some_and(
        |(regex, precedence)| {
            crate::semantic::token_collisions::k_token_at_other_precedence(regex, precedence)
                .is_some()
        },
    )
}

/// The [`CapabilityFeature::PartialEquationRestriction`] requirements of a
/// definition: for each function and each of `concrete` and `symbolic`, every
/// equation the key restricts, where the key names some binders only on one
/// of them or some equation of the function lacks it. A requirement names
/// the function. A simplification states no definition, and is not read.
fn partial_restrictions(
    definition: &DefinitionIr,
    production_names: &std::collections::BTreeMap<krs_ir_levels::SymbolId, String>,
) -> Vec<CapabilityRequirement> {
    type KeyOf = fn(&krs_ir_levels::IrMatchRestriction) -> Option<&krs_ir_levels::IrRestriction>;
    let mut functions = std::collections::BTreeMap::<_, Vec<&RuleSentence>>::new();
    for module in definition.modules() {
        for sentence in module.sentences() {
            if let DefinitionSentence::Rule(rule) = sentence
                && rule.kind() == SentenceKind::Equation
                && let RuleBodyRef::Term(rewrite) = rule.relational_body()
                && let DefinitionTermKind::Application {
                    application: ApplicationRef::Declared(symbol),
                    ..
                } = rewrite.from().kind()
            {
                functions.entry(symbol).or_default().push(rule);
            }
        }
    }
    let mut requirements = Vec::new();
    for (function, equations) in functions {
        for key in [
            krs_ir_levels::IrMatchRestriction::concrete as KeyOf,
            krs_ir_levels::IrMatchRestriction::symbolic as KeyOf,
        ] {
            let restriction = |rule: &RuleSentence| rule.restriction().and_then(key).cloned();
            let restricted = equations
                .iter()
                .filter(|rule| restriction(rule).is_some())
                .collect::<Vec<_>>();
            if restricted.is_empty()
                || equations
                    .iter()
                    .all(|rule| restriction(rule).is_some_and(|key| key.is_bare()))
            {
                continue;
            }
            for rule in restricted {
                requirements.push(CapabilityRequirement {
                    feature: CapabilityFeature::PartialEquationRestriction,
                    symbol: production_names
                        .get(function)
                        .cloned()
                        .unwrap_or_else(|| rule.label().emitted_name().to_owned()),
                    origin: rule.origin().key().clone(),
                });
            }
        }
    }
    requirements
}

/// `warning[krs::capability::ignored-ensures]` for each transition with an
/// `ensures` condition: concrete (LLVM) execution does not assume it
/// (upstream k/llvm-no-existentials, reviewed, not a request).
#[must_use]
pub fn concrete_execution_warnings(definition: &DefinitionIr) -> Vec<Diagnostic> {
    let mut warnings = Vec::new();
    for module in definition.modules() {
        for sentence in module.sentences() {
            let DefinitionSentence::Rule(rule) = sentence else {
                continue;
            };
            let Some(ensures) = rule.ensures() else {
                continue;
            };
            if rule.kind() != SentenceKind::Transition {
                continue;
            }
            let mut diagnostic = Diagnostic::error(
                codes::capability::IGNORED_ENSURES,
                format!(
                    "rule `{}` has an ensures condition; concrete (LLVM) execution ignores it, so build with --backend haskell to assume it",
                    rule.label().emitted_name()
                ),
                ensures
                    .origin()
                    .origin()
                    .exact_authored_range()
                    .map_or(Location::None, Location::Source),
            );
            diagnostic.severity = Severity::Warning;
            warnings.push(diagnostic);
        }
    }
    warnings
}

/// The `stream` cells of a configuration, by emitted name, with their attribute origins.
#[must_use]
pub fn stream_cells<S, C>(cells: &[FixedCell<S, C>]) -> Vec<(String, SourceMapKey)> {
    let mut streams = Vec::new();
    for cell in cells {
        for attribute in cell.attributes() {
            if let CellAttribute::Stream { origin, .. } = attribute {
                streams.push((format!("<{}>", cell.name()), origin.key().clone()));
            }
        }
        if let FixedCellContent::Children { children } = cell.content() {
            streams.extend(stream_cells(children));
        }
    }
    streams
}

/// The refusal text for a route that lacks `feature`, naming the sentences that need it.
#[must_use]
pub fn unavailable_message(
    feature: CapabilityFeature,
    route_reason: &str,
    requirements: &[CapabilityRequirement],
) -> String {
    let symbols = requirements
        .iter()
        .filter(|requirement| requirement.feature == feature)
        .map(CapabilityRequirement::symbol)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "definition contains {} [{symbols}]; {route_reason}",
        feature.description()
    )
}

#[cfg(test)]
mod tests {
    use krs_ir::{BuiltinOperation, BuiltinSort, NodeOrigin};
    use krs_ir_levels::{DefinitionApplicationRef, DefinitionSortRef, DefinitionTerm};

    use super::TermUse;

    fn node(key: &str) -> NodeOrigin {
        krs_ir::testing::origin_in(
            key,
            krs_ir::testing::package("KRS-CAPABILITY-TEST", "capability-test"),
            "src/lib.rs",
            krs_ir::testing::digest(),
            0,
            1,
        )
    }

    fn token(sort: BuiltinSort, value: &str) -> DefinitionTerm {
        DefinitionTerm::token(node(value), DefinitionSortRef::Builtin(sort), value).unwrap()
    }

    fn variable(sort: BuiltinSort) -> DefinitionTerm {
        DefinitionTerm::variable(
            node("variable"),
            DefinitionSortRef::Builtin(sort),
            krs_ir::SemanticId::new("x".to_owned()).unwrap(),
        )
    }

    fn apply(operation: BuiltinOperation, arguments: Vec<DefinitionTerm>) -> DefinitionTerm {
        let sort = operation.result_sort().builtin().unwrap();
        DefinitionTerm::application(
            node("application"),
            DefinitionSortRef::Builtin(sort),
            DefinitionApplicationRef::Builtin(operation),
            arguments,
        )
    }

    fn uses(term: &DefinitionTerm) -> (bool, bool) {
        let mut floats = TermUse::default();
        floats.term(term);
        (floats.ground, floats.beyond_binary64)
    }

    #[test]
    fn ground_float_applications_are_folded_by_the_native_frontend() {
        let float = |value| token(BuiltinSort::Float, value);
        let int = |value| token(BuiltinSort::Int, value);
        let ground = apply(BuiltinOperation::FloatAdd, vec![float("0.1"), float("0.2")]);
        assert_eq!(uses(&ground), (true, false));
        let nested = apply(
            BuiltinOperation::FloatEqual,
            vec![variable(BuiltinSort::Float), ground],
        );
        assert_eq!(uses(&nested), (true, false));
        let open = apply(
            BuiltinOperation::FloatAdd,
            vec![variable(BuiltinSort::Float), float("0.2")],
        );
        assert_eq!(uses(&open), (false, false));
        assert_eq!(
            uses(&apply(
                BuiltinOperation::FloatMaxValue,
                vec![int("53"), int("11")]
            )),
            (true, false)
        );
        // `sqrtFloat` and `=/=Float` are unhooked, so k-rust does not fold them.
        assert_eq!(
            uses(&apply(BuiltinOperation::FloatSqrt, vec![float("2.0")])),
            (false, false)
        );
    }

    #[test]
    fn formats_beyond_binary64_are_java_only() {
        let float = |value| token(BuiltinSort::Float, value);
        let int = |value| token(BuiltinSort::Int, value);
        assert_eq!(uses(&float("1.0p113x15")), (false, true));
        assert_eq!(uses(&float("1.0f")), (false, false));
        assert_eq!(uses(&float("1.0p53x11")), (false, false));
        let round = |precision, exponent| {
            apply(
                BuiltinOperation::FloatRound,
                vec![variable(BuiltinSort::Float), int(precision), int(exponent)],
            )
        };
        assert_eq!(uses(&round("24", "8")), (false, false));
        assert_eq!(uses(&round("113", "15")), (false, true));
        let from_int = apply(
            BuiltinOperation::FloatFromInt,
            vec![variable(BuiltinSort::Int), int("11"), int("53")],
        );
        assert_eq!(uses(&from_int), (false, true));
    }

    #[test]
    fn io_operations_need_console_io() {
        let write = DefinitionTerm::application(
            node("application"),
            DefinitionSortRef::Builtin(BuiltinSort::KSequence),
            DefinitionApplicationRef::Builtin(BuiltinOperation::IoWrite),
            vec![
                token(BuiltinSort::Int, "2"),
                token(BuiltinSort::String, "\"warn\""),
            ],
        );
        let mut console = TermUse::default();
        console.term(&write);
        assert!(console.console);
        assert!(console.console_write);
        let mut pure = TermUse::default();
        pure.term(&variable(BuiltinSort::Int));
        assert!(!pure.console);
        assert!(!pure.console_write);
    }

    #[test]
    fn a_k_token_regex_at_another_precedence_needs_its_own_capability() {
        use krs_ir_levels::{DefinitionProductionAttribute, ProductionItem};

        let regex = |text: &str| {
            vec![ProductionItem::regex_terminal(node("regex"), None, text, None).unwrap()]
        };
        let token = |lexical_precedence| {
            vec![DefinitionProductionAttribute::Token {
                origin: node("token"),
                lexical_precedence,
            }]
        };
        let needs = |items: &[ProductionItem], attributes: &[DefinitionProductionAttribute]| {
            super::is_k_token_regex_at_other_precedence(items, attributes)
        };
        // `#LowerId`'s regex at the default `prec`, and at K's own `prec(2)`.
        assert!(needs(&regex(r"[a-z][a-zA-Z0-9]*"), &token(None)));
        assert!(!needs(&regex(r"[a-z][a-zA-Z0-9]*"), &token(Some(2))));
        // Another regex, and the same regex on a production that is no token.
        assert!(!needs(&regex(r"[a-z][a-z0-9_]*"), &token(None)));
        assert!(!needs(&regex(r"[a-z][a-zA-Z0-9]*"), &[]));
        // A guarded regex is not K's own regex.
        let guarded = vec![
            ProductionItem::regex_terminal(
                node("regex"),
                Some("[a-z]".to_owned()),
                r"[a-z][a-zA-Z0-9]*",
                None,
            )
            .unwrap(),
        ];
        assert!(!needs(&guarded, &token(None)));
    }

    #[test]
    fn only_write_and_putc_are_direct_console_writes() {
        let apply_io = |operation, arguments| {
            DefinitionTerm::application(
                node("application"),
                DefinitionSortRef::Builtin(BuiltinSort::KSequence),
                DefinitionApplicationRef::Builtin(operation),
                arguments,
            )
        };
        let putc = apply_io(
            BuiltinOperation::IoPutc,
            vec![token(BuiltinSort::Int, "1"), token(BuiltinSort::Int, "65")],
        );
        let mut console = TermUse::default();
        console.term(&putc);
        assert!(console.console && console.console_write);
        // `#log` writes to the backend's log, which every route has.
        let log = apply_io(
            BuiltinOperation::IoLog,
            vec![token(BuiltinSort::String, "\"note\"")],
        );
        let mut logged = TermUse::default();
        logged.term(&log);
        assert!(logged.console && !logged.console_write);
    }

    #[test]
    fn unicode_regex_properties_are_detected_on_tokens_lexicals_and_layouts() {
        use krs_ir::{
            ConfigurationRoot, FixedCell, FixedConfiguration, FixedInitializerCell, LayoutSentence,
            LexicalSentence, ModuleId,
        };
        use krs_ir_levels::{
            DefinitionIr, DefinitionModule, DefinitionProductionAttribute, DefinitionSentence,
            ProductionItem, ProductionSentence, SymbolId, SymbolIdentity, SymbolKind,
            SyntaxSortSentence,
        };

        let sym = |id: &str, name: &str, kind: SymbolKind| {
            SymbolIdentity::new(SymbolId::new(id).unwrap(), name, kind).unwrap()
        };
        let sort_sym = sym("cap-unicode:UnicodeId", "UnicodeId", SymbolKind::Sort);
        let plain_sort_sym = sym("cap-unicode:PlainId", "PlainId", SymbolKind::Sort);
        let unicode_prod_sym = sym(
            "cap-unicode:unicode_token",
            "unicode_token",
            SymbolKind::Production,
        );
        let guarded_prod_sym = sym(
            "cap-unicode:guarded_token",
            "guarded_token",
            SymbolKind::Production,
        );
        let plain_prod_sym = sym(
            "cap-unicode:plain_token",
            "plain_token",
            SymbolKind::Production,
        );

        let configuration = FixedConfiguration::new(
            node("config"),
            krs_ir::SemanticId::new("config".to_owned()).unwrap(),
            ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    node("cell-k"),
                    SymbolId::new("cap-unicode:cell-k").unwrap(),
                    "k",
                    Vec::new(),
                    DefinitionSortRef::Builtin(BuiltinSort::Int),
                )
                .unwrap(),
            ],
            node("init"),
            krs_ir::SemanticId::new("init".to_owned()).unwrap(),
            Vec::new(),
            vec![FixedInitializerCell::term(
                node("init-k"),
                SymbolId::new("cap-unicode:cell-k").unwrap(),
                token(BuiltinSort::Int, "0"),
            )],
        )
        .unwrap();

        let sentences = vec![
            DefinitionSentence::Configuration(configuration),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(node("sort-unicode"), sort_sym.clone()).unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(node("sort-plain"), plain_sort_sym.clone()).unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-unicode"),
                    unicode_prod_sym,
                    DefinitionSortRef::Declared(sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(
                            node("regex-unicode"),
                            None,
                            r"[\p{XID_Start}_]\p{XID_Continue}*",
                            None,
                        )
                        .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-unicode"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-guarded"),
                    guarded_prod_sym,
                    DefinitionSortRef::Declared(plain_sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(
                            node("regex-guarded"),
                            Some(r"\P{White_Space}".to_owned()),
                            r"[a-z]+",
                            None,
                        )
                        .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-guarded"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-plain"),
                    plain_prod_sym,
                    DefinitionSortRef::Declared(plain_sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(node("regex-plain"), None, r"[a-z]+", None)
                            .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-plain"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Lexical(
                LexicalSentence::new(node("lex-unicode"), "IdentStart", r"\p{XID_Start}").unwrap(),
            ),
            DefinitionSentence::Lexical(
                LexicalSentence::new(node("lex-plain"), "AsciiDigit", r"[0-9]").unwrap(),
            ),
            DefinitionSentence::Layout(
                LayoutSentence::new(node("layout-unicode"), r"\p{White_Space}+").unwrap(),
            ),
        ];

        let main_module = ModuleId::new("MAIN").unwrap();
        let module = DefinitionModule::new(
            node("mod-main"),
            main_module.clone(),
            Vec::new(),
            Vec::new(),
            sentences,
        );
        let definition = DefinitionIr::new(main_module, vec![module]).unwrap();

        let reqs: Vec<_> = super::capability_requirements(&definition)
            .into_iter()
            .filter(|req| req.feature() == super::CapabilityFeature::UnicodeRegexProperty)
            .map(|req| req.symbol().to_owned())
            .collect();
        assert_eq!(reqs, vec!["#Layout", "IdentStart", "PlainId", "UnicodeId"]);
    }

    #[test]
    fn start_of_input_regex_anchor_requirements_cover_tokens_and_layout() {
        use krs_ir::{
            ConfigurationRoot, FixedCell, FixedConfiguration, FixedInitializerCell, LayoutSentence,
            ModuleId,
        };
        use krs_ir_levels::{
            DefinitionIr, DefinitionModule, DefinitionProductionAttribute, DefinitionSentence,
            ProductionItem, ProductionSentence, SymbolId, SymbolIdentity, SymbolKind,
            SyntaxSortSentence,
        };

        let sym = |id: &str, name: &str, kind: SymbolKind| {
            SymbolIdentity::new(SymbolId::new(id).unwrap(), name, kind).unwrap()
        };
        let shebang_sort_sym = sym("cap-soi:Shebang", "Shebang", SymbolKind::Sort);
        let combined_sort_sym = sym("cap-soi:BomIdent", "BomIdent", SymbolKind::Sort);
        let line_sort_sym = sym("cap-soi:LineStart", "LineStart", SymbolKind::Sort);
        let shebang_prod_sym = sym("cap-soi:shebang_tok", "shebang_tok", SymbolKind::Production);
        let combined_prod_sym = sym(
            "cap-soi:combined_tok",
            "combined_tok",
            SymbolKind::Production,
        );
        let line_prod_sym = sym("cap-soi:line_tok", "line_tok", SymbolKind::Production);

        let configuration = FixedConfiguration::new(
            node("config"),
            krs_ir::SemanticId::new("config".to_owned()).unwrap(),
            ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    node("cell-k"),
                    SymbolId::new("cap-soi:cell-k").unwrap(),
                    "k",
                    Vec::new(),
                    DefinitionSortRef::Builtin(BuiltinSort::Int),
                )
                .unwrap(),
            ],
            node("init"),
            krs_ir::SemanticId::new("init".to_owned()).unwrap(),
            Vec::new(),
            vec![FixedInitializerCell::term(
                node("init-k"),
                SymbolId::new("cap-soi:cell-k").unwrap(),
                token(BuiltinSort::Int, "0"),
            )],
        )
        .unwrap();

        let sentences = vec![
            DefinitionSentence::Configuration(configuration),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(node("sort-shebang"), shebang_sort_sym.clone()).unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(node("sort-combined"), combined_sort_sym.clone()).unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(node("sort-line"), line_sort_sym.clone()).unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-shebang"),
                    shebang_prod_sym,
                    DefinitionSortRef::Declared(shebang_sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(
                            node("regex-shebang"),
                            None,
                            r"\A#![^\n]*\n",
                            None,
                        )
                        .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-shebang"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-combined"),
                    combined_prod_sym,
                    DefinitionSortRef::Declared(combined_sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(
                            node("regex-combined"),
                            None,
                            r"\A\p{XID_Start}+",
                            None,
                        )
                        .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-combined"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("prod-line"),
                    line_prod_sym,
                    DefinitionSortRef::Declared(line_sort_sym.id().clone()),
                    vec![
                        ProductionItem::regex_terminal(node("regex-line"), None, r"^[a-z]+$", None)
                            .unwrap(),
                    ],
                    vec![DefinitionProductionAttribute::Token {
                        origin: node("tok-line"),
                        lexical_precedence: None,
                    }],
                )
                .unwrap(),
            ),
            DefinitionSentence::Layout(
                LayoutSentence::new(node("layout-bom"), "\\A\u{FEFF}").unwrap(),
            ),
        ];

        let main_module = ModuleId::new("MAIN").unwrap();
        let module = DefinitionModule::new(
            node("mod-main"),
            main_module.clone(),
            Vec::new(),
            Vec::new(),
            sentences,
        );
        let definition = DefinitionIr::new(main_module, vec![module]).unwrap();

        let all = super::capability_requirements(&definition);
        let soi_reqs: Vec<_> = all
            .iter()
            .filter(|req| req.feature() == super::CapabilityFeature::StartOfInputRegexAnchor)
            .map(|req| req.symbol().to_owned())
            .collect();
        assert_eq!(soi_reqs, vec!["#Layout", "BomIdent", "Shebang"]);

        let unicode_reqs: Vec<_> = all
            .iter()
            .filter(|req| req.feature() == super::CapabilityFeature::UnicodeRegexProperty)
            .map(|req| req.symbol().to_owned())
            .collect();
        assert_eq!(unicode_reqs, vec!["BomIdent"]);
    }
}
