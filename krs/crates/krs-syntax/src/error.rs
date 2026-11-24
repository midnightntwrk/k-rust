use std::error::Error;
use std::fmt;

use krs_diagnostic::{Code, Diagnostic, Location, ToDiagnostic, codes};
use proc_macro2::Span;

use crate::SourceRange;

/// Machine-readable category for a rejected syntax shape.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SyntaxErrorKind {
    /// An authored binder contained the generated-identity marker.
    ReservedBinder,
    /// Rust token parsing failed before KRS shape validation could finish.
    RustSyntax(String),
    /// An attribute which takes no arguments received a payload.
    UnexpectedAttributePayload {
        /// Attribute whose payload must be empty.
        attribute: &'static str,
    },
    /// A keyed attribute argument is not part of the attribute grammar.
    UnknownArgument {
        /// Rejected argument name.
        name: String,
    },
    /// A keyed attribute argument occurred more than once.
    DuplicateArgument {
        /// Repeated argument name.
        name: &'static str,
    },
    /// A `#[k::function]` that is program syntax omitted its `syntax`.
    MissingFunctionSyntax,
    /// A `#[k::function]` on a `fn` was outside the shorthand's shape.
    InvalidFunctionShorthand {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// A `#[k::constant]` item was outside the constant's shape.
    InvalidConstant {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// A `k::equations!` table was malformed.
    InvalidEquationTable {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// Two rows of one `k::equations!` table state the same equation.
    DuplicateEquationRow {
        /// Complete stable explanation, naming both rows.
        reason: String,
    },
    /// A catch-all row of a `k::equations!` table shares a priority with
    /// another row.
    CatchAllEquationRow {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// A `k::bits!` template was malformed.
    InvalidBitTemplate {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// A `k::bits!` template was outside a pattern that takes one.
    BitTemplatePosition {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// A `k::bits!` field letter collided with another name of its sentence.
    BitFieldCollision {
        /// Complete stable explanation, naming the fix.
        reason: String,
    },
    /// Templates of different widths matched one argument of a table.
    BitTemplateWidthMismatch {
        /// Complete stable explanation, naming both rows.
        reason: String,
    },
    /// A required keyed attribute argument was absent.
    MissingArgument {
        /// Missing argument name.
        name: &'static str,
    },
    /// A keyed argument had the wrong Rust AST shape.
    InvalidArgumentValue {
        /// Argument whose value was invalid.
        name: &'static str,
        /// Expected source shape.
        expected: &'static str,
    },
    /// A Rust path uses generics or another form outside the plain-path subset.
    UnsupportedPath,
    /// A `sort` trait was not a non-generic, safe, empty marker trait.
    UnsupportedSortDeclaration {
        /// Specific marker-trait restriction.
        reason: &'static str,
    },
    /// A constructor item was not a nongeneric unit or named-field struct.
    UnsupportedConstructorDeclaration {
        /// Specific constructor-shape restriction.
        reason: &'static str,
    },
    /// A closed enum constructor family was outside the supported Rust enum shape.
    UnsupportedEnumConstructorDeclaration {
        /// Specific closed-enum restriction.
        reason: &'static str,
    },
    /// A token newtype was outside the closed token declaration shape.
    UnsupportedTokenDeclaration {
        /// Specific token-newtype restriction.
        reason: &'static str,
    },
    /// A subsort implementation was outside the explicit subsort impl shape.
    UnsupportedSubsortDeclaration {
        /// Specific impl restriction.
        reason: &'static str,
    },
    /// A checked syntax or bracket template was malformed.
    InvalidSyntaxTemplate {
        /// Specific template restriction.
        reason: &'static str,
    },
    /// A checked syntax template named an unknown constructor field.
    UnknownTemplateField {
        /// Unknown placeholder spelling.
        name: String,
    },
    /// A checked syntax template omitted or repeated a constructor field.
    InvalidTemplateFieldOccurrence {
        /// Responsible field spelling.
        name: String,
        /// Required occurrence count.
        expected: u32,
        /// Actual occurrence count.
        actual: u32,
    },
    /// Token regular-expression text was malformed.
    InvalidTokenRegex {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// Structured unparse format text was malformed for its production.
    InvalidFormat {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// Production colour metadata was malformed or does not match the printed terminals.
    InvalidColor {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// Strictness metadata was empty, repeated a field, or named an unknown field.
    InvalidStrictness {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// A precedence or associativity macro payload was malformed.
    InvalidGrammarMacro {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// An enum-level readable-family precedence chain was invalid.
    InvalidEnumPrecedence {
        /// Specific exhaustive-chain failure.
        reason: String,
    },
    /// A configuration item was not a fixed cell-tree shape.
    UnsupportedConfigurationDeclaration {
        /// Specific declaration restriction.
        reason: &'static str,
    },
    /// A configuration field was outside the fixed cell shape.
    UnsupportedConfigurationField {
        /// Specific field restriction.
        reason: &'static str,
    },
    /// An initializer function used an unsupported signature feature.
    UnsupportedInitializerSignature {
        /// Specific signature restriction.
        reason: &'static str,
    },
    /// A configuration-variable parameter was outside the fixed-state subset.
    UnsupportedConfigurationVariable {
        /// Specific parameter restriction.
        reason: &'static str,
    },
    /// More than one initializer parameter claimed the main configuration input.
    AmbiguousMainConfigurationVariable,
    /// An initializer body was outside the closed declarative grammar.
    UnsupportedInitializerBody {
        /// Specific body restriction.
        reason: &'static str,
    },
    /// The one required initializer field was absent.
    MissingConfigurationField {
        /// Required Rust field name.
        name: &'static str,
    },
    /// An initializer field occurred more than once.
    DuplicateConfigurationField {
        /// Repeated Rust field name.
        name: &'static str,
    },
    /// A `#[k::cell(...)]` payload was malformed.
    InvalidCellAttribute {
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// A compiler-owned configuration/state macro payload was malformed.
    InvalidStateMacro {
        /// Reserved macro whose payload was rejected.
        macro_name: &'static str,
        /// Stable reason for rejection.
        reason: &'static str,
    },
    /// Source trivia could not be classified against the token byte ranges.
    InvalidTrivia {
        /// Stable reason for the coverage or lexical failure.
        reason: &'static str,
    },
    /// A non-documentation block comment occurred in a line-comment-only DSL body.
    UnsupportedDslBlockComment {
        /// DSL macro whose source body contained the comment.
        macro_name: &'static str,
    },
    /// A rule function used a signature feature outside the one-clause rule ABI.
    UnsupportedRuleSignature {
        /// Specific signature restriction.
        reason: &'static str,
    },
    /// A rule fn's typed binder list broke the binder-list contract (KF-009, X5).
    InvalidBinderList {
        /// Specific binder or list restriction.
        reason: String,
    },
    /// A rule subject was not a supported named-constructor pattern.
    UnsupportedRulePattern {
        /// Specific pattern restriction.
        reason: &'static str,
    },
    /// A symbolic constructor field or rule type was not a supported `Term` sort.
    InvalidTermType,
    /// A rule narrowing, or a rule binder's, equation's, or constant's sort,
    /// gave one of K's collection sorts (`List`, `Map`, `Set`) element types,
    /// which only a cell, a constructor field, or a function signature
    /// declares.
    ParametricCollectionSort {
        /// The collection sort: `List`, `Map`, or `Set`.
        collection: &'static str,
        /// The authored path without its generic arguments.
        bare: String,
        /// Whether the path is a `where` narrowing rather than a term sort.
        narrowing: bool,
    },
    /// An element type of a typed collection in a constructor field or a
    /// function signature was neither a sort nor a collection type.
    InvalidCollectionArgument,
    /// A rule body was not exactly one unterminated term expression.
    UnsupportedRuleBody {
        /// Specific body restriction.
        reason: &'static str,
    },
    /// A macro in a rule subject or result was not the reserved `term!` form.
    UnexpectedMacro {
        /// Macro path as written.
        path: String,
    },
    /// A Rust expression is outside the closed named-term grammar.
    UnsupportedTermExpression {
        /// Specific expression restriction.
        reason: std::borrow::Cow<'static, str>,
    },
    /// A `name @ pattern` (K's `#as`) is malformed or outside a left-hand
    /// side (KF-029).
    InvalidPatternAs {
        /// Specific restriction, naming the alias where known.
        reason: String,
    },
    /// A record update `Ctor { f: e, ..t }` is malformed or outside a term
    /// (F5).
    InvalidRecordUpdate {
        /// Specific restriction.
        reason: String,
    },
    /// An `A | B` or-pattern (K's `#Or`) is malformed or outside a
    /// left-hand side (KF-030).
    InvalidPatternOr {
        /// Specific restriction.
        reason: String,
    },
    /// A `k::matches!` (K's `:=K`) is malformed, guarded, spelled as std's
    /// bare `matches!`, or in a left-hand side (KF-031).
    InvalidMatches {
        /// Specific restriction.
        reason: String,
    },
    /// A term block (`let pattern = term;`* then one result term, K's
    /// `#let`) is malformed or occurs in a pattern (KF-032).
    InvalidLet {
        /// Specific restriction.
        reason: String,
    },
    /// An `ml::exists` closure is not `|x: Sort| predicate`, or a closure
    /// occurs anywhere else (KF-039).
    InvalidMlExists {
        /// Specific restriction.
        reason: String,
    },
    /// An equation's function context (`k::cells! { .., .. }: Machine`,
    /// K's `[[ .. ]]`) is malformed or placed on another sentence (KF-025).
    InvalidFunctionContext {
        /// Specific restriction.
        reason: String,
    },
    /// A production struct's generic parameter is not a K sort parameter
    /// `S: ?Sized` used by a field (KF-027).
    InvalidSortParameter {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A term head's turbofish is not a list of sort markers (KF-027).
    InvalidTurbofish {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A domain method call (`recv.op::<D>(..)`) names no domain, an unknown
    /// domain, or an operation its domain does not define, or a notation
    /// form (`&&`, `||`, a method call) occurs in a pattern.
    InvalidExpressionNotation {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A `k::rewrite!` (K's local `=>`) is malformed or misplaced, or a
    /// single-body rule has none (KF-011).
    InvalidLocalRewrite {
        /// Specific restriction.
        reason: String,
    },
    /// A `#[k::sort]` marker trait has no `alias`, or its name is not the
    /// alias followed by `Sort` (B2).
    UnaliasedSort {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A `#[k::subsort]` impl does not name its supersort's alias (B2).
    UnaliasedSubsort {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A token-bearing semantic node unexpectedly emitted no token leaves.
    MissingTokenEndpoint,
    /// A single invocation contained more same-role nodes than `u32` can key.
    TooManyProvenanceOccurrences {
        /// Stable parser-owned role spelling.
        role: &'static str,
    },
    /// A descriptor's keying recorded one provenance key twice: two pieces,
    /// or two nodes of one piece, hold the same key.
    RepeatedProvenanceKey {
        /// Stable parser-owned role spelling.
        role: &'static str,
        /// The repeated ordinal.
        ordinal: u32,
    },
    /// A sentence attribute combined keys that K does not accept together.
    InvalidRuleKey {
        /// Complete stable explanation, naming the fix.
        reason: &'static str,
    },
    /// A `priority = N` of a rule, equation or simplification is larger than 2^32-1, the largest
    /// priority KRS's IR carries: a limit of KRS, not a property of K's text.
    PriorityBeyondIr,
    /// A retired attribute was used.
    RetiredAttribute {
        /// Retired attribute as written, such as `#[k::priority(..)]`.
        attribute: &'static str,
        /// Replacement spelling on the sentence it is written on, with the authored values
        /// filled in; `None` where the sentence has no replacement (an order on a sentence that
        /// is chosen against no other).
        replacement: Option<String>,
    },
    /// A `#[k::token]` attribute, a stack of them, or a `k::lexeme!` term was malformed.
    InvalidTokenAttribute {
        /// Complete stable explanation, naming the fix.
        reason: &'static str,
    },
    /// A `k::lexical!` or `k::layout!` block was malformed.
    InvalidLexicalMacro {
        /// Complete stable explanation, naming the fix.
        reason: &'static str,
    },
    /// A `#[k::syntax_list]` attribute or enum was malformed (KF-020).
    InvalidSyntaxList {
        /// Complete stable explanation, naming the fix.
        reason: &'static str,
    },
    /// Bracket list notation (`[a, ..rest]`, F6) was malformed.
    InvalidListNotation {
        /// Specific restriction, naming the fix.
        reason: String,
    },
    /// A `k::patterns!` clause is malformed: its attributes, its parts or its binders (FB-49).
    InvalidPattern {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A single-body rule whose subject marks no change: the rule changes no cell, as the rule
    /// whose result restates its subject does (the compiler's `rule-changes-no-cell`).
    RuleChangesNoCell {
        /// Complete explanation ([`crate::rule_changes_no_cell_reason`]).
        reason: String,
    },
    /// A pattern holds a helper that would define a function, a `let` block or `k::matches!`
    /// (FB-49 item 7).
    PatternHelper {
        /// Complete explanation.
        reason: String,
    },
    /// A `#[k::cons_list]` constructors enum was malformed (F6).
    InvalidConsList {
        /// Specific restriction, naming the constructor that breaks it.
        reason: String,
    },
    /// A `k::raw_k!` text is not exactly one rule, claim, or context sentence.
    RawKShape {
        /// Complete explanation.
        reason: String,
    },
    /// A `#[k::fresh]` binder occurs where the step has not created it yet
    /// (the pattern or `requires`), shadows another binding, or is unused.
    FreshBinderPosition {
        /// Specific placement restriction.
        reason: &'static str,
    },
    /// A `#[k::fresh]` helper on a sentence that is no transition step: a
    /// claim, a context. Its code is the expand route's `fresh-placement`, not
    /// a syntax code: the class is the mistake, so the same mistake has the
    /// same code whether the macro or the shared parser finds it.
    MisplacedFresh {
        /// What the sentence is, and why it draws no value.
        reason: &'static str,
    },
    /// A `#[k::ensures]` or `#[k::exists]` helper on a sentence that reaches
    /// no result state: a context. Its code is the expand route's
    /// `existential-placement`, for the reason [`Self::MisplacedFresh`] gives.
    MisplacedExistential {
        /// What the sentence is, and why it has no result state.
        reason: &'static str,
    },
    /// A result's rest `..name` whose name nothing in the sentence binds. Its code is the expand
    /// route's `unbound-name`, the class of every name bound nowhere wherever it is written: the
    /// macro raises it for a computation's or a map's rest, and the parser for a collection's
    /// instance rest, whose instance list is judged against its cell's kind first.
    UnboundRemainder {
        /// The name.
        name: String,
    },
    /// An instance record's child written as a `?` cell's presence or absence, `Some(..)` or
    /// `None`: an instance record does not name a `?` or `*` child yet, a stated limitation
    /// ([`crate::INSTANCE_CHILD_MULTIPLICITY`]) whose code is the compiler's for the same child.
    InstanceChildMultiplicity {
        /// The refusal's reason, naming the child.
        reason: String,
    },
    /// A computation child of a group written inside an instance record, written as its items
    /// with a remainder (`jh: Hh { hk: [x, rest @ ..], .. }`): the instance record's group child
    /// is the group's term, which holds no binder of a computation's remainder yet, a stated limitation whose code
    /// is the compiler's for the same limit at a present `?` group.
    InstanceGroupComputation {
        /// The refusal's reason, naming the group child and its computation child.
        reason: String,
    },
    /// Two sibling fields of a cell declaration give one K cell name: the author's collision,
    /// with the code the configuration's lowering gives two cells of one name anywhere.
    DuplicateCellName {
        /// The refusal's reason, naming both fields and the cell.
        reason: String,
    },
    /// A function's `smtlib` or `smt_hook` metadata was malformed (KF-044).
    InvalidSmtMetadata {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A function's `underspecified` key was malformed or misplaced.
    InvalidUnderspecified {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A function's `assumed` key was malformed or misplaced.
    InvalidAssumed {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A `#[k::end(..)]` was malformed or written where no end is declared.
    InvalidEnd {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// An item's `skipped_operand` key was malformed.
    InvalidSkippedOperand {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A `concrete`, `symbolic`, or `smt_lemma` key was malformed (KF-043).
    InvalidMatchRestriction {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// An `unbound_variables = [..]` key of a desugar clause was malformed or
    /// misplaced (KF-046).
    InvalidUnboundVariables {
        /// Complete explanation, naming the fix.
        reason: String,
    },
    /// A `#[k::spec_module]` attribute or its module was malformed (KF-041).
    InvalidSpecModule {
        /// Complete explanation, naming the fix.
        reason: String,
    },
}

impl SyntaxErrorKind {
    /// Returns the registered code for this syntax category.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "One arm per syntax category, each naming its registered code."
    )]
    pub const fn code(&self) -> Code {
        match self {
            Self::ReservedBinder => codes::syntax::RESERVED_BINDER,
            Self::RustSyntax(_) => codes::syntax::RUST_SYNTAX,
            Self::UnexpectedAttributePayload { .. } => codes::syntax::UNEXPECTED_ATTRIBUTE_PAYLOAD,
            Self::UnknownArgument { .. } => codes::syntax::UNKNOWN_ARGUMENT,
            Self::DuplicateArgument { .. } => codes::syntax::DUPLICATE_ARGUMENT,
            Self::MissingArgument { .. } => codes::syntax::MISSING_ARGUMENT,
            Self::MissingFunctionSyntax => codes::syntax::MISSING_FUNCTION_SYNTAX,
            Self::InvalidFunctionShorthand { .. } => codes::syntax::INVALID_FUNCTION_SHORTHAND,
            Self::InvalidConstant { .. } => codes::syntax::INVALID_CONSTANT,
            Self::InvalidEquationTable { .. } => codes::syntax::INVALID_EQUATION_TABLE,
            Self::DuplicateEquationRow { .. } => codes::syntax::DUPLICATE_EQUATION_ROW,
            Self::CatchAllEquationRow { .. } => codes::syntax::CATCH_ALL_EQUATION_ROW,
            Self::InvalidBitTemplate { .. } => codes::syntax::INVALID_BIT_TEMPLATE,
            Self::BitTemplatePosition { .. } => codes::syntax::BIT_TEMPLATE_POSITION,
            Self::BitFieldCollision { .. } => codes::syntax::BIT_FIELD_COLLISION,
            Self::BitTemplateWidthMismatch { .. } => codes::syntax::BIT_TEMPLATE_WIDTH_MISMATCH,
            Self::InvalidArgumentValue { .. } => codes::syntax::INVALID_ARGUMENT_VALUE,
            Self::UnsupportedPath => codes::syntax::UNSUPPORTED_PATH,
            Self::UnsupportedSortDeclaration { .. } | Self::UnaliasedSort { .. } => {
                codes::syntax::UNSUPPORTED_SORT_DECLARATION
            }
            Self::UnsupportedConstructorDeclaration { .. } => {
                codes::syntax::UNSUPPORTED_CONSTRUCTOR_DECLARATION
            }
            Self::UnsupportedEnumConstructorDeclaration { .. } => {
                codes::syntax::UNSUPPORTED_ENUM_CONSTRUCTOR_DECLARATION
            }
            Self::UnsupportedTokenDeclaration { .. } => {
                codes::syntax::UNSUPPORTED_TOKEN_DECLARATION
            }
            Self::UnsupportedSubsortDeclaration { .. } | Self::UnaliasedSubsort { .. } => {
                codes::syntax::UNSUPPORTED_SUBSORT_DECLARATION
            }
            Self::InvalidSyntaxTemplate { .. } => codes::syntax::INVALID_SYNTAX_TEMPLATE,
            Self::UnknownTemplateField { .. } => codes::syntax::UNKNOWN_TEMPLATE_FIELD,
            Self::InvalidTemplateFieldOccurrence { .. } => {
                codes::syntax::INVALID_TEMPLATE_FIELD_OCCURRENCE
            }
            Self::InvalidTokenRegex { .. } => codes::syntax::INVALID_TOKEN_REGEX,
            Self::InvalidFormat { .. } => codes::syntax::INVALID_FORMAT,
            Self::InvalidColor { .. } => codes::syntax::INVALID_COLOR,
            Self::InvalidStrictness { .. } => codes::syntax::INVALID_STRICTNESS,
            Self::InvalidGrammarMacro { .. } => codes::syntax::INVALID_GRAMMAR_MACRO,
            Self::InvalidEnumPrecedence { .. } => codes::syntax::INVALID_ENUM_PRECEDENCE,
            Self::UnsupportedConfigurationDeclaration { .. } => {
                codes::syntax::UNSUPPORTED_CONFIGURATION_DECLARATION
            }
            Self::UnsupportedConfigurationField { .. } => {
                codes::syntax::UNSUPPORTED_CONFIGURATION_FIELD
            }
            Self::UnsupportedInitializerSignature { .. } => {
                codes::syntax::UNSUPPORTED_INITIALIZER_SIGNATURE
            }
            Self::UnsupportedConfigurationVariable { .. } => {
                codes::syntax::UNSUPPORTED_CONFIGURATION_VARIABLE
            }
            Self::AmbiguousMainConfigurationVariable => {
                codes::syntax::AMBIGUOUS_MAIN_CONFIGURATION_VARIABLE
            }
            Self::UnsupportedInitializerBody { .. } => codes::syntax::UNSUPPORTED_INITIALIZER_BODY,
            Self::MissingConfigurationField { .. } => codes::syntax::MISSING_CONFIGURATION_FIELD,
            Self::DuplicateConfigurationField { .. } => {
                codes::syntax::DUPLICATE_CONFIGURATION_FIELD
            }
            Self::InvalidCellAttribute { .. } => codes::syntax::INVALID_CELL_ATTRIBUTE,
            Self::InvalidStateMacro { .. } => codes::syntax::INVALID_STATE_MACRO,
            Self::InvalidTrivia { .. } => codes::syntax::INVALID_TRIVIA,
            Self::UnsupportedDslBlockComment { .. } => codes::syntax::UNSUPPORTED_DSL_BLOCK_COMMENT,
            Self::UnsupportedRuleSignature { .. } | Self::InvalidBinderList { .. } => {
                codes::syntax::UNSUPPORTED_RULE_SIGNATURE
            }
            Self::UnsupportedRulePattern { .. } => codes::syntax::UNSUPPORTED_RULE_PATTERN,
            Self::InvalidTermType => codes::syntax::INVALID_TERM_TYPE,
            Self::ParametricCollectionSort { .. } => codes::syntax::PARAMETRIC_COLLECTION_SORT,
            Self::InvalidCollectionArgument => codes::syntax::INVALID_COLLECTION_ARGUMENT,
            Self::UnsupportedRuleBody { .. } => codes::syntax::UNSUPPORTED_RULE_BODY,
            Self::UnexpectedMacro { .. } => codes::syntax::UNEXPECTED_MACRO,
            Self::UnsupportedTermExpression { .. } => codes::syntax::UNSUPPORTED_TERM_EXPRESSION,
            Self::InvalidPatternAs { .. } => codes::syntax::INVALID_PATTERN_AS,
            Self::InvalidRecordUpdate { .. } => codes::syntax::INVALID_RECORD_UPDATE,
            Self::InvalidPatternOr { .. } => codes::syntax::INVALID_PATTERN_OR,
            Self::InvalidMatches { .. } => codes::syntax::INVALID_MATCHES,
            Self::InvalidLet { .. } => codes::syntax::INVALID_LET,
            Self::InvalidMlExists { .. } => codes::syntax::INVALID_ML_EXISTS,
            Self::InvalidFunctionContext { .. } => codes::syntax::INVALID_FUNCTION_CONTEXT,
            Self::InvalidSortParameter { .. } => codes::syntax::INVALID_SORT_PARAMETER,
            Self::InvalidTurbofish { .. } => codes::syntax::INVALID_TURBOFISH,
            Self::InvalidExpressionNotation { .. } => codes::syntax::INVALID_EXPRESSION_NOTATION,
            Self::InvalidLocalRewrite { .. } => codes::syntax::INVALID_LOCAL_REWRITE,
            Self::MissingTokenEndpoint => codes::syntax::MISSING_TOKEN_ENDPOINT,
            Self::TooManyProvenanceOccurrences { .. } => {
                codes::syntax::TOO_MANY_PROVENANCE_OCCURRENCES
            }
            Self::RepeatedProvenanceKey { .. } => codes::syntax::REPEATED_PROVENANCE_KEY,
            Self::InvalidRuleKey { .. } => codes::syntax::INVALID_RULE_KEY,
            Self::PriorityBeyondIr => codes::syntax::PRIORITY_CAPACITY,
            Self::RetiredAttribute { .. } => codes::syntax::RETIRED_ATTRIBUTE,
            Self::InvalidTokenAttribute { .. } => codes::syntax::INVALID_TOKEN_ATTRIBUTE,
            Self::InvalidLexicalMacro { .. } => codes::syntax::INVALID_LEXICAL_MACRO,
            Self::InvalidSyntaxList { .. } => codes::syntax::INVALID_SYNTAX_LIST_ATTRIBUTE,
            Self::InvalidListNotation { .. } => codes::syntax::INVALID_LIST_NOTATION,
            Self::InvalidConsList { .. } => codes::syntax::INVALID_CONS_LIST_ATTRIBUTE,
            Self::InvalidPattern { .. } => codes::syntax::INVALID_PATTERN,
            Self::PatternHelper { .. } => codes::analysis::PATTERN_HELPER,
            Self::RuleChangesNoCell { .. } => codes::analysis::RULE_CHANGES_NO_CELL,
            Self::RawKShape { .. } => codes::syntax::RAW_K_SHAPE,
            Self::FreshBinderPosition { .. } => codes::analysis::FRESH_BINDER_POSITION,
            Self::MisplacedFresh { .. } => codes::expand::FRESH_PLACEMENT,
            Self::MisplacedExistential { .. } => codes::expand::EXISTENTIAL_PLACEMENT,
            Self::UnboundRemainder { .. } => codes::expand::UNBOUND_NAME,
            Self::InstanceChildMultiplicity { .. } | Self::InstanceGroupComputation { .. } => {
                codes::analysis::COLLECTION_ENTRY
            }
            Self::DuplicateCellName { .. } => codes::analysis::DUPLICATE_CELL_NAME,
            Self::InvalidSmtMetadata { .. } => codes::syntax::INVALID_SMT_METADATA,
            Self::InvalidUnderspecified { .. } => codes::syntax::INVALID_UNDERSPECIFIED,
            Self::InvalidSkippedOperand { .. } => codes::syntax::INVALID_SKIPPED_OPERAND,
            Self::InvalidAssumed { .. } => codes::syntax::INVALID_ASSUMED,
            Self::InvalidEnd { .. } => codes::syntax::INVALID_END,
            Self::InvalidMatchRestriction { .. } => codes::syntax::INVALID_MATCH_RESTRICTION_KEY,
            Self::InvalidUnboundVariables { .. } => codes::syntax::INVALID_UNBOUND_VARIABLES,
            Self::InvalidSpecModule { .. } => codes::syntax::INVALID_SPEC_MODULE,
        }
    }
}

/// A structured parser error carrying the most specific available source span.
#[derive(Clone, Debug)]
pub struct SyntaxError {
    kind: SyntaxErrorKind,
    span: Span,
    source_range: Option<SourceRange>,
    whole_subject: bool,
    help: Vec<String>,
}

impl SyntaxError {
    /// Creates an error at the token which caused it.
    #[must_use]
    pub const fn new(kind: SyntaxErrorKind, span: Span) -> Self {
        Self {
            kind,
            span,
            source_range: None,
            whole_subject: false,
            help: Vec::new(),
        }
    }

    /// Marks the error as the refusal of `_`, an alias or an island for a whole subject whose
    /// root names the constructor or function the sentence matches (decision D3).
    #[must_use]
    pub(crate) const fn for_whole_subject(mut self) -> Self {
        self.whole_subject = true;
        self
    }

    /// Whether the error refuses `_`, an alias or an island for a whole subject whose root names
    /// the constructor or function the sentence matches: the sentence's form decides what to
    /// write instead.
    #[must_use]
    pub const fn refuses_whole_subject(&self) -> bool {
        self.whole_subject
    }

    /// Adds a help line, which the diagnostic shows after its message.
    #[must_use]
    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.help.push(help.into());
        self
    }

    /// Adds a byte-exact range in the source string passed to a `_source` API.
    ///
    /// Comments have no `proc_macro2::Span`, so source-reparse diagnostics use this range while retaining [`Self::span`] for compatibility with callers that consume `syn::Error`.
    #[must_use]
    pub const fn with_source_range(mut self, source_range: SourceRange) -> Self {
        self.source_range = Some(source_range);
        self
    }

    /// Returns the machine-readable error category.
    #[must_use]
    pub const fn kind(&self) -> &SyntaxErrorKind {
        &self.kind
    }

    /// Returns the primary diagnostic span.
    #[must_use]
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the byte-exact source range when the error arose in trivia.
    #[must_use]
    pub const fn source_range(&self) -> Option<SourceRange> {
        self.source_range
    }
}

impl ToDiagnostic for SyntaxError {
    fn to_diagnostic(&self) -> Diagnostic {
        let location = self
            .source_range
            .map_or_else(|| Location::Span(self.span), Location::Range);
        self.help.iter().fold(
            Diagnostic::error(self.kind.code(), self.to_string(), location),
            |diagnostic, help| diagnostic.with_help(help.clone()),
        )
    }
}

impl From<SyntaxError> for syn::Error {
    fn from(error: SyntaxError) -> Self {
        Self::new(error.span(), error.to_string())
    }
}

impl fmt::Display for SyntaxError {
    #[expect(
        clippy::too_many_lines,
        reason = "Exhaustive formatting keeps each syntax error message with its variant."
    )]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            SyntaxErrorKind::ReservedBinder => write!(
                formatter,
                "marker `{}` is reserved for generated identifiers",
                krs_ir::ir::RESERVED_MARKER
            ),
            SyntaxErrorKind::RustSyntax(message) => formatter.write_str(message),
            SyntaxErrorKind::UnexpectedAttributePayload { attribute } => {
                write!(formatter, "`{attribute}` takes no arguments")
            }
            SyntaxErrorKind::UnknownArgument { name } => {
                write!(formatter, "unknown argument `{name}`")
            }
            SyntaxErrorKind::DuplicateArgument { name } => {
                write!(formatter, "duplicate argument `{name}`")
            }
            SyntaxErrorKind::MissingFunctionSyntax => formatter.write_str(
                "this function is program syntax (`pub` and not `internal`), so it needs an explicit `syntax = \"..\"`: a default terminal could shadow a token of the object language; mark it `internal` (or make it non-`pub`) to use the default `symbol({field}, ..)`",
            ),
            SyntaxErrorKind::MissingArgument { name } => {
                write!(formatter, "missing required argument `{name} = ...`")
            }
            SyntaxErrorKind::InvalidArgumentValue { name, expected } => {
                write!(formatter, "`{name}` must be {expected}")
            }
            SyntaxErrorKind::UnsupportedPath => {
                formatter.write_str("Rust references must be plain paths without generic arguments")
            }
            SyntaxErrorKind::UnsupportedSortDeclaration { reason } => {
                write!(formatter, "unsupported sort declaration: {reason}")
            }
            SyntaxErrorKind::UnsupportedConstructorDeclaration { reason } => {
                write!(formatter, "unsupported constructor declaration: {reason}")
            }
            SyntaxErrorKind::UnsupportedEnumConstructorDeclaration { reason } => {
                write!(
                    formatter,
                    "unsupported enum constructor declaration: {reason}"
                )
            }
            SyntaxErrorKind::UnsupportedTokenDeclaration { reason } => {
                write!(formatter, "unsupported token declaration: {reason}")
            }
            SyntaxErrorKind::UnsupportedSubsortDeclaration { reason } => {
                write!(formatter, "unsupported subsort declaration: {reason}")
            }
            SyntaxErrorKind::UnaliasedSort { reason } => {
                write!(formatter, "unsupported sort declaration: {reason}")
            }
            SyntaxErrorKind::UnaliasedSubsort { reason } => {
                write!(formatter, "unsupported subsort declaration: {reason}")
            }
            SyntaxErrorKind::InvalidSyntaxTemplate { reason } => {
                write!(formatter, "invalid KRS syntax template: {reason}")
            }
            SyntaxErrorKind::UnknownTemplateField { name } => {
                write!(formatter, "syntax template names unknown field `{name}`")
            }
            SyntaxErrorKind::InvalidTemplateFieldOccurrence {
                name,
                expected,
                actual,
            } => write!(
                formatter,
                "syntax template must name field `{name}` {expected} time(s), found {actual}"
            ),
            SyntaxErrorKind::InvalidTokenRegex { reason } => {
                write!(formatter, "invalid token regular expression: {reason}")
            }
            SyntaxErrorKind::InvalidFormat { reason } => {
                write!(formatter, "invalid production format: {reason}")
            }
            SyntaxErrorKind::InvalidColor { reason } => {
                write!(formatter, "invalid production colours: {reason}")
            }
            SyntaxErrorKind::InvalidStrictness { reason } => {
                write!(formatter, "invalid strictness metadata: {reason}")
            }
            SyntaxErrorKind::InvalidGrammarMacro { reason } => {
                write!(formatter, "invalid grammar macro: {reason}")
            }
            SyntaxErrorKind::InvalidEnumPrecedence { reason } => {
                write!(formatter, "invalid enum precedence chain: {reason}")
            }
            SyntaxErrorKind::UnsupportedConfigurationDeclaration { reason } => {
                write!(
                    formatter,
                    "unsupported fixed configuration declaration: {reason}"
                )
            }
            SyntaxErrorKind::UnsupportedConfigurationField { reason } => {
                write!(formatter, "unsupported fixed configuration field: {reason}")
            }
            SyntaxErrorKind::UnsupportedInitializerSignature { reason } => {
                write!(formatter, "unsupported initializer signature: {reason}")
            }
            SyntaxErrorKind::UnsupportedConfigurationVariable { reason } => {
                write!(formatter, "unsupported configuration variable: {reason}")
            }
            SyntaxErrorKind::AmbiguousMainConfigurationVariable => {
                formatter.write_str("at most one configuration variable may be marked `main`")
            }
            SyntaxErrorKind::UnsupportedInitializerBody { reason } => {
                write!(
                    formatter,
                    "unsupported declarative initializer body: {reason}"
                )
            }
            SyntaxErrorKind::MissingConfigurationField { name } => {
                write!(formatter, "initializer is missing required field `{name}`")
            }
            SyntaxErrorKind::DuplicateConfigurationField { name } => {
                write!(formatter, "initializer repeats field `{name}`")
            }
            SyntaxErrorKind::InvalidCellAttribute { reason } => {
                write!(formatter, "invalid `cell` attribute: {reason}")
            }
            SyntaxErrorKind::InvalidStateMacro { macro_name, reason } => {
                write!(formatter, "invalid `{macro_name}!` payload: {reason}")
            }
            SyntaxErrorKind::InvalidTrivia { reason } => {
                write!(formatter, "invalid source trivia: {reason}")
            }
            SyntaxErrorKind::UnsupportedDslBlockComment { macro_name } => write!(
                formatter,
                "non-documentation block comments are not allowed inside `{macro_name}!` bodies; use `//`"
            ),
            SyntaxErrorKind::UnsupportedRuleSignature { reason } => {
                write!(formatter, "unsupported rule signature: {reason}")
            }
            SyntaxErrorKind::InvalidBinderList { reason } => {
                write!(formatter, "unsupported rule signature: {reason}")
            }
            SyntaxErrorKind::UnsupportedRulePattern { reason } => {
                write!(formatter, "unsupported rule pattern: {reason}")
            }
            SyntaxErrorKind::InvalidTermType => {
                formatter.write_str("expected `Term<SortPath>` or `Term<dyn SortPath>`")
            }
            SyntaxErrorKind::ParametricCollectionSort {
                collection,
                bare,
                narrowing,
            } => {
                let contents = if *collection == "Map" {
                    "its keys or values"
                } else {
                    "its elements"
                };
                if *narrowing {
                    write!(
                        formatter,
                        "a `where` narrowing tests only the sort `{collection}` and cannot \
                         constrain {contents}; write `{bare}` without generic arguments"
                    )
                } else {
                    write!(
                        formatter,
                        "a binder's or term's sort names only the sort `{collection}`: a binder \
                         takes the types of {contents} from the position that matches it, and a \
                         cell, a constructor field, or a function signature declares them; write \
                         `{bare}` without generic arguments"
                    )
                }
            }
            SyntaxErrorKind::InvalidCollectionArgument => formatter.write_str(
                "an element type of a collection is a sort (`Int`, `k::Term<dyn Value>`) or a \
                 collection type (`Set<Int>`)",
            ),
            SyntaxErrorKind::UnsupportedRuleBody { reason } => {
                write!(formatter, "unsupported rule body: {reason}")
            }
            SyntaxErrorKind::UnexpectedMacro { path } => write!(
                formatter,
                "expected the reserved `term!` macro, found `{path}!`"
            ),
            SyntaxErrorKind::UnsupportedTermExpression { reason } => {
                write!(formatter, "unsupported term expression: {reason}")
            }
            SyntaxErrorKind::MissingTokenEndpoint => {
                formatter.write_str("semantic node had no token endpoints")
            }
            SyntaxErrorKind::TooManyProvenanceOccurrences { role } => {
                write!(
                    formatter,
                    "too many `{role}` nodes to assign provenance ordinals"
                )
            }
            SyntaxErrorKind::RepeatedProvenanceKey { role, ordinal } => {
                write!(
                    formatter,
                    "shared parser repeated provenance key `{role}`#{ordinal}"
                )
            }
            SyntaxErrorKind::InvalidRuleKey { reason }
            | SyntaxErrorKind::InvalidTokenAttribute { reason }
            | SyntaxErrorKind::InvalidLexicalMacro { reason }
            | SyntaxErrorKind::InvalidSyntaxList { reason }
            | SyntaxErrorKind::FreshBinderPosition { reason }
            | SyntaxErrorKind::MisplacedFresh { reason }
            | SyntaxErrorKind::MisplacedExistential { reason } => formatter.write_str(reason),
            SyntaxErrorKind::PriorityBeyondIr => {
                formatter.write_str("priority exceeds 2^32-1, the range KRS's IR carries")
            }
            SyntaxErrorKind::UnboundRemainder { name } => write!(
                formatter,
                "`{name}` is not bound in this sentence: a bare snake-case name is a binder, and only the pattern (or a `let`, `#[k::exists]`, or `#[k::fresh]`) introduces one"
            ),
            SyntaxErrorKind::RetiredAttribute {
                attribute,
                replacement,
            } => match replacement {
                Some(replacement) => {
                    write!(formatter, "`{attribute}` is retired; write `{replacement}`")
                }
                None => write!(
                    formatter,
                    "`{attribute}` is retired: an order is a key of a sentence's own marker, and this sentence is chosen against no other, so no order means anything on it"
                ),
            },
            SyntaxErrorKind::InvalidFunctionShorthand { reason }
            | SyntaxErrorKind::InvalidConstant { reason }
            | SyntaxErrorKind::InvalidEquationTable { reason }
            | SyntaxErrorKind::DuplicateEquationRow { reason }
            | SyntaxErrorKind::CatchAllEquationRow { reason }
            | SyntaxErrorKind::InvalidBitTemplate { reason }
            | SyntaxErrorKind::BitTemplatePosition { reason }
            | SyntaxErrorKind::BitFieldCollision { reason }
            | SyntaxErrorKind::BitTemplateWidthMismatch { reason }
            | SyntaxErrorKind::RawKShape { reason }
            | SyntaxErrorKind::InvalidSmtMetadata { reason }
            | SyntaxErrorKind::InvalidUnderspecified { reason }
            | SyntaxErrorKind::InvalidSkippedOperand { reason }
            | SyntaxErrorKind::InvalidAssumed { reason }
            | SyntaxErrorKind::InvalidEnd { reason }
            | SyntaxErrorKind::InvalidMatchRestriction { reason }
            | SyntaxErrorKind::InvalidUnboundVariables { reason }
            | SyntaxErrorKind::InvalidSpecModule { reason }
            | SyntaxErrorKind::InvalidPatternAs { reason }
            | SyntaxErrorKind::InvalidRecordUpdate { reason }
            | SyntaxErrorKind::InvalidPatternOr { reason }
            | SyntaxErrorKind::InvalidMatches { reason }
            | SyntaxErrorKind::InvalidLet { reason }
            | SyntaxErrorKind::InvalidMlExists { reason }
            | SyntaxErrorKind::InvalidFunctionContext { reason }
            | SyntaxErrorKind::InvalidSortParameter { reason }
            | SyntaxErrorKind::InvalidTurbofish { reason }
            | SyntaxErrorKind::InvalidExpressionNotation { reason }
            | SyntaxErrorKind::InvalidListNotation { reason }
            | SyntaxErrorKind::InvalidConsList { reason }
            | SyntaxErrorKind::InvalidPattern { reason }
            | SyntaxErrorKind::PatternHelper { reason }
            | SyntaxErrorKind::RuleChangesNoCell { reason }
            | SyntaxErrorKind::InvalidLocalRewrite { reason }
            | SyntaxErrorKind::InstanceChildMultiplicity { reason }
            | SyntaxErrorKind::InstanceGroupComputation { reason }
            | SyntaxErrorKind::DuplicateCellName { reason } => formatter.write_str(reason),
        }
    }
}

impl Error for SyntaxError {}

impl From<syn::Error> for SyntaxError {
    fn from(error: syn::Error) -> Self {
        Self::new(SyntaxErrorKind::RustSyntax(error.to_string()), error.span())
    }
}

#[cfg(test)]
mod tests;
