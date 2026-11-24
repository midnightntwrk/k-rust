use std::error::Error;
use std::fmt;

use krs_diagnostic::{Diagnostic, Location, ToDiagnostic, codes};
use krs_ir::{
    BuiltinSort, DescriptorCellIdentity, IrIdentityError, ItemKind, SourceRange, StableItemId,
};
use krs_ir_levels::SemanticValidationError;

/// The lexical rule a definition breaks (KF-004).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LexicalProblem {
    /// A lexical name is declared twice.
    Duplicate,
    /// A regex refers to a `{Name}` no lexical declares.
    Undefined,
    /// Lexicals refer to each other in a cycle.
    Recursive,
}

/// How an operator (`a + b`) fails to denote one builtin operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatorProblem {
    /// The operands' sorts choose no builtin domain, or two.
    Ambiguous,
    /// The chosen domain defines no such operation (`&` on `Bool`).
    Undefined,
}

/// The fresh-value rule a definition breaks (KF-022).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FreshProblem {
    /// A `#[k::fresh]` binder's sort has no `fresh_generator` function.
    NoGenerator,
    /// A sort has more than one `fresh_generator` function.
    DuplicateGenerator,
    /// A `fresh_generator` function is not total, does not take exactly one
    /// Int argument, or returns a sort it cannot generate.
    InvalidGenerator,
}

/// A pattern-only construct below a construct that computes a key
/// ([`DescriptorLoweringError::PatternInComputedKey`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KeyPattern {
    /// `_`.
    Wildcard,
    /// `name @ pattern`.
    Alias,
    /// `A | B`.
    Alternatives,
    /// `Ctor { f: e, .. }`.
    OpenRecord,
    /// A map pattern `map![k -> v, rest @ ..]`.
    MapPattern,
}

impl KeyPattern {
    /// The code of the construct's class outside a pattern.
    #[must_use]
    pub const fn code(self) -> krs_diagnostic::Code {
        match self {
            Self::Wildcard => codes::syntax::UNSUPPORTED_TERM_EXPRESSION,
            Self::Alias => codes::syntax::INVALID_PATTERN_AS,
            Self::Alternatives => codes::analysis::AMBIGUOUS_OPERATOR,
            Self::OpenRecord => codes::syntax::INVALID_RECORD_UPDATE,
            Self::MapPattern => codes::syntax::INVALID_EXPRESSION_NOTATION,
        }
    }

    /// The construct, for a diagnostic.
    #[must_use]
    pub const fn spelling(self) -> &'static str {
        match self {
            Self::Wildcard => "`_`",
            Self::Alias => "an alias `name @ pattern`",
            Self::Alternatives => "alternatives `A | B`",
            Self::OpenRecord => "an open record `Ctor { f: e, .. }`",
            Self::MapPattern => "a map pattern `map![k -> v, ..]`",
        }
    }

    /// Why a built term holds no such construct.
    #[must_use]
    pub const fn why(self) -> &'static str {
        match self {
            Self::Wildcard => "`_` matches any term, and names none to build",
            Self::Alias => {
                "an alias names the term a pattern matched, and nothing is matched there"
            }
            // A key reads `|` as alternatives at every depth (R-K1), so the bitwise operator
            // there is its call.
            Self::Alternatives => {
                "alternatives match one of several terms, and a built term is one term; a key's `|` is alternatives at every depth, and the bitwise or of `a` and `b` is the call `a.bit_or::<Int>(b)`"
            }
            // The walker's reason, which the compiler gives for a constructor's record too.
            Self::OpenRecord => krs_syntax::positions::Class::OpenRecordOutsidePattern.summary(),
            Self::MapPattern => {
                "a map pattern's rest is the map without the entries it names, which only a match finds, and a built map is written with its updates, `map![k -> v, ..m]`"
            }
        }
    }
}

/// Typed failure at the sole descriptor-bundle to semantic-theory boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DescriptorLoweringError {
    /// An authored sort would emit the name of a compiler builtin sort.
    BuiltinSortNameCollision {
        /// Offending authored sort.
        id: Box<StableItemId>,
        /// Compiler builtin sort to use.
        builtin: BuiltinSort,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
    },
    /// Lowering requires exactly one selected configuration descriptor.
    ConfigurationCount {
        /// The names of the configurations selected, in descriptor order.
        names: Vec<String>,
        /// The names of the `#[k::cell]` groups selected, in descriptor order, when no
        /// configuration is: rules for a group are checked through a definition whose
        /// configuration holds it.
        groups: Vec<String>,
        /// The exact authored range of the second configuration, when there are several.
        range: Option<Box<SourceRange>>,
        /// The exact authored range of the first configuration, when there are several.
        first: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A stable reference names no selected descriptor.
    DanglingReference {
        /// The reference.
        id: Box<StableItemId>,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
    },
    /// A reference or term uses a declaration in the wrong namespace.
    ReferenceKindMismatch {
        /// Referenced stable item.
        id: Box<StableItemId>,
        /// Required namespace.
        expected: ItemKind,
        /// Actual namespace.
        actual: ItemKind,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
    },
    /// A required parser-keyed origin or reference was absent or unexpected.
    ParserReferenceDisagreement {
        /// Descriptor being lowered.
        id: Box<StableItemId>,
        /// Stable diagnostic detail.
        detail: String,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
    },
    /// The term could not be represented structurally.
    InvalidTerm {
        /// Descriptor containing the term.
        id: Box<StableItemId>,
        /// Stable diagnostic detail.
        detail: String,
        /// The innermost enclosing term with an exact authored range.
        range: Option<Box<krs_ir::SourceRange>>,
    },
    /// The descriptor graph is outside the supported shape.
    UnsupportedShape {
        /// Semantic node family.
        node: &'static str,
        /// Stable diagnostic detail.
        detail: String,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// Two readable head-rule patterns can match one configuration state.
    OverlappingRules {
        /// First rule in deterministic stable-identity order.
        first: Box<StableItemId>,
        /// Second rule in deterministic stable-identity order.
        second: Box<StableItemId>,
        /// Sole exact authored range of the second rule's application head.
        second_head_range: Option<Box<SourceRange>>,
    },
    /// Two equations of one function at one priority apply to one argument
    /// and give it different results.
    OverlappingEquations {
        /// The function, rendered.
        function: String,
        /// First equation in deterministic stable-identity order.
        first: Box<StableItemId>,
        /// Second equation in deterministic stable-identity order.
        second: Box<StableItemId>,
        /// The application both apply to, rendered.
        application: String,
        /// The first and the second equation's result there, rendered.
        results: Box<(String, String)>,
        /// Sole exact authored range of the second equation's head.
        second_head_range: Option<Box<SourceRange>>,
    },
    /// One equation applies to one argument in two ways, selecting two entries of a map or two
    /// elements of a set, and gives it different results: the statement two overlapping
    /// equations make, made by one.
    OverlappingEquationChoices {
        /// The function, rendered.
        function: String,
        /// The equation.
        equation: Box<StableItemId>,
        /// The argument it applies to, rendered.
        application: String,
        /// The entry or element each way selects, rendered.
        choices: Box<(String, String)>,
        /// The result each way gives, rendered.
        results: Box<(String, String)>,
        /// Exact authored range of the selecting pattern, or of the equation's head.
        range: Option<Box<SourceRange>>,
    },
    /// A sentence with a written priority of 200 or more meets an `owise`
    /// sentence (an `owise` equation of its function, or an `owise`
    /// transition it overlaps): `owise` comes after every other sentence that
    /// applies, and the emitted `owise` attribute fixes no rank against
    /// priorities 200 to 254, so the two have no single order.
    PriorityAfterOwise {
        /// The sentence with the written priority.
        rule: Box<StableItemId>,
        /// The `owise` sentence.
        owise: Box<StableItemId>,
        /// The written priority.
        priority: u32,
        /// The function of two equations; `None` for two transitions.
        function: Option<String>,
        /// Sole exact authored range of the written priority.
        range: Option<Box<SourceRange>>,
    },
    /// Two arms of one function shorthand body's `match` both apply to one
    /// argument and give it different results.
    OverlappingMatchArms {
        /// The function, rendered.
        function: String,
        /// First arm's equation in deterministic stable-identity order.
        first: Box<StableItemId>,
        /// Second arm's equation in deterministic stable-identity order.
        second: Box<StableItemId>,
        /// The application both apply to, rendered.
        application: String,
        /// The first and the second arm's result there, rendered.
        results: Box<(String, String)>,
        /// The exact authored ranges of the first and the second arm.
        arms: Box<(SourceRange, SourceRange)>,
    },
    /// Two alternatives of one `A | B` or-pattern can match the same term with
    /// different bindings (F2 amendment clause 8, KF-030).
    AmbiguousOrPattern {
        /// The sentence with the or-pattern.
        rule: Box<StableItemId>,
        /// The first alternative, rendered.
        first: String,
        /// The second alternative, rendered.
        second: String,
        /// Sole exact authored range of the or-pattern.
        range: Option<Box<SourceRange>>,
    },
    /// A `nondet = group` key is not a valid nondeterminism group.
    NondetGroup {
        /// The rule the diagnostic points at.
        rule: Box<StableItemId>,
        /// Exact authored range of that rule's subject head or name.
        range: Option<Box<SourceRange>>,
        /// What is wrong with the group.
        problem: NondetGroupProblem,
    },
    /// An `overload` key relates productions K cannot treat as one family.
    InvalidOverload {
        /// Production that carries the key.
        production: Box<StableItemId>,
        /// Stable reason naming both productions.
        reason: String,
        /// Sole exact authored range of the target path.
        range: Option<Box<SourceRange>>,
    },
    /// A constructor family without a `#[k::precedence]` chain has a variant
    /// that can sit directly at the edge of another of its variants, where a
    /// chain decides how they parse.
    MissingPrecedenceChain {
        /// Complete reason naming the family and every such variant.
        reason: String,
        /// Sole exact authored range of the first such variant.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// An author spec module breaks a K proof-module rule (KF-041).
    InvalidSpecModule {
        /// The spec module, or the item the diagnostic is about.
        item: Box<StableItemId>,
        /// Complete reason naming the fix.
        reason: String,
        /// Sole exact authored range of the offending occurrence.
        range: Option<Box<SourceRange>>,
    },
    /// A claim, or any sentence of a spec module, names a private production,
    /// which its proof module cannot see.
    PrivateProductionInSpec {
        /// The private production.
        production: Box<StableItemId>,
        /// The claim or spec-module sentence that names it.
        sentence: Box<StableItemId>,
        /// How the note names the sentence (`claim`, `simplification lemma`).
        kind: &'static str,
        /// The author spec module holding the sentence; `None` for a claim in
        /// the generated `<MAIN>-SPEC`.
        module: Option<Box<str>>,
        /// Sole exact authored range of the sentence.
        range: Option<Box<SourceRange>>,
    },
    /// A sentence's binder is spelled as a name the definition declares
    /// ([`super::binder_names`]).
    BinderSpellsDeclaration {
        /// The sentence that binds it.
        rule: Box<StableItemId>,
        /// The binder's name.
        binder: String,
        /// What the definition declares under that name.
        declared: Vec<String>,
        /// The definition's other such binders, `binder` in `sentence`.
        others: Vec<String>,
        /// The binder's first authored occurrence.
        range: Option<Box<SourceRange>>,
    },
    /// A rule changes no cell, on any route (KF-015): if it applies, it
    /// applies again forever and changes nothing.
    RuleChangesNoCell {
        /// The rule.
        rule: Box<StableItemId>,
        /// Sole exact authored range of the rule's subject record.
        range: Option<Box<SourceRange>>,
    },
    /// A rule selects a nested (group) cell together with a cell below it
    /// (KF-016).
    GroupAndDescendant {
        /// The rule.
        rule: Box<StableItemId>,
        /// Rust field of the selected group cell.
        group: String,
        /// Rust field of the selected cell below it.
        descendant: String,
        /// Sole exact authored range of the rule's subject.
        range: Option<Box<SourceRange>>,
    },
    /// One nominal `#[k::cell]` declaration is the content of two cell
    /// fields, so its generated cell sort is ambiguous (KF-016).
    AmbiguousCellSort {
        /// The nested cell declaration.
        declaration: Box<StableItemId>,
        /// Rust fields whose content it is, in declaration order.
        fields: Vec<String>,
        /// Sole exact authored range of the second field.
        range: Option<Box<SourceRange>>,
    },
    /// Two cells of the configuration have one K cell name: K names each cell of a
    /// configuration once, so the cells of a group take their names in every configuration
    /// that holds it.
    DuplicateCellName {
        /// The configuration.
        configuration: Box<StableItemId>,
        /// The shared K cell name.
        name: String,
        /// The first cell with the name, in preorder: its owner and its Rust field.
        first: (Box<StableItemId>, String),
        /// The second cell with the name: its owner and its Rust field.
        second: (Box<StableItemId>, String),
        /// Sole exact authored range of the field to rename: a cell the configuration's own
        /// package declares when one of the two is, else the second.
        range: Option<Box<SourceRange>>,
        /// Exact authored range of the other cell's field.
        other_range: Option<Box<SourceRange>>,
    },
    /// A configuration-typed sentence names, through its owner (`Group::cell`), a cell outside
    /// its subject: a cell the configuration does not hold, or, for a sentence about a group, a
    /// cell outside that group.
    CellOutsideSubject {
        /// The sentence.
        item: Box<StableItemId>,
        /// The cell it names.
        cell: Box<DescriptorCellIdentity>,
        /// The configuration the sentence is lowered against.
        configuration: Box<StableItemId>,
        /// The group the sentence is about, absent when it is about the whole configuration.
        group: Option<Box<StableItemId>>,
        /// Sole exact authored range of the cell's name.
        range: Option<Box<SourceRange>>,
    },
    /// A rule whose every cell pattern matches every content, with no
    /// guard, matches every configuration, so execution never terminates
    /// (KF-015).
    AlwaysEnabledRule {
        /// The rule.
        rule: Box<StableItemId>,
        /// Sole exact authored range of the rule's subject record.
        range: Option<Box<SourceRange>>,
        /// Whether a computation the rule names is matched by no item before its kept tail
        /// (`[..]`, `KCell(..)`), which matches every computation as a variable does.
        whole_sequence: bool,
        /// Whether a collection the rule names is matched by no instance, its rest kept (`[..]`,
        /// `{ .. }`), which matches every content of the collection.
        whole_instances: bool,
    },
    /// A `k::is!` or `k::project!` term is matched or projects into `K` (KF-013).
    InvalidSortTest {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the fix.
        reason: String,
        /// Sole exact authored range of the offending occurrence.
        range: Option<Box<SourceRange>>,
    },
    /// A `k::bits!` template, which matches an `Int`, stands at a position
    /// of a sort neither `Int` nor above it.
    BitTemplateSort {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the position's sort.
        reason: String,
        /// Sole exact authored range of the template.
        range: Option<Box<SourceRange>>,
    },
    /// A typed binder's declared sort is not below the sort one of its
    /// occurrences needs (KF-009).
    IncompatibleBinder {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the binder and both sorts.
        reason: String,
        /// Sole exact authored range of the binder's declared type.
        range: Option<Box<SourceRange>>,
        /// The occurrence's exact authored range and the sort it needs.
        occurrence: Option<(Box<SourceRange>, String)>,
        /// The declaration that fits, when there is one.
        help: Option<String>,
    },
    /// A term at a typed collection position (`Map<K, V>`, `List<T>`,
    /// `Set<T>`) does not fit its element types, a read asks for a sort the
    /// collection never holds, or a collection type has the wrong number of
    /// arguments.
    CollectionElementSort {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the position, its declared type, and the term.
        reason: String,
        /// Sole exact authored range of the offending term.
        range: Option<Box<SourceRange>>,
    },
    /// A collection whose element types nothing declares (a bare `Map`
    /// cell, field, parameter, or result, or a binder matched in one) is
    /// written at a typed collection position.
    UntypedCollection {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the term, why it is untyped, and the position.
        reason: String,
        /// Sole exact authored range of the offending term.
        range: Option<Box<SourceRange>>,
    },
    /// A `name @ pattern` (K's `#as`) reaches a position that is not a
    /// pattern, or its alias needs a sort its pattern does not have (KF-029).
    InvalidPatternAs {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the alias.
        reason: String,
        /// Sole exact authored range of the `name @ pattern`.
        range: Option<Box<SourceRange>>,
    },
    /// A record update `Ctor { f: e, ..t }` (F5) whose base is not the alias
    /// of one record of the same constructor or cell in the left-hand side.
    InvalidRecordUpdate {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the base.
        reason: String,
        /// Sole exact authored range of the base or the alias.
        range: Option<Box<SourceRange>>,
    },
    /// An `A | B` or-pattern (K's `#Or`) reaches a position that is not a
    /// pattern, or its alternatives bind a name at different sorts (KF-030).
    InvalidPatternOr {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the or-pattern.
        range: Option<Box<SourceRange>>,
    },
    /// Alternatives one of which binds a name another does not and no other
    /// position of the pattern binds: the expansion's mistake
    /// (``variable `x` is not bound in all alternatives``), told once what binds
    /// is known from the heads, since a name a computed key reads binds nothing.
    AlternativesBindUnequally {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the or-pattern.
        range: Option<Box<SourceRange>>,
    },
    /// An operator's operands choose no single builtin domain, or the domain
    /// they choose does not define the operator.
    InvalidOperator {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Which of the two failures it is.
        problem: OperatorProblem,
        /// Stable reason, naming the calls to write instead.
        reason: String,
        /// Sole exact authored range of the operator.
        range: Option<Box<SourceRange>>,
    },
    /// A `k::matches!` (K's `:=K`) pattern name shadows a rule binder or is
    /// read once, or its pattern cannot meet its subject's sort (KF-031).
    InvalidMatches {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending name or term.
        range: Option<Box<SourceRange>>,
    },
    /// A function application where a rule's or an equation's pattern
    /// matches a term, which has its functions evaluated, so the pattern
    /// describes a term that never occurs; or an application of a
    /// constructor an `anywhere` rule rewrites there, which the rule's subject
    /// covers.
    FunctionInPattern {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the function.
        reason: String,
        /// Sole exact authored range of the application's head.
        range: Option<Box<SourceRange>>,
    },
    /// An equation's or a simplification's subject that is no function
    /// application: an equation states the value of the function it defines
    /// at its arguments, and a simplification rewrites an unevaluated
    /// application, so a constructor, a literal or another value at the root
    /// defines or simplifies nothing.
    SubjectRootNotFunction {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the root and what to write instead.
        reason: String,
        /// Sole exact authored range of the root's head.
        range: Option<Box<SourceRange>>,
    },
    /// A name that a map key or a set element of a rule's or an equation's
    /// pattern reads below a function application, and that the pattern
    /// binds nowhere else: the key or element is evaluated, so the name
    /// binds nothing.
    UnboundKeyName {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the name and the function.
        reason: String,
        /// Sole exact authored range of the name.
        range: Option<Box<SourceRange>>,
    },
    /// A pattern-only construct (`_`, an alias, alternatives, an open
    /// record) below a construct that computes a map key or a set element:
    /// the position is built, the value the key looks up.
    PatternInComputedKey {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// The construct, which chooses the code: its class's outside a
        /// pattern.
        construct: KeyPattern,
        /// Stable reason naming the construct that computes.
        reason: String,
        /// Sole exact authored range of the construct.
        range: Option<Box<SourceRange>>,
    },
    /// A record update `Ctor { f: e, ..base }` in a Map or a List
    /// collection's instance, which a pattern matches: the update builds a
    /// record, which no pattern denotes. The walker leaves it to resolution,
    /// since a Set collection's instance, which the same braces write, may
    /// compute it.
    RecordUpdateInPattern {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the update's head.
        range: Option<Box<SourceRange>>,
    },
    /// An open record `Ctor { f: e, .. }` of a constructor in a built term: a
    /// result, a condition or a rewrite's right side has no value for the
    /// fields `..` leaves open. A cell instance's record, whose open fields
    /// take their defaults, is no constructor's, so only resolution tells the
    /// two apart.
    OpenRecordOutsidePattern {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the record's head.
        range: Option<Box<SourceRange>>,
    },
    /// A `let` statement's (K's `#let`) pattern cannot meet its value's sort,
    /// one of its names has no single sort, or a let-bound name is used at a
    /// sort it does not have (KF-032).
    InvalidLet {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending statement or name.
        range: Option<Box<SourceRange>>,
    },
    /// A function declared `total` has an equation whose result KRS cannot
    /// show to have a value wherever the equation applies: `total` and the
    /// equation would contradict each other there.
    TotalWithoutValue {
        /// The function.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the construct or the call.
        range: Option<Box<SourceRange>>,
    },
    /// A `let` block or `k::matches!` in a claim written in an author spec
    /// module (NT-15-1): the function KRS lifts it into would be a syntax
    /// declaration in a proof module, which no prover takes.
    LocalFunctionInProofModule {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Whether the construct is a `k::matches!` rather than a `let` block.
        matches: bool,
        /// Sole exact authored range of the construct.
        range: Option<Box<SourceRange>>,
    },
    /// A `let` block or `k::matches!` where a pattern matches terms as they
    /// are: in a key or a set element that selects an entry by matching the
    /// collection's evaluated keys, or in a cell of a Map collection's
    /// instance, which the pattern matches. The construct denotes the value
    /// of a function generated for it, which no matched term is.
    LocalFunctionInPattern {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Whether the construct is a `k::matches!` rather than a `let` block.
        matches: bool,
        /// Sole exact authored range of the construct.
        range: Option<Box<SourceRange>>,
    },
    /// A matching-logic predicate (KF-039) is in the condition of a
    /// transition or equation.
    MlPlacement {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending predicate.
        range: Option<Box<SourceRange>>,
    },
    /// A matching-logic predicate (KF-039) is malformed: a connective as an
    /// object operand, a Bool where a predicate is expected, `ml::equals`
    /// operands without a common sort, a predicate simplification rooted
    /// elsewhere than `ml::equals` or `ml::ceil`, a wrong arity, or an
    /// `ml::exists` binder that shadows a rule binder.
    InvalidMlPredicate {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending node.
        range: Option<Box<SourceRange>>,
    },
    /// A single-body rule (`k::rewrite!`, KF-011) changes no cell, or a
    /// rewrite's sides have no sort in common.
    InvalidLocalRewrite {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending rewrite or rule.
        range: Option<Box<SourceRange>>,
    },
    /// A `?` cell's `Some(..)`, a collection's instance list or a group
    /// cell's entry in a context alias or an equation's function context,
    /// whose lowerings read fixed leaf cells only
    /// ([`krs_syntax::cell_entries::fixed_cells_only_reason`]).
    FixedCellsOnly {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the limit and the cell.
        reason: String,
        /// Sole exact authored range of the entry.
        range: Option<Box<SourceRange>>,
    },
    /// An equation's function context names a cell shape it cannot read, or
    /// declares a binder at a sort its cell does not have (KF-025).
    InvalidFunctionContext {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason.
        reason: String,
        /// Sole exact authored range of the offending cell or binder.
        range: Option<Box<SourceRange>>,
    },
    /// A parametric production (K's `syntax {S}`) names a parameter like a
    /// sort, or carries strictness, an alias, a hook, a token, or a bracket
    /// (KF-027).
    InvalidParametricProduction {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the fix.
        reason: String,
        /// Sole exact authored range of the offending node.
        range: Option<Box<SourceRange>>,
    },
    /// A `#[k::strict]` or `#[k::seqstrict]` position has no heating step:
    /// its field's sort is `KSequence`, a sequence of computation items
    /// rather than one item.
    InvalidStrictness {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the position and the fix.
        reason: String,
        /// Sole exact authored range of the position's field reference.
        range: Option<Box<SourceRange>>,
    },
    /// A parametric application's instance is missing, disagrees with its
    /// declared sort or arguments, or cannot be determined (KF-027).
    ParametricInstance {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the fix.
        reason: String,
        /// Sole exact authored range of the offending head or argument.
        range: Option<Box<SourceRange>>,
    },
    /// The instance k-rust solves from a head's argument sorts differs from
    /// its turbofish (KF-027, R2).
    NativeInstance {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the fix.
        reason: String,
        /// Sole exact authored range of the head.
        range: Option<Box<SourceRange>>,
    },
    /// A token sort, token alias, or `k::lexeme!` term is not well formed (KF-003).
    InvalidTokenSort {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the sort and the fix.
        reason: String,
        /// Sole exact authored range of the offending occurrence.
        range: Option<Box<SourceRange>>,
    },
    /// A token regex collides with one of K's own tokens, which both routes
    /// or Java K's configuration parser then reject
    /// (upstream k/token-regex-collisions, reviewed, not a request).
    TokenCollision {
        /// The token production.
        item: Box<StableItemId>,
        /// Stable reason naming K's token and the fix.
        reason: String,
        /// Sole exact authored range of the token attribute.
        range: Option<Box<SourceRange>>,
    },
    /// A `#[k::syntax_list]` sort is used in a way K's `List{}` forbids
    /// (KF-020).
    InvalidSyntaxList {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the list and the fix.
        reason: String,
        /// Sole exact authored range of the offending occurrence.
        range: Option<Box<SourceRange>>,
    },
    /// Bracket list notation stands where no cons list is expected, or a
    /// readable record's bracketed value names a cell no reading fits (F6).
    InvalidListNotation {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the position's sort and the fix.
        reason: String,
        /// Sole exact authored range of the brackets.
        range: Option<Box<SourceRange>>,
    },
    /// A package holding a `k::patterns!` block declares something else, or the definition's
    /// semantics imports it (FB-49).
    PatternsPackage {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Complete reason, naming the fix.
        reason: String,
        /// The item's authored range.
        range: Option<Box<SourceRange>>,
    },
    /// Two `k::patterns!` clauses of one package have one id (FB-49).
    DuplicatePatternId {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Complete reason, naming both places.
        reason: String,
        /// The second clause's authored range.
        range: Option<Box<SourceRange>>,
    },
    /// A declared end (`#[k::end(..)]`) that the definition cannot hold: a sentence names one
    /// of its functions, or its states lie where no function of the configuration reads.
    InvalidEnd {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Complete reason, naming the fix.
        reason: String,
        /// The authored range of what is refused.
        range: Option<Box<SourceRange>>,
    },
    /// A package holding a `k::patterns!` block defines a function (FB-49 item 7).
    PatternHelper {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Complete reason, naming the fix.
        reason: String,
        /// The function's authored range.
        range: Option<Box<SourceRange>>,
    },
    /// A builtin `List` pattern holds two or more parts that are not single
    /// elements, so it matches some lists in several ways.
    AmbiguousListPattern {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason counting the open parts and naming the fix.
        reason: String,
        /// Sole exact authored range of the pattern.
        range: Option<Box<SourceRange>>,
    },
    /// A `#[k::cons_list]` enum does not build a cons list of its own sort,
    /// or two cons-list declarations construct one sort (F6).
    InvalidConsList {
        /// Item the diagnostic is about.
        item: Box<StableItemId>,
        /// Stable reason naming the constructor and the fix.
        reason: String,
        /// Sole exact authored range of the offending declaration.
        range: Option<Box<SourceRange>>,
    },
    /// A `k::lexical!` name or a `{Name}` regex reference is invalid (KF-004).
    InvalidLexical {
        /// Which rule the definition breaks.
        problem: LexicalProblem,
        /// Stable reason naming the lexical and the fix.
        reason: String,
        /// Sole exact authored range of the offending declaration.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A heat or cool rule does not bind its hole exactly once on its left
    /// side (KF-014).
    InvalidEvaluationStep {
        /// Stable reason naming the hole and the fix.
        reason: String,
        /// Sole exact authored range of the `hole = x` binder.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A context's hole is absent, bound twice, outside the computation
    /// cell, or badly rewritten, or a context alias's HERE is outside the
    /// computation cell (KF-021).
    InvalidContext {
        /// Stable reason naming the hole and the fix.
        reason: String,
        /// Exact authored range of the offending binder or cell.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A fresh binder's sort has no usable generator, or a generator is
    /// malformed or repeated (KF-022).
    InvalidFresh {
        /// Which rule the definition breaks.
        problem: FreshProblem,
        /// Stable reason naming the sort or function and the fix.
        reason: String,
        /// Sole exact authored range of the offending binder or function.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A `concrete` or `symbolic` key names no left-hand binder, restricts one
    /// binder both ways, or is inconsistent across a function's equations (KF-043).
    InvalidMatchRestriction {
        /// Stable reason naming the binder or function and the fix.
        reason: String,
        /// Sole exact authored range of the offending key or binder.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// An alias or desugar clause does not expand a production of its own
    /// mode, or an alias or desugar production has no clause (KF-028), or a
    /// clause's subject holds below its root an alias or desugar production's
    /// application whose expansion needs a value (NT-14), or two clauses of one such production
    /// overlap (NT-22).
    InvalidStaticClause {
        /// Stable reason naming the clause or production and the fix.
        reason: String,
        /// Sole exact authored range of the clause's root (its name when the root has none), the
        /// production marker, or the static application below the root.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
        /// Another clause the error involves: the exact authored range of its subject root and
        /// what it says there.
        other: Option<(Box<SourceRange>, String)>,
        /// How to repair it, when the reason does not already say.
        help: Option<String>,
    },
    /// An alias's or a desugar clause's subject holds below its root a collection of two or more
    /// parts, which static expansion, comparing terms as written, matches in one of its
    /// spellings only (NT-14).
    CollectionInStaticSubject {
        /// Stable reason naming the clause, the collection, and the fix.
        reason: String,
        /// Sole exact authored range of the refused term.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A named constant's value is not a ground constructor term, the
    /// constants form a cycle, or a use applies a constant to arguments.
    InvalidConstant {
        /// Stable reason naming the constant and the offending term.
        reason: String,
        /// Sole exact authored range of the offending term or use.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// An `smt_lemma` mentions a function Z3 cannot see (KF-043).
    SmtLemmaUntranslatable {
        /// Stable reason naming the function and the fix.
        reason: String,
        /// Sole exact authored range of the `smt_lemma` flag.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// Two functions declare the same `smtlib` symbol (KF-044).
    DuplicateSmtlib {
        /// Stable reason naming the symbol and both functions.
        reason: String,
        /// Sole exact authored range of the second declaration.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A `stream` or `exit` cell does not have the shape K requires (KF-035), or it or a cell
    /// holding it is declared `unobservable`, although every run observes it.
    InvalidConsoleCell {
        /// Stable reason naming the cell.
        reason: String,
        /// Sole exact authored range of the offending attribute.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A sentence about one instance of a cell group held in an optional cell or a Map
    /// collection that the definition may not state there, or that is not emitted there yet: a
    /// function applied outside the one instance its context reads
    /// (`instance-context-caller`), a written key (`map-collection-key`), or a form inside an
    /// instance that has no emission yet (`group-subject-position`).
    GroupInstance {
        /// The diagnostic code of the specific check.
        code: krs_diagnostic::Code,
        /// Stable reason naming the group, the holder and what is refused.
        reason: String,
        /// Sole exact authored range of what is refused.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// An optional or collection cell entry K cannot express (KF-023).
    CellCollection {
        /// The diagnostic code of the specific check.
        code: krs_diagnostic::Code,
        /// Stable reason naming the cell.
        reason: String,
        /// Sole exact authored range of the offending entry.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A `cells!` record without a rest (`..`, `state @ ..`) that leaves cells of its
    /// configuration out: an exact record names every cell.
    RecordMissingCells {
        /// Stable reason naming the cells left out.
        reason: String,
        /// Sole exact authored range of the record.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A configuration entry whose wrapper is not its cell's.
    CellWrapper {
        /// Stable reason naming the cell and the wrapper it takes.
        reason: String,
        /// Sole exact authored range of the entry.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// The optional and collection cells that start present although they are not `initial`
    /// (KF-023), each its own diagnostic: each cell's text lacks its own `initial`.
    ImplicitPresence {
        /// The cells, in declaration order, an enclosing cell before the cells inside it; never
        /// empty.
        cells: Vec<ImplicitPresentCell>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A configuration that does not name its main cell ([`krs_ir_levels::k_surface::main_cell`]):
    /// several `KSequence` cells, none or more than one of which reads the program, or a cell
    /// named `k`, which K takes as the computation cell, that is not the main cell.
    MainCell {
        /// Stable reason naming the cells.
        reason: String,
        /// The exact authored range of the `k` cell's initial value.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A rule stated over the computation cell, in a configuration without a main cell
    /// ([`krs_ir::MainCell`]): no `KSequence` cell holds a computation.
    ComputationCell {
        /// Stable reason naming the configuration.
        reason: String,
        /// The exact authored range of the rule.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A part of sort `K` of unknown item count matched before the end of a computation, in a
    /// sentence the target matches: the emitted K would match it with an `append` on the
    /// pattern's side, which the target never matches (a stated limit).
    ComputationBackItem {
        /// Stable reason naming the parts.
        reason: String,
        /// The exact authored range of the item after the part.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A configuration variable no cell's initial content reads.
    UnusedConfigurationVariable {
        /// Stable reason naming the variable.
        reason: String,
        /// The exact authored range of the parameter.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// An input's default holding a construct krs cannot bind as the input's value yet.
    UnsupportedInputDefault {
        /// Stable reason naming the input and the construct.
        reason: String,
        /// The exact authored range of the construct.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A compiler-generated module, semantic, or source-map identity was invalid.
    InvalidGeneratedIdentity {
        /// Stable diagnostic detail.
        detail: String,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// Whole-theory validation rejected the constructed graph.
    InvalidSemanticTheory {
        /// The validator's error.
        error: SemanticValidationError,
        /// The exact authored range of the error's subject, when it has one.
        range: Option<Box<SourceRange>>,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
}

/// One cell of [`DescriptorLoweringError::ImplicitPresence`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImplicitPresentCell {
    /// Stable reason naming the cell.
    pub reason: String,
    /// The exact authored range of the cell's declaration.
    pub range: Option<Box<SourceRange>>,
}

/// How a `nondet = group` key fails group validation (F2 amendment, clause 3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NondetGroupProblem {
    /// The group has one rule.
    SingleMember {
        /// Authored group identifier.
        group: String,
    },
    /// The rule overlaps no other rule of its group.
    StaleMember {
        /// Authored group identifier.
        group: String,
    },
    /// The group's rules have different priorities.
    MixedPriorities {
        /// Authored group identifier.
        group: String,
        /// The first rule's priority and the differing one.
        priorities: (u32, u32),
    },
}

/// Matches every variant of a [`DescriptorLoweringError`] by its subject slots: its
/// authored-range slot and the item it is about. A variant names its item by construction
/// (`named`: an overlap names its second rule, the primary) or has a slot its enclosing frames
/// fill (`open`); two overlapping match arms are located by construction and have no range slot
/// (`arms`, which names the second equation); the cells that start present without `initial`
/// have a range slot each and one item slot (`cells`). Explicit for every variant, so a new one
/// cannot be added without deciding where it is located and which item it is about.
macro_rules! by_subject_slots {
    (
        $error:expr,
        named($named_range:pat, $named_item:pat) => $named:expr,
        open($open_range:pat, $open_item:pat) => $open:expr,
        arms($arms_item:pat) => $arms:expr,
        cells($cells:pat, $cells_item:pat) => $each:expr $(,)?
    ) => {
        match $error {
            DescriptorLoweringError::OverlappingRules {
                second_head_range: $named_range,
                second: $named_item,
                ..
            }
            | DescriptorLoweringError::OverlappingEquations {
                second_head_range: $named_range,
                second: $named_item,
                ..
            }
            | DescriptorLoweringError::OverlappingEquationChoices {
                range: $named_range,
                equation: $named_item,
                ..
            }
            | DescriptorLoweringError::BuiltinSortNameCollision {
                range: $named_range,
                id: $named_item,
                ..
            }
            | DescriptorLoweringError::DanglingReference {
                range: $named_range,
                id: $named_item,
                ..
            }
            | DescriptorLoweringError::ReferenceKindMismatch {
                range: $named_range,
                id: $named_item,
                ..
            }
            | DescriptorLoweringError::ParserReferenceDisagreement {
                range: $named_range,
                id: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidTerm {
                range: $named_range,
                id: $named_item,
                ..
            }
            | DescriptorLoweringError::AmbiguousOrPattern {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::NondetGroup {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::PriorityAfterOwise {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidOverload {
                range: $named_range,
                production: $named_item,
                ..
            }
            | DescriptorLoweringError::PrivateProductionInSpec {
                range: $named_range,
                sentence: $named_item,
                ..
            }
            | DescriptorLoweringError::RuleChangesNoCell {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::BinderSpellsDeclaration {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::GroupAndDescendant {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::AmbiguousCellSort {
                range: $named_range,
                declaration: $named_item,
                ..
            }
            | DescriptorLoweringError::DuplicateCellName {
                range: $named_range,
                configuration: $named_item,
                ..
            }
            | DescriptorLoweringError::CellOutsideSubject {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::AlwaysEnabledRule {
                range: $named_range,
                rule: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidSpecModule {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidSortTest {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::BitTemplateSort {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::IncompatibleBinder {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::CollectionElementSort {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::UntypedCollection {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidPatternAs {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidRecordUpdate {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidPatternOr {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::AlternativesBindUnequally {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidOperator {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidMatches {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::FunctionInPattern {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::UnboundKeyName {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::PatternInComputedKey {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::RecordUpdateInPattern {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::OpenRecordOutsidePattern {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::SubjectRootNotFunction {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidLet {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::TotalWithoutValue {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::MlPlacement {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::LocalFunctionInProofModule {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::LocalFunctionInPattern {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidMlPredicate {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidLocalRewrite {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidFunctionContext {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::FixedCellsOnly {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidParametricProduction {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidStrictness {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::ParametricInstance {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::NativeInstance {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidTokenSort {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::TokenCollision {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidSyntaxList {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidListNotation {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::PatternsPackage {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::PatternHelper {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidEnd {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::DuplicatePatternId {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::AmbiguousListPattern {
                range: $named_range,
                item: $named_item,
                ..
            }
            | DescriptorLoweringError::InvalidConsList {
                range: $named_range,
                item: $named_item,
                ..
            } => $named,
            DescriptorLoweringError::UnsupportedShape {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::ConfigurationCount {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::MissingPrecedenceChain {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidLexical {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidEvaluationStep {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidContext {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidFresh {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidMatchRestriction {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidStaticClause {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::CollectionInStaticSubject {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidConstant {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::SmtLemmaUntranslatable {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::DuplicateSmtlib {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidConsoleCell {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::GroupInstance {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::CellCollection {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::RecordMissingCells {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::CellWrapper {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::UnusedConfigurationVariable {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::UnsupportedInputDefault {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::MainCell {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::ComputationCell {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::ComputationBackItem {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidGeneratedIdentity {
                range: $open_range,
                item: $open_item,
                ..
            }
            | DescriptorLoweringError::InvalidSemanticTheory {
                range: $open_range,
                item: $open_item,
                ..
            } => $open,
            DescriptorLoweringError::OverlappingMatchArms {
                second: $arms_item, ..
            } => $arms,
            DescriptorLoweringError::ImplicitPresence {
                cells: $cells,
                item: $cells_item,
            } => $each,
        }
    };
}

impl DescriptorLoweringError {
    /// The exact authored range of the error's subject, if known.
    #[must_use]
    pub fn range(&self) -> Option<&SourceRange> {
        by_subject_slots!(
            self,
            named(range, _item) => range.as_deref(),
            open(range, _item) => range.as_deref(),
            arms(_item) => None,
            cells(cells, _item) => cells.first().and_then(|cell| cell.range.as_deref()),
        )
    }

    /// This error located at `range` and about `item` when it has neither yet: the traversal
    /// that encloses a failure attaches its node's range and item, innermost first, so the
    /// innermost keyed node around the raise site becomes the error's subject and the innermost
    /// frame that knows an item names it.
    #[must_use]
    pub fn within(mut self, item: &StableItemId, range: Option<&SourceRange>) -> Self {
        let fill_range = |slot: &mut Option<Box<SourceRange>>| {
            if slot.is_none() {
                *slot = range.cloned().map(Box::new);
            }
        };
        by_subject_slots!(
            &mut self,
            named(slot, _item) => fill_range(slot),
            open(slot, subject) => {
                fill_range(slot);
                if subject.is_none() {
                    *subject = Some(Box::new(item.clone()));
                }
            },
            arms(_item) => (),
            cells(cells, subject) => {
                for cell in cells {
                    fill_range(&mut cell.range);
                }
                if subject.is_none() {
                    *subject = Some(Box::new(item.clone()));
                }
            },
        );
        self
    }

    /// The item the error is about, when it names one: an error without a range names its item
    /// instead, so a tool can still group it.
    #[must_use]
    pub fn subject_item(&self) -> Option<&StableItemId> {
        by_subject_slots!(
            self,
            named(_range, item) => Some(&**item),
            open(_range, item) => item.as_deref(),
            arms(item) => Some(&**item),
            cells(_cells, item) => item.as_deref(),
        )
    }

    /// The error's diagnostics: one for each cell of [`Self::ImplicitPresence`], since each cell
    /// is its own mistake, and the one of [`ToDiagnostic::to_diagnostic`] for any other error.
    /// Render through this: `to_diagnostic` joins an `ImplicitPresence` error's cells into one
    /// diagnostic located at the first cell.
    #[must_use]
    pub fn to_diagnostics(&self) -> Vec<Diagnostic> {
        let Self::ImplicitPresence { cells, item } = self else {
            return vec![self.to_diagnostic()];
        };
        cells
            .iter()
            .map(|cell| {
                Self::ImplicitPresence {
                    cells: vec![cell.clone()],
                    item: item.clone(),
                }
                .to_diagnostic()
            })
            .collect()
    }

    /// A wrapper error about the cell `name` (this cell, when no name is at hand), which takes
    /// `wrapper` (`None` for a group).
    pub(crate) fn cell_wrapper(
        name: Option<&str>,
        wrapper: Option<krs_ir::CellWrapper>,
        range: Option<Box<SourceRange>>,
    ) -> Self {
        let cell = name.map_or_else(|| "this cell".to_owned(), |name| format!("`{name}`"));
        let reason = match wrapper {
            Some(krs_ir::CellWrapper::KCell) => format!(
                "{cell} is the computation cell: its entry is `k::configuration::KCell(..)` around its items, or its items in brackets"
            ),
            Some(krs_ir::CellWrapper::Cell) => format!(
                "{cell} is a leaf cell: its entry is `k::configuration::Cell(..)` around its content"
            ),
            None => format!(
                "{cell} is a nested cell group: its entry is the group itself (a binder, `_`, `k::fragment![..]` or the group's record), with no wrapper"
            ),
        };
        Self::CellWrapper {
            reason,
            range,
            item: None,
        }
    }

    /// An unsupported-shape error, without a range or an item: the traversal that encloses it
    /// locates it and names its item.
    pub(crate) fn unsupported_shape(node: &'static str, detail: impl Into<String>) -> Self {
        Self::UnsupportedShape {
            node,
            detail: detail.into(),
            range: None,
            item: None,
        }
    }

    /// An invalid-term error for the descriptor `id`, without a range: where
    /// it arises in a term, sort inference and lowering locate it.
    pub(crate) fn invalid_term(id: &StableItemId, detail: impl Into<String>) -> Self {
        Self::InvalidTerm {
            id: Box::new(id.clone()),
            detail: detail.into(),
            range: None,
        }
    }
}

impl fmt::Display for DescriptorLoweringError {
    #[expect(
        clippy::too_many_lines,
        reason = "One arm per lowering error keeps every message beside its variant."
    )]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BuiltinSortNameCollision { id, builtin, .. } => write!(
                formatter,
                "declared sort {id} has K name `{}`; use `k::builtin::{}` instead",
                builtin.k_name(),
                builtin.marker_name()
            ),
            Self::ConfigurationCount { names, .. } if names.is_empty() => formatter.write_str(
                "the definition has no `#[k::configuration]`; every definition declares its state with exactly one",
            ),
            Self::ConfigurationCount { names, .. } => write!(
                formatter,
                "the definition declares {} configurations, {}; a definition has exactly one",
                names.len(),
                names
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::ReferenceKindMismatch {
                id,
                expected,
                actual,
                ..
            } => write!(
                formatter,
                "descriptor reference {id} has kind {actual}, expected {expected}"
            ),
            Self::DanglingReference { id, .. } => {
                write!(formatter, "dangling descriptor reference {id}")
            }
            Self::ParserReferenceDisagreement { id, detail, .. } => write!(
                formatter,
                "parser/reference disagreement for {id}: {detail}"
            ),
            Self::InvalidTerm { id, detail, .. } => {
                write!(formatter, "invalid descriptor term for {id}: {detail}")
            }
            Self::UnsupportedShape { node, detail, .. } => {
                write!(formatter, "unsupported {node}: {detail}")
            }
            Self::OverlappingRules { first, second, .. } => write!(
                formatter,
                "rules `{}` and `{}` can both apply to the same configuration at the same priority; K would take either one (nondeterminism). If that is intended, put both in one group with `#[k::rule(nondet = NAME)]`; otherwise refine a pattern, add disjoint `where` sorts or complementary requires guards, or order them with `owise` or `priority = N`.",
                first.item_name(),
                second.item_name()
            ),
            Self::OverlappingEquations {
                function,
                first,
                second,
                application,
                results,
                ..
            } => write!(
                formatter,
                "equations `{}` and `{}` of `{function}` both apply to `{application}` at the same priority and give it different results, `{}` and `{}`; equations are unordered, so the definition would state that these are equal. Make the equations disjoint (a pattern, or a `requires` that excludes the argument), or give one of them another priority (`owise` or `priority = N`).",
                first.item_name(),
                second.item_name(),
                results.0,
                results.1
            ),
            Self::OverlappingEquationChoices {
                function,
                equation,
                application,
                choices,
                results,
                ..
            } => write!(
                formatter,
                "equation `{}` of `{function}` applies to {application} in two ways, choosing {} or {}, and gives it different results, `{}` and `{}`; an equation holds for every way its pattern matches, so the definition would state that these are equal. To test whether some entry or element has a property, guard the equation on it and give a result that reads neither it nor the rest, beside an `owise` equation for the other case (`#[k::requires(..)]` on `f(map![k -> _, ..]) => false`, and `f(_) => true` with `#[k::equation(owise)]`); to read the entry at a known key, bind the key elsewhere in the pattern, so that the entry is looked up (`f(map![k -> v, ..], k)`).",
                equation.item_name(),
                choices.0,
                choices.1,
                results.0,
                results.1
            ),
            Self::OverlappingMatchArms {
                function,
                first,
                second,
                application,
                results,
                ..
            } => write!(
                formatter,
                "branches `{}` and `{}` of `{function}` both apply to `{application}` and give it different results, `{}` and `{}`; Rust would take the earlier arm, but each branch is an equation and equations are unordered, so the arms of a branching body must not overlap. Make them disjoint with a pattern or a guard that excludes the argument.",
                first.item_name(),
                second.item_name(),
                results.0,
                results.1
            ),
            Self::AmbiguousOrPattern { first, second, .. } => write!(
                formatter,
                "alternatives `{first}` and `{second}` of this or-pattern can match the same term with different bindings; K's #Or then is ambiguous (LLVM takes one, Haskell explores both). Make them disjoint or split the rule."
            ),
            Self::PriorityAfterOwise {
                rule,
                owise,
                priority,
                function: Some(function),
                ..
            } => write!(
                formatter,
                "equation `{}` of `{function}` has priority {priority} beside the `owise` equation `{}`; `owise` gives the value only where no other equation of `{function}` applies, but the emitted `owise` attribute fixes no rank against priorities 200 to 254, so a route that tries equations in order may try the `owise` one first",
                rule.item_name(),
                owise.item_name()
            ),
            Self::PriorityAfterOwise {
                rule,
                owise,
                priority,
                function: None,
                ..
            } => write!(
                formatter,
                "rule `{}` has priority {priority} and can apply where the `owise` rule `{}` does; `owise` comes after every other rule that applies, but the emitted `owise` attribute fixes no rank against priorities 200 to 254, so the two rules have no single order",
                rule.item_name(),
                owise.item_name()
            ),
            Self::NondetGroup { rule, problem, .. } => match problem {
                NondetGroupProblem::SingleMember { group } => {
                    write!(formatter, "nondet group `{group}` has only one rule")
                }
                NondetGroupProblem::StaleMember { group } => write!(
                    formatter,
                    "rule `{}` is in nondet group `{group}` but overlaps no other rule of the group",
                    rule.item_name()
                ),
                NondetGroupProblem::MixedPriorities {
                    group,
                    priorities: (first, second),
                } => write!(
                    formatter,
                    "nondet group `{group}` mixes priorities {first} and {second}; rules at different priorities never compete"
                ),
            },
            Self::InvalidOverload { reason, .. } => {
                write!(formatter, "invalid `overload`: {reason}")
            }
            Self::PrivateProductionInSpec { production, .. } => {
                formatter.write_str(&super::visibility::private_production_message(production))
            }
            Self::RuleChangesNoCell { rule, .. } => {
                formatter.write_str(&krs_syntax::rule_changes_no_cell_reason(rule.item_name()))
            }
            Self::BinderSpellsDeclaration {
                rule,
                binder,
                declared,
                others,
                ..
            } => {
                write!(
                    formatter,
                    "`{binder}` in `{}` is spelled as {}, but a bare name in a pattern binds unless it is spelled as a constant, so here it is a variable that matches every term where it stands: to match that item, write it as a term (`{binder}()` for a constructor with no fields, or a path to it); to bind a variable, rename the binder, or declare its sort (`{binder}: Term<S>` as a rule fn's parameter, `where {binder}: S` in a readable rule)",
                    rule.item_name(),
                    declared.join(" and "),
                )?;
                if !others.is_empty() {
                    write!(
                        formatter,
                        "; the definition's other binders spelled as declared names: {}",
                        others.join(", ")
                    )?;
                }
                Ok(())
            }
            Self::GroupAndDescendant {
                rule,
                group,
                descendant,
                ..
            } => formatter.write_str(&krs_syntax::cell_entries::group_and_descendant_reason(
                rule.item_name(),
                group,
                descendant,
            )),
            Self::AmbiguousCellSort {
                declaration,
                fields,
                ..
            } => write!(
                formatter,
                "cell declaration `{}` is the content of more than one cell field ({}), so its K cell sort is ambiguous; declare one struct per nested cell",
                declaration.item_name(),
                quoted_fields(fields)
            ),
            Self::DuplicateCellName {
                name,
                first,
                second,
                ..
            } => write!(
                formatter,
                "cells `{}::{}` and `{}::{}` both have the K cell name `{name}`; a configuration names each of its cells once",
                first.0.item_name(),
                first.1,
                second.0.item_name(),
                second.1
            ),
            Self::CellOutsideSubject {
                item,
                cell,
                configuration,
                group,
                ..
            } => match group {
                Some(group) => write!(
                    formatter,
                    "`{}` is about the group `{}` and names the cell `{}::{}`, which is not inside `{}`",
                    item.item_name(),
                    group.item_name(),
                    cell.owner.item_name(),
                    cell.field,
                    group.item_name()
                ),
                None => write!(
                    formatter,
                    "`{}` names the cell `{}::{}`, but the configuration `{}` does not hold the group `{}`",
                    item.item_name(),
                    cell.owner.item_name(),
                    cell.field,
                    configuration.item_name(),
                    cell.owner.item_name()
                ),
            },
            Self::AlwaysEnabledRule {
                rule,
                whole_sequence,
                whole_instances,
                ..
            } => write!(
                formatter,
                "rule `{}` is always enabled, so execution never terminates: every cell pattern it names is a variable or `_` of the cell's sort{}{}, and it has no requires guard",
                rule.item_name(),
                if *whole_sequence {
                    ", or a computation's `[..]` (`KCell(..)`), which no item constrains"
                } else {
                    ""
                },
                if *whole_instances {
                    ", or a collection's instance list that names no instance (`[..]`, `{ .. }`), which every content of the collection matches"
                } else {
                    ""
                }
            ),
            Self::InvalidSpecModule { reason, .. }
            | Self::MissingPrecedenceChain { reason, .. }
            | Self::InvalidTokenSort { reason, .. }
            | Self::TokenCollision { reason, .. }
            | Self::InvalidSortTest { reason, .. }
            | Self::BitTemplateSort { reason, .. }
            | Self::IncompatibleBinder { reason, .. }
            | Self::CollectionElementSort { reason, .. }
            | Self::UntypedCollection { reason, .. }
            | Self::InvalidPatternAs { reason, .. }
            | Self::InvalidRecordUpdate { reason, .. }
            | Self::InvalidPatternOr { reason, .. }
            | Self::AlternativesBindUnequally { reason, .. }
            | Self::InvalidOperator { reason, .. }
            | Self::InvalidMatches { reason, .. }
            | Self::FunctionInPattern { reason, .. }
            | Self::UnboundKeyName { reason, .. }
            | Self::PatternInComputedKey { reason, .. }
            | Self::RecordUpdateInPattern { reason, .. }
            | Self::OpenRecordOutsidePattern { reason, .. }
            | Self::SubjectRootNotFunction { reason, .. }
            | Self::InvalidLet { reason, .. }
            | Self::TotalWithoutValue { reason, .. }
            | Self::MlPlacement { reason, .. }
            | Self::LocalFunctionInProofModule { reason, .. }
            | Self::LocalFunctionInPattern { reason, .. }
            | Self::InvalidMlPredicate { reason, .. }
            | Self::InvalidLocalRewrite { reason, .. }
            | Self::InvalidFunctionContext { reason, .. }
            | Self::FixedCellsOnly { reason, .. }
            | Self::InvalidParametricProduction { reason, .. }
            | Self::InvalidStrictness { reason, .. }
            | Self::ParametricInstance { reason, .. }
            | Self::NativeInstance { reason, .. }
            | Self::InvalidLexical { reason, .. }
            | Self::InvalidFresh { reason, .. }
            | Self::InvalidEvaluationStep { reason, .. }
            | Self::InvalidContext { reason, .. }
            | Self::DuplicateSmtlib { reason, .. }
            | Self::InvalidMatchRestriction { reason, .. }
            | Self::InvalidStaticClause { reason, .. }
            | Self::CollectionInStaticSubject { reason, .. }
            | Self::InvalidConstant { reason, .. }
            | Self::SmtLemmaUntranslatable { reason, .. }
            | Self::InvalidSyntaxList { reason, .. }
            | Self::InvalidListNotation { reason, .. }
            | Self::PatternsPackage { reason, .. }
            | Self::PatternHelper { reason, .. }
            | Self::InvalidEnd { reason, .. }
            | Self::DuplicatePatternId { reason, .. }
            | Self::AmbiguousListPattern { reason, .. }
            | Self::InvalidConsList { reason, .. }
            | Self::InvalidConsoleCell { reason, .. }
            | Self::GroupInstance { reason, .. }
            | Self::CellCollection { reason, .. }
            | Self::RecordMissingCells { reason, .. }
            | Self::CellWrapper { reason, .. }
            | Self::UnusedConfigurationVariable { reason, .. }
            | Self::UnsupportedInputDefault { reason, .. }
            | Self::MainCell { reason, .. }
            | Self::ComputationCell { reason, .. }
            | Self::ComputationBackItem { reason, .. } => formatter.write_str(reason),
            Self::ImplicitPresence { cells, .. } => formatter.write_str(
                &cells
                    .iter()
                    .map(|cell| cell.reason.as_str())
                    .collect::<Vec<_>>()
                    .join("\n"),
            ),
            Self::InvalidGeneratedIdentity { detail, .. } => formatter.write_str(detail),
            Self::InvalidSemanticTheory { error, .. } => error.fmt(formatter),
        }
    }
}

/// Backquotes each Rust field name and joins them with commas.
fn quoted_fields(fields: &[String]) -> String {
    fields
        .iter()
        .map(|field| format!("`{field}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

impl ToDiagnostic for DescriptorLoweringError {
    #[expect(
        clippy::too_many_lines,
        reason = "One code and note per lowering error variant keeps the mapping exhaustive."
    )]
    fn to_diagnostic(&self) -> Diagnostic {
        let code = match self {
            Self::BuiltinSortNameCollision { .. } => codes::analysis::BUILTIN_SORT_NAME_COLLISION,
            Self::ConfigurationCount { .. } => codes::analysis::CONFIGURATION_COUNT,
            Self::DanglingReference { .. } => codes::analysis::DANGLING_REFERENCE,
            Self::ReferenceKindMismatch { .. } => codes::analysis::REFERENCE_KIND_MISMATCH,
            Self::ParserReferenceDisagreement { .. } => {
                codes::analysis::PARSER_REFERENCE_DISAGREEMENT
            }
            Self::InvalidTerm { .. } => codes::analysis::INVALID_TERM,
            Self::UnsupportedShape { .. } => codes::analysis::UNSUPPORTED_SHAPE,
            Self::OverlappingRules { .. } => codes::analysis::OVERLAPPING_RULE_HEADS,
            Self::OverlappingEquations { .. } | Self::OverlappingEquationChoices { .. } => {
                codes::analysis::OVERLAPPING_EQUATIONS
            }
            Self::OverlappingMatchArms { .. } => codes::analysis::OVERLAPPING_MATCH_ARMS,
            Self::AmbiguousOrPattern { .. } => codes::analysis::AMBIGUOUS_OR_PATTERN,
            Self::NondetGroup { .. } => codes::analysis::NONDET_GROUP,
            Self::PriorityAfterOwise { .. } => codes::analysis::PRIORITY_AFTER_OWISE,
            Self::InvalidOverload { .. } => codes::analysis::INVALID_OVERLOAD,
            Self::MissingPrecedenceChain { .. } => codes::analysis::MISSING_PRECEDENCE_CHAIN,
            Self::PrivateProductionInSpec { .. } => codes::analysis::PRIVATE_PRODUCTION_IN_SPEC,
            Self::InvalidSpecModule { .. } => codes::analysis::INVALID_SPEC_MODULE,
            Self::RuleChangesNoCell { .. } => codes::analysis::RULE_CHANGES_NO_CELL,
            Self::BinderSpellsDeclaration { .. } => codes::analysis::BINDER_SPELLS_DECLARATION,
            Self::AlwaysEnabledRule { .. } => codes::analysis::ALWAYS_ENABLED_RULE,
            Self::GroupAndDescendant { .. } => codes::analysis::GROUP_AND_DESCENDANT,
            Self::AmbiguousCellSort { .. } => codes::analysis::AMBIGUOUS_CELL_SORT,
            Self::DuplicateCellName { .. } => codes::analysis::DUPLICATE_CELL_NAME,
            Self::CellOutsideSubject { .. } => codes::analysis::CELL_OUTSIDE_SUBJECT,
            Self::InvalidTokenSort { .. } => codes::analysis::INVALID_TOKEN_SORT,
            Self::TokenCollision { .. } => codes::analysis::TOKEN_COLLISION,
            Self::InvalidSortTest { .. } => codes::analysis::INVALID_SORT_TEST,
            Self::BitTemplateSort { .. } => codes::analysis::BIT_TEMPLATE_SORT,
            Self::IncompatibleBinder { .. } => codes::analysis::INCOMPATIBLE_BINDER,
            Self::CollectionElementSort { .. } => codes::analysis::COLLECTION_ELEMENT_SORT,
            Self::UntypedCollection { .. } => codes::analysis::UNTYPED_COLLECTION,
            Self::InvalidPatternAs { .. } => codes::analysis::INVALID_PATTERN_AS,
            Self::InvalidRecordUpdate { .. } => codes::analysis::INVALID_RECORD_UPDATE,
            Self::InvalidPatternOr { .. } => codes::analysis::INVALID_PATTERN_OR,
            Self::AlternativesBindUnequally { .. } => codes::syntax::INVALID_PATTERN_OR,
            Self::InvalidOperator { problem, .. } => match problem {
                OperatorProblem::Ambiguous => codes::analysis::AMBIGUOUS_OPERATOR,
                OperatorProblem::Undefined => codes::syntax::INVALID_EXPRESSION_NOTATION,
            },
            Self::InvalidMatches { .. } => codes::analysis::INVALID_MATCHES,
            Self::FunctionInPattern { .. } => codes::analysis::FUNCTION_IN_PATTERN,
            Self::UnboundKeyName { .. } => codes::expand::UNBOUND_NAME,
            Self::PatternInComputedKey { construct, .. } => construct.code(),
            Self::RecordUpdateInPattern { .. } | Self::OpenRecordOutsidePattern { .. } => {
                codes::syntax::INVALID_RECORD_UPDATE
            }
            Self::SubjectRootNotFunction { .. } => codes::analysis::SUBJECT_ROOT_NOT_FUNCTION,
            Self::InvalidLet { .. } => codes::analysis::INVALID_LET,
            Self::TotalWithoutValue { .. } => codes::analysis::TOTAL_WITHOUT_VALUE,
            Self::MlPlacement { .. } => codes::analysis::ML_PLACEMENT,
            Self::LocalFunctionInProofModule { matches: true, .. }
            | Self::LocalFunctionInPattern { matches: true, .. } => {
                codes::expand::MATCHES_OUTSIDE_CONDITION
            }
            Self::LocalFunctionInProofModule { matches: false, .. }
            | Self::LocalFunctionInPattern { matches: false, .. } => {
                codes::expand::LET_OUTSIDE_TERM
            }
            Self::InvalidMlPredicate { .. } => codes::analysis::INVALID_ML_PREDICATE,
            Self::InvalidLocalRewrite { .. } => codes::analysis::INVALID_LOCAL_REWRITE,
            Self::InvalidFunctionContext { .. } => codes::analysis::INVALID_FUNCTION_CONTEXT,
            Self::FixedCellsOnly { .. } => codes::expand::CELL_COLLECTION_PLACEMENT,
            Self::InvalidParametricProduction { .. } => {
                codes::analysis::INVALID_PARAMETRIC_PRODUCTION
            }
            Self::InvalidStrictness { .. } => codes::analysis::INVALID_STRICTNESS,
            Self::ParametricInstance { .. } => codes::analysis::PARAMETRIC_INSTANCE,
            Self::NativeInstance { .. } => codes::analysis::NATIVE_INSTANCE,
            Self::InvalidSyntaxList { .. } => codes::analysis::INVALID_SYNTAX_LIST,
            Self::InvalidListNotation { .. } => codes::analysis::INVALID_LIST_NOTATION,
            Self::PatternsPackage { .. } => codes::analysis::PATTERNS_PACKAGE,
            Self::PatternHelper { .. } => codes::analysis::PATTERN_HELPER,
            Self::InvalidEnd { .. } => codes::analysis::INVALID_END,
            Self::DuplicatePatternId { .. } => codes::syntax::INVALID_PATTERN,
            Self::AmbiguousListPattern { .. } => codes::analysis::AMBIGUOUS_LIST_PATTERN,
            Self::InvalidConsList { .. } => codes::analysis::INVALID_CONS_LIST,
            Self::InvalidLexical { problem, .. } => match problem {
                LexicalProblem::Duplicate => codes::analysis::DUPLICATE_LEXICAL,
                LexicalProblem::Undefined => codes::analysis::UNDEFINED_LEXICAL,
                LexicalProblem::Recursive => codes::analysis::RECURSIVE_LEXICAL,
            },
            Self::InvalidConsoleCell { .. } => codes::analysis::CONSOLE_CELL,
            Self::CellCollection { code, .. } | Self::GroupInstance { code, .. } => code.clone(),
            Self::RecordMissingCells { .. } => codes::analysis::RECORD_MISSING_CHILDREN,
            Self::InvalidFresh { problem, .. } => match problem {
                FreshProblem::NoGenerator => codes::analysis::NO_FRESH_GENERATOR,
                FreshProblem::DuplicateGenerator => codes::analysis::DUPLICATE_FRESH_GENERATOR,
                FreshProblem::InvalidGenerator => codes::analysis::INVALID_FRESH_GENERATOR,
            },
            Self::InvalidEvaluationStep { .. } => codes::analysis::INVALID_HEAT_COOL,
            Self::InvalidContext { .. } => codes::analysis::INVALID_CONTEXT,
            Self::DuplicateSmtlib { .. } => codes::analysis::DUPLICATE_SMTLIB,
            Self::InvalidMatchRestriction { .. } => codes::analysis::INVALID_MATCH_RESTRICTION,
            Self::SmtLemmaUntranslatable { .. } => codes::analysis::SMT_LEMMA_UNTRANSLATABLE,
            Self::InvalidStaticClause { .. } => codes::analysis::INVALID_STATIC_CLAUSE,
            Self::CollectionInStaticSubject { .. } => codes::analysis::COLLECTION_IN_STATIC_SUBJECT,
            Self::InvalidConstant { .. } => codes::analysis::INVALID_CONSTANT,
            Self::CellWrapper { .. } => codes::analysis::CELL_WRAPPER,
            Self::MainCell { .. } => codes::analysis::MAIN_CELL,
            Self::ComputationCell { .. } => codes::analysis::COMPUTATION_CELL,
            Self::ComputationBackItem { .. } => codes::collect::INVALID_CONFIGURATION,
            Self::UnusedConfigurationVariable { .. } => {
                codes::analysis::UNUSED_CONFIGURATION_VARIABLE
            }
            Self::UnsupportedInputDefault { .. } => codes::analysis::UNSUPPORTED_INPUT_DEFAULT,
            Self::ImplicitPresence { .. } => codes::analysis::COLLECTION_CONFIG_VAR_WITHOUT_INITIAL,
            Self::InvalidGeneratedIdentity { .. } => codes::analysis::INVALID_GENERATED_IDENTITY,
            // The validators restate rules the expander's walker, the parser and inference check
            // first, so every failure is KRS's.
            Self::InvalidSemanticTheory { .. } => codes::analysis::INVALID_SEMANTIC_THEORY,
        };
        let location = match self {
            // The later arm is the one Rust would not reach.
            Self::OverlappingMatchArms { arms, .. } => Location::Source(later_arm(arms).1.clone()),
            located => located
                .range()
                .cloned()
                .map_or(Location::None, Location::Source),
        };
        let unlocated = matches!(location, Location::None);
        let mut diagnostic = Diagnostic::error(code, self.to_string(), location);
        if unlocated && let Some(item) = self.subject_item() {
            diagnostic = diagnostic.with_item(item.to_string());
        }
        match self {
            Self::OverlappingRules { first, second, .. } => diagnostic
                .with_note(format!("first rule: {first}"))
                .with_note(format!("second rule: {second}")),
            Self::OverlappingEquations { first, second, .. } => diagnostic
                .with_note(format!("first equation: {first}"))
                .with_note(format!("second equation: {second}")),
            Self::OverlappingEquationChoices { equation, .. } => {
                diagnostic.with_note(format!("equation: {equation}"))
            }
            Self::OverlappingMatchArms {
                first,
                second,
                arms,
                ..
            } => diagnostic
                .with_secondary({
                    let (earlier, name) = if later_arm(arms).1 == &arms.1 {
                        (&arms.0, first.item_name())
                    } else {
                        (&arms.1, second.item_name())
                    };
                    krs_diagnostic::Label::new(Location::Source(earlier.clone()))
                        .with_message(format!("the earlier arm, `{name}`, also applies"))
                })
                .with_note(format!("first equation: {first}"))
                .with_note(format!("second equation: {second}")),
            Self::NondetGroup { rule, .. } | Self::AmbiguousOrPattern { rule, .. } => {
                diagnostic.with_note(format!("rule: {rule}"))
            }
            Self::PriorityAfterOwise {
                rule,
                owise,
                function,
                ..
            } => diagnostic
                .with_note(format!("owise: {owise}"))
                .with_note(format!("unordered against it: {rule}"))
                .with_help(if function.is_some() {
                    "give the equation a priority below 200"
                } else {
                    "give the rule a priority below 200, or make the two rules disjoint"
                }),
            Self::ConfigurationCount {
                first: Some(first), ..
            } => diagnostic.with_secondary(
                krs_diagnostic::Label::new(Location::Source((**first).clone()))
                    .with_message("the first configuration"),
            ),
            Self::ConfigurationCount { names, groups, .. }
                if names.is_empty() && !groups.is_empty() =>
            {
                let quoted = groups
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>();
                diagnostic.with_help(match quoted.as_slice() {
                    [one] => format!(
                        "{one} is a cell group, not a configuration: rules for a group are checked through a definition whose configuration holds it"
                    ),
                    [init @ .., last] => format!(
                        "{} and {last} are cell groups, not configurations: rules for a group are checked through a definition whose configuration holds it",
                        init.join(", ")
                    ),
                    [] => unreachable!("the guard requires a group"),
                })
            }
            Self::AmbiguousCellSort { .. } => diagnostic.with_help(
                "a group has one position in a configuration, where its rules apply; several instances of a group are a `*` collection of it, and in a Map collection, keyed by the instance's first child, a rule for the group is a step of one instance",
            ),
            Self::DuplicateCellName { other_range, .. } => {
                let diagnostic = diagnostic.with_help(
                    "rename one of the two cells with `#[k::cell(name = \"..\")]`",
                );
                match other_range {
                    Some(other) => diagnostic.with_secondary(
                        krs_diagnostic::Label::new(Location::Source((**other).clone()))
                            .with_message("the other cell with this name"),
                    ),
                    None => diagnostic,
                }
            }
            Self::CellOutsideSubject { group: Some(_), .. } => diagnostic.with_help(
                "a sentence about a group names only the cells inside the group; write it for the configuration to name other cells",
            ),
            Self::InvalidStaticClause { other, help, .. } => {
                let diagnostic = match other {
                    Some((range, message)) => diagnostic.with_secondary(
                        krs_diagnostic::Label::new(Location::Source((**range).clone()))
                            .with_message(message.clone()),
                    ),
                    None => diagnostic,
                };
                match help {
                    Some(help) => diagnostic.with_help(help.clone()),
                    None => diagnostic,
                }
            }
            Self::IncompatibleBinder {
                occurrence, help, ..
            } => {
                let diagnostic = match occurrence {
                    Some((range, needed)) => diagnostic.with_secondary(
                        krs_diagnostic::Label::new(Location::Source((**range).clone()))
                            .with_message(format!("this occurrence needs `{needed}`")),
                    ),
                    None => diagnostic,
                };
                match help {
                    Some(help) => diagnostic.with_help(help.clone()),
                    None => diagnostic,
                }
            }
            Self::PrivateProductionInSpec {
                sentence,
                kind,
                module,
                ..
            } => {
                let diagnostic = diagnostic.with_note(format!("{kind}: {sentence}"));
                match module {
                    Some(module) => diagnostic.with_note(format!("spec module: {module}")),
                    None => diagnostic,
                }
            }
            _ => diagnostic,
        }
    }
}

impl Error for DescriptorLoweringError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidSemanticTheory { error, .. } => Some(error),
            _ => None,
        }
    }
}

impl From<IrIdentityError> for DescriptorLoweringError {
    fn from(error: IrIdentityError) -> Self {
        Self::InvalidGeneratedIdentity {
            detail: error.to_string(),
            range: None,
            item: None,
        }
    }
}

impl From<SemanticValidationError> for DescriptorLoweringError {
    fn from(error: SemanticValidationError) -> Self {
        Self::InvalidSemanticTheory {
            error,
            range: None,
            item: None,
        }
    }
}

impl From<krs_ir::StateShapeError> for DescriptorLoweringError {
    fn from(error: krs_ir::StateShapeError) -> Self {
        Self::unsupported_shape("fixed configuration", error.to_string())
    }
}

impl From<krs_ir::LookupError> for DescriptorLoweringError {
    fn from(error: krs_ir::LookupError) -> Self {
        match error {
            krs_ir::LookupError::Missing { id } => Self::DanglingReference { id, range: None },
            krs_ir::LookupError::WrongKind {
                id,
                expected,
                actual,
            } => Self::ReferenceKindMismatch {
                id,
                expected,
                actual,
                range: None,
            },
        }
    }
}

/// The earlier and the later of two arms, by their authored position.
fn later_arm(arms: &(SourceRange, SourceRange)) -> (&SourceRange, &SourceRange) {
    if arms.1.start_byte >= arms.0.start_byte {
        (&arms.0, &arms.1)
    } else {
        (&arms.1, &arms.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_innermost_frame_names_the_item_and_the_range() {
        let inner = krs_ir::testing::item("rules", "inner", ItemKind::Rule);
        let outer = krs_ir::testing::item("rules", "outer", ItemKind::Rule);
        let range = krs_ir::testing::authored(3, 8)
            .exact_authored_range()
            .unwrap();
        let error = DescriptorLoweringError::unsupported_shape("rule", "detail");
        assert_eq!(error.subject_item(), None);
        let error = error.within(&inner, None).within(&outer, Some(&range));
        assert_eq!(error.subject_item(), Some(&inner));
        assert_eq!(error.range(), Some(&range));

        // Unlocated, the diagnostic names the item instead.
        let unlocated = DescriptorLoweringError::unsupported_shape("rule", "detail")
            .within(&inner, None)
            .to_diagnostic();
        assert!(matches!(unlocated.primary.location, Location::None));
        assert_eq!(unlocated.item, Some(inner.to_string()));

        // An item named by construction is kept; an overlap names its second rule.
        let named = DescriptorLoweringError::OverlappingRules {
            first: Box::new(outer.clone()),
            second: Box::new(inner.clone()),
            second_head_range: None,
        }
        .within(&outer, None);
        assert_eq!(named.subject_item(), Some(&inner));
    }

    #[test]
    fn overlapping_rules_own_the_code_head_range_and_ordered_notes() {
        let first = krs_ir::testing::item("rules", "first", ItemKind::Rule);
        let second = krs_ir::testing::item("rules", "second", ItemKind::Rule);
        let range = krs_ir::testing::authored(3, 8)
            .exact_authored_range()
            .unwrap();
        let error = DescriptorLoweringError::OverlappingRules {
            first: Box::new(first.clone()),
            second: Box::new(second.clone()),
            second_head_range: Some(Box::new(range.clone())),
        };
        let diagnostic = error.to_diagnostic();
        assert_eq!(diagnostic.code, codes::analysis::OVERLAPPING_RULE_HEADS);
        assert_eq!(diagnostic.message, error.to_string());
        let Location::Source(actual) = diagnostic.primary.location else {
            panic!("missing overlap application head range");
        };
        assert_eq!(actual, range);
        assert_eq!(
            diagnostic.notes,
            [
                format!("first rule: {first}"),
                format!("second rule: {second}"),
            ]
        );
    }

    #[test]
    fn overlapping_match_arms_point_at_the_later_arm_and_name_the_earlier() {
        // Stable-identity order puts `f_10` before `f_2`; the arm written
        // later is still the primary location.
        let first = krs_ir::testing::item("arms", "f_10", ItemKind::Equation);
        let second = krs_ir::testing::item("arms", "f_2", ItemKind::Equation);
        let later = krs_ir::testing::authored(40, 45)
            .exact_authored_range()
            .unwrap();
        let earlier = krs_ir::testing::authored(10, 15)
            .exact_authored_range()
            .unwrap();
        let error = DescriptorLoweringError::OverlappingMatchArms {
            function: "F".to_owned(),
            first: Box::new(first),
            second: Box::new(second),
            application: "F(0)".to_owned(),
            results: Box::new(("1".to_owned(), "2".to_owned())),
            arms: Box::new((later.clone(), earlier.clone())),
        };
        let diagnostic = error.to_diagnostic();
        assert_eq!(diagnostic.code, codes::analysis::OVERLAPPING_MATCH_ARMS);
        let Location::Source(primary) = diagnostic.primary.location else {
            panic!("missing the later arm");
        };
        assert_eq!(primary, later);
        let [label] = diagnostic.secondary.as_slice() else {
            panic!("one secondary label");
        };
        assert!(matches!(&label.location, Location::Source(range) if *range == earlier));
        assert_eq!(
            label.message.as_deref(),
            Some("the earlier arm, `f_2`, also applies")
        );
    }
}
