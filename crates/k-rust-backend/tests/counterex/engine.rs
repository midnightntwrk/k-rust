//! A finite model finder for a KORE text's theory, and the queries that search for a model
//! falsifying a decided answer.
//!
//! The encoding is matching logic's semantics, taken literally over finite carriers. Each sort
//! `S` has a carrier of at most `bound` elements, `S.0` always present and the others switched on
//! by a Boolean each (`active`, monotone, so carriers are non-empty and symmetric models are
//! not counted twice). Each symbol instance `σ : S1 … Sk → S` is a relation: one Boolean per
//! argument tuple and result element, true where the result element is among the elements the
//! application denotes. Symbols are relations, not functions: an application may denote no
//! element or several, and only a law (written or added by a convention) says otherwise. A
//! pattern's denotation under a valuation of its element variables is a vector of Booleans over
//! its sort's carrier; quantifiers expand over the carrier, and `\equals`, `\ceil`, `\floor` and
//! `\in` are predicates (all of the result sort's carrier or none of it). An axiom holds when its
//! pattern denotes the whole carrier at every valuation of its free variables. An axiom's sort
//! parameter is read at a one-element sort, which is exact for the predicate patterns these texts
//! write at a sort parameter.
//!
//! Everything is a propositional problem; Z3 decides it under a timeout. A model found is a
//! model of the encoded sentences: a candidate counterexample to an answer, as good as the list
//! of sentences encoded ([`Theory::notes`] says what is and is not). No model up to the bound is
//! information only: a theory whose models are all infinite (a free constructor `g : Exp → Exp`
//! apart from the sort's constants, say) has no model at any bound.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast::{
    Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use z3::{Params, SatResult, Solver, ast::Bool};

pub type Res<T> = Result<T, String>;

/// The sort an axiom's sort parameter is read at: one element, so a predicate pattern there is
/// true or false.
const PARAM_SORT: &str = "#R";

/// The pick of registry row overload-uncovered-arguments (kk:t407-overload-uncovered).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverloadPick {
    /// Members' terms at arguments no more specific overload covers are apart from one another,
    /// from the sort's constructors outside every family and from the injections into the sort,
    /// and each member is injective there.
    OverloadEqual,
    /// Nothing is stated of the members' terms beyond the written sentences.
    CoveredOnly,
    /// The registry's policy meet-closed-family: overload-equal at a family closed under meets
    /// (every lower bound of two members' argument sorts has a member between), covered-only at
    /// another.
    MeetClosedFamily,
}

/// Row constructor-attribute-meaning (kk:t396-ctor-attribute-alone).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CtorMeaning {
    /// No no junk; injectivity and distinctness withheld only by t396 (4)'s pairwise test: a
    /// no-claim equation, written or added by a convention, whose sides are each headed by a
    /// constructor{}() symbol or a variable (a variable side withholds the other side's head
    /// against every constructor).
    StatedLawsOnly,
    /// Injectivity and distinctness at every constructor{}() symbol outside the overload
    /// families; no no junk.
    NoConfusion,
    /// As no-confusion, and no junk with t396 (14)'s generators.
    ConstructorsForSort,
    /// As constructors-for-sort, except that a symbol heading the left side of a no-claim
    /// equation (written or added by a convention) gets neither injectivity nor distinctness.
    ConstructorsUnlessEquated,
}

/// Row constructor-term-value-count (kk:t400-ctor-functional), at the symbols its reader's test
/// ([ruling.kore] (3)) selects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueCount {
    /// Exactly one value at every argument tuple.
    OneValue,
    /// `\ceil` only; a written one-value axiom of a selected symbol keeps its at-least part, its
    /// at-most part being the erratum of [ruling.kore] (1), (4).
    AtLeastOne,
}

/// Row functional-attribute-meaning (kk:t397-functional-attribute-alone).
// Alternatives the one-point variations of step 2 take.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FunctionalMeaning {
    /// functional{}() gives exactly one value at every argument.
    FunctionalAxiom,
    /// functional{}() states nothing.
    StatedLawsOnly,
}

/// Row injective-attribute-meaning (kk:t493-injective-attribute-alone).
// Alternatives the one-point variations of step 2 take.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InjectiveMeaning {
    /// Injectivity at injective{}() (without function{}(), or with anywhere{}()) unless the symbol
    /// heads the left side of a no-claim equation.
    InjectivityUnlessEquated,
    /// Nothing.
    AttributeOnly,
    /// Injectivity at every symbol carrying injective{}().
    InjectivityAxiom,
    /// One value at every argument, no injectivity.
    UniqueOutput,
}

/// Row constructor-terms-finite (kk:t710-ctor-terms-finite), at every sort with no junk.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TermsFinite {
    /// Every element of a no-junk sort is the value of a finite generator term: a least fixed
    /// point over all no-junk sorts jointly, from elements of sorts without no junk.
    Generated,
    /// Every element is in some generator's image (no finiteness).
    OneStep,
}

/// Row hookless-token-literal (kk:t440-hookless-token-dv), at a sort with hasDomainValues{}()
/// and no hook.
// Alternatives the one-point variations of step 2 take.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HooklessToken {
    /// One element per string, different strings different elements: the sort is infinite, so
    /// no finite carrier holds it (NOT CHECKABLE).
    DistinctElements,
    /// Each written `\dv` one element.
    EveryStringOneElement,
    /// Written `\dv`s of different strings apart.
    DistinctTexts,
    /// Nothing.
    Unconstrained,
}

/// Row dv-outside-domain (kk:t815-dv-outside-domain): a `\dv` at a sort with neither hook nor
/// hasDomainValues{}().
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DvOutside {
    /// An unconstrained pattern of the sort.
    NoSentence,
    /// The text is no definition (NOT CHECKABLE).
    NotValid,
}

/// Row rule-blocks-with-undefined-result (kk:t03-applied-rule-blocks): what App'_c, a
/// competitor's applying in the priority guard of kk:t02-step-successors [ruling.kore] (1), reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuleBlocks {
    /// App'_c is the left side as written: a rule whose result has no value still applies, blocks
    /// the larger numbers and leaves the configuration no final.
    AppliedBlocks,
    /// App'_c is \and(L_c, \ceil(R°_c)), R°_c the right side without its ensures; a rule whose R°
    /// has no value has not applied.
    UndefinedRhsDoesNotBlock,
}

/// Row total-attribute-meaning (kk:t464-total-attribute-alone), at a symbol carrying total{}()
/// and not function{}().
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TotalMeaning {
    /// \ceil of every application: at least one value at every argument.
    AtLeastOne,
    /// Nothing.
    StatesNothing,
}

/// Row injective-function-symbol-meaning (kk:t801-injective-function-symbol), at a symbol
/// carrying injective{}() and function{}() and not anywhere{}().
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InjectiveFunction {
    /// Injectivity unless the symbol heads the left side of a no-claim equation.
    InjectivityUnlessEquated,
    /// Injectivity.
    InjectiveWord,
    /// Nothing beyond function{}().
    InjectiveGloss,
    /// One value at every argument, no injectivity.
    UniqueOutput,
}

/// Row priority-not-a-numeral (kk:t409-priority-not-numeral): a priority attribute whose argument
/// is no string of digits alone.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PriorityForm {
    /// The policy nonnegative-numeral-else-unstated: as-integer at a sign and digits naming a
    /// non-negative integer, unstated elsewhere.
    Policy,
    /// A sign and digits are that integer ("-1" before 0); another form is unstated.
    AsInteger,
    /// The attribute indicates no number; with no other mark the rule has 50.
    UnreadIs50,
    /// The number is one no sentence names.
    Unstated,
}

/// Row rule-with-two-priorities (kk:t410-two-priority-attributes).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TwoPriorities {
    Smaller,
    Larger,
}

/// Rows rule-owise-beside-priority (kk:t424) and equation-owise-beside-priority (kk:t425):
/// owise{}() (200) beside a priority attribute's number N.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwiseBeside {
    /// The policy least-candidate: the smaller of N and 200.
    Least,
    /// priority-attribute: N.
    Attribute,
    /// priority-owise: 200.
    Owise,
}

/// The readings the theory is built under: one field per registry row, and two switches for
/// settled conventions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reading {
    pub overload: OverloadPick,
    /// kk:t100-ctor-unit and kk:t406-ctor-algebraic-attribute [ruling.kore] (5): assoc{}(),
    /// comm{}(), idem{}() and unit{}(e) on a binary symbol `S, S → S` add their law.
    pub attribute_laws: bool,
    pub ctor: CtorMeaning,
    pub value_count: ValueCount,
    pub functional: FunctionalMeaning,
    pub injective: InjectiveMeaning,
    pub finite: TermsFinite,
    pub token: HooklessToken,
    pub dv_outside: DvOutside,
    /// kk:t401-inj-ctor-distinct (1), (2) and kk:t399-inj-coherence-convention's injectivity,
    /// both only where exactly one sortInjection{}() symbol is declared (kk:t841 (4)).
    pub injection_conventions: bool,
    pub blocks: RuleBlocks,
    pub total: TotalMeaning,
    pub injective_function: InjectiveFunction,
    pub priority_form: PriorityForm,
    pub two_priorities: TwoPriorities,
    pub owise_rule: OwiseBeside,
    pub owise_eq: OwiseBeside,
}

impl Reading {
    /// The registry's decided defaults.
    pub const DECIDED: Reading = Reading {
        overload: OverloadPick::MeetClosedFamily,
        attribute_laws: true,
        ctor: CtorMeaning::ConstructorsUnlessEquated,
        value_count: ValueCount::OneValue,
        functional: FunctionalMeaning::FunctionalAxiom,
        injective: InjectiveMeaning::InjectivityUnlessEquated,
        finite: TermsFinite::Generated,
        token: HooklessToken::DistinctElements,
        dv_outside: DvOutside::NoSentence,
        injection_conventions: true,
        blocks: RuleBlocks::AppliedBlocks,
        total: TotalMeaning::AtLeastOne,
        injective_function: InjectiveFunction::InjectivityUnlessEquated,
        priority_form: PriorityForm::Policy,
        two_priorities: TwoPriorities::Smaller,
        owise_rule: OwiseBeside::Least,
        owise_eq: OwiseBeside::Least,
    };

    /// The decided defaults with finite generation off: the engine's assignment before the
    /// points were switchable (e1's tests).
    pub const TODAY: Reading = Reading {
        finite: TermsFinite::OneStep,
        ..Reading::DECIDED
    };

    /// The points where this assignment differs from the decided defaults.
    pub fn label(&self) -> String {
        let d = Reading::DECIDED;
        let mut out = vec![];
        if self.overload != d.overload {
            out.push(format!("t407={:?}", self.overload));
        }
        if self.attribute_laws != d.attribute_laws {
            out.push("t100/t406=off".to_string());
        }
        if self.ctor != d.ctor {
            out.push(format!("t396={:?}", self.ctor));
        }
        if self.value_count != d.value_count {
            out.push(format!("t400={:?}", self.value_count));
        }
        if self.functional != d.functional {
            out.push(format!("t397={:?}", self.functional));
        }
        if self.injective != d.injective {
            out.push(format!("t493={:?}", self.injective));
        }
        if self.finite != d.finite {
            out.push(format!("t710={:?}", self.finite));
        }
        if self.token != d.token {
            out.push(format!("t440={:?}", self.token));
        }
        if self.dv_outside != d.dv_outside {
            out.push(format!("t815={:?}", self.dv_outside));
        }
        if self.injection_conventions != d.injection_conventions {
            out.push("t401/t399=off".to_string());
        }
        if self.blocks != d.blocks {
            out.push(format!("t03={:?}", self.blocks));
        }
        if self.total != d.total {
            out.push(format!("t464={:?}", self.total));
        }
        if self.injective_function != d.injective_function {
            out.push(format!("t801={:?}", self.injective_function));
        }
        if self.priority_form != d.priority_form {
            out.push(format!("t409={:?}", self.priority_form));
        }
        if self.two_priorities != d.two_priorities {
            out.push(format!("t410={:?}", self.two_priorities));
        }
        if self.owise_rule != d.owise_rule {
            out.push(format!("t424={:?}", self.owise_rule));
        }
        if self.owise_eq != d.owise_eq {
            out.push(format!("t425={:?}", self.owise_eq));
        }
        if out.is_empty() {
            "decided defaults".into()
        } else {
            out.join(", ")
        }
    }
}

/// A decided answer whose negation is searched for.
#[derive(Clone, Debug)]
pub enum Answer {
    /// The theory has no model.
    NoModel,
    /// The closed pattern denotes no element in any model (a refutation, such as of a cycle).
    Empty(Pattern),
    /// In every model the configurations reached from the start that no rule applies to are
    /// the elements the listed patterns denote (a pattern may carry a condition).
    Finals(Vec<Pattern>),
}

/// What a search found.
#[derive(Debug)]
pub enum Verdict {
    /// A model of the encoded theory where the queried property holds, rendered.
    Model(String),
    /// No model with every carrier at most this size.
    NoModelUpTo(usize),
    /// Z3 stopped (timeout or resource limit).
    Unknown(String),
}

impl Verdict {
    pub fn is_model(&self) -> bool {
        matches!(self, Verdict::Model(_))
    }
}

#[derive(Clone, Debug, Default)]
struct Attrs {
    constructor: bool,
    functional: bool,
    function: bool,
    injective: bool,
    sort_injection: bool,
    anywhere: bool,
    total: bool,
    assoc: bool,
    comm: bool,
    idem: bool,
    unit: Option<String>,
    hooked: bool,
    /// The hook attribute's name, at a hooked symbol the engine encodes ([`BOOL_OPS`]).
    hook: Option<String>,
    /// macro, macro-rec, alias or alias-rec.
    macro_like: bool,
}

#[derive(Clone, Debug)]
struct Decl {
    params: Vec<String>,
    args: Vec<Sort>,
    result: Sort,
    attrs: Attrs,
}

/// A symbol instance: the symbol's name and its sort parameters.
type Key = (String, Vec<String>);

/// An overload axiom `general(…, inj{A,B}(x), …) = specific(…)`: which positions of the general
/// member's argument it covers, and through which injection.
#[derive(Clone, Debug)]
struct Cover {
    general: Key,
    positions: Vec<Option<Key>>,
}

/// A rewrite axiom: its sort, its sides as written, and its attributes (the priority and owise
/// marks among them).
#[derive(Clone, Debug)]
struct Rule {
    sort: Sort,
    left: Pattern,
    right: Pattern,
    attributes: Attributes,
}

/// A loaded text: its sorts, declarations, axioms and rewrite rules.
pub struct Text {
    sorts: Vec<String>,
    decls: BTreeMap<String, Decl>,
    axioms: Vec<(Vec<String>, Pattern, Attributes)>,
    rules: Vec<Rule>,
    subsorts: Vec<(String, String)>,
    families: Vec<BTreeSet<Key>>,
    covers: Vec<Cover>,
    written_heads: BTreeSet<String>,
    /// The no-claim equations: each side's head, and whether the right side is `\bottom`.
    equations: Vec<(Side, Side, bool)>,
    /// Sorts declared with hasDomainValues{}() and no hook.
    dv_sorts: BTreeSet<String>,
    /// The hooked sorts the engine encodes, with their hook: only BOOL.Bool, a carrier of exactly
    /// the two elements true (element 0) and false (element 1).
    theory: BTreeMap<String, String>,
}

/// The sort hook of Bool, whose domain is the two truth values (domains.md:1103-1114, the
/// operations "Negate a boolean value", "AND two boolean values", ...).
pub const BOOL_SORT: &str = "BOOL.Bool";

/// The BOOL hooks encoded under kk:t405-hook-attribute (A): a hooked production is the operation
/// K's text states beside it. Each is total on Bool (declared `function, total`,
/// domains.md:1120-1129) and its value is the truth function the prose names (domains.md:1105-1114:
/// negate, AND, XOR, OR, "IMPLIES two boolean values (i.e., `P impliesBool Q` is the same as
/// `notBool P orBool Q`)", equality, inequality); andThenBool and orElseBool are andBool and orBool
/// evaluated short-circuiting (1116-1118), the same values on two truth values.
pub const BOOL_OPS: &[(&str, usize)] = &[
    ("BOOL.not", 1),     // domains.md:1120, "Negate a boolean value" (1106)
    ("BOOL.and", 2),     // domains.md:1121, "AND two boolean values" (1107)
    ("BOOL.andThen", 2), // domains.md:1122, andBool short-circuiting (1116)
    ("BOOL.xor", 2),     // domains.md:1123, "XOR two boolean values" (1108)
    ("BOOL.or", 2),      // domains.md:1124, "OR two boolean values" (1109)
    ("BOOL.orElse", 2),  // domains.md:1125, orBool short-circuiting (1116)
    ("BOOL.implies", 2), // domains.md:1126, notBool P orBool Q (1110-1111)
    ("BOOL.eq", 2),      // domains.md:1128, "Check equality of two boolean values" (1112)
    ("BOOL.ne", 2),      // domains.md:1129, "Check inequality of two boolean values" (1113)
];

/// The value of a BOOL hook at truth values.
fn bool_op(hook: &str, a: &[bool]) -> bool {
    match (hook, a) {
        ("BOOL.not", [x]) => !x,
        ("BOOL.and" | "BOOL.andThen", [x, y]) => *x && *y,
        ("BOOL.or" | "BOOL.orElse", [x, y]) => *x || *y,
        ("BOOL.xor" | "BOOL.ne", [x, y]) => x != y,
        ("BOOL.implies", [x, y]) => !x || *y,
        ("BOOL.eq", [x, y]) => x == y,
        _ => unreachable!("hook signatures are checked at load"),
    }
}

/// The string argument of the attribute `hook{}("NAME")`.
fn hook_of(attributes: &Attributes) -> Option<String> {
    match attr_named(attributes, "hook") {
        Some(Pattern::Application { arguments, .. }) => match arguments.as_slice() {
            [Pattern::String(s)] => Some(String::from_utf8_lossy(s.as_bytes()).into_owned()),
            _ => Some("<hook of another form>".into()),
        },
        _ => None,
    }
}

fn attr_named<'a>(attributes: &'a Attributes, name: &str) -> Option<&'a Pattern> {
    attributes
        .0
        .iter()
        .find(|p| matches!(p, Pattern::Application { symbol, .. } if symbol.name == name))
}

fn has_attr(attributes: &Attributes, name: &str) -> bool {
    attr_named(attributes, name).is_some()
}

fn read_attrs(attributes: &Attributes, hooked: bool) -> Attrs {
    let unit = match attr_named(attributes, "unit") {
        Some(Pattern::Application { arguments, .. }) => match arguments.first() {
            Some(Pattern::Application { symbol, .. }) => Some(symbol.name.clone()),
            _ => None,
        },
        _ => None,
    };
    Attrs {
        constructor: has_attr(attributes, "constructor"),
        functional: has_attr(attributes, "functional"),
        function: has_attr(attributes, "function"),
        injective: has_attr(attributes, "injective"),
        sort_injection: has_attr(attributes, "sortInjection"),
        anywhere: has_attr(attributes, "anywhere"),
        total: has_attr(attributes, "total"),
        assoc: has_attr(attributes, "assoc"),
        comm: has_attr(attributes, "comm"),
        idem: has_attr(attributes, "idem"),
        unit,
        hooked,
        hook: hook_of(attributes),
        macro_like: ["macro", "macro-rec", "alias", "alias-rec"]
            .iter()
            .any(|n| has_attr(attributes, n)),
    }
}

fn sort_name(sort: &Sort, subst: &BTreeMap<String, String>) -> Res<String> {
    match sort {
        Sort::Variable(v) => subst
            .get(v)
            .cloned()
            .ok_or_else(|| format!("unbound sort variable {v}")),
        Sort::Application { name, arguments } if arguments.is_empty() => Ok(name.clone()),
        Sort::Application { name, .. } => Err(format!("parametric sort {name}: out of scope")),
    }
}

fn plain(name: &str) -> Sort {
    Sort::Application {
        name: name.to_string(),
        arguments: vec![],
    }
}

/// The head of an equation's side, for t396 (4)'s pairwise test.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Side {
    Sym(String),
    Var,
    Other,
}

/// A predicate pattern: `\top`, `\bottom`, `\ceil`, `\floor`, `\equals`, `\in`, and the
/// connectives over predicates.
fn is_predicate(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::Ceil { .. }
        | Pattern::Floor { .. }
        | Pattern::Equals { .. }
        | Pattern::In { .. } => true,
        Pattern::Not { argument, .. } => is_predicate(argument),
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
            arguments.iter().all(is_predicate)
        }
        Pattern::Implies { left, right, .. } | Pattern::Iff { left, right, .. } => {
            is_predicate(left) && is_predicate(right)
        }
        _ => false,
    }
}

/// A side's head: an application's symbol, a variable, or, through `\and` with predicate
/// operands (kompile's right side `\and{S}(t, \top{S}())`, or `\and(t, P)`), the remaining
/// operand's (KCore's ruling 6 on ENDCHECK, 2026-12-05).
fn side_of(pattern: &Pattern) -> Side {
    match pattern {
        Pattern::Application { symbol, .. } => Side::Sym(symbol.name.clone()),
        Pattern::Variable(_) => Side::Var,
        Pattern::And { arguments, .. } => {
            let rest: Vec<&Pattern> = arguments.iter().filter(|a| !is_predicate(a)).collect();
            match rest.as_slice() {
                [one] => side_of(one),
                _ => Side::Other,
            }
        }
        _ => Side::Other,
    }
}

/// The equation an axiom states, if it is one: `l = r`, under a premise or not.
fn equation_of(pattern: &Pattern) -> Option<(&Pattern, &Pattern)> {
    match pattern {
        Pattern::Forall { body, .. } => equation_of(body),
        Pattern::Equals { left, right, .. } => Some((left, right)),
        Pattern::Implies { right, .. } => match right.as_ref() {
            Pattern::Equals { left, right, .. } => Some((left, right)),
            Pattern::And { arguments, .. } => arguments.iter().find_map(equation_of),
            _ => None,
        },
        _ => None,
    }
}

/// What one priority attribute marks, under row priority-not-a-numeral.
enum Mark {
    Number(i64),
    /// No number (unread-is-50).
    Unread,
    /// A number no sentence names.
    Open,
}

/// kk:t02-step-successors [ruling.kore] (1): priority{}("N"), one string argument of digits
/// alone and no sort parameters, is N in decimal; any other form is kk:t409-priority-not-numeral's.
fn priority_mark(symbol: &Symbol, arguments: &[Pattern], form: PriorityForm) -> Mark {
    let text = match arguments {
        [Pattern::String(s)] if symbol.sort_parameters.is_empty() => Some(s.as_bytes()),
        _ => None,
    };
    let digits = |t: &[u8]| {
        (!t.is_empty() && t.iter().all(u8::is_ascii_digit)).then(|| {
            t.iter().fold(0i64, |n, d| {
                n.saturating_mul(10).saturating_add((d - b'0') as i64)
            })
        })
    };
    if let Some(n) = text.and_then(digits) {
        return Mark::Number(n);
    }
    let signed = text.and_then(|t| match t.split_first() {
        Some((b'+', rest)) => digits(rest),
        Some((b'-', rest)) => digits(rest).map(|n| -n),
        _ => None,
    });
    match form {
        PriorityForm::Policy => match signed {
            Some(n) if n >= 0 => Mark::Number(n),
            _ => Mark::Open,
        },
        PriorityForm::AsInteger => signed.map_or(Mark::Open, Mark::Number),
        PriorityForm::UnreadIs50 => Mark::Unread,
        PriorityForm::Unstated => Mark::Open,
    }
}

/// A rewrite or equation axiom's number from its marks (kk:t02-step-successors [ruling.kore] (1),
/// kk:t12-eq-priority-owise): 50 with no mark, 200 for owise{}(), N for priority{}("N"); two
/// priority numbers by row rule-with-two-priorities, owise beside a number by rows
/// rule-owise-beside-priority (`rule`) and equation-owise-beside-priority. None where the number
/// is open (kk:t409-priority-not-numeral's unstated).
fn number(attributes: &Attributes, reading: &Reading, rule: bool) -> Option<i64> {
    let mut numbers = vec![];
    let mut owise = false;
    for a in &attributes.0 {
        let Pattern::Application { symbol, arguments } = a else {
            continue;
        };
        match symbol.name.as_str() {
            "owise" => owise = true,
            "priority" => match priority_mark(symbol, arguments, reading.priority_form) {
                Mark::Number(n) => numbers.push(n),
                Mark::Unread => {}
                Mark::Open => return None,
            },
            _ => {}
        }
    }
    numbers.sort();
    let stated = match reading.two_priorities {
        TwoPriorities::Smaller => numbers.first(),
        TwoPriorities::Larger => numbers.last(),
    };
    let beside = if rule {
        reading.owise_rule
    } else {
        reading.owise_eq
    };
    Some(match (stated, owise) {
        (None, false) => 50,
        (None, true) => 200,
        (Some(&n), false) => n,
        (Some(&n), true) => match beside {
            OwiseBeside::Least => n.min(200),
            OwiseBeside::Attribute => n,
            OwiseBeside::Owise => 200,
        },
    })
}

/// An ensures conjunct as kk:t03-applied-rule-blocks reads it: \top{S}() or
/// \equals{SortBool{}, S}(e, \dv{SortBool{}}("true")).
fn is_ensures(pattern: &Pattern) -> bool {
    let bool_sort = |s: &Sort| matches!(s, Sort::Application { name, arguments } if name == "SortBool" && arguments.is_empty());
    match pattern {
        Pattern::Top { .. } => true,
        Pattern::Equals {
            operand_sort,
            right,
            ..
        } => {
            bool_sort(operand_sort)
                && matches!(right.as_ref(), Pattern::DomainValue { sort, value } if bool_sort(sort) && value.as_bytes() == b"true")
        }
        _ => false,
    }
}

/// R°, a right side without its ensures (kk:t03-applied-rule-blocks [ruling.kore], App' under
/// undefined-rhs-does-not-block): under the \exists binders at its top, \and(Q, E) with E of the
/// ensures form is Q, a pattern that is no \and is itself, and another \and is open.
fn without_ensures(right: &Pattern) -> Res<Pattern> {
    match right {
        Pattern::Exists {
            sort,
            variable,
            body,
        } => Ok(Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(without_ensures(body)?),
        }),
        Pattern::And { arguments, .. } => match arguments.as_slice() {
            [q, e] if is_ensures(e) => Ok(q.clone()),
            _ => Err("NOT CHECKABLE: t03 undefined-rhs-does-not-block: a right side whose written form does not show its ensures (App' open)".into()),
        },
        other => Ok(other.clone()),
    }
}

/// Whether a set variable occurs in the pattern, free or bound.
fn has_set_variable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Variable(v) => v.kind != VariableKind::Element,
        Pattern::Mu { .. } | Pattern::Nu { .. } => true,
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            variable.kind != VariableKind::Element || has_set_variable(body)
        }
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => arguments.iter().any(has_set_variable),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => has_set_variable(argument),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => has_set_variable(left) || has_set_variable(right),
        _ => false,
    }
}

/// kk:t12-eq-priority-owise's key, read as written: \implies{R}(P, \equals{S,R}(f(T1, ..., Tn),
/// Q)), the application of f the first operand. Its premise, f, the arguments and the \equals.
fn equation_axiom(pattern: &Pattern) -> Option<(&Pattern, &Symbol, &[Pattern], &Pattern)> {
    let Pattern::Implies { left, right, .. } = pattern else {
        return None;
    };
    let Pattern::Equals { left: f, .. } = right.as_ref() else {
        return None;
    };
    let Pattern::Application { symbol, arguments } = f.as_ref() else {
        return None;
    };
    Some((left, symbol, arguments, right))
}

impl Text {
    /// Loads `module` of `definition` and the modules it imports.
    pub fn load(definition: &Definition, module: &str) -> Res<Text> {
        let mut text = Text {
            sorts: vec![],
            decls: BTreeMap::new(),
            axioms: vec![],
            rules: vec![],
            subsorts: vec![],
            families: vec![],
            covers: vec![],
            written_heads: BTreeSet::new(),
            equations: vec![],
            dv_sorts: BTreeSet::new(),
            theory: BTreeMap::new(),
        };
        let mut seen = BTreeSet::new();
        text.read_module(definition, module, &mut seen)?;
        text.analyse()?;
        Ok(text)
    }

    fn read_module(
        &mut self,
        definition: &Definition,
        name: &str,
        seen: &mut BTreeSet<String>,
    ) -> Res<()> {
        if !seen.insert(name.to_string()) {
            return Ok(());
        }
        let module = definition
            .modules
            .iter()
            .find(|m| m.name == name)
            .ok_or_else(|| format!("no module {name}"))?;
        for sentence in &module.sentences {
            match sentence {
                Sentence::Import { module, .. } => self.read_module(definition, module, seen)?,
                Sentence::SortDeclaration {
                    hooked,
                    name,
                    parameters,
                    attributes,
                } => {
                    if !parameters.is_empty() {
                        return Err(format!("parametric sort {name}: out of scope"));
                    }
                    if *hooked || has_attr(attributes, "hook") {
                        // A hooked sort's domain is the hook's (kk:t405-hook-attribute (A)), its
                        // domain values the hook's values, not t440's tokens.
                        match hook_of(attributes) {
                            Some(h) if h == BOOL_SORT => {
                                self.theory.insert(name.clone(), h);
                            }
                            h => {
                                return Err(format!(
                                    "NOT CHECKABLE: unencoded hook {} (sort {name})",
                                    h.unwrap_or_else(|| "<no hook attribute>".into())
                                ));
                            }
                        }
                    } else if has_attr(attributes, "hasDomainValues") {
                        self.dv_sorts.insert(name.clone());
                    }
                    self.sorts.push(name.clone());
                }
                Sentence::SymbolDeclaration {
                    hooked,
                    symbol,
                    argument_sorts,
                    result_sort,
                    attributes,
                } => {
                    let params = symbol
                        .sort_parameters
                        .iter()
                        .map(|s| match s {
                            Sort::Variable(v) => Ok(v.clone()),
                            _ => Err(format!(
                                "symbol {} declares a non-variable sort parameter",
                                symbol.name
                            )),
                        })
                        .collect::<Res<Vec<_>>>()?;
                    let attrs = read_attrs(attributes, *hooked);
                    if attrs.hooked || attrs.hook.is_some() {
                        match &attrs.hook {
                            Some(h) if BOOL_OPS.iter().any(|(n, _)| n == h) => {}
                            h => {
                                return Err(format!(
                                    "NOT CHECKABLE: unencoded hook {} (symbol {})",
                                    h.clone().unwrap_or_else(|| "<no hook attribute>".into()),
                                    symbol.name
                                ));
                            }
                        }
                    }
                    self.decls.insert(
                        symbol.name.clone(),
                        Decl {
                            params,
                            args: argument_sorts.clone(),
                            result: result_sort.clone(),
                            attrs,
                        },
                    );
                }
                Sentence::AliasDeclaration { alias, .. } => {
                    return Err(format!("alias {}: out of scope", alias.name));
                }
                Sentence::Axiom {
                    parameters,
                    pattern,
                    attributes,
                } => match pattern.as_ref() {
                    // A simplification is a claim (kk:t217-simp-ens): no sentence of the theory,
                    // a rewrite one included (kk:t02-step-successors [ruling.kore] (2)).
                    _ if has_attr(attributes, "simplification") => {}
                    Pattern::Rewrites { sort, left, right } => self.rules.push(Rule {
                        sort: sort.clone(),
                        left: left.as_ref().clone(),
                        right: right.as_ref().clone(),
                        attributes: attributes.clone(),
                    }),
                    _ => self.axioms.push((
                        parameters.clone(),
                        pattern.as_ref().clone(),
                        attributes.clone(),
                    )),
                },
                // A claim is no sentence of the theory.
                Sentence::Claim { .. } => {}
            }
        }
        Ok(())
    }

    fn analyse(&mut self) -> Res<()> {
        let none = BTreeMap::new();
        for (_, pattern, attributes) in &self.axioms {
            if let Some(Pattern::Application { symbol, .. }) = attr_named(attributes, "subsort") {
                let [low, high] = symbol.sort_parameters.as_slice() else {
                    return Err("subsort attribute without two sorts".into());
                };
                self.subsorts
                    .push((sort_name(low, &none)?, sort_name(high, &none)?));
            }
            if let Some((left, right)) = equation_of(pattern) {
                if let Pattern::Application { symbol, .. } = left {
                    self.written_heads.insert(symbol.name.clone());
                }
                self.equations.push((
                    side_of(left),
                    side_of(right),
                    matches!(right, Pattern::Bottom { .. }),
                ));
            }
            if let Some(Pattern::Application { arguments, .. }) =
                attr_named(attributes, "symbol-overload")
            {
                let members = arguments
                    .iter()
                    .map(|a| match a {
                        Pattern::Application { symbol, .. } => Ok((symbol.name.clone(), vec![])),
                        _ => Err("symbol-overload argument is no symbol".to_string()),
                    })
                    .collect::<Res<BTreeSet<Key>>>()?;
                self.families.push(members);
                let Some((Pattern::Application { symbol, arguments }, _)) = equation_of(pattern)
                else {
                    return Err("overload axiom is no equation at an application".into());
                };
                let mut positions = vec![];
                for argument in arguments {
                    positions.push(match argument {
                        Pattern::Application {
                            symbol: inj,
                            arguments,
                        } if arguments.len() == 1 => {
                            let params = inj
                                .sort_parameters
                                .iter()
                                .map(|s| sort_name(s, &none))
                                .collect::<Res<Vec<_>>>()?;
                            Some((inj.name.clone(), params))
                        }
                        Pattern::Variable(_) => None,
                        _ => return Err("overload axiom argument of another shape".into()),
                    });
                }
                self.covers.push(Cover {
                    general: (symbol.name.clone(), vec![]),
                    positions,
                });
            }
        }
        // A hooked symbol is its library operation only at the library's sorts (kk:t405-hook-attribute
        // (A)); and no constructor{}() symbol into a hooked sort is encoded, its domain being the
        // hook's alone.
        for (name, d) in &self.decls {
            let bool_sort = |s: &Sort| {
                sort_name(s, &none)
                    .is_ok_and(|n| self.theory.get(&n).is_some_and(|h| h == BOOL_SORT))
            };
            if let Some(h) = &d.attrs.hook {
                let arity = BOOL_OPS.iter().find(|(n, _)| n == h).map(|(_, k)| *k);
                if !d.params.is_empty()
                    || Some(d.args.len()) != arity
                    || !d.args.iter().all(bool_sort)
                    || !bool_sort(&d.result)
                {
                    return Err(format!(
                        "NOT CHECKABLE: unencoded hook {h} at sorts other than the library's (symbol {name})"
                    ));
                }
            } else if d.attrs.constructor
                && sort_name(&d.result, &none).is_ok_and(|n| self.theory.contains_key(&n))
            {
                return Err(format!(
                    "NOT CHECKABLE: a non-hooked constructor{{}}() symbol {name} into a hooked sort"
                ));
            }
        }
        // Families sharing a member are one family.
        let mut merged: Vec<BTreeSet<Key>> = vec![];
        for family in std::mem::take(&mut self.families) {
            let mut family = family;
            merged.retain(|other| {
                if other.is_disjoint(&family) {
                    true
                } else {
                    family.extend(other.iter().cloned());
                    false
                }
            });
            merged.push(family);
        }
        self.families = merged;
        for (a, b) in &self.subsorts {
            if self.subsorts.iter().any(|(c, _)| c == b) {
                return Err(format!(
                    "subsort chain {a} < {b} < …: the injection triangle is not encoded"
                ));
            }
        }
        Ok(())
    }

    fn in_family(&self, name: &str) -> bool {
        self.families
            .iter()
            .any(|f| f.iter().any(|(n, _)| n == name))
    }

    /// The registry's policy meet-closed-family (kk:t407-overload-uncovered [default]): the family
    /// is closed under meets when, for every two members and every tuple of sorts below both
    /// members' argument sorts, some member's argument sorts lie between that tuple and both. A
    /// member this cannot read (sort parameters, another arity) makes the family not closed: the
    /// test then takes the weaker pick, as the policy's own reason allows.
    fn meet_closed(&self, family: &BTreeSet<Key>) -> bool {
        let none = BTreeMap::new();
        let leq = |a: &str, b: &str| a == b || self.subsorts.iter().any(|(l, h)| l == a && h == b);
        let mut args: Vec<Vec<String>> = vec![];
        for (name, _) in family {
            let Some(d) = self.decls.get(name) else {
                return false;
            };
            let Ok(a) = d
                .args
                .iter()
                .map(|s| sort_name(s, &none))
                .collect::<Res<Vec<_>>>()
            else {
                return false;
            };
            args.push(a);
        }
        if args.iter().any(|a| a.len() != args[0].len()) {
            return false;
        }
        for (i, a1) in args.iter().enumerate() {
            for a2 in &args[i + 1..] {
                let lower: Vec<Vec<&String>> = a1
                    .iter()
                    .zip(a2)
                    .map(|(x, y)| {
                        self.sorts
                            .iter()
                            .filter(|s| leq(s, x) && leq(s, y))
                            .collect()
                    })
                    .collect();
                let sizes: Vec<usize> = lower.iter().map(|l| l.len()).collect();
                for t in tuples(&sizes) {
                    let low: Vec<&String> =
                        t.iter().enumerate().map(|(k, &j)| lower[k][j]).collect();
                    let between = args.iter().any(|m| {
                        (0..m.len())
                            .all(|k| leq(low[k], &m[k]) && leq(&m[k], &a1[k]) && leq(&m[k], &a2[k]))
                    });
                    if !between {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Whether the row of `point` (a registry entry's tag) can bear on this text: the sweep varies
    /// a point only where it can. t03 bears where a rewrite axiom stands, t409 to t425 where
    /// a priority or owise mark is written; t464 and t801 only at a symbol in their scope.
    pub fn bears(&self, point: &str) -> bool {
        let marked = |attributes: &Attributes| {
            attributes.0.iter().any(|a| {
                matches!(a, Pattern::Application { symbol, .. } if symbol.name == "priority" || symbol.name == "owise")
            })
        };
        let any_marked = self.rules.iter().any(|r| marked(&r.attributes))
            || self.axioms.iter().any(|(_, _, a)| marked(a));
        match point {
            "t407" => !self.families.is_empty(),
            "t03" => !self.rules.is_empty(),
            "t409" | "t410" | "t424" | "t425" => any_marked,
            "t464" => self
                .decls
                .values()
                .any(|d| d.attrs.total && !d.attrs.function),
            "t801" => self
                .decls
                .values()
                .any(|d| d.attrs.injective && d.attrs.function && !d.attrs.anywhere),
            _ => true,
        }
    }

    fn has_law_attribute(attrs: &Attrs) -> bool {
        attrs.assoc || attrs.comm || attrs.idem || attrs.unit.is_some()
    }

    /// Heads the left side of a no-claim equation of the theory, written or added by a
    /// convention keyed on an attribute.
    fn equation_head(&self, name: &str, reading: &Reading) -> bool {
        self.written_heads.contains(name)
            || (reading.attribute_laws
                && self
                    .decls
                    .get(name)
                    .is_some_and(|d| Self::has_law_attribute(&d.attrs)))
    }

    /// kk:t396-ctor-attribute-alone's no confusion reaches a constructor{}() symbol, whatever
    /// else it carries, outside every overload family ((4), member bullet).
    fn ctor_candidate(&self, name: &str) -> bool {
        self.decls
            .get(name)
            .is_some_and(|d| d.attrs.constructor && !self.in_family(name))
    }

    /// Row constructor-attribute-meaning: whether the reading states c's no confusion at all
    /// (stated-laws-only's pairwise withholding is [`Text::withheld`]).
    fn constructor_scope(&self, name: &str, reading: &Reading) -> bool {
        self.ctor_candidate(name)
            && (reading.ctor != CtorMeaning::ConstructorsUnlessEquated
                || !self.equation_head(name, reading))
    }

    fn is_ctor(&self, name: &str) -> bool {
        self.decls.get(name).is_some_and(|d| d.attrs.constructor)
    }

    /// kk:t396-ctor-attribute-alone (4)'s pairwise test, for stated-laws-only: the pairs whose
    /// distinctness (or, a symbol with itself, injectivity) a no-claim equation withholds, and
    /// the symbols withheld against every constructor (a variable side). The equations are the
    /// written ones and the laws kk:t100-ctor-unit and kk:t406 add (unit and idem: a variable
    /// side; assoc and comm: the symbol on both sides).
    fn withheld(&self, reading: &Reading) -> (BTreeSet<(String, String)>, BTreeSet<String>) {
        let mut eqs = self.equations.clone();
        if reading.attribute_laws {
            for (n, d) in &self.decls {
                let s = Side::Sym(n.clone());
                if d.attrs.unit.is_some() || d.attrs.idem {
                    eqs.push((s.clone(), Side::Var, false));
                }
                if d.attrs.assoc || d.attrs.comm {
                    eqs.push((s.clone(), s, false));
                }
            }
        }
        let mut pairs = BTreeSet::new();
        let mut every = BTreeSet::new();
        for (l, r, _) in &eqs {
            let ok = |s: &Side| match s {
                Side::Sym(n) => self.is_ctor(n),
                Side::Var => true,
                Side::Other => false,
            };
            if !ok(l) || !ok(r) {
                continue;
            }
            match (l, r) {
                (Side::Sym(a), Side::Sym(b)) => {
                    pairs.insert((a.clone(), b.clone()));
                    pairs.insert((b.clone(), a.clone()));
                }
                (Side::Sym(a), Side::Var) | (Side::Var, Side::Sym(a)) => {
                    every.insert(a.clone());
                }
                _ => {}
            }
        }
        (pairs, every)
    }

    /// kk:t400-ctor-functional [ruling.kore] (3)'s reader's test: a symbol sentence of result
    /// other than SortK carrying none of function, sortInjection, anywhere, macro, macro-rec,
    /// alias, alias-rec. It does not read constructor{}().
    fn t400_selected(&self, name: &str) -> bool {
        self.decls.get(name).is_some_and(|d| {
            !matches!(&d.result, Sort::Application { name, .. } if name == "SortK")
                && !d.attrs.function
                && !d.attrs.sort_injection
                && !d.attrs.anywhere
                && !d.attrs.macro_like
        })
    }

    /// kk:t401-inj-ctor-distinct [ruling.kore] (4)'s scope test: none of function,
    /// sortInjection, anywhere, macro, macro-rec, alias, alias-rec, idem, unit; named by no
    /// symbol-overload{}() attribute.
    fn injection_apart_scope(&self, name: &str) -> bool {
        self.decls.get(name).is_some_and(|d| {
            !d.attrs.function
                && !d.attrs.sort_injection
                && !d.attrs.anywhere
                && !d.attrs.macro_like
                && !d.attrs.idem
                && d.attrs.unit.is_none()
                && !self.in_family(name)
        })
    }

    /// The constructor{}() symbols whose terms a written sentence gives no value, for
    /// stated-laws-only (KCore's ruling 2 on ENDCHECK, 2026-12-05): `\not\ceil(t)`,
    /// `\equals(t, \bottom)` or `\equals(\bottom, t)`, or a bare `\not(t)`, each possibly under
    /// `\implies(\top, ·)`, with `t` headed by a constructor{}() symbol. Another written sentence
    /// that puts a constructor term under `\not` or in an `\implies` premise may deny its value
    /// as well: the text is then NOT CHECKABLE under stated-laws-only, except at the two shapes
    /// that deny an overlap only, `\not(\and(c(…), d(…)))` with two different heads and the
    /// one way `\implies(\and(c(…), c(…)), c(…))`.
    fn no_value_heads(&self) -> Res<BTreeSet<String>> {
        let ctor_head = |p: &Pattern| match p {
            Pattern::Application { symbol, .. } if self.is_ctor(&symbol.name) => {
                Some(symbol.name.clone())
            }
            _ => None,
        };
        let mut out = BTreeSet::new();
        for (_, pattern, _) in &self.axioms {
            let body = match pattern {
                Pattern::Implies { left, right, .. }
                    if matches!(left.as_ref(), Pattern::Top { .. }) =>
                {
                    right.as_ref()
                }
                p => p,
            };
            let denied = match body {
                Pattern::Not { argument, .. } => match argument.as_ref() {
                    Pattern::Ceil { argument, .. } => ctor_head(argument),
                    a => ctor_head(a),
                },
                Pattern::Equals { left, right, .. } => match (left.as_ref(), right.as_ref()) {
                    (t, Pattern::Bottom { .. }) | (Pattern::Bottom { .. }, t) => ctor_head(t),
                    _ => None,
                },
                _ => None,
            };
            if let Some(c) = denied {
                out.insert(c);
                continue;
            }
            let overlap_only = match body {
                Pattern::Not { argument, .. } => match argument.as_ref() {
                    Pattern::And { arguments, .. } => match arguments.as_slice() {
                        [Pattern::Application { symbol: a, .. }, Pattern::Application { symbol: b, .. }] => {
                            a.name != b.name
                        }
                        _ => false,
                    },
                    _ => false,
                },
                Pattern::Implies { left, right, .. } => match (left.as_ref(), right.as_ref()) {
                    (
                        Pattern::And { arguments, .. },
                        Pattern::Application { symbol: c, .. },
                    ) => {
                        arguments.len() == 2
                            && arguments.iter().all(|a| {
                                matches!(a, Pattern::Application { symbol, .. } if symbol.name == c.name)
                            })
                    }
                    _ => false,
                },
                _ => false,
            };
            if !overlap_only && self.ctor_term_guarded(pattern, false) {
                return Err(
                    "NOT CHECKABLE: t396 stated-laws-only: a written sentence puts a constructor term under \\not or in an \\implies premise in a form that may deny its value".into(),
                );
            }
        }
        Ok(out)
    }

    /// Whether a constructor{}() term occurs under `\not` or in an `\implies` premise.
    fn ctor_term_guarded(&self, pattern: &Pattern, guarded: bool) -> bool {
        match pattern {
            Pattern::Application { symbol, arguments } => {
                (guarded && self.is_ctor(&symbol.name))
                    || arguments.iter().any(|a| self.ctor_term_guarded(a, guarded))
            }
            Pattern::Not { argument, .. } => self.ctor_term_guarded(argument, true),
            Pattern::Implies { left, right, .. } => {
                self.ctor_term_guarded(left, true) || self.ctor_term_guarded(right, guarded)
            }
            Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
                arguments.iter().any(|a| self.ctor_term_guarded(a, guarded))
            }
            Pattern::Iff { left, right, .. } => {
                self.ctor_term_guarded(left, true) || self.ctor_term_guarded(right, true)
            }
            Pattern::Ceil { argument, .. } | Pattern::Floor { argument, .. } => {
                self.ctor_term_guarded(argument, guarded)
            }
            Pattern::Equals { left, right, .. } | Pattern::In { left, right, .. } => {
                self.ctor_term_guarded(left, guarded) || self.ctor_term_guarded(right, guarded)
            }
            Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => {
                self.ctor_term_guarded(body, guarded)
            }
            _ => false,
        }
    }

    fn sort_injection_count(&self) -> usize {
        self.decls
            .values()
            .filter(|d| d.attrs.sort_injection)
            .count()
    }
}

/// One relation: a symbol instance's argument sorts, result sort, tuples and table.
struct Rel {
    args: Vec<String>,
    result: String,
    tuples: Vec<Vec<usize>>,
    /// `table[t][e]`: the result element `e` is among the elements the application at tuple `t`
    /// denotes.
    table: Vec<Vec<Bool>>,
}

/// The theory of a text under a reading, encoded at a bound.
pub struct Theory<'t> {
    text: &'t Text,
    reading: Reading,
    bound: usize,
    active: BTreeMap<String, Vec<Bool>>,
    rels: BTreeMap<Key, Rel>,
    constraints: Vec<Bool>,
    /// What the encoding states and leaves out, printed with every model.
    pub notes: Vec<String>,
}

type Env = BTreeMap<String, (String, usize)>;

fn and(values: &[Bool]) -> Bool {
    match values.len() {
        0 => Bool::from_bool(true),
        1 => values[0].clone(),
        _ => Bool::and(values),
    }
}

fn or(values: &[Bool]) -> Bool {
    match values.len() {
        0 => Bool::from_bool(false),
        1 => values[0].clone(),
        _ => Bool::or(values),
    }
}

fn is_false(b: &Bool) -> bool {
    b.as_bool() == Some(false)
}

fn tuples(sizes: &[usize]) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for &n in sizes {
        out = out
            .into_iter()
            .flat_map(|t| (0..n).map(move |i| [t.clone(), vec![i]].concat()))
            .collect();
    }
    out
}

fn free_variables(pattern: &Pattern, bound: &mut Vec<String>, out: &mut BTreeMap<String, Sort>) {
    match pattern {
        Pattern::Variable(Variable { name, sort, .. }) => {
            if !bound.contains(name) {
                out.insert(name.clone(), sort.clone());
            }
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            bound.push(variable.name.clone());
            free_variables(body, bound, out);
            bound.pop();
        }
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => {
            arguments.iter().for_each(|a| free_variables(a, bound, out))
        }
        Pattern::Not { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => free_variables(argument, bound, out),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            free_variables(left, bound, out);
            free_variables(right, bound, out);
        }
        _ => {}
    }
}

impl<'t> Theory<'t> {
    /// Encodes the theory of `text` under `reading` with every carrier at most `bound`, reading
    /// the symbol instances that `extra` patterns (the start, the answer) use as well.
    pub fn new(
        text: &'t Text,
        reading: Reading,
        bound: usize,
        extra: &[&Pattern],
    ) -> Res<Theory<'t>> {
        let mut theory = Theory {
            text,
            reading,
            bound,
            active: BTreeMap::new(),
            rels: BTreeMap::new(),
            constraints: vec![],
            notes: vec![],
        };
        if bound < 2 && !text.theory.is_empty() {
            return Err("a bound below 2 holds no Bool carrier".into());
        }
        for sort in &text.sorts {
            if text.theory.contains_key(sort) {
                // Bool's carrier: exactly true (0) and false (1).
                let flags = (0..bound).map(|i| Bool::from_bool(i < 2)).collect();
                theory.active.insert(sort.clone(), flags);
                continue;
            }
            let flags: Vec<Bool> = (0..bound)
                .map(|i| {
                    if i == 0 {
                        Bool::from_bool(true)
                    } else {
                        Bool::new_const(format!("active|{sort}|{i}"))
                    }
                })
                .collect();
            for i in 1..bound {
                theory.constraints.push(flags[i].implies(&flags[i - 1]));
            }
            theory.active.insert(sort.clone(), flags);
        }
        theory
            .active
            .insert(PARAM_SORT.to_string(), vec![Bool::from_bool(true)]);
        // The instances: every declared symbol without sort parameters, the injections of the
        // subsort pairs, and every instance a sentence or an extra pattern applies.
        let mut keys: BTreeSet<Key> = text
            .decls
            .iter()
            .filter(|(_, d)| d.params.is_empty())
            .map(|(n, _)| (n.clone(), vec![]))
            .collect();
        let injection = text
            .decls
            .iter()
            .find(|(_, d)| d.params.len() == 2 && has_sort_injection(d))
            .map(|(n, _)| n);
        if let Some(inj) = injection {
            for (low, high) in &text.subsorts {
                keys.insert((inj.clone(), vec![low.clone(), high.clone()]));
            }
        }
        // t396 (14): one generator per instance of a sort-parametric constructor{}()
        // declaration, over the declared sorts.
        for (n, d) in &text.decls {
            if d.attrs.constructor && !d.params.is_empty() && !d.attrs.sort_injection {
                for inst in tuples(&vec![text.sorts.len(); d.params.len()]) {
                    keys.insert((
                        n.clone(),
                        inst.iter().map(|&i| text.sorts[i].clone()).collect(),
                    ));
                }
            }
        }
        for (params, pattern, _) in &text.axioms {
            collect_instances(pattern, &param_subst(params), &mut keys)?;
        }
        for rule in &text.rules {
            collect_instances(&rule.left, &BTreeMap::new(), &mut keys)?;
            collect_instances(&rule.right, &BTreeMap::new(), &mut keys)?;
        }
        for p in extra {
            collect_instances(p, &BTreeMap::new(), &mut keys)?;
        }
        for key in keys {
            theory.add_relation(key)?;
        }
        theory.hooks()?;
        theory.rule_forms()?;
        theory.written()?;
        theory.conventions()?;
        Ok(theory)
    }

    /// Every rewrite axiom in a form kk:t02-step-successors's conventions read, whatever the end
    /// (a nomodel end included): no set variable (the closure then has no stated form,
    /// kk:t411-rewrite-free-set-variable), no right-side variable its left side lacks, a sort
    /// without parameters, and sides the encoding evaluates. Anything else is NOT CHECKABLE
    /// (rewrite-form), never skipped.
    fn rule_forms(&self) -> Res<()> {
        let none = BTreeMap::new();
        let form = |why: String| format!("NOT CHECKABLE: rewrite-form: {why}");
        let refuse = |why: String| Err(form(why));
        for rule in &self.text.rules {
            if has_set_variable(&rule.left) || has_set_variable(&rule.right) {
                return refuse(
                    "a rewrite axiom with a set variable (kk:t411-rewrite-free-set-variable)"
                        .into(),
                );
            }
            if let Err(e) = sort_name(&rule.sort, &none) {
                return refuse(e);
            }
            let mut fl = BTreeMap::new();
            free_variables(&rule.left, &mut vec![], &mut fl);
            let mut fr = BTreeMap::new();
            free_variables(&rule.right, &mut vec![], &mut fr);
            if fr.keys().any(|k| !fl.contains_key(k)) {
                return refuse("a rule's right side has a variable its left side lacks".into());
            }
            let valuations = self.valuations(&fl, &none).map_err(form)?;
            if let Some((env, _)) = valuations.first() {
                self.eval(&rule.left, &none, env).map_err(form)?;
                self.eval(&rule.right, &none, env).map_err(form)?;
            }
        }
        Ok(())
    }

    fn add_relation(&mut self, key: Key) -> Res<()> {
        let (args, result) = if key.0 == DV {
            (vec![], key.1[0].clone())
        } else {
            let decl = self
                .text
                .decls
                .get(&key.0)
                .ok_or_else(|| format!("undeclared symbol {}", key.0))?;
            let subst: BTreeMap<String, String> = decl
                .params
                .iter()
                .cloned()
                .zip(key.1.iter().cloned())
                .collect();
            let args = decl
                .args
                .iter()
                .map(|s| sort_name(s, &subst))
                .collect::<Res<Vec<_>>>()?;
            (args, sort_name(&decl.result, &subst)?)
        };
        for s in args.iter().chain([&result]) {
            if !self.active.contains_key(s) || s == PARAM_SORT {
                return Err(format!("symbol {} at undeclared sort {s}", key.0));
            }
        }
        let sizes: Vec<usize> = args.iter().map(|_| self.bound).collect();
        let tuples = tuples(&sizes);
        let mut table = vec![];
        for t in &tuples {
            let guard = self.tuple_active(&args, t);
            let mut row = vec![];
            for e in 0..self.bound {
                let b = Bool::new_const(format!("{}{:?}|{t:?}|{e}", key.0, key.1));
                // Only active arguments and results are related.
                self.constraints
                    .push(b.implies(and(&[guard.clone(), self.active[&result][e].clone()])));
                row.push(b);
            }
            table.push(row);
        }
        self.rels.insert(
            key,
            Rel {
                args,
                result,
                tuples,
                table,
            },
        );
        Ok(())
    }

    /// The hooked sorts' domain values and the hooked symbols, pinned to the library's values: a
    /// `\dv` of Bool is true (element 0) or false (element 1), a BOOL hook its truth function at
    /// every pair of truth values ([`BOOL_OPS`]). Any other `\dv` at a hooked sort is NOT
    /// CHECKABLE.
    fn hooks(&mut self) -> Res<()> {
        let truth = [
            format!("{:?}", k_rust_kore::kore::ast::KoreString::from("true")),
            format!("{:?}", k_rust_kore::kore::ast::KoreString::from("false")),
        ];
        let mut out = vec![];
        let mut pinned = vec![];
        for (key, rel) in &self.rels {
            if key.0 == DV {
                if !self.text.theory.contains_key(&rel.result) {
                    continue;
                }
                let Some(v) = truth.iter().position(|t| *t == key.1[1]) else {
                    return Err(format!(
                        "NOT CHECKABLE: unencoded hook {BOOL_SORT} domain value {} (sort {})",
                        key.1[1], rel.result
                    ));
                };
                for (e, cell) in rel.table[0].iter().enumerate() {
                    out.push(if e == v { cell.clone() } else { cell.not() });
                }
                continue;
            }
            let Some(hook) = &self.text.decls[&key.0].attrs.hook else {
                continue;
            };
            pinned.push(key.0.clone());
            for (t, tuple) in rel.tuples.iter().enumerate() {
                if tuple.iter().any(|&i| i >= 2) {
                    continue; // inactive arguments: no element, by add_relation
                }
                let args: Vec<bool> = tuple.iter().map(|&i| i == 0).collect();
                let v = if bool_op(hook, &args) { 0 } else { 1 };
                for (e, cell) in rel.table[t].iter().enumerate() {
                    out.push(if e == v { cell.clone() } else { cell.not() });
                }
            }
        }
        self.constraints.extend(out);
        if !self.text.theory.is_empty() {
            self.notes.push(format!(
                "hooked: {:?} as {{true, false}}; BOOL hooks pinned (kk:t405-hook-attribute (A), domains.md:1105-1129): {pinned:?}",
                self.text.theory.keys().collect::<Vec<_>>()
            ));
        }
        Ok(())
    }

    fn tuple_active(&self, sorts: &[String], tuple: &[usize]) -> Bool {
        let parts: Vec<Bool> = sorts
            .iter()
            .zip(tuple)
            .map(|(s, &i)| self.active[s][i].clone())
            .collect();
        and(&parts)
    }

    fn size(&self, sort: &str) -> usize {
        if sort == PARAM_SORT { 1 } else { self.bound }
    }

    /// The denotation of `pattern` under `env`: its sort and one Boolean per carrier element.
    fn eval(
        &self,
        pattern: &Pattern,
        subst: &BTreeMap<String, String>,
        env: &Env,
    ) -> Res<(String, Vec<Bool>)> {
        Ok(match pattern {
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name,
                sort,
            }) => {
                let sort = sort_name(sort, subst)?;
                let (vs, i) = env
                    .get(name)
                    .ok_or_else(|| format!("unvalued variable {name}"))?;
                if *vs != sort {
                    return Err(format!("variable {name} at two sorts"));
                }
                let den = (0..self.size(&sort))
                    .map(|e| Bool::from_bool(e == *i))
                    .collect();
                (sort, den)
            }
            Pattern::Application { symbol, arguments } => {
                let key = instance_key(symbol, subst)?;
                let rel = self
                    .rels
                    .get(&key)
                    .ok_or_else(|| format!("no relation for {key:?}"))?;
                let dens = arguments
                    .iter()
                    .map(|a| Ok(self.eval(a, subst, env)?.1))
                    .collect::<Res<Vec<_>>>()?;
                let mut den = vec![vec![]; self.size(&rel.result)];
                for (t, tuple) in rel.tuples.iter().enumerate() {
                    let parts: Vec<Bool> = tuple
                        .iter()
                        .enumerate()
                        .map(|(k, &i)| dens[k][i].clone())
                        .collect();
                    if parts.iter().any(is_false) {
                        continue;
                    }
                    let args = and(&parts);
                    for (e, cell) in den.iter_mut().enumerate() {
                        cell.push(and(&[args.clone(), rel.table[t][e].clone()]));
                    }
                }
                (rel.result.clone(), den.iter().map(|c| or(c)).collect())
            }
            Pattern::DomainValue { sort, value } => {
                let key = dv_key(sort, value, subst)?;
                let rel = self
                    .rels
                    .get(&key)
                    .ok_or_else(|| format!("no relation for {key:?}"))?;
                (rel.result.clone(), rel.table[0].clone())
            }
            Pattern::Top { sort } => {
                let sort = sort_name(sort, subst)?;
                let den = self.active[&sort].clone();
                (sort, den)
            }
            Pattern::Bottom { sort } => {
                let sort = sort_name(sort, subst)?;
                (sort.clone(), vec![Bool::from_bool(false); self.size(&sort)])
            }
            Pattern::And { sort, arguments } | Pattern::Or { sort, arguments } => {
                let sort = sort_name(sort, subst)?;
                let dens = arguments
                    .iter()
                    .map(|a| Ok(self.eval(a, subst, env)?.1))
                    .collect::<Res<Vec<_>>>()?;
                let conj = matches!(pattern, Pattern::And { .. });
                let den = (0..self.size(&sort))
                    .map(|e| {
                        let col: Vec<Bool> = dens.iter().map(|d| d[e].clone()).collect();
                        if conj {
                            and(&[self.active[&sort][e].clone(), and(&col)])
                        } else {
                            or(&col)
                        }
                    })
                    .collect();
                (sort, den)
            }
            Pattern::Not { sort, argument } => {
                let sort = sort_name(sort, subst)?;
                let (_, d) = self.eval(argument, subst, env)?;
                let den = d
                    .iter()
                    .enumerate()
                    .map(|(e, x)| and(&[x.not(), self.active[&sort][e].clone()]))
                    .collect();
                (sort, den)
            }
            Pattern::Implies { sort, left, right } | Pattern::Iff { sort, left, right } => {
                let sort = sort_name(sort, subst)?;
                let (_, l) = self.eval(left, subst, env)?;
                let (_, r) = self.eval(right, subst, env)?;
                let iff = matches!(pattern, Pattern::Iff { .. });
                let den = (0..self.size(&sort))
                    .map(|e| {
                        let v = if iff {
                            l[e].iff(&r[e])
                        } else {
                            l[e].implies(&r[e])
                        };
                        and(&[v, self.active[&sort][e].clone()])
                    })
                    .collect();
                (sort, den)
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
                if variable.kind != VariableKind::Element {
                    return Err("set variable: out of scope".into());
                }
                let sort = sort_name(sort, subst)?;
                let vs = sort_name(&variable.sort, subst)?;
                let exists = matches!(pattern, Pattern::Exists { .. });
                let mut cols = vec![vec![]; self.size(&sort)];
                for v in 0..self.size(&vs) {
                    let mut inner = env.clone();
                    inner.insert(variable.name.clone(), (vs.clone(), v));
                    let (_, d) = self.eval(body, subst, &inner)?;
                    let a = self.active[&vs][v].clone();
                    for (e, col) in cols.iter_mut().enumerate() {
                        col.push(if exists {
                            and(&[a.clone(), d[e].clone()])
                        } else {
                            a.implies(&d[e])
                        });
                    }
                }
                let den = cols
                    .iter()
                    .enumerate()
                    .map(|(e, c)| {
                        if exists {
                            or(c)
                        } else {
                            and(&[and(c), self.active[&sort][e].clone()])
                        }
                    })
                    .collect();
                (sort, den)
            }
            Pattern::Ceil {
                result_sort,
                argument,
                ..
            }
            | Pattern::Floor {
                result_sort,
                argument,
                ..
            } => {
                let sort = sort_name(result_sort, subst)?;
                let (os, d) = self.eval(argument, subst, env)?;
                let b = if matches!(pattern, Pattern::Ceil { .. }) {
                    or(&d)
                } else {
                    let parts: Vec<Bool> = d
                        .iter()
                        .enumerate()
                        .map(|(e, x)| self.active[&os][e].implies(x))
                        .collect();
                    and(&parts)
                };
                self.predicate(sort, b)
            }
            Pattern::Equals {
                result_sort,
                left,
                right,
                ..
            }
            | Pattern::In {
                result_sort,
                left,
                right,
                ..
            } => {
                let sort = sort_name(result_sort, subst)?;
                let (_, l) = self.eval(left, subst, env)?;
                let (_, r) = self.eval(right, subst, env)?;
                let b = if matches!(pattern, Pattern::Equals { .. }) {
                    and(&l.iter().zip(&r).map(|(a, b)| a.iff(b)).collect::<Vec<_>>())
                } else {
                    or(&l
                        .iter()
                        .zip(&r)
                        .map(|(a, b)| and(&[a.clone(), b.clone()]))
                        .collect::<Vec<_>>())
                };
                self.predicate(sort, b)
            }
            other => return Err(format!("construct out of scope: {}", construct_name(other))),
        })
    }

    fn predicate(&self, sort: String, b: Bool) -> (String, Vec<Bool>) {
        let den = self.active[&sort]
            .iter()
            .map(|a| and(&[a.clone(), b.clone()]))
            .collect();
        (sort, den)
    }

    /// The constraint that `pattern` denotes the whole carrier at every valuation of its free
    /// variables.
    fn holds(&self, pattern: &Pattern, subst: &BTreeMap<String, String>) -> Res<Bool> {
        let mut fv = BTreeMap::new();
        free_variables(pattern, &mut vec![], &mut fv);
        let mut parts = vec![];
        for (env, guard) in self.valuations(&fv, subst)? {
            let (sort, den) = self.eval(pattern, subst, &env)?;
            let all: Vec<Bool> = den
                .iter()
                .enumerate()
                .map(|(e, d)| self.active[&sort][e].implies(d))
                .collect();
            parts.push(guard.implies(and(&all)));
        }
        Ok(and(&parts))
    }

    fn valuations(
        &self,
        fv: &BTreeMap<String, Sort>,
        subst: &BTreeMap<String, String>,
    ) -> Res<Vec<(Env, Bool)>> {
        let names: Vec<&String> = fv.keys().collect();
        let sorts = fv
            .values()
            .map(|s| sort_name(s, subst))
            .collect::<Res<Vec<_>>>()?;
        let sizes: Vec<usize> = sorts.iter().map(|s| self.size(s)).collect();
        Ok(tuples(&sizes)
            .into_iter()
            .map(|t| {
                let env: Env = names
                    .iter()
                    .zip(&sorts)
                    .zip(&t)
                    .map(|((n, s), &i)| ((*n).clone(), (s.clone(), i)))
                    .collect();
                (env, self.tuple_active(&sorts, &t))
            })
            .collect())
    }

    fn written(&mut self) -> Res<()> {
        let mut out = vec![];
        let mut weakened = vec![];
        for (i, (params, pattern, _)) in self.text.axioms.iter().enumerate() {
            let subst = param_subst(params);
            // kk:t400-ctor-functional [ruling.kore] (1), (4): under at-least-one, a written
            // one-value axiom of a symbol the reader's test selects keeps its at-least part.
            if self.reading.value_count == ValueCount::AtLeastOne
                && let Some(symbol) = one_value_form(pattern)
                && self.text.t400_selected(&symbol.name)
            {
                let key = instance_key(symbol, &subst)?;
                out.push(self.ceil_all(&key));
                weakened.push(symbol.name.clone());
                continue;
            }
            if let Some(restricted) = self.restricted_equation(i)? {
                out.push(restricted);
                continue;
            }
            out.push(self.holds(pattern, &subst)?);
        }
        if !weakened.is_empty() {
            self.notes.push(format!(
                "t400 at-least-one: written one-value axioms read as their at-least part (the at-most part an erratum): {weakened:?}"
            ));
        }
        self.constraints.extend(out);
        self.notes.push(format!(
            "written: {} axioms, every one at every valuation (k-rust-a8's ruling 3 of 2026-12-03); {} rewrite rules",
            self.text.axioms.len(),
            self.text.rules.len()
        ));
        Ok(())
    }

    /// kk:t12-eq-priority-owise: an equation axiom of f of number p holds as
    /// \implies(\and(P, \not(A_p)), \equals(f(T1, ..., Tn), Q)), A_p the disjunction over f's other
    /// equation axioms of a smaller number of \exists x'. \and(P', \in(T1, T1'), ..., \in(Tn, Tn')),
    /// read through their written premises. None where the axiom is no equation axiom or no sibling
    /// has a smaller number: the written form holds.
    fn restricted_equation(&self, i: usize) -> Res<Option<Bool>> {
        let open = || {
            Err("NOT CHECKABLE: t409: an equation's number is open (kk:t409-priority-not-numeral) beside a sibling equation".to_string())
        };
        let axioms = &self.text.axioms;
        let (params, pattern, attributes) = &axioms[i];
        let Some((premise, f, args, equals)) = equation_axiom(pattern) else {
            return Ok(None);
        };
        let siblings: Vec<usize> = (0..axioms.len())
            .filter(|&j| {
                j != i && equation_axiom(&axioms[j].1).is_some_and(|(_, g, _, _)| g.name == f.name)
            })
            .collect();
        if siblings.is_empty() {
            return Ok(None);
        }
        let Some(p) = number(attributes, &self.reading, false) else {
            return open();
        };
        let mut smaller = vec![];
        for j in siblings {
            match number(&axioms[j].2, &self.reading, false) {
                None => return open(),
                Some(q) if q < p => smaller.push(j),
                Some(_) => {}
            }
        }
        if smaller.is_empty() {
            return Ok(None);
        }
        // Each sibling's applying, by argument tuple: \exists x'. P' and the arguments T'.
        let mut competitors: Vec<(Vec<String>, Vec<Bool>)> = vec![];
        for j in smaller {
            let (pj, patj, _) = &axioms[j];
            let (pre, _, argsj, _) = equation_axiom(patj).expect("an equation axiom");
            let sj = param_subst(pj);
            let mut fv = BTreeMap::new();
            free_variables(patj, &mut vec![], &mut fv);
            let mut sorts = vec![];
            let mut rows: Vec<(Bool, Vec<Vec<Bool>>)> = vec![];
            for (env, guard) in self.valuations(&fv, &sj)? {
                let (_, pd) = self.eval(pre, &sj, &env)?;
                let mut dens = vec![];
                sorts.clear();
                for a in argsj {
                    let (s, d) = self.eval(a, &sj, &env)?;
                    sorts.push(s);
                    dens.push(d);
                }
                rows.push((and(&[guard, or(&pd)]), dens));
            }
            let sizes: Vec<usize> = sorts.iter().map(|s| self.size(s)).collect();
            let table = tuples(&sizes)
                .iter()
                .map(|t| {
                    or(&rows
                        .iter()
                        .map(|(g, dens)| {
                            let mut parts = vec![g.clone()];
                            parts.extend(t.iter().enumerate().map(|(k, &e)| dens[k][e].clone()));
                            and(&parts)
                        })
                        .collect::<Vec<_>>())
                })
                .collect();
            competitors.push((sorts, table));
        }
        let subst = param_subst(params);
        let mut fv = BTreeMap::new();
        free_variables(pattern, &mut vec![], &mut fv);
        let mut parts = vec![];
        for (env, guard) in self.valuations(&fv, &subst)? {
            let (sort, pd) = self.eval(premise, &subst, &env)?;
            let (_, ed) = self.eval(equals, &subst, &env)?;
            let mut sorts = vec![];
            let mut dens = vec![];
            for a in args {
                let (s, d) = self.eval(a, &subst, &env)?;
                sorts.push(s);
                dens.push(d);
            }
            let sizes: Vec<usize> = sorts.iter().map(|s| self.size(s)).collect();
            let mut applies = vec![];
            for (cs, table) in &competitors {
                if *cs != sorts {
                    return Err(
                        "NOT CHECKABLE: t12: sibling equations at different argument sorts".into(),
                    );
                }
                for (t, tuple) in tuples(&sizes).iter().enumerate() {
                    let mut hit = vec![table[t].clone()];
                    hit.extend(tuple.iter().enumerate().map(|(k, &e)| dens[k][e].clone()));
                    if !hit.iter().any(is_false) {
                        applies.push(and(&hit));
                    }
                }
            }
            let blocked = or(&applies);
            let all: Vec<Bool> = (0..pd.len())
                .map(|e| {
                    self.active[&sort][e]
                        .implies(and(&[pd[e].clone(), blocked.not()]).implies(&ed[e]))
                })
                .collect();
            parts.push(guard.implies(and(&all)));
        }
        Ok(Some(and(&parts)))
    }

    /// At every active tuple the application denotes exactly one element.
    fn one_value(&self, key: &Key) -> Bool {
        let rel = &self.rels[key];
        let mut parts = vec![];
        for (t, tuple) in rel.tuples.iter().enumerate() {
            let row = &rel.table[t];
            let mut one = vec![or(row)];
            for a in 0..row.len() {
                for b in a + 1..row.len() {
                    one.push(and(&[row[a].clone(), row[b].clone()]).not());
                }
            }
            parts.push(self.tuple_active(&rel.args, tuple).implies(and(&one)));
        }
        and(&parts)
    }

    /// At every active tuple the application denotes at least one element.
    fn ceil_all(&self, key: &Key) -> Bool {
        let rel = &self.rels[key];
        let parts: Vec<Bool> = rel
            .tuples
            .iter()
            .enumerate()
            .map(|(t, tuple)| {
                self.tuple_active(&rel.args, tuple)
                    .implies(or(&rel.table[t]))
            })
            .collect();
        and(&parts)
    }

    /// No element is both among `σ(a)` and `τ(b)`, for every `a`, `b` the guards admit (and
    /// `a ≠ b` where `σ` is `τ`).
    fn apart(
        &self,
        sigma: &Key,
        tau: &Key,
        guard_sigma: &dyn Fn(&[usize]) -> Bool,
        guard_tau: &dyn Fn(&[usize]) -> Bool,
    ) -> Bool {
        let (rs, rt) = (&self.rels[sigma], &self.rels[tau]);
        let same = sigma == tau;
        let mut parts = vec![];
        for (i, ti) in rs.tuples.iter().enumerate() {
            for (j, tj) in rt.tuples.iter().enumerate() {
                if same && i >= j {
                    continue;
                }
                let g = and(&[guard_sigma(ti), guard_tau(tj)]);
                for e in 0..self.size(&rs.result) {
                    parts.push(
                        g.implies(and(&[rs.table[i][e].clone(), rt.table[j][e].clone()]).not()),
                    );
                }
            }
        }
        and(&parts)
    }

    /// The elements of `S` that the injection `key` reaches.
    fn image(&self, key: &Key, e: usize) -> Bool {
        let rel = &self.rels[key];
        or(&rel
            .table
            .iter()
            .map(|row| row[e].clone())
            .collect::<Vec<_>>())
    }

    /// No overload more specific than `general` covers the argument tuple.
    fn uncovered(&self, general: &Key, tuple: &[usize]) -> Bool {
        let mut parts = vec![];
        for cover in self.text.covers.iter().filter(|c| &c.general == general) {
            let mut at = vec![];
            for (k, position) in cover.positions.iter().enumerate() {
                if let Some(inj) = position
                    && self.rels.contains_key(inj)
                {
                    at.push(self.image(inj, tuple[k]));
                }
            }
            parts.push(and(&at).not());
        }
        and(&parts)
    }

    fn keys_where(&self, pred: &dyn Fn(&str) -> bool) -> Vec<Key> {
        self.rels
            .keys()
            .filter(|(n, _)| n != DV && pred(n))
            .cloned()
            .collect()
    }

    fn conventions(&mut self) -> Res<()> {
        let text = self.text;
        let reading = self.reading;
        let mut out = vec![];
        let truth = |_: &[usize]| Bool::from_bool(true);
        let names: Vec<String> = text.decls.keys().cloned().collect();
        // Domain values: kk:t440-hookless-token-dv at a sort with hasDomainValues{}(), and
        // kk:t815-dv-outside-domain elsewhere.
        if reading.token == HooklessToken::DistinctElements && !text.dv_sorts.is_empty() {
            return Err(format!(
                "NOT CHECKABLE: t440 distinct-elements makes {:?} infinite (one element per string)",
                text.dv_sorts
            ));
        }
        let dvs: Vec<Key> = self.rels.keys().filter(|(n, _)| n == DV).cloned().collect();
        for (i, dv) in dvs.iter().enumerate() {
            // A hooked sort's \dv is the hook's value ([`Theory::hooks`]), neither row's case.
            if text.theory.contains_key(&dv.1[0]) {
                continue;
            }
            if text.dv_sorts.contains(&dv.1[0]) {
                match reading.token {
                    HooklessToken::EveryStringOneElement => out.push(self.one_value(dv)),
                    HooklessToken::DistinctTexts => {
                        for other in dvs[i + 1..].iter().filter(|o| o.1[0] == dv.1[0]) {
                            out.push(self.apart(dv, other, &truth, &truth));
                        }
                    }
                    _ => {}
                }
            } else if reading.dv_outside == DvOutside::NotValid {
                return Err(format!(
                    "NOT CHECKABLE: t815 not-valid: \\dv at {} (no hook, no hasDomainValues) makes the text no definition",
                    dv.1[0]
                ));
            }
        }
        if !dvs.is_empty() {
            self.notes.push(format!(
                "domain values {dvs:?}: t440 {:?} at hasDomainValues sorts, t815 {:?} elsewhere (an unconstrained pattern)",
                reading.token, reading.dv_outside
            ));
        }
        // Value counts. kk:t397-functional-attribute-alone at functional{}();
        // kk:t400-ctor-functional at its reader's test (it does not read constructor{}());
        // kk:t396-ctor-attribute-alone (5): at least one value at every constructor{}() symbol,
        // under every reading (stated-laws-only excepted where a written sentence gives its term
        // no value, [`Text::no_value_heads`]). A hand-written symbol carrying both
        // constructor{}() and anywhere{}() is kk:t816's (KCore's ruling 4 on ENDCHECK).
        if let Some(n) = names
            .iter()
            .find(|n| text.decls[*n].attrs.constructor && text.decls[*n].attrs.anywhere)
        {
            return Err(format!(
                "NOT CHECKABLE: {n} carries constructor{{}}() and anywhere{{}}() (t396 does not rule it; t816)"
            ));
        }
        let bottom_heads: BTreeSet<String> = if reading.ctor == CtorMeaning::StatedLawsOnly {
            text.no_value_heads()?
        } else {
            BTreeSet::new()
        };
        let mut one = BTreeSet::new();
        let mut at_least = BTreeSet::new();
        for key in self.keys_where(&|_| true) {
            let attrs = &text.decls[&key.0].attrs;
            let selected = text.t400_selected(&key.0);
            if (attrs.functional && reading.functional == FunctionalMeaning::FunctionalAxiom)
                || (selected && reading.value_count == ValueCount::OneValue)
                || (attrs.injective
                    && !attrs.function
                    && reading.injective == InjectiveMeaning::UniqueOutput)
                || (attrs.injective
                    && attrs.function
                    && !attrs.anywhere
                    && reading.injective_function == InjectiveFunction::UniqueOutput)
            {
                one.insert(key);
            } else if (selected && reading.value_count == ValueCount::AtLeastOne)
                || (attrs.constructor
                    && !attrs.anywhere
                    && !(reading.ctor == CtorMeaning::StatedLawsOnly
                        && bottom_heads.contains(&key.0)))
                // kk:t464-total-attribute-alone, at total{}() without function{}().
                || (attrs.total && !attrs.function && reading.total == TotalMeaning::AtLeastOne)
            {
                at_least.insert(key);
            }
        }
        for key in &one {
            out.push(self.one_value(key));
        }
        for key in &at_least {
            out.push(self.ceil_all(key));
        }
        self.notes.push(format!(
            "one value (t397 {:?}, t400 {:?}, t493/t801 unique-output): {one:?}; at least one (t400 at-least-one, t396 (5), t464 {:?}): {at_least:?}",
            reading.functional, reading.value_count, reading.total
        ));
        // Row constructor-attribute-meaning: no confusion.
        let (pairs, every) = text.withheld(&reading);
        let withheld = |a: &str, b: &str| {
            reading.ctor == CtorMeaning::StatedLawsOnly
                && (every.contains(a)
                    || every.contains(b)
                    || pairs.contains(&(a.to_string(), b.to_string())))
        };
        let scope_keys = self.keys_where(&|n| text.constructor_scope(n, &reading));
        let mut stated = vec![];
        for (i, ka) in scope_keys.iter().enumerate() {
            if !withheld(&ka.0, &ka.0) {
                out.push(self.apart(ka, ka, &truth, &truth));
                stated.push(format!("{}~{}", ka.0, ka.0));
            }
            for kb in &scope_keys[i + 1..] {
                if self.rels[ka].result == self.rels[kb].result && !withheld(&ka.0, &kb.0) {
                    out.push(self.apart(ka, kb, &truth, &truth));
                    stated.push(format!("{}~{}", ka.0, kb.0));
                }
            }
        }
        self.notes.push(format!(
            "t396 {:?}: no confusion stated at {stated:?} (overload-family members never)",
            reading.ctor
        ));
        // The constructors outside every family that head no equation, for
        // kk:t407-overload-uncovered's overload-equal.
        let scope: Vec<String> = names
            .iter()
            .filter(|n| {
                text.ctor_candidate(n)
                    && !text.equation_head(n, &reading)
                    && self.rels.contains_key(&((*n).clone(), vec![]))
            })
            .cloned()
            .collect();
        // No junk (constructors-for-sort, constructors-unless-equated), t396 (14)'s generators:
        // constructor{}() symbols of result S (equation heads and family members included; one
        // per instance of a sort-parametric one), the injections into S, and S's domain values.
        // A symbol without constructor{}() is never a generator.
        let injections: Vec<Key> = self
            .rels
            .keys()
            .filter(|(n, p)| n != DV && p.len() == 2 && has_sort_injection(&text.decls[n]))
            .cloned()
            .collect();
        if matches!(
            reading.ctor,
            CtorMeaning::ConstructorsForSort | CtorMeaning::ConstructorsUnlessEquated
        ) {
            let mut family: BTreeMap<String, Vec<Key>> = BTreeMap::new();
            for (key, rel) in &self.rels {
                if key.0 != DV && text.decls[&key.0].attrs.constructor {
                    family.entry(rel.result.clone()).or_default();
                }
            }
            let mut skipped = vec![];
            family.retain(|s, _| {
                // At a hasDomainValues sort the unwritten domain values are generators too, and
                // no reading of t440 that has a finite model stops them covering the carrier.
                let keep = !text.dv_sorts.contains(s);
                if !keep {
                    skipped.push(s.clone());
                }
                keep
            });
            for (key, rel) in &self.rels {
                if let Some(gens) = family.get_mut(&rel.result)
                    && key.0 != DV
                    && (text.decls[&key.0].attrs.constructor || injections.contains(key))
                {
                    gens.push(key.clone());
                }
            }
            let reached_arg = |reach: &BTreeMap<String, Vec<Bool>>, s: &String, i: usize| {
                reach
                    .get(s)
                    .map(|r| r[i].clone())
                    .unwrap_or_else(|| self.active[s][i].clone())
            };
            let image = |reach: &BTreeMap<String, Vec<Bool>>, s: &String, e: usize| {
                let mut cells = vec![];
                for g in &family[s] {
                    let rel = &self.rels[g];
                    for (t, tuple) in rel.tuples.iter().enumerate() {
                        let mut parts: Vec<Bool> = rel
                            .args
                            .iter()
                            .zip(tuple)
                            .map(|(a, &i)| reached_arg(reach, a, i))
                            .collect();
                        parts.push(rel.table[t][e].clone());
                        cells.push(and(&parts));
                    }
                }
                or(&cells)
            };
            let reach = match reading.finite {
                // One step: every element in some generator's image (arguments anywhere).
                TermsFinite::OneStep => {
                    let none = BTreeMap::new();
                    family
                        .keys()
                        .map(|s| {
                            (
                                s.clone(),
                                (0..self.bound).map(|e| image(&none, s, e)).collect(),
                            )
                        })
                        .collect::<BTreeMap<String, Vec<Bool>>>()
                }
                // Generated: the least fixed point over all no-junk sorts jointly, from elements
                // of sorts without no junk; it saturates within the total carrier size.
                TermsFinite::Generated => {
                    let mut reach: BTreeMap<String, Vec<Bool>> = family
                        .keys()
                        .map(|s| (s.clone(), vec![Bool::from_bool(false); self.bound]))
                        .collect();
                    for _ in 0..self.bound * family.len() {
                        reach = family
                            .keys()
                            .map(|s| {
                                let row = (0..self.bound)
                                    .map(|e| or(&[reach[s][e].clone(), image(&reach, s, e)]))
                                    .collect();
                                (s.clone(), row)
                            })
                            .collect();
                    }
                    reach
                }
            };
            for (s, row) in &reach {
                for (e, r) in row.iter().enumerate() {
                    out.push(self.active[s][e].implies(r));
                }
            }
            self.notes.push(format!(
                "no junk (t710 {:?}) at {:?}; generators {:?}; not stated at hasDomainValues sorts {skipped:?}",
                reading.finite,
                family.keys().collect::<Vec<_>>(),
                family.values().collect::<Vec<_>>()
            ));
        }
        // Row injective-attribute-meaning.
        let mut injective = vec![];
        for key in self.keys_where(&|n| text.decls[n].attrs.injective) {
            let attrs = &text.decls[&key.0].attrs;
            // t493 (9): its readings apply at a symbol that carries injective{}() and not
            // function{}(); a function's injective is another entry's.
            // kk:t801-injective-function-symbol at a function symbol without anywhere{}().
            let states = if attrs.function {
                !attrs.anywhere
                    && match reading.injective_function {
                        InjectiveFunction::InjectivityUnlessEquated => {
                            !text.equation_head(&key.0, &reading)
                        }
                        InjectiveFunction::InjectiveWord => true,
                        _ => false,
                    }
            } else {
                match reading.injective {
                    InjectiveMeaning::InjectivityUnlessEquated => {
                        !text.equation_head(&key.0, &reading)
                    }
                    InjectiveMeaning::InjectivityAxiom => true,
                    _ => false,
                }
            };
            if states {
                out.push(self.apart(&key, &key, &truth, &truth));
                injective.push(key);
            }
        }
        self.notes.push(format!(
            "t493 {:?}, t801 {:?}: injective {injective:?}",
            reading.injective, reading.injective_function
        ));
        // kk:t401-inj-ctor-distinct (1), (2), and kk:t399-inj-coherence-convention
        // [ruling.kore] (3): "along that relation the injectivity of each injection", the written
        // subsort relation closed under transitivity (texts with chains are refused, so the
        // written pairs are the closure); only where exactly one symbol carries sortInjection{}()
        // (kk:t841 (4)).
        if reading.injection_conventions && text.sort_injection_count() == 1 {
            for inj in &injections {
                out.push(self.apart(inj, inj, &truth, &truth));
                let sort = &inj.1[1];
                if sort != "SortK" {
                    for name in names.iter().filter(|n| text.injection_apart_scope(n)) {
                        let key = (name.clone(), vec![]);
                        if self.rels.get(&key).is_some_and(|r| &r.result == sort) {
                            out.push(self.apart(inj, &key, &truth, &truth));
                        }
                    }
                }
                for other in &injections {
                    if other > inj
                        && other.1[1] == *sort
                        && !self.common_lower(&inj.1[0], &other.1[0])
                    {
                        out.push(self.apart(inj, other, &truth, &truth));
                    }
                }
            }
            self.notes.push("t401 (1), (2): injections apart from the sort's productions in (4)'s scope and from one another without a common lower sort; t399: each injection injective".into());
        } else {
            self.notes.push(format!(
                "t401/t399 not applied ({} sortInjection symbols, switch {})",
                text.sort_injection_count(),
                reading.injection_conventions
            ));
        }
        // Row overload-uncovered-arguments.
        if reading.overload != OverloadPick::CoveredOnly {
            let mut equal = vec![];
            for family in &text.families {
                if reading.overload == OverloadPick::MeetClosedFamily && !text.meet_closed(family) {
                    continue;
                }
                equal.push(family.clone());
                let members: Vec<Key> = family
                    .iter()
                    .filter(|k| self.rels.contains_key(*k))
                    .cloned()
                    .collect();
                for (i, p) in members.iter().enumerate() {
                    let sort = self.rels[p].result.clone();
                    let gp = |t: &[usize]| self.uncovered(p, t);
                    out.push(self.apart(p, p, &gp, &gp));
                    for q in &members[i + 1..] {
                        let gq = |t: &[usize]| self.uncovered(q, t);
                        out.push(self.apart(p, q, &gp, &gq));
                    }
                    for d in &scope {
                        let kd = (d.clone(), vec![]);
                        if self.rels[&kd].result == sort {
                            out.push(self.apart(p, &kd, &gp, &truth));
                        }
                    }
                    for inj in injections.iter().filter(|k| k.1[1] == sort) {
                        out.push(self.apart(p, inj, &gp, &truth));
                    }
                }
            }
            self.notes.push(format!(
                "t407 {:?}: overload-equal at families {equal:?} (injective at uncovered arguments, apart there from one another, from the constructors in scope and from the injections; coverage by direct overload axioms only), covered-only at the others of {:?}",
                reading.overload, text.families
            ));
        } else {
            self.notes.push(
                "overload-equal-covered-only: nothing beyond the written overload axioms".into(),
            );
        }
        // kk:t406-ctor-algebraic-attribute [ruling.kore] (5).
        if reading.attribute_laws {
            let mut added = vec![];
            for name in &names {
                let d = &text.decls[name];
                let laws = law_sentences(name, d);
                if laws.is_empty() {
                    continue;
                }
                let Some(laws) = laws.into_iter().collect::<Option<Vec<_>>>() else {
                    self.notes.push(format!(
                        "law attribute of {name} at another shape: an open point, no law added"
                    ));
                    continue;
                };
                for law in &laws {
                    out.push(self.holds(law, &BTreeMap::new())?);
                }
                added.push(name.clone());
            }
            self.notes.push(format!(
                "attribute laws (assoc, comm, idem as x x = x where defined, unit): {added:?}"
            ));
        }
        self.notes.push("not encoded: the injection triangle and transitive subsorts (texts with subsort chains are refused), hooked sorts and symbols other than BOOL's, errata exclusion".into());
        self.constraints.extend(out);
        Ok(())
    }

    fn common_lower(&self, a: &str, b: &str) -> bool {
        let below =
            |x: &str, y: &str| x == y || self.text.subsorts.iter().any(|(l, h)| l == x && h == y);
        self.text.sorts.iter().any(|s| below(s, a) && below(s, b))
    }

    /// The configurations a rule applies to, and the steps, over the carrier of `sort`, by
    /// kk:t02-step-successors [ruling.kore]: the rewrite axioms of `sort` only (one of another sort
    /// neither competes nor steps here); a rule of number p steps a configuration only where no
    /// rule of a smaller number at the sort applies (1), each instance to the elements of its right
    /// side under the same valuation, so an instance whose result has no value gives no successor
    /// (3), and nothing else steps (the closure (2)). A rule applies where App' holds: its left
    /// side under applied-blocks, and \ceil of its right side without ensures besides under
    /// undefined-rhs-does-not-block (kk:t03-applied-rule-blocks); a configuration no rule applies
    /// to is final (kk:t06-final-configuration).
    fn transitions(&self, sort: &str) -> Res<(Vec<Bool>, Vec<Vec<Bool>>)> {
        let n = self.size(sort);
        let none = BTreeMap::new();
        let rules: Vec<&Rule> = self
            .text
            .rules
            .iter()
            .filter(|r| sort_name(&r.sort, &none).is_ok_and(|s| s == sort))
            .collect();
        let numbers: Vec<Option<i64>> = rules
            .iter()
            .map(|r| number(&r.attributes, &self.reading, true))
            .collect();
        if rules.len() > 1 && numbers.iter().any(Option::is_none) {
            return Err("NOT CHECKABLE: t409: a rule's number is open (kk:t409-priority-not-numeral) beside another rule of its sort".into());
        }
        let mut app: Vec<Vec<Bool>> = vec![];
        let mut instances: Vec<Vec<(Bool, Vec<Bool>, Vec<Bool>)>> = vec![];
        for rule in &rules {
            let mut fl = BTreeMap::new();
            free_variables(&rule.left, &mut vec![], &mut fl);
            let bare = match self.reading.blocks {
                RuleBlocks::AppliedBlocks => None,
                RuleBlocks::UndefinedRhsDoesNotBlock => Some(without_ensures(&rule.right)?),
            };
            let mut parts = vec![vec![]; n];
            let mut list = vec![];
            for (env, guard) in self.valuations(&fl, &none)? {
                let (_, ld) = self.eval(&rule.left, &none, &env)?;
                let (_, rd) = self.eval(&rule.right, &none, &env)?;
                let defined = match &bare {
                    Some(p) => or(&self.eval(p, &none, &env)?.1),
                    None => Bool::from_bool(true),
                };
                for (e, part) in parts.iter_mut().enumerate() {
                    part.push(and(&[guard.clone(), ld[e].clone(), defined.clone()]));
                }
                list.push((guard, ld, rd));
            }
            app.push(parts.iter().map(|p| or(p)).collect());
            instances.push(list);
        }
        let mut step = vec![vec![vec![]; n]; n];
        for (i, list) in instances.iter().enumerate() {
            let blocked: Vec<Bool> = (0..n)
                .map(|e| {
                    or(&(0..rules.len())
                        .filter(|&j| j != i && numbers[j] < numbers[i])
                        .map(|j| app[j][e].clone())
                        .collect::<Vec<_>>())
                })
                .collect();
            for (guard, ld, rd) in list {
                for e in 0..n {
                    let at = and(&[guard.clone(), ld[e].clone(), blocked[e].not()]);
                    for f in 0..n {
                        step[e][f].push(and(&[at.clone(), rd[f].clone()]));
                    }
                }
            }
        }
        Ok((
            (0..n)
                .map(|e| or(&app.iter().map(|a| a[e].clone()).collect::<Vec<_>>()))
                .collect(),
            step.iter()
                .map(|row| row.iter().map(|c| or(c)).collect())
                .collect(),
        ))
    }

    /// The constraint that the answer is false in the model.
    pub fn negation(&self, start: &Pattern, answer: &Answer) -> Res<Bool> {
        let finals = match answer {
            Answer::NoModel => return Ok(Bool::from_bool(true)),
            Answer::Empty(p) => {
                let (_, d) = self.eval(p, &BTreeMap::new(), &Env::new())?;
                return Ok(or(&d));
            }
            Answer::Finals(finals) => finals,
        };
        let none = BTreeMap::new();
        let (sort, s) = self.eval(start, &none, &Env::new())?;
        let (applies, step) = self.transitions(&sort)?;
        let n = self.size(&sort);
        // Reachability saturates within the carrier's size.
        let mut reach = s;
        for _ in 0..n {
            reach = (0..n)
                .map(|f| {
                    let mut via = vec![reach[f].clone()];
                    via.extend((0..n).map(|e| and(&[reach[e].clone(), step[e][f].clone()])));
                    or(&via)
                })
                .collect();
        }
        let reached_final: Vec<Bool> = (0..n)
            .map(|e| and(&[reach[e].clone(), applies[e].not()]))
            .collect();
        let listed = finals
            .iter()
            .map(|p| {
                let (ps, d) = self.eval(p, &none, &Env::new())?;
                if ps != sort {
                    return Err(format!("a final at sort {ps}, the start at {sort}"));
                }
                Ok(d)
            })
            .collect::<Res<Vec<_>>>()?;
        let mut wrong = vec![];
        // A reached final that no listed pattern denotes.
        for e in 0..n {
            let any: Vec<Bool> = listed.iter().map(|d| d[e].clone()).collect();
            wrong.push(and(&[reached_final[e].clone(), or(&any).not()]));
        }
        // A listed pattern with elements, none of them a reached final.
        for d in &listed {
            let hit: Vec<Bool> = (0..n)
                .map(|e| and(&[d[e].clone(), reached_final[e].clone()]))
                .collect();
            wrong.push(and(&[or(d), or(&hit).not()]));
        }
        Ok(or(&wrong))
    }

    /// The conjunction of the theory's constraints, which [`Theory::search`] asserts beside a
    /// query. Two theories whose conjunctions are equal by Z3's structural equality (hash-consed
    /// in the thread's context) are equivalent: with equal queries their searches have the same
    /// verdict, whatever readings built them.
    pub fn encoded(&self) -> Bool {
        and(&self.constraints)
    }

    /// Searches for a model of the theory and `query`, under a timeout in milliseconds.
    pub fn search(&self, query: &Bool, timeout_ms: u32) -> Verdict {
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32("timeout", timeout_ms);
        solver.set_params(&params);
        for c in &self.constraints {
            solver.assert(c);
        }
        solver.assert(query);
        match solver.check() {
            SatResult::Unsat => Verdict::NoModelUpTo(self.bound),
            SatResult::Unknown => Verdict::Unknown(solver.get_reason_unknown().unwrap_or_default()),
            SatResult::Sat => match solver.get_model() {
                Some(model) => Verdict::Model(self.render(&model)),
                None => Verdict::Unknown("no model returned".into()),
            },
        }
    }

    fn render(&self, model: &z3::Model) -> String {
        let truth = |b: &Bool| {
            model
                .eval(b, true)
                .and_then(|v| v.as_bool())
                .unwrap_or(false)
        };
        let mut out = String::new();
        for (sort, flags) in &self.active {
            if sort != PARAM_SORT {
                out.push_str(&format!(
                    "{sort}: {} elements\n",
                    flags.iter().filter(|b| truth(b)).count()
                ));
            }
        }
        for ((name, params), rel) in &self.rels {
            for (t, tuple) in rel.tuples.iter().enumerate() {
                if !rel
                    .args
                    .iter()
                    .zip(tuple)
                    .all(|(s, &i)| truth(&self.active[s][i]))
                {
                    continue;
                }
                let values: Vec<String> = (0..self.bound)
                    .filter(|&e| truth(&rel.table[t][e]))
                    .map(|e| format!("{}.{e}", rel.result))
                    .collect();
                let args: Vec<String> = rel
                    .args
                    .iter()
                    .zip(tuple)
                    .map(|(s, i)| format!("{s}.{i}"))
                    .collect();
                let params = if params.is_empty() {
                    String::new()
                } else {
                    format!("{{{}}}", params.join(","))
                };
                out.push_str(&format!(
                    "  {name}{params}({}) = {{{}}}\n",
                    args.join(", "),
                    values.join(", ")
                ));
            }
        }
        out.push_str("encoded:\n");
        for note in &self.notes {
            out.push_str(&format!("  - {note}\n"));
        }
        out
    }
}

fn has_sort_injection(d: &Decl) -> bool {
    d.attrs.sort_injection && d.params.len() == 2 && d.args.len() == 1
}

fn param_subst(params: &[String]) -> BTreeMap<String, String> {
    params
        .iter()
        .map(|p| (p.clone(), PARAM_SORT.to_string()))
        .collect()
}

fn instance_key(symbol: &Symbol, subst: &BTreeMap<String, String>) -> Res<Key> {
    let params = symbol
        .sort_parameters
        .iter()
        .map(|s| sort_name(s, subst))
        .collect::<Res<Vec<_>>>()?;
    Ok((symbol.name.clone(), params))
}

fn collect_instances(
    pattern: &Pattern,
    subst: &BTreeMap<String, String>,
    out: &mut BTreeSet<Key>,
) -> Res<()> {
    match pattern {
        Pattern::Application { symbol, arguments } => {
            out.insert(instance_key(symbol, subst)?);
            arguments
                .iter()
                .try_for_each(|a| collect_instances(a, subst, out))
        }
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => arguments
            .iter()
            .try_for_each(|a| collect_instances(a, subst, out)),
        Pattern::Not { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => collect_instances(argument, subst, out),
        Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => {
            collect_instances(body, subst, out)
        }
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            collect_instances(left, subst, out)?;
            collect_instances(right, subst, out)
        }
        Pattern::DomainValue { sort, value } => {
            out.insert(dv_key(sort, value, subst)?);
            Ok(())
        }
        _ => Ok(()),
    }
}

/// The symbol of a written one-value axiom `\exists Val. Val = σ(K1, …, Kn)` (either side
/// order), its arguments distinct element variables other than `Val`.
fn one_value_form(pattern: &Pattern) -> Option<&Symbol> {
    let Pattern::Exists { variable, body, .. } = pattern else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return None;
    };
    let app = match (left.as_ref(), right.as_ref()) {
        (Pattern::Variable(v), a) | (a, Pattern::Variable(v)) if v.name == variable.name => a,
        _ => return None,
    };
    let Pattern::Application { symbol, arguments } = app else {
        return None;
    };
    let mut seen = BTreeSet::new();
    for a in arguments {
        match a {
            Pattern::Variable(v)
                if v.kind == VariableKind::Element
                    && v.name != variable.name
                    && seen.insert(v.name.clone()) => {}
            _ => return None,
        }
    }
    Some(symbol)
}

/// The relation name of a written `\dv`: a nullary relation per sort and string.
const DV: &str = "\\dv";

fn dv_key(
    sort: &Sort,
    value: &k_rust_kore::kore::ast::KoreString,
    subst: &BTreeMap<String, String>,
) -> Res<Key> {
    Ok((
        DV.to_string(),
        vec![sort_name(sort, subst)?, format!("{value:?}")],
    ))
}

fn construct_name(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::String(_) => "string literal",
        Pattern::DomainValue { .. } => "domain value",
        Pattern::Next { .. } => "\\next",
        Pattern::Mu { .. } | Pattern::Nu { .. } => "fixpoint",
        Pattern::Rewrites { .. } => "\\rewrites inside a sentence",
        Pattern::AssociativeApplication { .. } => "associative application",
        Pattern::Variable(_) => "set variable",
        _ => "other",
    }
}

fn var(name: &str, sort: &str) -> Pattern {
    Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name: name.to_string(),
        sort: plain(sort),
    })
}

fn app(name: &str, arguments: Vec<Pattern>) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: name.to_string(),
            sort_parameters: vec![],
        },
        arguments,
    }
}

fn equals(sort: &str, left: Pattern, right: Pattern) -> Pattern {
    Pattern::Equals {
        operand_sort: Box::new(plain(sort)),
        result_sort: plain(PARAM_SORT),
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// The sentences kk:t406-ctor-algebraic-attribute [ruling.kore] (5) adds for a declaration's law
/// attributes: `None` for an attribute at a shape other than `S, S → S`.
fn law_sentences(name: &str, d: &Decl) -> Vec<Option<Pattern>> {
    let mut out = vec![];
    let shape = match (d.params.is_empty(), d.args.as_slice(), &d.result) {
        (
            true,
            [
                Sort::Application { name: a, .. },
                Sort::Application { name: b, .. },
            ],
            Sort::Application { name: r, .. },
        ) if a == r && b == r => Some(r.clone()),
        _ => None,
    };
    let c = |x: Pattern, y: Pattern| app(name, vec![x, y]);
    if d.attrs.assoc {
        out.push(shape.as_ref().map(|s| {
            let k = |n: &str| var(n, s);
            equals(
                s,
                c(c(k("K1"), k("K2")), k("K3")),
                c(k("K1"), c(k("K2"), k("K3"))),
            )
        }));
    }
    if d.attrs.comm {
        out.push(shape.as_ref().map(|s| {
            equals(
                s,
                c(var("K1", s), var("K2", s)),
                c(var("K2", s), var("K1", s)),
            )
        }));
    }
    if d.attrs.idem {
        out.push(shape.as_ref().map(|s| Pattern::Implies {
            sort: plain(PARAM_SORT),
            left: Box::new(Pattern::Ceil {
                operand_sort: Box::new(plain(s)),
                result_sort: plain(PARAM_SORT),
                argument: Box::new(c(var("K", s), var("K", s))),
            }),
            right: Box::new(equals(s, c(var("K", s), var("K", s)), var("K", s))),
        }));
    }
    if let Some(unit) = &d.attrs.unit {
        out.push(
            shape
                .as_ref()
                .map(|s| equals(s, c(var("K", s), app(unit, vec![])), var("K", s))),
        );
        out.push(
            shape
                .as_ref()
                .map(|s| equals(s, c(app(unit, vec![]), var("K", s)), var("K", s))),
        );
    }
    out
}
