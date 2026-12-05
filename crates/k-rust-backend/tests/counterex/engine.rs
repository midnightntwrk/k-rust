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
//! Everything is a propositional problem; Z3 decides it under a budget ([`Budget`]). A model
//! found is a model of the encoded sentences: a candidate counterexample to an answer, as good as
//! the list of sentences encoded ([`Theory::notes`] says what is and is not). No model up to the
//! bound is information only: a theory whose models are all infinite (a free constructor
//! `g : Exp → Exp` apart from the sort's constants, say) has no model at any bound.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast::{
    Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use z3::{
    FuncDecl, Params, SatResult, Solver,
    ast::{Ast, BV, Bool, Dynamic, Int, Seq},
};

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

/// Row string-surrogate-code-points (kk:t802-string-surrogate-characters; kk:t712-chrchar-surrogate's
/// readings are its aliases).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Surrogates {
    /// No String holds a surrogate code point (U+D800 to U+DFFF): chr has no value there.
    ScalarValuesOnly,
    /// A surrogate code point is a character: chr(n) is its one-character String.
    SurrogatesAreCharacters,
}

/// Row bytes-negative-start (kk:t447-replaceat-memset-negative-start): replaceAtBytes at a
/// negative index whose end, index + N with N > 0, is a valid index of dest (memsetBytes is not
/// encoded).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BytesNegativeStart {
    /// The registry's default: no value there.
    NoValue,
    /// rest: in each interpretation the application there takes some Bytes or none, as the
    /// interpretation gives (an uninterpreted domain and value, the same at every occurrence).
    Rest,
}

/// Row mint-division-by-zero (kk:t441-mint-division-by-zero): /sMInt, %sMInt, /uMInt and %uMInt
/// at a divisor of N zero bits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MintDivZero {
    /// The registry's default: none of the four has a value there.
    NoValue,
    /// rest: in each interpretation each of the four there takes some MInt or none, as the
    /// interpretation gives (an uninterpreted domain and value of the dividend).
    Rest,
    /// some-value: each of the four has one value there, which no sentence names (an
    /// uninterpreted value of the dividend).
    SomeValue,
    /// modulus-dividend: %sMInt and %uMInt there are the dividend, its own N bits; /sMInt and
    /// /uMInt as rest leaves them.
    ModulusDividend,
}

/// Row float-root-inexact-rounding (kk:t843-float-root-inexact): rootFloat(F, N) at a finite
/// nonzero F and N >= 1 whose real Nth root is the value of no datum of F's format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FloatRootInexact {
    /// The registry's default: the datum of F's format nearest the real root, ties to even.
    NearestEven,
    /// unnamed-or-none: in each interpretation nothing or one Float no sentence names (an
    /// uninterpreted domain and value of the arguments).
    UnnamedOrNone,
}

/// Row float-inexact-arithmetic-rounding (kk:t804-float-inexact-arithmetic): +Float, -Float,
/// *Float and /Float at two operands of one format whose exact sum, difference, product or
/// quotient is no datum of that format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FloatInexactArith {
    /// The registry's default: the exact result rounded to the nearest datum of the format, ties
    /// to even, an underflow giving the zero of the exact result's sign and an overflow the
    /// infinity of its sign (IEEE 754's roundTiesToEven).
    NearestEven,
    /// rest: in each interpretation some Float or no value (an uninterpreted domain and value of
    /// the operands).
    Rest,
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
    pub surrogates: Surrogates,
    pub bytes_negative_start: BytesNegativeStart,
    pub mint_div_zero: MintDivZero,
    pub float_root_inexact: FloatRootInexact,
    pub float_inexact_arith: FloatInexactArith,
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
        surrogates: Surrogates::ScalarValuesOnly,
        bytes_negative_start: BytesNegativeStart::NoValue,
        mint_div_zero: MintDivZero::NoValue,
        float_root_inexact: FloatRootInexact::NearestEven,
        float_inexact_arith: FloatInexactArith::NearestEven,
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
        if self.surrogates != d.surrogates {
            out.push(format!("t802={:?}", self.surrogates));
        }
        if self.bytes_negative_start != d.bytes_negative_start {
            out.push(format!("t447={:?}", self.bytes_negative_start));
        }
        if self.mint_div_zero != d.mint_div_zero {
            out.push(format!("t441={:?}", self.mint_div_zero));
        }
        if self.float_root_inexact != d.float_root_inexact {
            out.push(format!("t843={:?}", self.float_root_inexact));
        }
        if self.float_inexact_arith != d.float_inexact_arith {
            out.push(format!("t804={:?}", self.float_inexact_arith));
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
    /// Z3 stopped; the reason names the stop ([`Budget`]).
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
    /// The sort-parametric sorts declared with hook{}("MINT.MInt") and one parameter: MInt
    /// (domains.md:2888). Their instances at a width the text gives are theory sorts.
    mint_sorts: BTreeSet<String>,
    /// The sorts declared with hook{}("FLOAT.Float"), each read at the format of its literals
    /// ([`Text::float_formats`]).
    float_sorts: BTreeSet<String>,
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

/// The sort hooks of Int and String: domains whose carriers are Z3's integers and strings, not an
/// enumerated finite carrier (kk:t405-hook-attribute (A)).
pub const INT_SORT: &str = "INT.Int";
pub const STRING_SORT: &str = "STRING.String";

/// The INT and STRING hooks encoded under kk:t405-hook-attribute (A), each with the sort hooks of
/// its arguments and result as K's text declares them, and the line of domains.md
/// (k/k-distribution/include/kframework/builtin/domains.md) that states the operation. The values
/// are [`Theory::theory_op`]'s.
pub const THEORY_OPS: &[(&str, &[&str], &str)] = &[
    // domains.md:1259-1260, "+Int"/"-Int", "the sum `+Int` or difference `-Int`" (1240)
    ("INT.add", &[INT_SORT, INT_SORT], INT_SORT),
    ("INT.sub", &[INT_SORT, INT_SORT], INT_SORT),
    // domains.md:1247, "*Int", "the product `*Int`" (1231)
    ("INT.mul", &[INT_SORT, INT_SORT], INT_SORT),
    // domains.md:1250-1255, /Int and %Int, "t-division, which rounds towards zero" (1232-1233)
    ("INT.tdiv", &[INT_SORT, INT_SORT], INT_SORT),
    ("INT.tmod", &[INT_SORT, INT_SORT], INT_SORT),
    // domains.md:1257-1258, divInt and modInt, "Euclidean division, in which the remainder is
    // always non-negative" (1234-1236)
    ("INT.ediv", &[INT_SORT, INT_SORT], INT_SORT),
    ("INT.emod", &[INT_SORT, INT_SORT], INT_SORT),
    // domains.md:1328-1333, the comparisons <=Int, <Int, >=Int, >Int, ==Int, =/=Int
    ("INT.le", &[INT_SORT, INT_SORT], BOOL_SORT),
    ("INT.lt", &[INT_SORT, INT_SORT], BOOL_SORT),
    ("INT.ge", &[INT_SORT, INT_SORT], BOOL_SORT),
    ("INT.gt", &[INT_SORT, INT_SORT], BOOL_SORT),
    ("INT.eq", &[INT_SORT, INT_SORT], BOOL_SORT),
    ("INT.ne", &[INT_SORT, INT_SORT], BOOL_SORT),
    // domains.md:1725, "+String", concatenation (1721)
    ("STRING.concat", &[STRING_SORT, STRING_SORT], STRING_SORT),
    // domains.md:1733, lengthString (1730)
    ("STRING.length", &[STRING_SORT], INT_SORT),
    // domains.md:1742, chrChar, "a character (as represented by a string containing a single code
    // point)" from an integer (1738-1739)
    ("STRING.chr", &[INT_SORT], STRING_SORT),
    // domains.md:1865-1866, ==String and =/=String, equal or unequal (1860-1861)
    ("STRING.eq", &[STRING_SORT, STRING_SORT], BOOL_SORT),
    ("STRING.ne", &[STRING_SORT, STRING_SORT], BOOL_SORT),
    // domains.md:2030-2033, ".Bytes", "the byte array of length zero"
    ("BYTES.empty", &[], BYTES_SORT),
    // domains.md:2201-2205, lengthBytes, the length of a Bytes
    ("BYTES.length", &[BYTES_SORT], INT_SORT),
    // domains.md:2212-2216, +Bytes, "concatenating two `Bytes` objects"
    ("BYTES.concat", &[BYTES_SORT, BYTES_SORT], BYTES_SORT),
    // domains.md:2114-2118, B[i], the value of a byte; "#False if `index` is not a valid index"
    // (kk:t177-bytes-valid-index, settled: 0 <= i < length)
    ("BYTES.get", &[BYTES_SORT, INT_SORT], INT_SORT),
    // domains.md:2101-2108, B[i <- v], "#False if `value` is not in the range [0..255] or if
    // `index` is not a valid index"
    ("BYTES.update", &[BYTES_SORT, INT_SORT, INT_SORT], BYTES_SORT),
    // domains.md:2124-2139, substrBytes, the range [startIndex..endIndex), #Bottom at
    // startIndex < 0, endIndex < startIndex or length < endIndex
    ("BYTES.substr", &[BYTES_SORT, INT_SORT, INT_SORT], BYTES_SORT),
    // domains.md:2142-2152, replaceAtBytes, dest with the N bytes starting at index replaced by
    // src's; #False where index + N is not a valid index, read by the registry's rows
    // replaceat-end-bound, replaceat-empty-off-range and bytes-negative-start
    // ([`Theory::replace_at`])
    ("BYTES.replaceAt", &[BYTES_SORT, INT_SORT, BYTES_SORT], BYTES_SORT),
    // domains.md:2065-2072, 2083, Int2Bytes(length, I, E), total: at length >= 0 the length
    // low-order bytes of I in two's complement in byte order E (kk:t180-int2bytes-length,
    // settled), E one of the two byte orders at each value (row
    // bytes-conversion-added-enum-constructor, described). Computed at numeral length and I;
    // elsewhere an uninterpreted function ([`Theory::int2bytes`]), a weakening: no length law
    // is stated there, so a falsifier is NOT CHECKABLE.
    ("BYTES.int2bytes", &[INT_SORT, INT_SORT, ENDIANNESS], BYTES_SORT),
    // MINT, at one width N ([`MINT_SORT`]): "machine integers of arbitrary bit width represented
    // in 2's complement" (domains.md:2886-2887), a value N bits read unsigned or signed by the
    // operator (2911-2915). The values are [`Theory::mint_op`]'s.
    // domains.md:3000, ~MInt, "the bitwise complement" (2977)
    ("MINT.not", &[MINT_SORT], MINT_SORT),
    // domains.md:3001, --MInt, "the unary negation" (2978), the residue modulo 2^N (t499)
    ("MINT.neg", &[MINT_SORT], MINT_SORT),
    // domains.md:3004, *MInt, "the product" (2981), the residue modulo 2^N (t499)
    ("MINT.mul", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3005-3006, /sMInt and %sMInt, quotient and modulus "interpreted as signed
    // integers" (2982-2983); at a zero divisor row mint-division-by-zero (t441), at a negative
    // operand not ruled (t441's "Not ruled here"), uninterpreted
    ("MINT.sdiv", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.srem", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3007-3008, /uMInt and %uMInt, "interpreted as unsigned integers" (2984-2986); at
    // a zero divisor row mint-division-by-zero (t441)
    ("MINT.udiv", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.urem", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3010-3011, +MInt and -MInt, "the sum", "the difference" (2987-2988), residues
    ("MINT.add", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.sub", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3013-3015, <<MInt, >>aMInt, >>lMInt, "the second `MInt` is always interpreted as
    // positive" (2989-2994): the amount read unsigned, a value at every amount (t499, t500)
    ("MINT.shl", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.ashr", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.lshr", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3017, 3019, 3021, &MInt, xorMInt, |MInt, bitwise (2995-2997)
    ("MINT.and", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.xor", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.or", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:3032-3041, the comparisons, signed or unsigned, and equality (3026-3029)
    ("MINT.slt", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.ult", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.sle", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.ule", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.sgt", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.ugt", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.sge", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.uge", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.eq", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    ("MINT.ne", &[MINT_SORT, MINT_SORT], BOOL_SORT),
    // domains.md:3051-3054, sMaxMInt, sMinMInt, uMaxMInt, uMinMInt (3046-3048)
    ("MINT.smax", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.smin", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.umax", &[MINT_SORT, MINT_SORT], MINT_SORT),
    ("MINT.umin", &[MINT_SORT, MINT_SORT], MINT_SORT),
    // domains.md:2923-2924, MInt2Signed and MInt2Unsigned, the signed or unsigned reading
    // (2911-2915)
    ("MINT.svalue", &[MINT_SORT], INT_SORT),
    ("MINT.uvalue", &[MINT_SORT], INT_SORT),
    // domains.md:2926, Int2MInt, at the width of its sort context (2917-2920), the residue
    // modulo 2^N (t526)
    ("MINT.integer", &[INT_SORT], MINT_SORT),
    // domains.md:2906, bitwidthMInt, "the number of bits of width" (2903)
    ("MINT.bitwidth", &[MINT_SORT], INT_SORT),
    // FLOAT, at the one format of the text's Float sort ([`FLOAT_SORT`]). The values are
    // [`Theory::float_op`]'s; where it states none the operation is uninterpreted.
    // domains.md:1577, 1607, rootFloat, "the Nth integer root" (kk:t522-float-root, settled: the
    // datum r > 0 with r^N = F where there is one; row float-root-inexact-rounding, kk:t843,
    // where there is none)
    ("FLOAT.root", &[FLOAT_SORT, INT_SORT], FLOAT_SORT),
    // domains.md:1565-1566, 1569-1570, *Float, /Float, +Float, -Float, "the product", "quotient",
    // "the sum", "difference" of two floats (1556-1559), at operands of the one format: where the
    // exact result is a datum, that datum; where it is none, row float-inexact-arithmetic-rounding
    // (kk:t804-float-inexact-arithmetic; [`Theory::float_arith`])
    ("FLOAT.mul", &[FLOAT_SORT, FLOAT_SORT], FLOAT_SORT),
    ("FLOAT.div", &[FLOAT_SORT, FLOAT_SORT], FLOAT_SORT),
    ("FLOAT.add", &[FLOAT_SORT, FLOAT_SORT], FLOAT_SORT),
    ("FLOAT.sub", &[FLOAT_SORT, FLOAT_SORT], FLOAT_SORT),
    // domains.md:1641-1645, <=Float, <Float, >=Float, >Float, ==Float: IEEE 754's comparisons
    // (1631-1638: NaN unequal to every value, 0.0 ==Float -0.0); at an infinite operand row
    // float-infinity-token-order (kk:t144), not encoded, uninterpreted
    ("FLOAT.le", &[FLOAT_SORT, FLOAT_SORT], BOOL_SORT),
    ("FLOAT.lt", &[FLOAT_SORT, FLOAT_SORT], BOOL_SORT),
    ("FLOAT.ge", &[FLOAT_SORT, FLOAT_SORT], BOOL_SORT),
    ("FLOAT.gt", &[FLOAT_SORT, FLOAT_SORT], BOOL_SORT),
    ("FLOAT.eq", &[FLOAT_SORT, FLOAT_SORT], BOOL_SORT),
];

/// Not a sort hook: the Float positions of a FLOAT hook's signature, every one at the one format
/// of the text's Float sort. K's Float holds the data of every format pNxM
/// (kk:t726-float-precision-exponent-bits); the engine reads a text's Float sort at the one
/// format its literals write ([`Text::float_formats`]), a carrier of that format's data alone,
/// Z3's floating-point numbers of N bits of precision and M of exponent (one NaN, two zeros, two
/// infinities). A text whose literals write two formats, or none, is NOT CHECKABLE, as is every
/// hook that changes format (none of them is encoded).
pub const FLOAT_SORT: &str = "FLOAT.Float";

/// The four FLOAT arithmetic hooks, row float-inexact-arithmetic-rounding's
/// (kk:t804-float-inexact-arithmetic).
pub const FLOAT_ARITH: [&str; 4] = ["FLOAT.add", "FLOAT.sub", "FLOAT.mul", "FLOAT.div"];

/// The sort hook of a Float sort read at the format pNxM: "FLOAT.Float/N/M" (interned).
fn float_hook(p: u32, e: u32) -> &'static str {
    static HOOKS: std::sync::Mutex<BTreeMap<(u32, u32), &'static str>> =
        std::sync::Mutex::new(BTreeMap::new());
    let mut hooks = HOOKS.lock().expect("float hooks");
    hooks
        .entry((p, e))
        .or_insert_with(|| Box::leak(format!("{FLOAT_SORT}/{p}/{e}").into_boxed_str()))
}

/// The format (precision, exponent bits) of a Float sort hook.
fn float_format(hook: &str) -> Option<(u32, u32)> {
    let (p, e) = hook.strip_prefix(FLOAT_SORT)?.strip_prefix('/')?.split_once('/')?;
    Some((p.parse().ok()?, e.parse().ok()?))
}

/// A literal of FLOAT-SYNTAX's first production that its prose form admits too (row
/// float-literal-forms, decided either-form-value: a spelling both readings give one value):
/// an optional sign before digits, a decimal point, an optional exponent, an optional suffix
/// (domains.md:1469-1476, 1495). Its sign, its value as num / den, and its format: f or F
/// binary32, d, D or none binary64, pNxM N bits of precision and M of exponent (1484-1490).
/// None where the spelling is no such literal (Infinity, NaN, a mantissa without a point, a
/// sign before a point, a field 0): those are left out.
fn float_literal(text: &str) -> Option<(bool, num_bigint::BigInt, num_bigint::BigInt, (u32, u32))> {
    use num_bigint::BigInt;
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let (body, format) = if let Some(b) = text.strip_suffix(['f', 'F']) {
        (b, (24, 8))
    } else if let Some(b) = text.strip_suffix(['d', 'D']) {
        (b, (53, 11))
    } else if let Some(at) = text.rfind(['p', 'P']) {
        let (n, m) = text[at + 1..].split_once(['x', 'X'])?;
        if !digits(n) || !digits(m) {
            return None;
        }
        let (n, m): (u32, u32) = (n.parse().ok()?, m.parse().ok()?);
        if n == 0 || m == 0 {
            return None;
        }
        (&text[..at], (n, m))
    } else {
        (text, (53, 11))
    };
    let (mantissa, exponent) = match body.find(['e', 'E']) {
        Some(at) => {
            let x = &body[at + 1..];
            let unsigned = x.strip_prefix(['+', '-']).unwrap_or(x);
            if !digits(unsigned) || unsigned.len() > 6 {
                return None;
            }
            (&body[..at], x.strip_prefix('+').unwrap_or(x).parse::<i64>().ok()?)
        }
        None => (body, 0),
    };
    let negative = mantissa.starts_with('-');
    let unsigned = mantissa.strip_prefix(['+', '-']).unwrap_or(mantissa);
    let (int, frac) = unsigned.split_once('.')?;
    if (int.is_empty() && (frac.is_empty() || unsigned.len() != mantissa.len()))
        || !(int.is_empty() || digits(int))
        || !(frac.is_empty() || digits(frac))
    {
        return None;
    }
    let all: BigInt = format!("0{int}{frac}").parse().ok()?;
    let shift = exponent - frac.len() as i64;
    let ten = |k: i64| num_traits::pow(BigInt::from(10), k as usize);
    let (num, den) = if shift >= 0 { (all * ten(shift), BigInt::from(1)) } else { (all, ten(-shift)) };
    Some((negative, num, den, format))
}

/// The largest k with 2^k <= num / den (num, den > 0).
fn floor_log2(num: &num_bigint::BigInt, den: &num_bigint::BigInt) -> i64 {
    let mut k = num.bits() as i64 - den.bits() as i64;
    let below = |k: i64| if k >= 0 { *num < den << (k as usize) } else { (num << ((-k) as usize)) < *den };
    if below(k) {
        k -= 1;
    }
    k
}

/// num / den > 0 rounded to the format pNxM's nearest datum, ties to even (IEEE 754's rounding
/// to nearest, the exponent bounded below by the format's, subnormals included): (I, q), the
/// datum I * 2^q; None past the largest finite datum (an overflow).
fn round_nearest_even(
    num: &num_bigint::BigInt,
    den: &num_bigint::BigInt,
    (p, e): (u32, u32),
) -> Option<(num_bigint::BigInt, i64)> {
    use num_bigint::BigInt;
    let emax = (1i64 << (e - 1)) - 1;
    let emin = 1 - emax;
    let q = floor_log2(num, den).max(emin) - (p as i64 - 1);
    let (n, d) = if q >= 0 { (num.clone(), den << (q as usize)) } else { (num << ((-q) as usize), den.clone()) };
    let (mut i, rem) = (&n / &d, &n % &d);
    let twice: BigInt = rem * 2;
    if twice > d || (twice == d && i.bit(0)) {
        i += 1;
    }
    // A value at or past 2^(emax + 1) is no finite datum.
    if i.bits() > 0 && i.bits() as i64 - 1 + q > emax {
        return None;
    }
    Some((i, q))
}

/// The datum I * 2^q (I < 2^53, a datum of a format within binary64) as an f64, exactly.
fn datum_f64(i: &num_bigint::BigInt, q: i64) -> f64 {
    let pow2 = |k: i64| f64::from_bits(((k + 1023) as u64) << 52);
    let m: u64 = i.try_into().expect("I < 2^53");
    (m as f64) * pow2(q / 2) * pow2(q - q / 2)
}

/// rootFloat(F, N)'s value at numerals F > 0 finite and N >= 1, computed exactly: (true, the
/// datum) where the real root r is a datum's value (kk:t522-float-root (3)), (false, the datum
/// nearest r, ties to even) where it is none. With K fraction bits, K at least one past half a
/// unit in r's last place, R = floor(r * 2^K) is the integer Nth root of F * 2^(K N); r is
/// exact where R^N = F * 2^(K N), and otherwise lies strictly between R / 2^K and (R + 1) / 2^K,
/// an interval no midpoint of two data falls strictly within, so r rounds as (2R + 1) / 2^(K+1)
/// does. A degree past that computation's size: F = 1 has the root 1.0; at F > 1 with
/// F - 1 < N 2^-p, (1 + 2^-p)^N >= 1 + N 2^-p > F (Bernoulli) puts r strictly between 1 and the
/// midpoint above 1.0, and at F < 1 with F (1 + N 2^-(p+1)) > 1, (1 - 2^-(p+1))^N <=
/// 1 / (1 + N 2^-(p+1)) < F puts it strictly between the midpoint below 1.0 and 1: the nearest
/// datum is 1.0, and r is none. None elsewhere, and at any other argument.
fn root_at_numerals(f: &z3::ast::Float, n: &Int) -> Option<(bool, z3::ast::Float)> {
    use num_bigint::BigInt;
    let sort = f.get_sort();
    let format = (sort.float_significand_size()?, sort.float_exponent_size()?);
    let p = format.0 as i64;
    let truth = |b: Bool| b.simplify().as_bool();
    if truth(f.is_nan())? || truth(f.is_infinite())? || truth(f.is_zero())? || truth(f.is_negative())? {
        return None;
    }
    let n: BigInt = n.simplify().to_string().parse().ok()?;
    if n < BigInt::from(1) {
        return None;
    }
    let rne = z3::ast::RoundingMode::round_nearest_ties_to_even();
    let bits = f.to_fp_with_rounding_mode(&rne, &z3::Sort::double()).to_ieee_bv().simplify().as_u64()?;
    let (raw, frac) = (((bits >> 52) & 0x7ff) as i64, bits & ((1u64 << 52) - 1));
    let (m, k) = if raw == 0 { (frac, -1074) } else { (frac | (1u64 << 52), raw - 1075) };
    let m = BigInt::from(m);
    let one = BigInt::from(1);
    let l = m.bits() as i64 - 1 + k;
    let datum = |exact: bool, num: &BigInt, den: &BigInt| {
        round_nearest_even(num, den, format).map(|(i, q)| (exact, float_datum(false, &i, q, format)))
    };
    if let Ok(nn) = u32::try_from(&n) {
        let nn64 = nn as i64;
        let big_k = (p + 2 + (-l).max(0)).max((-k + nn64 - 1).max(0) / nn64);
        if (big_k as u128) * (nn as u128) <= 1 << 16 {
            let a: BigInt = &m << ((k + big_k * nn64) as usize);
            let r = a.nth_root(nn);
            if num_traits::pow(r.clone(), nn as usize) == a {
                let (i, q) = round_nearest_even(&r, &(&one << (big_k as usize)), format)?;
                let s = q + big_k;
                let exact = if s >= 0 { (&i << (s as usize)) == r } else { i == (&r << ((-s) as usize)) };
                return Some((exact, float_datum(false, &i, q, format)));
            }
            return datum(false, &(r * 2 + 1), &(&one << ((big_k + 1) as usize)));
        }
    }
    // F = fnum / fden.
    let (fnum, fden) = (&m << (k.max(0) as usize), &one << ((-k).max(0) as usize));
    if fnum == fden {
        return datum(true, &one, &one);
    }
    let two_p = &one << (p as usize);
    let near_one = if fnum > fden {
        (&fnum - &fden) * &two_p < &n * &fden
    } else {
        &fnum * (&two_p * 2 + &n) > &fden * &two_p * 2
    };
    if near_one { datum(false, &one, &one) } else { None }
}

/// Whether a Float term is a numeral (its class folds to a constant).
fn float_numeral(x: &z3::ast::Float) -> bool {
    x.is_nan().simplify().as_bool().is_some() && x.is_zero().simplify().as_bool().is_some()
}

/// The Z3 term of the datum I * 2^q of the format pNxM (a format within binary64: exact).
fn float_datum(negative: bool, i: &num_bigint::BigInt, q: i64, (p, e): (u32, u32)) -> z3::ast::Float {
    let v = datum_f64(i, q);
    z3::ast::Float::from_f64(if negative { -v } else { v }).to_fp_with_rounding_mode(
        &z3::ast::RoundingMode::round_nearest_ties_to_even(),
        &z3::Sort::float(e, p),
    )
}

/// Not a sort hook: the MInt positions of a MINT hook's signature, every one at the one instance
/// MInt{N} of the declaration (domains.md:2888, `syntax {Width} MInt{Width}`). An instance's own
/// sort hook is [`mint_hook`]'s, carrying its width; its carrier is Z3's bit-vectors of width N,
/// each one machine integer of N bits (kk:t810-mint-carrier).
pub const MINT_SORT: &str = "MINT.MInt";

/// The four MINT divisions, row mint-division-by-zero's (kk:t441-mint-division-by-zero).
pub const MINT_DIVISIONS: [&str; 4] = ["MINT.sdiv", "MINT.srem", "MINT.udiv", "MINT.urem"];

/// The sort hook of an MInt instance of width `n`: "MINT.MInt/n" (interned, so that it is a
/// `&'static str` like the other sort hooks).
fn mint_hook(n: u32) -> &'static str {
    static HOOKS: std::sync::Mutex<BTreeMap<u32, &'static str>> =
        std::sync::Mutex::new(BTreeMap::new());
    let mut hooks = HOOKS.lock().expect("mint hooks");
    hooks
        .entry(n)
        .or_insert_with(|| Box::leak(format!("{MINT_SORT}/{n}").into_boxed_str()))
}

/// The width of an MInt instance's sort hook.
fn mint_width(hook: &str) -> Option<u32> {
    hook.strip_prefix(MINT_SORT)?.strip_prefix('/')?.parse().ok()
}

/// An MInt literal `[+-]?[0-9]+[pP][0-9]+` (domains.md:2891): its integer and its suffix width.
fn mint_literal(text: &str) -> Option<(num_bigint::BigInt, u32)> {
    let at = text.rfind(['p', 'P'])?;
    let (value, width) = (&text[..at], &text[at + 1..]);
    let digits = value.strip_prefix(['+', '-']).unwrap_or(value);
    if digits.is_empty()
        || !digits.bytes().all(|b| b.is_ascii_digit())
        || width.is_empty()
        || !width.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let v: num_bigint::BigInt = value.strip_prefix('+').unwrap_or(value).parse().ok()?;
    Some((v, width.parse().ok()?))
}

/// The sort hook of Bytes: a theory sort whose carrier is Z3's sequences of 8-bit bit-vectors,
/// each sequence one byte array (domains.md:1996-2001). A sequence of bytes is exactly what a
/// byte array is, its length, positions and concatenation Z3's.
pub const BYTES_SORT: &str = "BYTES.Bytes";

/// Not a sort hook: the library's Endianness is a plain sort with the constructors LE and BE
/// (domains.md:2043-2044). A hooked operation's Endianness argument is any enumerated sort of
/// the text, and no constructor's name is read (kk:t405-hook-attribute [ruling.kore] (1)-(3)):
/// each element of that sort is one byte order, which one left to the model, the same at every
/// conversion (row bytes-conversion-added-enum-constructor, kk:t495-bytes-foreign-enum-value,
/// default described). The argument is passed to the operation as a Z3 Boolean, true for big
/// endian.
pub const ENDIANNESS: &str = "<Endianness>";

/// The argument and result sort hooks of an encoded hook.
fn hook_signature(hook: &str) -> Option<(Vec<&'static str>, &'static str)> {
    if let Some((_, k)) = BOOL_OPS.iter().find(|(n, _)| *n == hook) {
        return Some((vec![BOOL_SORT; *k], BOOL_SORT));
    }
    THEORY_OPS
        .iter()
        .find(|(n, _, _)| *n == hook)
        .map(|(_, a, r)| (a.to_vec(), *r))
}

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
        // An instance H{X} of a sort of one parameter, named as written; the load admits only
        // MInt's ([`Text::mint_instances`]), every other one being out of scope.
        Sort::Application { name, arguments } if arguments.len() == 1 => {
            let x = sort_name(&arguments[0], subst)?;
            if x.contains('{') {
                return Err(format!("parametric sort {name}: out of scope"));
            }
            Ok(format!("{name}{{{x}}}"))
        }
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
/// \equals{B, S}(e, \dv{B}("true")), B a sort declared with hook{}("BOOL.Bool"). The sort is
/// known by its hook, not its name (kk:t405-hook-attribute [ruling.kore] (1) to (3): no name is
/// read); `theory` is [`Text`]'s map of hooked sorts to their hooks.
fn is_ensures(pattern: &Pattern, theory: &BTreeMap<String, String>) -> bool {
    let bool_sort = |s: &Sort| matches!(s, Sort::Application { name, arguments } if arguments.is_empty() && theory.get(name).is_some_and(|h| h == BOOL_SORT));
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
fn without_ensures(right: &Pattern, theory: &BTreeMap<String, String>) -> Res<Pattern> {
    match right {
        Pattern::Exists {
            sort,
            variable,
            body,
        } => Ok(Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(without_ensures(body, theory)?),
        }),
        Pattern::And { arguments, .. } => match arguments.as_slice() {
            [q, e] if is_ensures(e, theory) => Ok(q.clone()),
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
            mint_sorts: BTreeSet::new(),
            float_sorts: BTreeSet::new(),
        };
        let mut seen = BTreeSet::new();
        text.read_module(definition, module, &mut seen)?;
        text.mint_instances()?;
        text.float_formats()?;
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
                        // MInt (domains.md:2888, `syntax {Width} MInt{Width}
                        // [hook(MINT.MInt)]`): its instances are read where the text gives
                        // their width ([`Text::mint_instances`]). Every other parametric sort
                        // is out of scope.
                        if parameters.len() == 1
                            && hook_of(attributes).as_deref() == Some(MINT_SORT)
                        {
                            self.mint_sorts.insert(name.clone());
                            continue;
                        }
                        return Err(format!("parametric sort {name}: out of scope"));
                    }
                    if hook_of(attributes).as_deref() == Some(FLOAT_SORT) {
                        self.float_sorts.insert(name.clone());
                    } else if *hooked || has_attr(attributes, "hook") {
                        // A hooked sort's domain is the hook's (kk:t405-hook-attribute (A)), its
                        // domain values the hook's values, not t440's tokens.
                        match hook_of(attributes) {
                            Some(h)
                                if [BOOL_SORT, INT_SORT, STRING_SORT, BYTES_SORT]
                                    .contains(&h.as_str()) =>
                            {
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
                            Some(h) if hook_signature(h).is_some() => {}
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

    /// The instances M{X} of the MInt sorts that the text writes, each a theory sort at the width
    /// the text gives it (row mint-kore-width, decided by-name): X's name, Sort followed by its
    /// numeral, writes the width, whatever nat{}() X carries; where X's name writes none, an MInt
    /// literal written at M{X} marks it, its suffix N making M{X} MInt{N} (kk:t800-mint-kore-width
    /// (3a); domains.md:2878-2882, "the sort of `0p8` is `MInt{8}`"). A sort no mark gives a width,
    /// literals of two widths at a nameless sort, a name of t800 (8)'s unruled spelling (a leading
    /// zero) and a width of 0 (kk:t526-int-to-mint (9)) are NOT CHECKABLE. An application of any
    /// other parametric sort is out of scope, as before.
    fn mint_instances(&mut self) -> Res<()> {
        let mut sorts: Vec<Sort> = vec![];
        let mut literals: Vec<(Sort, String)> = vec![];
        let visit = |p: &Pattern, sorts: &mut Vec<Sort>, literals: &mut Vec<(Sort, String)>| {
            p.for_each_sort(|s| sorts.push(s.clone()));
            k_rust_kore::kore::walk::for_each_post_order(p, |q| {
                if let Pattern::DomainValue { sort, value } = q
                    && let Ok(t) = value.as_utf8()
                {
                    literals.push((sort.clone(), t.to_string()));
                }
            });
        };
        for d in self.decls.values() {
            sorts.extend(d.args.iter().cloned());
            sorts.push(d.result.clone());
        }
        for (_, p, attributes) in &self.axioms {
            visit(p, &mut sorts, &mut literals);
            for a in &attributes.0 {
                visit(a, &mut sorts, &mut literals);
            }
        }
        for r in &self.rules {
            sorts.push(r.sort.clone());
            visit(&r.left, &mut sorts, &mut literals);
            visit(&r.right, &mut sorts, &mut literals);
        }
        let mut instances: BTreeSet<(String, String)> = BTreeSet::new();
        for s in &sorts {
            let Sort::Application { name, arguments } = s else {
                continue;
            };
            if arguments.is_empty() {
                continue;
            }
            match arguments.as_slice() {
                [Sort::Application { name: x, arguments: a }]
                    if a.is_empty() && self.mint_sorts.contains(name) =>
                {
                    instances.insert((name.clone(), x.clone()));
                }
                // A declaration's own MInt{W}, read at each instance where it is applied.
                [Sort::Variable(_)] if self.mint_sorts.contains(name) => {}
                _ => return Err(format!("parametric sort {name}: out of scope")),
            }
        }
        for (m, x) in instances {
            let at = format!("{m}{{{x}}}");
            let by_name = x
                .strip_prefix("Sort")
                .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
            let width = match by_name {
                Some(d) if d.starts_with('0') => {
                    return Err(format!(
                        "NOT CHECKABLE: t800: the width {x} writes at {at} (a leading zero, or 0) is not ruled"
                    ));
                }
                Some(d) => d.parse::<u32>().map_err(|_| {
                    format!("NOT CHECKABLE: t800: the width {x} writes at {at} is past a u32")
                })?,
                None => {
                    let marks: BTreeSet<u32> = literals
                        .iter()
                        .filter(|(s, _)| {
                            matches!(s, Sort::Application { name, arguments }
                                if *name == m && matches!(arguments.as_slice(),
                                    [Sort::Application { name: y, arguments: b }] if *y == x && b.is_empty()))
                        })
                        .filter_map(|(_, t)| mint_literal(t).map(|(_, w)| w))
                        .collect();
                    match marks.iter().collect::<Vec<_>>().as_slice() {
                        [w] if **w > 0 => **w,
                        [_] => {
                            return Err(format!("NOT CHECKABLE: t800: a width of 0 at {at} is not ruled"));
                        }
                        [] => {
                            return Err(format!(
                                "NOT CHECKABLE: t800: {at}'s name writes no width and no MInt literal marks it"
                            ));
                        }
                        _ => {
                            return Err(format!(
                                "NOT CHECKABLE: t800 (8): literals of two widths {marks:?} at {at}, whose name writes none"
                            ));
                        }
                    }
                }
            };
            self.sorts.push(at.clone());
            self.theory.insert(at, mint_hook(width).to_string());
        }
        Ok(())
    }

    /// Each Float sort at the one format its literals write (kk:t726-float-precision-exponent-bits
    /// (2): a literal's format is its suffix's), its carrier that format's data ([`FLOAT_SORT`]).
    /// Literals of two formats at one sort, or none, are NOT CHECKABLE, as is a format Z3's
    /// floating point does not hold within binary64 (precision 2 to 53, exponent 2 to 11): the
    /// thin formats of kk:t141-float-thin-formats among them.
    fn float_formats(&mut self) -> Res<()> {
        if self.float_sorts.is_empty() {
            return Ok(());
        }
        let mut literals: Vec<(Sort, String)> = vec![];
        let visit = |p: &Pattern, literals: &mut Vec<(Sort, String)>| {
            k_rust_kore::kore::walk::for_each_post_order(p, |q| {
                if let Pattern::DomainValue { sort, value } = q
                    && let Ok(t) = value.as_utf8()
                {
                    literals.push((sort.clone(), t.to_string()));
                }
            });
        };
        for (_, p, _) in &self.axioms {
            visit(p, &mut literals);
        }
        for r in &self.rules {
            visit(&r.left, &mut literals);
            visit(&r.right, &mut literals);
        }
        let none = BTreeMap::new();
        for f in self.float_sorts.clone() {
            let mut formats = BTreeSet::new();
            for (s, t) in &literals {
                if sort_name(s, &none).ok().as_deref() != Some(f.as_str()) {
                    continue;
                }
                match float_literal(t) {
                    Some((_, _, _, format)) => {
                        formats.insert(format);
                    }
                    None => {
                        return Err(format!(
                            "NOT CHECKABLE: theory: Float \\dv {t:?} at {f}, a spelling not encoded (Infinity, NaN, or a form the productions and the prose do not share: kk:t90, t144)"
                        ));
                    }
                }
            }
            let format = match formats.iter().collect::<Vec<_>>().as_slice() {
                [one] => **one,
                [] => {
                    return Err(format!("NOT CHECKABLE: theory: no Float literal gives {f} a format (kk:t726)"));
                }
                _ => {
                    return Err(format!(
                        "NOT CHECKABLE: theory: Float literals of formats {formats:?} at {f}: the engine reads one format"
                    ));
                }
            };
            if !(2..=53).contains(&format.0) || !(2..=11).contains(&format.1) {
                return Err(format!("NOT CHECKABLE: theory: the Float format {format:?} at {f} is not encoded"));
            }
            self.theory.insert(f, float_hook(format.0, format.1).to_string());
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
            let at = |s: &Sort, hook: &str| {
                sort_name(s, &none).is_ok_and(|n| {
                    if hook == ENDIANNESS {
                        // An enumerated sort of the text, neither hooked nor with domain values.
                        self.sorts.contains(&n)
                            && !self.theory.contains_key(&n)
                            && !self.dv_sorts.contains(&n)
                    } else if hook == MINT_SORT {
                        self.theory.get(&n).is_some_and(|h| mint_width(h).is_some())
                    } else if hook == FLOAT_SORT {
                        self.theory.get(&n).is_some_and(|h| float_format(h).is_some())
                    } else {
                        self.theory.get(&n).is_some_and(|h| h == hook)
                    }
                })
            };
            if let Some(h) = &d.attrs.hook {
                let (args, result) = hook_signature(h).expect("checked at read");
                if !d.params.is_empty()
                    || d.args.len() != args.len()
                    || !d.args.iter().zip(&args).all(|(s, a)| at(s, a))
                    || !at(&d.result, result)
                {
                    return Err(format!(
                        "NOT CHECKABLE: unencoded hook {h} at sorts other than the library's (symbol {name})"
                    ));
                }
                // A MINT hook's MInt positions are one MInt{Width} (domains.md:2888-3054): every
                // one at one width.
                let widths: BTreeSet<u32> = d
                    .args
                    .iter()
                    .zip(&args)
                    .chain([(&d.result, &result)])
                    .filter(|(_, a)| **a == MINT_SORT)
                    .filter_map(|(s, _)| {
                        let n = sort_name(s, &none).ok()?;
                        mint_width(self.theory.get(&n)?)
                    })
                    .collect();
                // A FLOAT hook's Float positions at one format (two formats are row
                // float-arith-mixed-formats', kk:t145, not encoded).
                let formats: BTreeSet<&String> = d
                    .args
                    .iter()
                    .zip(&args)
                    .chain([(&d.result, &result)])
                    .filter(|(_, a)| **a == FLOAT_SORT)
                    .filter_map(|(s, _)| self.theory.get(&sort_name(s, &none).ok()?))
                    .collect();
                if formats.len() > 1 {
                    return Err(format!(
                        "NOT CHECKABLE: unencoded hook {h} at Float sorts of formats {formats:?} (symbol {name})"
                    ));
                }
                if widths.len() > 1 {
                    return Err(format!(
                        "NOT CHECKABLE: unencoded hook {h} at MInt sorts of widths {widths:?} (symbol {name})"
                    ));
                }
                // The conventions the engine states at a hooked Int or String operation are its
                // value counts ([`Theory::conventions`]); injectivity or no confusion there is not
                // encoded.
                if result != BOOL_SORT || args.iter().any(|a| *a != BOOL_SORT) {
                    if d.attrs.injective || d.attrs.constructor {
                        return Err(format!(
                            "NOT CHECKABLE: theory: hooked symbol {name} ({h}) carries injective{{}}() or constructor{{}}()"
                        ));
                    }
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

    /// The sort hook of an Int, String, Bytes or MInt sort: a theory sort, whose carrier is Z3's.
    pub fn infinite(&self, sort: &str) -> Option<&'static str> {
        match self.theory.get(sort).map(String::as_str) {
            Some(INT_SORT) => Some(INT_SORT),
            Some(STRING_SORT) => Some(STRING_SORT),
            Some(BYTES_SORT) => Some(BYTES_SORT),
            Some(h) => mint_width(h)
                .map(mint_hook)
                .or_else(|| float_format(h).map(|(p, e)| float_hook(p, e))),
            _ => None,
        }
    }

    /// Whether a declared symbol carries this hook.
    pub fn has_hook(&self, hook: &str) -> bool {
        self.decls
            .values()
            .any(|d| d.attrs.hook.as_deref() == Some(hook))
    }

    /// Whether the text has an Int or String sort.
    pub fn has_theory_sort(&self) -> bool {
        self.sorts.iter().any(|s| self.infinite(s).is_some())
    }

    /// Whether a declared symbol carries the hook STRING.chr.
    pub fn has_chr(&self) -> bool {
        self.decls
            .values()
            .any(|d| d.attrs.hook.as_deref() == Some("STRING.chr"))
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
            "t802" => self.sorts.iter().any(|s| self.infinite(s) == Some(STRING_SORT)),
            // memsetBytes is not encoded: the row bears through replaceAtBytes alone.
            "t447" => self.has_hook("BYTES.replaceAt"),
            "t441" => MINT_DIVISIONS.iter().any(|h| self.has_hook(h)),
            "t843" => self.has_hook("FLOAT.root"),
            "t804" => FLOAT_ARITH.iter().any(|h| self.has_hook(h)),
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
    /// denotes. Empty for a mixed relation ([`Rel::funcs`]).
    table: Vec<Vec<Bool>>,
    /// The sort hooks of the arguments that are Int or String, in order: a mixed relation, whose
    /// tuples enumerate the other arguments (a theory position is index 0 in a tuple).
    th: Vec<&'static str>,
    /// For a mixed relation, `funcs[t][e]`: an uninterpreted Boolean function over the theory
    /// arguments, true where `e` is among the elements the application denotes.
    funcs: Vec<Vec<FuncDecl>>,
}

impl Rel {
    /// Whether `e` is among the values at tuple `t` and theory arguments `ths`.
    fn cell(&self, t: usize, e: usize, ths: &[Dynamic]) -> Bool {
        if self.th.is_empty() {
            return self.table[t][e].clone();
        }
        let args: Vec<&dyn Ast> = ths.iter().map(|d| d as &dyn Ast).collect();
        self.funcs[t][e].apply(&args).as_bool().expect("a Boolean function")
    }
}

/// A theory-sorted pattern's denotation: the elements `term` where `guard` holds.
type ThDen = Vec<(Bool, Dynamic)>;

/// A variable's value: an element of an enumerated carrier, or a Z3 term of a theory sort (a
/// bound constant).
#[derive(Clone, Debug)]
enum Val {
    E(usize),
    T(Dynamic),
}

fn z3_sort(hook: &str) -> z3::Sort {
    match hook {
        INT_SORT => z3::Sort::int(),
        STRING_SORT => z3::Sort::string(),
        BYTES_SORT => z3::Sort::seq(&z3::Sort::bitvector(8)),
        ENDIANNESS => z3::Sort::bool(),
        h if mint_width(h).is_some() => z3::Sort::bitvector(mint_width(h).expect("a width")),
        h if float_format(h).is_some() => {
            let (p, e) = float_format(h).expect("a format");
            z3::Sort::float(e, p)
        }
        _ => unreachable!("no Z3 sort for {hook}"),
    }
}

/// The theory of a text under a reading, encoded at a bound.
pub struct Theory<'t> {
    text: &'t Text,
    reading: Reading,
    bound: usize,
    active: BTreeMap<String, Vec<Bool>>,
    rels: BTreeMap<Key, Rel>,
    constraints: Vec<Bool>,
    /// The injectivity laws of symbols with an Int or String argument, written or added by a
    /// convention (KCore's ruling R3 on ENDCHECK A3): left out of the relaxed search that
    /// VALUE-ON-NO-MODEL asks for.
    inj_th: Vec<Bool>,
    /// The hooked operations with no value somewhere that a law gives a value at every argument:
    /// (symbol, hook, the law's source).
    pub value_laws: Vec<(String, String, String)>,
    /// Some value law is false as a closed sentence of its hook alone: a contradiction of the text
    /// that no carrier bound causes (KCore, 2026-12-05: VALUE-ON-NO-MODEL needs this; a no model
    /// with no such cause may be the bound's, and is VACUOUS).
    pub contradicted: bool,
    /// The next theory constant's number ([`Theory::fresh`]).
    counter: std::cell::Cell<usize>,
    /// STRING.chr beyond 0x2FFFF, uninterpreted (Z3's characters end there): its domain and value.
    chr_hi: (FuncDecl, FuncDecl),
    /// BYTES.replaceAt at t447's point under its reading rest: the interpretation's domain and
    /// value there, uninterpreted functions of (dest, index, src).
    replace_at_rest: (FuncDecl, FuncDecl),
    /// BYTES.int2bytes's value at arguments that are not numerals: an uninterpreted function of
    /// (length, I, big endian). The real operation is one such function, so every model of the
    /// text stays a model of the encoding (a weakening).
    int2bytes: FuncDecl,
    /// What the encoding states and leaves out, printed with every model.
    pub notes: Vec<String>,
    /// The hooks an evaluation applied where the encoder, not a reading, leaves the value
    /// uninterpreted (a weakening, [`Theory::weaken`]): a falsifier of such a theory may rest on
    /// it, and is NOT CHECKABLE. The freedom a reading states (unnamed-or-none) is no weakening.
    pub weakened: std::cell::RefCell<BTreeSet<String>>,
    /// The encoding's work so far, in enumerated cells ([`Theory::charge`]); past [`WORK_CAP`]
    /// the theory is NOT CHECKABLE (encoding size).
    work: std::cell::Cell<u64>,
    /// The rlimit Z3 consumed in this theory's checks so far (value-law checks and searches), and
    /// the most one check consumed ([`Theory::rlimit_spent`]).
    spent: std::cell::Cell<(u64, u64)>,
}

/// The most enumerated cells (argument tuples times elements, pairs of tuples for no confusion,
/// valuations) one theory's encoding builds. The bound is a count, so whether a text is within
/// it does not depend on the machine, the load or the scheduling; a text past it is NOT
/// CHECKABLE, never a pass. Measured 2026-12-05: the largest text the sweep decides,
/// c4913-fnmeet2-kseq-append-value, needs 6.8M cells (under 0.5 GiB); c2160's constructor of
/// eight Bool arguments needs 10M for its relation alone (6^8 tuples times 6 elements) and its
/// no confusion the square of the tuples, c850's twenty Bool arguments 6^20.
pub const WORK_CAP: u64 = 8_000_000;

/// Z3's resource limit for one search of the sweeps ([`Budget::sweep`]): the `rlimit` solver
/// parameter, a count of Z3's own work steps. Like [`WORK_CAP`] it is a count, so whether a
/// search finishes within it does not depend on the machine, the load or the scheduling (each
/// sweep task runs in a Z3 context of its own, so its searches start from the same state).
///
/// Measured 2026-12-05 (Z3 5.3.3 static, rlimit off, 40 s timeout, `ENDCHECK_TRACE_Z3`; 415
/// checks of c10, c4531, c5045, c1564, c711, c870, c200, c201, c1063 and c1065, ten processes
/// beside a machine load of 25-40 on 32 CPUs): checks that finished took at most 8.7M within 1 s,
/// 28.8M within 5 s, 36.7M within 10 s, 52.0M within 20 s and 121M within 40 s. Heavy checks
/// ran at 1.2M-8.7M per second (c5045 alone, 8.7M/s; c1063 and c1065, 1.2M/s), the same checks
/// consuming the same counts in every run. 100M is then what the fastest of them does in about
/// 11 s, and twice what any check finishing within 20 s under that load needed. At 100M (load
/// 40-60), 14 of the a4 sweep's 58 timeout rows of c1063, c1065, c200, c870 and c5045 decide
/// (VACUOUS), and one more stops on a decided search (c200 t802: infinite image).
pub const RLIMIT: u32 = 100_000_000;

/// The wall-clock backstop of a sweep search, in ms. [`RLIMIT`] took up to 162 s at a load of 55
/// on 32 CPUs (c870, 0.6M per second), and Z3 overran a 40 s timeout by up to 21 s (c711), so
/// 600 s fires only where Z3's work between two resource checks runs away; its reason says so.
pub const BACKSTOP_MS: u32 = 600_000;

/// Where Z3 stops one search.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// Z3's `rlimit` (0: none).
    pub rlimit: u32,
    /// The wall-clock timeout, in ms (0: none).
    pub backstop_ms: u32,
}

impl Budget {
    /// A wall-clock timeout alone (the single-control harnesses).
    pub const fn wall(ms: u32) -> Budget {
        Budget {
            rlimit: 0,
            backstop_ms: ms,
        }
    }

    /// The sweeps' budget: [`RLIMIT`] and [`BACKSTOP_MS`], or `ENDCHECK_RLIMIT` and
    /// `ENDCHECK_BACKSTOP_MS` where set (recalibration; 0 turns a stop off).
    pub fn sweep() -> Budget {
        let env = |name: &str, default: u32| {
            std::env::var(name)
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(default)
        };
        Budget {
            rlimit: env("ENDCHECK_RLIMIT", RLIMIT),
            backstop_ms: env("ENDCHECK_BACKSTOP_MS", BACKSTOP_MS),
        }
    }
}

/// The context's cumulative `rlimit count` (Z3 exposes it as an unsigned or a double statistic).
fn rlimit_count(solver: &Solver) -> u64 {
    match solver.get_statistics().value("rlimit count") {
        Some(z3::StatisticsValue::UInt(v)) => v as u64,
        Some(z3::StatisticsValue::Double(v)) => v as u64,
        None => 0,
    }
}

/// One `check` of `solver` under `budget`: its result, the rlimit it consumed, and at an unknown
/// which stop fired (`rlimit N`, `wall-clock backstop N ms`, or Z3's own reason, such as
/// incompleteness). `ENDCHECK_TRACE_Z3` logs each check's consumption and wall time.
fn check_within(solver: &Solver, budget: Budget) -> (SatResult, u64, Option<String>) {
    let mut params = Params::new();
    if budget.rlimit > 0 {
        params.set_u32("rlimit", budget.rlimit);
    }
    if budget.backstop_ms > 0 {
        params.set_u32("timeout", budget.backstop_ms);
    }
    solver.set_params(&params);
    let before = rlimit_count(solver);
    let t0 = std::time::Instant::now();
    let result = solver.check();
    let ms = t0.elapsed().as_millis();
    let after = rlimit_count(solver);
    // The statistic may be the counter truncated to 32 bits.
    let used = if after >= before {
        after - before
    } else {
        (after as u32).wrapping_sub(before as u32) as u64
    };
    let stop = (result == SatResult::Unknown).then(|| {
        let reason = solver.get_reason_unknown().unwrap_or_default();
        if budget.rlimit > 0 && used >= budget.rlimit as u64 {
            format!("rlimit {}", budget.rlimit)
        } else if budget.backstop_ms > 0
            && (ms >= budget.backstop_ms as u128 || matches!(reason.as_str(), "timeout" | "canceled"))
        {
            format!("wall-clock backstop {} ms", budget.backstop_ms)
        } else {
            reason
        }
    });
    if std::env::var("ENDCHECK_TRACE_Z3").is_ok() {
        eprintln!(
            "z3 check: {result:?} rlimit {used} {ms} ms{}",
            stop.as_deref().map(|s| format!(" ({s})")).unwrap_or_default()
        );
    }
    (result, used, stop)
}

type Env = BTreeMap<String, (String, Val)>;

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
            inj_th: vec![],
            value_laws: vec![],
            contradicted: false,
            counter: std::cell::Cell::new(0),
            chr_hi: (
                FuncDecl::new("chr>0x2FFFF|defined", &[&z3::Sort::int()], &z3::Sort::bool()),
                FuncDecl::new("chr>0x2FFFF|value", &[&z3::Sort::int()], &z3::Sort::string()),
            ),
            replace_at_rest: {
                let (b, i) = (z3_sort(BYTES_SORT), z3::Sort::int());
                (
                    FuncDecl::new("replaceAt|t447-rest|defined", &[&b, &i, &b], &z3::Sort::bool()),
                    FuncDecl::new("replaceAt|t447-rest|value", &[&b, &i, &b], &b),
                )
            },
            int2bytes: {
                let (b, i) = (z3_sort(BYTES_SORT), z3::Sort::int());
                FuncDecl::new("int2bytes|value", &[&i, &i, &z3::Sort::bool()], &b)
            },
            notes: vec![],
            work: std::cell::Cell::new(0),
            spent: std::cell::Cell::new((0, 0)),
            weakened: std::cell::RefCell::new(BTreeSet::new()),
        };
        if text.has_hook("BYTES.int2bytes") {
            theory.notes.push(
                "BYTES.int2bytes: computed at numeral arguments (t180), uninterpreted elsewhere (a falsifier is NOT CHECKABLE)"
                    .into(),
            );
        }
        if bound < 2 && !text.theory.is_empty() {
            return Err("a bound below 2 holds no Bool carrier".into());
        }
        for sort in &text.sorts {
            if text.infinite(sort).is_some() {
                // A theory sort: its elements are Z3 terms, never enumerated; one placeholder
                // position, always active, stands for a theory argument in a tuple.
                theory
                    .active
                    .insert(sort.clone(), vec![Bool::from_bool(true)]);
                continue;
            }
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
        let trace = std::env::var("ENDCHECK_TRACE").is_ok();
        let t0 = std::time::Instant::now();
        for key in keys {
            theory.add_relation(key)?;
        }
        if trace {
            eprintln!("trace: relations {} ms", t0.elapsed().as_millis());
        }
        theory.hooks()?;
        theory.rule_forms()?;
        if trace {
            eprintln!("trace: rule forms {} ms", t0.elapsed().as_millis());
        }
        theory.written()?;
        if trace {
            eprintln!("trace: written {} ms", t0.elapsed().as_millis());
        }
        theory.conventions()?;
        if trace {
            eprintln!(
                "trace: conventions {} ms, work {} cells",
                t0.elapsed().as_millis(),
                theory.work.get()
            );
        }
        theory.budget()?;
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
            let (valuations, _) = self.valuations_th(&fl, &none).map_err(form)?;
            if let Some((env, _)) = valuations.first() {
                self.eval(&rule.left, &none, env).map_err(form)?;
                self.eval(&rule.right, &none, env).map_err(form)?;
            }
        }
        Ok(())
    }

    fn add_relation(&mut self, key: Key) -> Res<()> {
        // A theory sort's \dv and a hooked Int or String operation are evaluated, not related
        // ([`Theory::eval_th`], [`Theory::theory_op`]).
        if key.0 == DV && self.text.infinite(&key.1[0]).is_some() {
            return Ok(());
        }
        if key.0 != DV
            && let Some(h) = self.text.decls.get(&key.0).and_then(|d| d.attrs.hook.as_ref())
            && THEORY_OPS.iter().any(|(n, _, _)| n == h)
        {
            return Ok(());
        }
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
        if self.text.infinite(&result).is_some() {
            return Err(format!(
                "NOT CHECKABLE: theory: a non-hooked symbol {} into the theory sort {result}",
                key.0
            ));
        }
        let th: Vec<&'static str> = args.iter().filter_map(|s| self.text.infinite(s)).collect();
        let sizes: Vec<usize> = args.iter().map(|s| self.size(s)).collect();
        let tuples = self.tuples_charged(&sizes, self.bound as u64)?;
        let mut table = vec![];
        let mut funcs = vec![];
        let domain: Vec<z3::Sort> = th.iter().map(|h| z3_sort(h)).collect();
        let domain: Vec<&z3::Sort> = domain.iter().collect();
        for t in &tuples {
            let guard = self.tuple_active(&args, t);
            let mut row = vec![];
            let mut frow = vec![];
            for e in 0..self.bound {
                let name = format!("{}{:?}|{t:?}|{e}", key.0, key.1);
                if th.is_empty() {
                    let b = Bool::new_const(name);
                    // Only active arguments and results are related.
                    self.constraints
                        .push(b.implies(and(&[guard.clone(), self.active[&result][e].clone()])));
                    row.push(b);
                } else {
                    let f = FuncDecl::new(name, &domain, &z3::Sort::bool());
                    let xs = self.fresh_all(&th);
                    let refs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
                    let b = f.apply(&refs).as_bool().expect("a Boolean function");
                    let c = b.implies(and(&[guard.clone(), self.active[&result][e].clone()]));
                    let c = self.bind(true, &xs, c);
                    self.constraints.push(c);
                    frow.push(f);
                }
            }
            table.push(row);
            funcs.push(frow);
        }
        if th.is_empty() {
            funcs.clear();
        } else {
            table.clear();
        }
        self.rels.insert(
            key,
            Rel {
                args,
                result,
                tuples,
                table,
                th,
                funcs,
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
        if sort == PARAM_SORT || self.text.infinite(sort).is_some() {
            1
        } else {
            self.bound
        }
    }

    /// Adds `cells` to the encoding's work; false once the work is past [`WORK_CAP`] (the work
    /// then stays past it, and [`Theory::budget`] refuses the theory).
    fn charge(&self, cells: u64) -> bool {
        self.work.set(self.work.get().saturating_add(cells));
        self.work.get() <= WORK_CAP
    }

    /// NOT CHECKABLE where the encoding's work is past [`WORK_CAP`].
    fn budget(&self) -> Res<()> {
        if self.work.get() > WORK_CAP {
            return Err(format!(
                "NOT CHECKABLE: encoding size: more than {WORK_CAP} enumerated cells at bound {}",
                self.bound
            ));
        }
        Ok(())
    }

    /// Every tuple over `sizes`, each charged `per` cells, or NOT CHECKABLE (encoding size)
    /// before the enumeration where they are past the cap.
    fn tuples_charged(&self, sizes: &[usize], per: u64) -> Res<Vec<Vec<usize>>> {
        let n = sizes
            .iter()
            .try_fold(1u64, |acc, &k| acc.checked_mul(k as u64))
            .unwrap_or(u64::MAX);
        if !self.charge(n.saturating_mul(per.max(1))) {
            self.budget()?;
        }
        Ok(tuples(sizes))
    }

    /// A new theory constant of the sort hook, to be bound by [`Theory::bind`] and nowhere else
    /// free (a free one would be read existentially).
    fn fresh(&self, hook: &str) -> Dynamic {
        let n = self.counter.get();
        self.counter.set(n + 1);
        Dynamic::new_const(format!("th|{n}"), &z3_sort(hook))
    }

    fn fresh_all(&self, hooks: &[&'static str]) -> Vec<Dynamic> {
        hooks.iter().map(|h| self.fresh(h)).collect()
    }

    /// Under scalar-values-only (row string-surrogate-code-points), a String holds no surrogate:
    /// every character in U+0000-U+D7FF or U+E000-U+2FFFF, Z3's last character (KCore's R4).
    fn in_domain(&self, x: &Dynamic) -> Bool {
        let Some(s) = x.as_string() else {
            return Bool::from_bool(true);
        };
        if self.reading.surrogates == Surrogates::SurrogatesAreCharacters {
            return Bool::from_bool(true);
        }
        s.regex_matches(&scalar_strings())
    }

    /// `\forall xs. dom(xs) -> body` or `\exists xs. dom(xs) /\ body`, the theory constants
    /// `xs` bound; `body` itself where there are none.
    fn bind(&self, forall: bool, xs: &[Dynamic], body: Bool) -> Bool {
        if xs.is_empty() {
            return body;
        }
        let dom = and(&xs.iter().map(|x| self.in_domain(x)).collect::<Vec<_>>());
        let refs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
        if forall {
            z3::ast::forall_const(&refs, &[], &dom.implies(&body))
        } else {
            z3::ast::exists_const(&refs, &[], &and(&[dom, body]))
        }
    }

    /// The denotation of `pattern` under `env`: its sort and one Boolean per carrier element.
    fn eval(
        &self,
        pattern: &Pattern,
        subst: &BTreeMap<String, String>,
        env: &Env,
    ) -> Res<(String, Vec<Bool>)> {
        if let Some(sort) = connective_sort(pattern)
            && self.text.infinite(&sort_name(sort, subst)?).is_some()
        {
            return Err(format!(
                "NOT CHECKABLE: theory: {} where a pattern of an enumerated sort is read",
                construct_name(pattern)
            ));
        }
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
                let Val::E(i) = i else {
                    return Err(format!(
                        "NOT CHECKABLE: theory: the theory-sorted variable {name} read as an element of an enumerated sort"
                    ));
                };
                let den = (0..self.size(&sort))
                    .map(|e| Bool::from_bool(e == *i))
                    .collect();
                (sort, den)
            }
            Pattern::Application { symbol, arguments } if self.theory_hook(&symbol.name).is_some() => {
                // A hooked comparison into Bool: true (element 0) or false (element 1).
                let (hook, sorts) = self.theory_hook(&symbol.name).expect("hooked");
                let (_, result) = hook_signature(&hook).expect("encoded");
                if result != BOOL_SORT {
                    return Err(format!(
                        "NOT CHECKABLE: theory: {hook} where a pattern of an enumerated sort is read"
                    ));
                }
                let lists = self.eval_th_args(arguments, &sorts, subst, env)?;
                let mut den = vec![vec![]; self.size(&sorts.1)];
                for (g, terms) in combinations(&lists) {
                    let (defined, value) = self.theory_op(&hook, &terms, &sorts.1);
                    let v = value.as_bool().expect("a comparison");
                    den[0].push(and(&[g.clone(), defined.clone(), v.clone()]));
                    den[1].push(and(&[g, defined, v.not()]));
                }
                (sorts.1.clone(), den.iter().map(|c| or(c)).collect())
            }
            Pattern::Application { symbol, arguments } => {
                let key = instance_key(symbol, subst)?;
                let rel = self
                    .rels
                    .get(&key)
                    .ok_or_else(|| format!("no relation for {key:?}"))?;
                // Enumerated arguments by element; theory arguments as (guard, term) lists.
                let mut dens = vec![];
                let mut lists = vec![];
                for (a, s) in arguments.iter().zip(&rel.args) {
                    if self.text.infinite(s).is_some() {
                        lists.push(self.eval_th(a, subst, env)?);
                        dens.push(vec![Bool::from_bool(true)]);
                    } else {
                        dens.push(self.eval(a, subst, env)?.1);
                    }
                }
                let combos = combinations(&lists);
                let mut den = vec![vec![]; self.size(&rel.result)];
                let cells = (rel.tuples.len() as u64)
                    .saturating_mul(self.size(&rel.result) as u64)
                    .saturating_mul(combos.len().max(1) as u64);
                if !self.charge(cells) {
                    self.budget()?;
                }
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
                    for (g, terms) in &combos {
                        for (e, cell) in den.iter_mut().enumerate() {
                            cell.push(and(&[args.clone(), g.clone(), rel.cell(t, e, terms)]));
                        }
                    }
                }
                (rel.result.clone(), den.iter().map(|c| or(c)).collect())
            }
            Pattern::DomainValue { sort, .. }
                if self.text.infinite(&sort_name(sort, subst)?).is_some() =>
            {
                return Err(
                    "NOT CHECKABLE: theory: a theory sort's \\dv where a pattern of an enumerated sort is read".into(),
                );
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
                if let Some(hook) = self.text.infinite(&vs) {
                    let x = self.fresh(hook);
                    let mut inner = env.clone();
                    inner.insert(variable.name.clone(), (vs.clone(), Val::T(x.clone())));
                    let (_, d) = self.eval(body, subst, &inner)?;
                    let den = d
                        .iter()
                        .enumerate()
                        .map(|(e, b)| {
                            let q = self.bind(!exists, std::slice::from_ref(&x), b.clone());
                            and(&[q, self.active[&sort][e].clone()])
                        })
                        .collect();
                    return Ok((sort, den));
                }
                let mut cols = vec![vec![]; self.size(&sort)];
                for v in 0..self.size(&vs) {
                    let mut inner = env.clone();
                    inner.insert(variable.name.clone(), (vs.clone(), Val::E(v)));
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
                if let Pattern::Ceil { operand_sort, .. } | Pattern::Floor { operand_sort, .. } =
                    pattern
                    && self.text.infinite(&sort_name(operand_sort, subst)?).is_some()
                {
                    if matches!(pattern, Pattern::Floor { .. }) {
                        return Err("NOT CHECKABLE: theory: \\floor at a theory sort".into());
                    }
                    let l = self.eval_th(argument, subst, env)?;
                    let b = or(&l.iter().map(|(g, _)| g.clone()).collect::<Vec<_>>());
                    return Ok(self.predicate(sort, b));
                }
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
                if let Pattern::Equals { operand_sort, .. } | Pattern::In { operand_sort, .. } =
                    pattern
                    && self.text.infinite(&sort_name(operand_sort, subst)?).is_some()
                {
                    let l = self.eval_th(left, subst, env)?;
                    let r = self.eval_th(right, subst, env)?;
                    let b = if matches!(pattern, Pattern::Equals { .. }) {
                        // The same set: each side's elements among the other's.
                        and(&[within(&l, &r), within(&r, &l)])
                    } else {
                        let mut hits = vec![];
                        for (g, t) in &l {
                            for (h, u) in &r {
                                hits.push(and(&[g.clone(), h.clone(), t.eq(u)]));
                            }
                        }
                        or(&hits)
                    };
                    return Ok(self.predicate(sort, b));
                }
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

    /// A hooked Int or String operation's hook and its argument and result sorts.
    fn theory_hook(&self, name: &str) -> Option<(String, (Vec<String>, String))> {
        let d = self.text.decls.get(name)?;
        let h = d.attrs.hook.as_ref()?;
        THEORY_OPS.iter().find(|(n, _, _)| n == h)?;
        let none = BTreeMap::new();
        let args = d.args.iter().map(|s| sort_name(s, &none).ok()).collect::<Option<_>>()?;
        Some((h.clone(), (args, sort_name(&d.result, &none).ok()?)))
    }

    fn eval_th_args(
        &self,
        arguments: &[Pattern],
        sorts: &(Vec<String>, String),
        subst: &BTreeMap<String, String>,
        env: &Env,
    ) -> Res<Vec<ThDen>> {
        arguments
            .iter()
            .zip(&sorts.0)
            .map(|(a, s)| {
                if self.text.infinite(s).is_none() {
                    // An Endianness argument ([`ENDIANNESS`]; the load admits an enumerated sort
                    // at no other position): each element of its denotation, as its byte order.
                    if !self.text.theory.contains_key(s) {
                        let (_, den) = self.eval(a, subst, env)?;
                        return Ok(den
                            .into_iter()
                            .enumerate()
                            .map(|(e, d)| {
                                let big = Bool::new_const(format!("big-endian|{s}|{e}"));
                                (and(&[self.active[s][e].clone(), d]), Dynamic::from_ast(&big))
                            })
                            .collect());
                    }
                    return Err(format!("NOT CHECKABLE: theory: an argument at {s}"));
                }
                self.eval_th(a, subst, env)
            })
            .collect()
    }

    /// A hook row (KCore's R5): whether the operation has a value at the terms, and the value,
    /// as K's text states it (kk:t405-hook-attribute (A); the lines at [`THEORY_OPS`]). Where
    /// domains.md says division by zero is `#False` (1232-1236), settled kk:t31 gives no value.
    fn theory_op(&self, hook: &str, terms: &[Dynamic], result: &str) -> (Bool, Dynamic) {
        if hook.starts_with("MINT.") {
            return self.mint_op(hook, terms, result);
        }
        if hook.starts_with("FLOAT.") {
            return self.float_op(hook, terms);
        }
        let yes = Bool::from_bool(true);
        let int = |k: usize| terms[k].as_int().expect("an Int argument");
        let string = |k: usize| terms[k].as_string().expect("a String argument");
        let bytes = |k: usize| terms[k].as_seq().expect("a Bytes argument");
        // A valid index of a Bytes of length L: 0 <= i < L (kk:t177-bytes-valid-index, settled;
        // domains.md:2104-2105).
        let valid = |b: &Seq, i: &Int| Bool::and(&[i.ge(Int::from_i64(0)), i.lt(b.length())]);
        let euclid = || (int(0).div(int(1)), int(0).modulo(int(1)));
        // t-division rounds the quotient towards zero (domains.md:1232): where the Euclidean
        // remainder r (0 <= r < |b|) is 0 or a >= 0 the Euclidean quotient q is already a/b
        // truncated; else a < 0 and a/b lies strictly between q and q+1 (b > 0) or between q-1
        // and q (b < 0), so truncation towards zero is q+1 or q-1. The remainder is a - b*quotient.
        let tdiv = || {
            let (q, r) = euclid();
            let exact = Bool::or(&[r.eq(Int::from_i64(0)), int(0).ge(Int::from_i64(0))]);
            let adjusted = int(1)
                .gt(Int::from_i64(0))
                .ite(&(q.clone() + Int::from_i64(1)), &(q.clone() - Int::from_i64(1)));
            exact.ite(&q, &adjusted)
        };
        let nonzero = || int(1).eq(Int::from_i64(0)).not();
        match hook {
            "INT.add" => (yes, Dynamic::from_ast(&(int(0) + int(1)))),
            "INT.sub" => (yes, Dynamic::from_ast(&(int(0) - int(1)))),
            "INT.mul" => (yes, Dynamic::from_ast(&(int(0) * int(1)))),
            "INT.tdiv" => (nonzero(), Dynamic::from_ast(&tdiv())),
            "INT.tmod" => (nonzero(), Dynamic::from_ast(&(int(0) - int(1) * tdiv()))),
            "INT.ediv" => (nonzero(), Dynamic::from_ast(&euclid().0)),
            "INT.emod" => (nonzero(), Dynamic::from_ast(&euclid().1)),
            "INT.le" => (yes, Dynamic::from_ast(&int(0).le(int(1)))),
            "INT.lt" => (yes, Dynamic::from_ast(&int(0).lt(int(1)))),
            "INT.ge" => (yes, Dynamic::from_ast(&int(0).ge(int(1)))),
            "INT.gt" => (yes, Dynamic::from_ast(&int(0).gt(int(1)))),
            "INT.eq" | "STRING.eq" => (yes, Dynamic::from_ast(&terms[0].eq(&terms[1]))),
            "INT.ne" | "STRING.ne" => (yes, Dynamic::from_ast(&terms[0].eq(&terms[1]).not())),
            "STRING.concat" => (yes, Dynamic::from_ast(&z3::ast::String::concat(&[string(0), string(1)]))),
            // A String's length is its number of characters (domains.md:1730-1733), Z3's str.len.
            "STRING.length" => (yes, Dynamic::from_ast(&string(0).length())),
            "STRING.chr" => self.chr(&int(0)),
            "BYTES.empty" => (yes, Dynamic::from_ast(&Seq::empty(&z3::Sort::bitvector(8)))),
            "BYTES.length" => (yes, Dynamic::from_ast(&bytes(0).length())),
            "BYTES.concat" => (yes, Dynamic::from_ast(&Seq::concat(&[bytes(0), bytes(1)]))),
            "BYTES.get" => {
                let (b, i) = (bytes(0), int(1));
                let byte = b.nth(i.clone()).as_bv().expect("a byte");
                (valid(&b, &i), Dynamic::from_ast(&byte.to_int(false)))
            }
            "BYTES.update" => {
                let (b, i, v) = (bytes(0), int(1), int(2));
                let in_range = Bool::and(&[v.ge(Int::from_i64(0)), v.le(Int::from_i64(255))]);
                let one = Int::from_i64(1);
                let value = Seq::concat(&[
                    seq_extract(&b, &Int::from_i64(0), &i),
                    Seq::unit(&BV::from_int(&v, 8)),
                    seq_extract(&b, &(i.clone() + one.clone()), &(b.length() - i.clone() - one)),
                ]);
                (Bool::and(&[valid(&b, &i), in_range]), Dynamic::from_ast(&value))
            }
            "BYTES.substr" => {
                let (b, s, e) = (bytes(0), int(1), int(2));
                let defined =
                    Bool::and(&[s.ge(Int::from_i64(0)), e.ge(&s), b.length().ge(&e)]);
                (defined, Dynamic::from_ast(&seq_extract(&b, &s, &(e.clone() - s.clone()))))
            }
            "BYTES.replaceAt" => self.replace_at(&bytes(0), &int(1), &bytes(2)),
            "BYTES.int2bytes" => {
                let big = terms[2].as_bool().expect("a byte order");
                let numeral = |k: usize| int(k).simplify().as_i64();
                let value = match (numeral(0), numeral(1)) {
                    (Some(length), Some(i)) if (0..=4096).contains(&length) => {
                        Dynamic::from_ast(&big.ite(
                            &bytes_literal(&int2bytes_be(length as usize, i)),
                            &bytes_literal(
                                &int2bytes_be(length as usize, i).into_iter().rev().collect::<Vec<_>>(),
                            ),
                        ))
                    }
                    _ => self.int2bytes.apply(&[&int(0), &int(1), &big]),
                };
                (yes, value)
            }
            _ => unreachable!("THEORY_OPS"),
        }
    }

    /// replaceAtBytes(dest, index, src), N = length(src): dest "except the `N` elements starting
    /// at `index` are replaced with the contents of `src`", "#False if `index` + `N` is not a
    /// valid index" (domains.md:2142-2147). The registry's decided rows read the #False sentence
    /// of the replaced positions: at N = 0 nothing is replaced and the value is dest at every
    /// index (replaceat-empty-off-range, description, kk:t448); at 0 <= index and index + N <=
    /// length(dest) the run lies in dest, its end included (replaceat-end-bound, description,
    /// kk:t178). At index < 0 with index + N a valid index (0 <= index + N < length(dest),
    /// kk:t177) is t447's point, row bytes-negative-start; elsewhere a replaced position lies
    /// outside dest and there is no value.
    fn replace_at(&self, dest: &Seq, index: &Int, src: &Seq) -> (Bool, Dynamic) {
        let zero = Int::from_i64(0);
        let (n, len) = (src.length(), dest.length());
        let end = index.clone() + n.clone();
        let empty = n.eq(&zero);
        let inside = Bool::and(&[index.ge(&zero), end.le(&len)]);
        let replaced = Seq::concat(&[
            seq_extract(dest, &zero, index),
            src.clone(),
            seq_extract(dest, &end, &(len.clone() - end.clone())),
        ]);
        let computed = empty.ite(dest, &replaced);
        let stated = Bool::or(&[empty.clone(), inside]);
        match self.reading.bytes_negative_start {
            BytesNegativeStart::NoValue => (stated, Dynamic::from_ast(&computed)),
            BytesNegativeStart::Rest => {
                let point = Bool::and(&[
                    empty.not(),
                    index.lt(&zero),
                    end.ge(&zero),
                    end.lt(&len),
                ]);
                let args: [&dyn Ast; 3] = [dest, index, src];
                let defined = self.replace_at_rest.0.apply(&args).as_bool().expect("Boolean");
                let value = self.replace_at_rest.1.apply(&args).as_seq().expect("a Bytes");
                (
                    Bool::or(&[stated, Bool::and(&[point.clone(), defined])]),
                    Dynamic::from_ast(&point.ite(&value, &computed)),
                )
            }
        }
    }

    /// A MINT hook at machine integers of one width N, each a Z3 bit-vector of N bits, bit 0 the
    /// least significant; the unsigned reading is Z3's bv2int, the signed one 2's complement
    /// (domains.md:2886-2887, 2911-2915; kk:t497-mint-bitwise). The lines are at [`THEORY_OPS`].
    /// The arithmetic and the left shift are the residue modulo 2^N of the integer result
    /// (kk:t499-mint-result-outside-width), the right shifts the floor at the amount read unsigned
    /// (kk:t500-mint-right-shifts), Int2MInt the residue (kk:t526-int-to-mint), MInt2Signed and
    /// MInt2Unsigned the two readings (kk:t521-mint-to-int), the min/max one of the operands
    /// (kk:t560-mint-min-max): Z3's bv operations are exactly these values, at every argument.
    fn mint_op(&self, hook: &str, terms: &[Dynamic], result: &str) -> (Bool, Dynamic) {
        let yes = || Bool::from_bool(true);
        let bv = |k: usize| terms[k].as_bv().expect("an MInt argument");
        let m = |b: BV| (yes(), Dynamic::from_ast(&b));
        let p = |b: Bool| (yes(), Dynamic::from_ast(&b));
        match hook {
            "MINT.not" => m(bv(0).bvnot()),
            "MINT.neg" => m(bv(0).bvneg()),
            "MINT.add" => m(bv(0).bvadd(&bv(1))),
            "MINT.sub" => m(bv(0).bvsub(&bv(1))),
            "MINT.mul" => m(bv(0).bvmul(&bv(1))),
            "MINT.shl" => m(bv(0).bvshl(&bv(1))),
            "MINT.ashr" => m(bv(0).bvashr(&bv(1))),
            "MINT.lshr" => m(bv(0).bvlshr(&bv(1))),
            "MINT.and" => m(bv(0).bvand(&bv(1))),
            "MINT.xor" => m(bv(0).bvxor(&bv(1))),
            "MINT.or" => m(bv(0).bvor(&bv(1))),
            "MINT.slt" => p(bv(0).bvslt(&bv(1))),
            "MINT.ult" => p(bv(0).bvult(&bv(1))),
            "MINT.sle" => p(bv(0).bvsle(&bv(1))),
            "MINT.ule" => p(bv(0).bvule(&bv(1))),
            "MINT.sgt" => p(bv(0).bvsgt(&bv(1))),
            "MINT.ugt" => p(bv(0).bvugt(&bv(1))),
            "MINT.sge" => p(bv(0).bvsge(&bv(1))),
            "MINT.uge" => p(bv(0).bvuge(&bv(1))),
            "MINT.eq" => p(bv(0).eq(&bv(1))),
            "MINT.ne" => p(bv(0).eq(&bv(1)).not()),
            "MINT.smax" => m(bv(0).bvslt(&bv(1)).ite(&bv(1), &bv(0))),
            "MINT.smin" => m(bv(0).bvslt(&bv(1)).ite(&bv(0), &bv(1))),
            "MINT.umax" => m(bv(0).bvult(&bv(1)).ite(&bv(1), &bv(0))),
            "MINT.umin" => m(bv(0).bvult(&bv(1)).ite(&bv(0), &bv(1))),
            "MINT.svalue" => (yes(), Dynamic::from_ast(&bv(0).to_int(true))),
            "MINT.uvalue" => (yes(), Dynamic::from_ast(&bv(0).to_int(false))),
            "MINT.integer" => {
                let w = self
                    .text
                    .infinite(result)
                    .and_then(mint_width)
                    .expect("Int2MInt's result an MInt instance, checked at load");
                m(BV::from_int(&terms[0].as_int().expect("an Int argument"), w))
            }
            "MINT.bitwidth" => (yes(), Dynamic::from_ast(&Int::from_u64(bv(0).get_size() as u64))),
            h if MINT_DIVISIONS.contains(&h) => self.mint_div(h, &bv(0), &bv(1)),
            _ => unreachable!("THEORY_OPS"),
        }
    }

    /// /sMInt, %sMInt, /uMInt, %uMInt (domains.md:3005-3008; 2982-2986). At a nonzero divisor the
    /// unsigned ones are the quotient, rounded down, and the remainder of the unsigned readings;
    /// the signed ones are the same where both operands' signed readings are non-negative (the
    /// two readings then agree), and uninterpreted at a negative operand, whose rounding and sign
    /// kk:t441-mint-division-by-zero leaves "not ruled here" (a weakening: a falsifier is NOT
    /// CHECKABLE). At a zero divisor, row mint-division-by-zero ([`MintDivZero`]).
    fn mint_div(&self, hook: &str, a: &BV, b: &BV) -> (Bool, Dynamic) {
        let w = a.get_size();
        let s = z3::Sort::bitvector(w);
        let zero = BV::from_u64(0, w);
        let at_zero = b.eq(&zero);
        let rem = hook.ends_with("rem");
        let computed = if rem { a.bvurem(b) } else { a.bvudiv(b) };
        let uninterpreted = |what: &str, args: &[&BV]| {
            let domain: Vec<&z3::Sort> = args.iter().map(|_| &s).collect();
            let refs: Vec<&dyn Ast> = args.iter().map(|x| *x as &dyn Ast).collect();
            let defined = FuncDecl::new(format!("{hook}/{w}|{what}|defined"), &domain, &z3::Sort::bool());
            let value = FuncDecl::new(format!("{hook}/{w}|{what}|value"), &domain, &s);
            (
                defined.apply(&refs).as_bool().expect("Boolean"),
                value.apply(&refs).as_bv().expect("an MInt"),
            )
        };
        let (defined, value) = if hook.starts_with("MINT.s") {
            let negative = Bool::or(&[a.bvslt(&zero), b.bvslt(&zero)]);
            let (d, v) = uninterpreted("negative-operand", &[a, b]);
            (negative.ite(&d, &Bool::from_bool(true)), negative.ite(&v, &computed))
        } else {
            (Bool::from_bool(true), computed)
        };
        let (zd, zv) = match self.reading.mint_div_zero {
            MintDivZero::NoValue => (Bool::from_bool(false), zero.clone()),
            MintDivZero::ModulusDividend if rem => (Bool::from_bool(true), a.clone()),
            MintDivZero::Rest | MintDivZero::ModulusDividend => uninterpreted("t441-rest", &[a]),
            MintDivZero::SomeValue => (Bool::from_bool(true), uninterpreted("t441-some-value", &[a]).1),
        };
        (
            at_zero.ite(&zd, &defined),
            Dynamic::from_ast(&at_zero.ite(&zv, &value)),
        )
    }

    /// Records that `hook` is uninterpreted by the encoder where `at` holds, unless `at` is
    /// false at the evaluated arguments ([`Theory::weakened`]).
    fn weaken(&self, at: &Bool, hook: &str) {
        if !is_false(&at.simplify()) {
            self.weakened.borrow_mut().insert(hook.to_string());
        }
    }

    /// An uninterpreted domain and value of a FLOAT hook at its arguments: the interpretation's
    /// choice, one per argument tuple.
    fn float_free(&self, hook: &str, args: &[&Dynamic], range: &z3::Sort) -> (Bool, Dynamic) {
        let sorts: Vec<z3::Sort> = args.iter().map(|x| x.get_sort()).collect();
        let domain: Vec<&z3::Sort> = sorts.iter().collect();
        let refs: Vec<&dyn Ast> = args.iter().map(|x| *x as &dyn Ast).collect();
        let tag = sorts.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(",");
        let defined = FuncDecl::new(format!("{hook}|{tag}|defined"), &domain, &z3::Sort::bool());
        let value = FuncDecl::new(format!("{hook}|{tag}|value"), &domain, range);
        (defined.apply(&refs).as_bool().expect("Boolean"), value.apply(&refs))
    }

    /// A FLOAT hook at the data of the text's one format ([`FLOAT_SORT`]); the lines are at
    /// [`THEORY_OPS`]. The comparisons are IEEE 754's (Z3's fp.leq, fp.lt, fp.geq, fp.gt,
    /// fp.eq: NaN in no order and unequal to itself, the two zeros equal; domains.md:1631-1638)
    /// at operands that are no infinity; at an infinity the value is row
    /// float-infinity-token-order's (kk:t144-float-comparisons), not encoded: uninterpreted.
    fn float_op(&self, hook: &str, terms: &[Dynamic]) -> (Bool, Dynamic) {
        let fl = |k: usize| terms[k].as_float().expect("a Float argument");
        if hook == "FLOAT.root" {
            return self.float_root(&terms[0], &terms[1]);
        }
        if FLOAT_ARITH.contains(&hook) {
            return self.float_arith(hook, terms);
        }
        let (a, b) = (fl(0), fl(1));
        let value = match hook {
            "FLOAT.le" => a.le(&b),
            "FLOAT.lt" => a.lt(&b),
            "FLOAT.ge" => a.ge(&b),
            "FLOAT.gt" => a.gt(&b),
            "FLOAT.eq" => a.eq_fpa(&b),
            _ => unreachable!("THEORY_OPS"),
        };
        let infinite = Bool::or(&[a.is_infinite(), b.is_infinite()]);
        self.weaken(&infinite, hook);
        let (d, v) = self.float_free(hook, &[&terms[0], &terms[1]], &z3::Sort::bool());
        (
            infinite.ite(&d, &Bool::from_bool(true)),
            Dynamic::from_ast(&infinite.ite(&v.as_bool().expect("Boolean"), &value)),
        )
    }

    /// +Float, -Float, *Float or /Float at operands a, b of the one format: (the value under
    /// nearest-even, where the encoder leaves the hook uninterpreted, whether the exact result is
    /// no datum). The value is Z3's fp.add, fp.sub, fp.mul or fp.div at roundNearestTiesToEven,
    /// IEEE 754's correctly rounded operation.
    /// - Where the exact result is a nonzero datum every rounding gives that datum: the value the
    ///   sentences compute (domains.md:1556-1559), under every reading.
    /// - Where it is 0, which zero is kk:t143-float-special-operands's, decided by the registry:
    ///   row float-zero-result-sign (per-case: an exact zero sum or difference is the positive
    ///   zero, but the negative zero where both addends are negative zeros) and row
    ///   float-zero-product-sign (operand-signs: an exact zero product or quotient has the
    ///   product of the operands' signs). Both are IEEE 754's signs of an exact zero at
    ///   roundTiesToEven, which Z3's RNE result has.
    /// - Where it is no datum, row float-inexact-arithmetic-rounding (kk:t804): nearest-even is the
    ///   RNE result, an underflow included (the zero of the exact result's sign); an overflow,
    ///   which nearest-even takes to an infinity, is left uninterpreted (the infinities are not
    ///   encoded: kk:t144-float-comparisons' row float-infinity-token-order). rest leaves the
    ///   value to the interpretation.
    /// - An infinite or NaN operand (kk:t849-float-arith-infinite-operand,
    ///   kk:t837-float-arith-nan-operand) and a zero divisor (row float-zero-divisor, kk:t143) give
    ///   infinite or NaN results, not encoded: uninterpreted.
    ///
    /// The exact result is no datum exactly where the rounding towards negative and towards
    /// positive part: they agree at a nonzero datum, and at an exact 0 both give a zero; at an
    /// inexact result they are its two neighbours (a datum and the next one, or a zero and the
    /// least subnormal at an underflow, or the largest finite datum and an infinity at an
    /// overflow), never both zeros.
    fn arith_parts(hook: &str, a: &z3::ast::Float, b: &z3::ast::Float) -> (z3::ast::Float, Bool, Bool) {
        use z3::ast::RoundingMode as M;
        let op = |m: &M| match hook {
            "FLOAT.add" => a.add_with_rounding_mode(b, m),
            "FLOAT.sub" => a.sub_with_rounding_mode(b, m),
            "FLOAT.mul" => a.mul_with_rounding_mode(b, m),
            "FLOAT.div" => a.div_with_rounding_mode(b, m),
            _ => unreachable!("FLOAT_ARITH"),
        };
        let r = op(&M::round_nearest_ties_to_even());
        let (down, up) = (op(&M::round_towards_negative()), op(&M::round_towards_positive()));
        let exact = Bool::or(&[down.eq(&up), Bool::and(&[down.is_zero(), up.is_zero()])]);
        let mut special = vec![a.is_infinite(), a.is_nan(), b.is_infinite(), b.is_nan()];
        if hook == "FLOAT.div" {
            special.push(b.is_zero());
        }
        let special = Bool::or(&special);
        // Under nearest-even an infinite RNE result at finite operands is an overflow.
        let weak = Bool::or(&[special.clone(), r.is_infinite(), r.is_nan()]);
        (r, weak, Bool::and(&[special.not(), exact.not()]))
    }

    /// A FLOAT arithmetic hook ([`Theory::arith_parts`]): the RNE result, uninterpreted where the
    /// encoder leaves it so (a weakening), and under rest uninterpreted at an inexact result
    /// (the reading's freedom, no weakening).
    fn float_arith(&self, hook: &str, terms: &[Dynamic]) -> (Bool, Dynamic) {
        let (a, b) = (terms[0].as_float().expect("a Float"), terms[1].as_float().expect("a Float"));
        let (r, weak, inexact) = Self::arith_parts(hook, &a, &b);
        let (d, v) = self.float_free(hook, &[&terms[0], &terms[1]], &r.get_sort());
        let v = v.as_float().expect("a Float");
        let free = match self.reading.float_inexact_arith {
            FloatInexactArith::NearestEven => weak.clone(),
            // Whether the result is exact is computed at numerals alone (two more roundings of
            // symbolic operands outgrow Z3's budget): elsewhere the value is uninterpreted, a
            // weakening.
            FloatInexactArith::Rest if !(float_numeral(&a) && float_numeral(&b)) => {
                let yes = Bool::from_bool(true);
                self.weaken(&yes, hook);
                yes
            }
            FloatInexactArith::Rest => Bool::or(&[weak.clone(), inexact]),
        };
        self.weaken(&weak, hook);
        (free.ite(&d, &Bool::from_bool(true)), Dynamic::from_ast(&free.ite(&v, &r)))
    }

    /// rootFloat(F, N) at numerals F, a positive finite nonzero datum, and N >= 1: where the real
    /// root r (r > 0, r^N = F) is the value of a datum, that datum (kk:t522-float-root (3),
    /// settled); where it is none, row float-root-inexact-rounding ([`FloatRootInexact`]): the
    /// nearest datum, ties to even, or the reading unnamed-or-none's uninterpreted value. The
    /// root is computed exactly ([`root_at_numerals`]). A zero, negative, infinite or NaN F and
    /// N <= 0 (kk:t819-float-root-off-domain, kk:t844-float-root-special-operands, rows not
    /// encoded), arguments that are no numerals, and a degree too large to decide are
    /// uninterpreted, a weakening.
    fn float_root(&self, f: &Dynamic, n: &Dynamic) -> (Bool, Dynamic) {
        let x = f.as_float().expect("a Float argument");
        let free = self.float_free("FLOAT.root", &[f, n], &x.get_sort());
        let yes = Bool::from_bool(true);
        match root_at_numerals(&x, &n.as_int().expect("an Int argument")) {
            Some((true, v)) => (yes, Dynamic::from_ast(&v)),
            Some((false, v)) => match self.reading.float_root_inexact {
                FloatRootInexact::NearestEven => (yes, Dynamic::from_ast(&v)),
                FloatRootInexact::UnnamedOrNone => free,
            },
            None => {
                self.weaken(&yes, "FLOAT.root");
                free
            }
        }
    }

    /// The arguments where a hook's domain is no statement of K's text but an interpretation's
    /// choice (uninterpreted): a value law there constrains the interpretation, and is no
    /// contradiction ([`Theory::hook_value_law`]).
    fn free_part(&self, hook: &str, xs: &[Dynamic]) -> Bool {
        if MINT_DIVISIONS.contains(&hook) {
            let (a, b) = (xs[0].as_bv().expect("MInt"), xs[1].as_bv().expect("MInt"));
            let zero = BV::from_u64(0, a.get_size());
            let at_zero = b.eq(&zero);
            let zero_free = match self.reading.mint_div_zero {
                MintDivZero::NoValue | MintDivZero::SomeValue => false,
                MintDivZero::ModulusDividend => !hook.ends_with("rem"),
                MintDivZero::Rest => true,
            };
            let mut parts = vec![];
            if zero_free {
                parts.push(at_zero.clone());
            }
            if hook.starts_with("MINT.s") {
                parts.push(Bool::and(&[
                    at_zero.not(),
                    Bool::or(&[a.bvslt(&zero), b.bvslt(&zero)]),
                ]));
            }
            return or(&parts);
        }
        match hook {
            // rootFloat is computed at numerals alone: at fresh arguments every tuple is free.
            "FLOAT.root" => Bool::from_bool(true),
            "FLOAT.add" | "FLOAT.sub" | "FLOAT.mul" | "FLOAT.div" => {
                let (a, b) = (xs[0].as_float().expect("Float"), xs[1].as_float().expect("Float"));
                let (_, weak, inexact) = Self::arith_parts(hook, &a, &b);
                match self.reading.float_inexact_arith {
                    FloatInexactArith::NearestEven => weak,
                    // As at [`Theory::float_arith`]: under rest, fresh arguments are free.
                    FloatInexactArith::Rest if !(float_numeral(&a) && float_numeral(&b)) => {
                        Bool::from_bool(true)
                    }
                    FloatInexactArith::Rest => Bool::or(&[weak, inexact]),
                }
            }
            "FLOAT.le" | "FLOAT.lt" | "FLOAT.ge" | "FLOAT.gt" | "FLOAT.eq" => {
                let (a, b) = (xs[0].as_float().expect("Float"), xs[1].as_float().expect("Float"));
                Bool::or(&[a.is_infinite(), b.is_infinite()])
            }
            "STRING.chr" => xs[0].as_int().expect("Int").gt(Int::from_i64(0x2FFFF)),
            "BYTES.replaceAt" if self.reading.bytes_negative_start == BytesNegativeStart::Rest => {
                let (dest, index, src) = (
                    xs[0].as_seq().expect("Bytes"),
                    xs[1].as_int().expect("Int"),
                    xs[2].as_seq().expect("Bytes"),
                );
                let zero = Int::from_i64(0);
                let end = index.clone() + src.length();
                Bool::and(&[
                    src.length().eq(&zero).not(),
                    index.lt(&zero),
                    end.ge(&zero),
                    end.lt(&dest.length()),
                ])
            }
            _ => Bool::from_bool(false),
        }
    }

    /// chrChar(n), "a string containing a single code point" whose number is n (domains.md:1738,
    /// 1742). Settled kk:t174-chr-off-range: no value off the code points 0..0x10FFFF. Row
    /// string-surrogate-code-points (kk:t802, kk:t712): under scalar-values-only no value at
    /// 0xD800..0xDFFF. Z3's characters end at 0x2FFFF, so chr beyond it is uninterpreted (KCore's
    /// R4): its domain and value there are free functions, and a model that rests on them is no
    /// model of the text ([`Theory::search`]'s caller reads that as NOT CHECKABLE).
    fn chr(&self, n: &Int) -> (Bool, Dynamic) {
        let i = |v: i64| Int::from_i64(v);
        let code_point = Bool::and(&[n.ge(i(0)), n.le(i(0x10FFFF))]);
        let surrogate = Bool::and(&[n.ge(i(0xD800)), n.le(i(0xDFFF))]);
        let low = n.le(i(0x2FFFF));
        let hi_defined = self.chr_hi.0.apply(&[n]).as_bool().expect("Boolean");
        let defined_here = match self.reading.surrogates {
            Surrogates::ScalarValuesOnly => surrogate.not(),
            Surrogates::SurrogatesAreCharacters => Bool::from_bool(true),
        };
        let defined = and(&[code_point, low.ite(&defined_here, &hi_defined)]);
        let hi_value = self.chr_hi.1.apply(&[n]).as_string().expect("String");
        (defined, Dynamic::from_ast(&low.ite(&string_from_code(n), &hi_value)))
    }

    /// The denotation of a theory-sorted pattern: a list of (guard, term). `\top` and `\not` at
    /// a theory sort, and anything but a variable, a `\dv`, a hooked operation, `\bottom`, `\and`
    /// and `\or`, are NOT CHECKABLE.
    fn eval_th(&self, pattern: &Pattern, subst: &BTreeMap<String, String>, env: &Env) -> Res<ThDen> {
        let refuse = |what: &str| Err(format!("NOT CHECKABLE: theory: {what} at a theory sort"));
        Ok(match pattern {
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name,
                ..
            }) => match env.get(name) {
                Some((_, Val::T(x))) => vec![(Bool::from_bool(true), x.clone())],
                _ => return Err(format!("unvalued theory variable {name}")),
            },
            Pattern::DomainValue { sort, value } => {
                let sort = sort_name(sort, subst)?;
                let text = value
                    .as_utf8()
                    .map_err(|_| "NOT CHECKABLE: theory: a \\dv that is no UTF-8 text".to_string())?;
                let term = match self.text.infinite(&sort) {
                    Some(INT_SORT) => {
                        let digits = text.strip_prefix('-').unwrap_or(text);
                        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                            return Err(format!("NOT CHECKABLE: theory: Int \\dv {text:?}"));
                        }
                        let n: Int = text.parse().map_err(|_| "Int numeral".to_string())?;
                        Dynamic::from_ast(&n)
                    }
                    // A Bytes \dv: each character one byte, its code 0 to 255.
                    Some(BYTES_SORT) => {
                        let bytes: Vec<u8> = text
                            .chars()
                            .map(|c| u8::try_from(c as u32))
                            .collect::<Result<_, _>>()
                            .map_err(|_| {
                                format!("NOT CHECKABLE: theory: a Bytes \\dv {text:?} with a character above 255")
                            })?;
                        Dynamic::from_ast(&bytes_literal(&bytes))
                    }
                    Some(STRING_SORT) => {
                        let codes: Vec<u32> = text.chars().map(|c| c as u32).collect();
                        if codes.iter().any(|&c| c > 0x2FFFF) {
                            return Err("NOT CHECKABLE: theory: a String \\dv beyond Z3's last character 0x2FFFF".into());
                        }
                        Dynamic::from_ast(&string_literal(&codes))
                    }
                    // An MInt literal vpN at MInt{N} (domains.md:2878-2882, 2890-2891): the
                    // machine integer of N bits whose signed or unsigned reading is v, for
                    // -2^(N-1) <= v < 2^N (kk:t810-mint-carrier). A suffix other than the
                    // sort's width makes the \dv no literal of the sort (row
                    // mint-literal-suffix-against-marks, marks-width), held under t815's
                    // no-sentence, not encoded; a v outside the range is row
                    // mint-literal-out-of-range's (t427), which has no Reading field.
                    Some(h) if mint_width(h).is_some() => {
                        let n = mint_width(h).expect("a width");
                        let Some((v, w)) = mint_literal(text) else {
                            return Err(format!("NOT CHECKABLE: theory: MInt \\dv {text:?} is no MInt literal (t815)"));
                        };
                        if w != n {
                            return Err(format!(
                                "NOT CHECKABLE: theory: t829 marks-width: \\dv {text:?} at {sort} of width {n} is no literal of the sort (t815's no-sentence, not encoded)"
                            ));
                        }
                        let one = num_bigint::BigInt::from(1);
                        let top = one.clone() << (n as usize);
                        if v < -(one << (n as usize - 1)) || v >= top {
                            return Err(format!(
                                "NOT CHECKABLE: theory: t427: MInt \\dv {text:?} outside the values of width {n}"
                            ));
                        }
                        let residue = ((v % &top) + &top) % &top;
                        Dynamic::from_ast(&BV::from_str(n, &residue.to_string()).expect("a numeral"))
                    }
                    // A Float literal at the sort's format (kk:t90-float-literal-forms (2)): its
                    // rational rounded to the format's nearest datum, ties to even (t90 (3), a8's
                    // ruling at kk:t537-rat2float-nearest (4)), its written sign applied. A literal
                    // of value 0 names the zero of its written sign (row float-zero-literal-sign,
                    // decided written-sign, kk:t290-float-literal-neg-zero): -0.0 the negative
                    // zero, 0.0 and +0.0 the positive one. Not encoded: another format's literal
                    // (t726 (2): no datum of this carrier), a nonzero literal rounding to a zero,
                    // and one at or above the rounding threshold (row float-literal-above-range,
                    // t90's out-of-range-literal).
                    Some(h) if float_format(h).is_some() => {
                        let format = float_format(h).expect("a format");
                        let Some((negative, num, den, at)) = float_literal(text) else {
                            return Err(format!("NOT CHECKABLE: theory: Float \\dv {text:?} is a spelling not encoded (kk:t90, t144)"));
                        };
                        if at != format {
                            return Err(format!(
                                "NOT CHECKABLE: theory: Float \\dv {text:?} of format {at:?} at {sort}, read at {format:?}"
                            ));
                        }
                        if num.bits() == 0 {
                            let zero = z3::ast::Float::from_f64(if negative { -0.0 } else { 0.0 });
                            let rne = z3::ast::RoundingMode::round_nearest_ties_to_even();
                            let (p, e) = format;
                            Dynamic::from_ast(&zero.to_fp_with_rounding_mode(&rne, &z3::Sort::float(e, p)))
                        } else { match round_nearest_even(&num, &den, format) {
                            None => {
                                return Err(format!(
                                    "NOT CHECKABLE: theory: t90 out-of-range-literal: {text:?} at or above the format's threshold"
                                ));
                            }
                            Some((i, _)) if i.bits() == 0 => {
                                return Err(format!("NOT CHECKABLE: theory: t290: {text:?} rounds to a zero"));
                            }
                            Some((i, q)) => Dynamic::from_ast(&float_datum(negative, &i, q, format)),
                        } }
                    }
                    Some(_) | None => {
                        return Err(format!("\\dv at {sort} read as a theory sort"));
                    }
                };
                vec![(Bool::from_bool(true), term)]
            }
            Pattern::Application { symbol, arguments } => {
                let Some((hook, sorts)) = self.theory_hook(&symbol.name) else {
                    return refuse(&format!("the non-hooked symbol {}", symbol.name));
                };
                let lists = self.eval_th_args(arguments, &sorts, subst, env)?;
                combinations(&lists)
                    .into_iter()
                    .map(|(g, terms)| {
                        let (defined, value) = self.theory_op(&hook, &terms, &sorts.1);
                        (and(&[g, defined]), value)
                    })
                    .collect()
            }
            Pattern::Bottom { .. } => vec![],
            Pattern::Or { arguments, .. } => {
                let mut out = vec![];
                for a in arguments {
                    out.extend(self.eval_th(a, subst, env)?);
                }
                out
            }
            Pattern::And { arguments, .. } => {
                let mut out: Option<ThDen> = None;
                for a in arguments {
                    let l = self.eval_th(a, subst, env)?;
                    out = Some(match out {
                        None => l,
                        Some(acc) => {
                            let mut next = vec![];
                            for (g, t) in &acc {
                                for (h, u) in &l {
                                    next.push((and(&[g.clone(), h.clone(), t.eq(u)]), t.clone()));
                                }
                            }
                            next
                        }
                    });
                }
                match out {
                    Some(o) => o,
                    None => return refuse("an empty \\and"),
                }
            }
            other => return refuse(construct_name(other)),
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
        let (valuations, xs) = self.valuations_th(&fv, subst)?;
        for (env, guard) in valuations {
            let (sort, den) = self.eval(pattern, subst, &env)?;
            if self.text.infinite(&sort).is_some() {
                return Err(format!("NOT CHECKABLE: theory: an axiom at the theory sort {sort}"));
            }
            let all: Vec<Bool> = den
                .iter()
                .enumerate()
                .map(|(e, d)| self.active[&sort][e].implies(d))
                .collect();
            parts.push(guard.implies(and(&all)));
        }
        // At every value of the theory-sorted free variables.
        Ok(self.bind(true, &xs, and(&parts)))
    }

    /// The valuations of enumerated-sort variables; a theory-sorted variable is NOT CHECKABLE
    /// here (the callers that enumerate cannot bind it).
    fn valuations(
        &self,
        fv: &BTreeMap<String, Sort>,
        subst: &BTreeMap<String, String>,
    ) -> Res<Vec<(Env, Bool)>> {
        let (v, xs) = self.valuations_th(fv, subst)?;
        if !xs.is_empty() {
            return Err("NOT CHECKABLE: theory: a theory-sorted variable where the engine enumerates valuations (t12's siblings)".into());
        }
        Ok(v)
    }

    /// The valuations of the enumerated-sort variables, each theory-sorted variable one theory
    /// constant in every valuation: the caller binds the constants returned.
    fn valuations_th(
        &self,
        fv: &BTreeMap<String, Sort>,
        subst: &BTreeMap<String, String>,
    ) -> Res<(Vec<(Env, Bool)>, Vec<Dynamic>)> {
        let names: Vec<&String> = fv.keys().collect();
        let sorts = fv
            .values()
            .map(|s| sort_name(s, subst))
            .collect::<Res<Vec<_>>>()?;
        let consts: Vec<Option<Dynamic>> = sorts
            .iter()
            .map(|s| self.text.infinite(s).map(|h| self.fresh(h)))
            .collect();
        let sizes: Vec<usize> = sorts.iter().map(|s| self.size(s)).collect();
        let valuations = self
            .tuples_charged(&sizes, 1)?
            .into_iter()
            .map(|t| {
                let env: Env = names
                    .iter()
                    .zip(&sorts)
                    .zip(&t)
                    .zip(&consts)
                    .map(|(((n, s), &i), c)| {
                        let v = match c {
                            Some(x) => Val::T(x.clone()),
                            None => Val::E(i),
                        };
                        ((*n).clone(), (s.clone(), v))
                    })
                    .collect();
                (env, self.tuple_active(&sorts, &t))
            })
            .collect();
        Ok((valuations, consts.into_iter().flatten().collect()))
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
            // A written one-value sentence of a hooked theory operation, at distinct variables: a
            // hook has at most one value, so the sentence states exactly that the hook has a value
            // at every argument, the law [`Theory::hook_value_law`] decides as a closed sentence
            // (a quantifier over Bytes is otherwise left to Z3's instantiation).
            if let Some(symbol) = one_value_form(pattern)
                && self.theory_hook(&symbol.name).is_some()
            {
                let why = format!("the written one-value sentence (axiom {i})");
                let law = self.hook_value_law(&symbol.name, &why);
                out.push(law);
                continue;
            }
            let law = self.holds(pattern, &subst)?;
            if self.th_injectivity(pattern) {
                self.inj_th.push(law);
            } else {
                out.push(law);
            }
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

    /// A written injectivity law of a symbol with a theory-sorted argument:
    /// `\implies(\and(c(…), c(…)), c(…))` (the shape kompile writes for a constructor).
    fn th_injectivity(&self, pattern: &Pattern) -> bool {
        let Pattern::Implies { left, right, .. } = pattern else {
            return false;
        };
        let (Pattern::And { arguments, .. }, Pattern::Application { symbol: c, .. }) =
            (left.as_ref(), right.as_ref())
        else {
            return false;
        };
        let none = BTreeMap::new();
        arguments.len() == 2
            && arguments.iter().all(
                |a| matches!(a, Pattern::Application { symbol, .. } if symbol.name == c.name),
            )
            && self.text.decls.get(&c.name).is_some_and(|d| {
                d.args.iter().any(|s| {
                    sort_name(s, &none).is_ok_and(|n| self.text.infinite(&n).is_some())
                })
            })
    }

    /// A value-count convention at a hooked Int or String operation: a value at every argument
    /// tuple, `\forall args. defined`.
    fn hook_value_law(&mut self, name: &str, why: &str) -> Bool {
        let (hook, sorts) = self.theory_hook(name).expect("hooked");
        // The hook's own argument sorts (an Endianness position a Boolean, both byte orders; an
        // MInt position the declaration's instance, at its width).
        let (hooks, _) = hook_signature(&hook).expect("encoded");
        let hooks: Vec<&'static str> = hooks
            .iter()
            .zip(&sorts.0)
            .map(|(h, s)| {
                if *h == MINT_SORT || *h == FLOAT_SORT {
                    self.text.infinite(s).expect("an MInt or Float sort, checked at load")
                } else {
                    *h
                }
            })
            .collect();
        let xs = self.fresh_all(&hooks);
        // A law at fresh arguments applies no hook where an evaluation would.
        let weakened = self.weakened.borrow().clone();
        let (defined, _) = self.theory_op(&hook, &xs, &sorts.1);
        *self.weakened.borrow_mut() = weakened;
        if matches!(defined.as_bool(), Some(true)) {
            return Bool::from_bool(true);
        }
        self.value_laws
            .push((name.to_string(), hook.clone(), why.to_string()));
        // The law is a closed sentence of the hook alone: where an argument tuple the hook
        // decides (not its uninterpreted part, [`Theory::free_part`]: chr beyond 0x2FFFF, replaceAt
        // at t447's point under rest) has no value, it is false in every model, and stated so;
        // otherwise it stands quantified.
        // Z3 stops at the sweeps' budget; an unknown keeps the law quantified (no contradiction
        // claimed), and says so in the notes.
        let solver = Solver::new();
        let dom = and(&xs.iter().map(|x| self.in_domain(x)).collect::<Vec<_>>());
        solver.assert(&dom);
        solver.assert(&defined.not());
        solver.assert(&self.free_part(&hook, &xs).not());
        let (result, used, stop) = check_within(&solver, Budget::sweep());
        self.charge_rlimit(used);
        if let Some(stop) = stop {
            self.notes.push(format!(
                "value law of {name} ({hook}): Z3 stopped ({stop}); the law is kept quantified"
            ));
        }
        if result == SatResult::Sat {
            self.contradicted = true;
            return Bool::from_bool(false);
        }
        self.bind(true, &xs, defined)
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
            let table = self
                .tuples_charged(&sizes, rows.len() as u64)?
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
                for (t, tuple) in self.tuples_charged(&sizes, 1)?.iter().enumerate() {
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
        let n = self.size(&rel.result) as u64;
        if !self.charge((rel.tuples.len() as u64).saturating_mul(n * n)) {
            return Bool::from_bool(true); // refused by Theory::budget
        }
        let xs = self.fresh_all(&rel.th);
        let mut parts = vec![];
        for (t, tuple) in rel.tuples.iter().enumerate() {
            let row: Vec<Bool> = (0..self.size(&rel.result)).map(|e| rel.cell(t, e, &xs)).collect();
            let mut one = vec![or(&row)];
            for a in 0..row.len() {
                for b in a + 1..row.len() {
                    one.push(and(&[row[a].clone(), row[b].clone()]).not());
                }
            }
            parts.push(self.tuple_active(&rel.args, tuple).implies(and(&one)));
        }
        // At every value of the theory arguments.
        self.bind(true, &xs, and(&parts))
    }

    /// At every active tuple the application denotes at least one element.
    fn ceil_all(&self, key: &Key) -> Bool {
        let rel = &self.rels[key];
        if !self.charge((rel.tuples.len() as u64).saturating_mul(self.size(&rel.result) as u64)) {
            return Bool::from_bool(true); // refused by Theory::budget
        }
        let xs = self.fresh_all(&rel.th);
        let parts: Vec<Bool> = rel
            .tuples
            .iter()
            .enumerate()
            .map(|(t, tuple)| {
                let row: Vec<Bool> =
                    (0..self.size(&rel.result)).map(|e| rel.cell(t, e, &xs)).collect();
                self.tuple_active(&rel.args, tuple).implies(or(&row))
            })
            .collect();
        self.bind(true, &xs, and(&parts))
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
        let pairs = (rs.tuples.len() as u64).saturating_mul(rt.tuples.len() as u64);
        if !self.charge(pairs.saturating_mul(self.size(&rs.result) as u64)) {
            return Bool::from_bool(true); // refused by Theory::budget
        }
        // Theory arguments: σ's at xs, τ's at ys, every value of both; where σ is τ and the
        // enumerated tuples are one, the argument tuples differ only if xs and ys do. Only then
        // are xs and ys compared: two different symbols' theory arguments are unrelated (one
        // may be an Int where the other is a String, as #istream(Int) and #parseInput(String,
        // String) of one sort), and their no-confusion holds at every pair of argument tuples.
        let xs = self.fresh_all(&rs.th);
        let ys = self.fresh_all(&rt.th);
        let differ = same.then(|| {
            or(&xs
                .iter()
                .zip(&ys)
                .map(|(x, y)| x.eq(y).not())
                .collect::<Vec<_>>())
        });
        let mut parts = vec![];
        for (i, ti) in rs.tuples.iter().enumerate() {
            for (j, tj) in rt.tuples.iter().enumerate() {
                if same && (i > j || (i == j && xs.is_empty())) {
                    continue;
                }
                let mut g = and(&[guard_sigma(ti), guard_tau(tj)]);
                if let Some(differ) = &differ
                    && i == j
                {
                    g = and(&[g, differ.clone()]);
                }
                for e in 0..self.size(&rs.result) {
                    parts.push(
                        g.implies(and(&[rs.cell(i, e, &xs), rt.cell(j, e, &ys)]).not()),
                    );
                }
            }
        }
        let mut all = xs.clone();
        all.extend(ys);
        self.bind(true, &all, and(&parts))
    }

    /// The elements of `S` that the injection `key` reaches.
    fn image(&self, key: &Key, e: usize) -> Bool {
        let rel = &self.rels[key];
        if !self.charge(rel.tuples.len() as u64) {
            return Bool::from_bool(true); // refused by Theory::budget
        }
        let xs = self.fresh_all(&rel.th);
        let cells = (0..rel.tuples.len()).map(|t| rel.cell(t, e, &xs)).collect::<Vec<_>>();
        self.bind(false, &xs, or(&cells))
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
        let mut keys = self.keys_where(&|_| true);
        // The hooked Int and String operations, evaluated rather than related, take the same
        // value-count conventions ([`Theory::hook_value_law`]).
        let hooked: Vec<Key> = names
            .iter()
            .filter(|n| self.theory_hook(n).is_some())
            .map(|n| (n.clone(), vec![]))
            .collect();
        keys.extend(hooked.iter().cloned());
        for key in keys {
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
        for key in one.iter().chain(&at_least) {
            if hooked.contains(key) {
                // A hook row has at most one value: either convention is its domain everywhere.
                let why = if one.contains(key) {
                    "one value (t397, t400, t493/t801 unique-output)"
                } else {
                    "at least one value (t400, t396 (5), t464)"
                };
                out.push(self.hook_value_law(&key.0, why));
            } else if one.contains(key) {
                out.push(self.one_value(key));
            } else {
                out.push(self.ceil_all(key));
            }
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
                let law = self.apart(ka, ka, &truth, &truth);
                if self.rels[ka].th.is_empty() {
                    out.push(law);
                } else {
                    self.inj_th.push(law);
                }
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
                    // A theory argument is any element of its sort (no no junk there).
                    let xs = self.fresh_all(&rel.th);
                    let mut mine = vec![];
                    for (t, tuple) in rel.tuples.iter().enumerate() {
                        let mut parts: Vec<Bool> = rel
                            .args
                            .iter()
                            .zip(tuple)
                            .map(|(a, &i)| reached_arg(reach, a, i))
                            .collect();
                        parts.push(rel.cell(t, e, &xs));
                        mine.push(and(&parts));
                    }
                    cells.push(self.bind(false, &xs, or(&mine)));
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
                let law = self.apart(&key, &key, &truth, &truth);
                if self.rels[&key].th.is_empty() {
                    out.push(law);
                } else {
                    self.inj_th.push(law);
                }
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
                let law = self.apart(inj, inj, &truth, &truth);
                if self.rels[inj].th.is_empty() {
                    out.push(law);
                } else {
                    self.inj_th.push(law);
                }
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
                if members.iter().any(|k| !self.rels[k].th.is_empty()) {
                    return Err("NOT CHECKABLE: theory: t407 at an overload member with a theory-sorted argument".into());
                }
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
        let mut instances: Vec<(Vec<(Bool, Vec<Bool>, Vec<Bool>)>, Vec<Dynamic>)> = vec![];
        for rule in &rules {
            let mut fl = BTreeMap::new();
            free_variables(&rule.left, &mut vec![], &mut fl);
            let bare = match self.reading.blocks {
                RuleBlocks::AppliedBlocks => None,
                RuleBlocks::UndefinedRhsDoesNotBlock => Some(without_ensures(&rule.right, &self.text.theory)?),
            };
            let mut parts = vec![vec![]; n];
            let mut list = vec![];
            let (valuations, xs) = self.valuations_th(&fl, &none)?;
            for (env, guard) in valuations {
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
            // A rule applies where some value of its theory-sorted variables makes it apply.
            app.push(parts.iter().map(|p| self.bind(false, &xs, or(p))).collect());
            instances.push((list, xs));
        }
        let mut step = vec![vec![vec![]; n]; n];
        for (i, (list, xs)) in instances.iter().enumerate() {
            let blocked: Vec<Bool> = (0..n)
                .map(|e| {
                    or(&(0..rules.len())
                        .filter(|&j| j != i && numbers[j] < numbers[i])
                        .map(|j| app[j][e].clone())
                        .collect::<Vec<_>>())
                })
                .collect();
            let mut cells = vec![vec![vec![]; n]; n];
            for (guard, ld, rd) in list {
                for e in 0..n {
                    let at = and(&[guard.clone(), ld[e].clone(), blocked[e].not()]);
                    for f in 0..n {
                        cells[e][f].push(and(&[at.clone(), rd[f].clone()]));
                    }
                }
            }
            // A step at some value of the rule's theory-sorted variables.
            for e in 0..n {
                for f in 0..n {
                    step[e][f].push(self.bind(false, xs, or(&cells[e][f])));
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
        and(&[and(&self.constraints), and(&self.inj_th)])
    }

    /// The rlimit Z3 consumed in this theory's checks so far, and the most one check consumed.
    pub fn rlimit_spent(&self) -> (u64, u64) {
        self.spent.get()
    }

    fn charge_rlimit(&self, used: u64) {
        let (sum, max) = self.spent.get();
        self.spent.set((sum + used, max.max(used)));
    }

    /// Searches for a model of the theory and `query`, Z3 stopping at `budget`.
    pub fn search(&self, query: &Bool, budget: Budget) -> Verdict {
        self.search_with(query, budget, true)
    }

    /// Searches for a model, the injectivity laws of symbols with a theory-sorted argument
    /// asserted (`full`) or left out (KCore's R3: the relaxed theory VALUE-ON-NO-MODEL asks for).
    /// At an unknown the reason names the stop that fired ([`check_within`]).
    pub fn search_with(&self, query: &Bool, budget: Budget, full: bool) -> Verdict {
        let solver = Solver::new();
        for c in &self.constraints {
            solver.assert(c);
        }
        if full {
            for c in &self.inj_th {
                solver.assert(c);
            }
        }
        solver.assert(query);
        let (result, used, stop) = check_within(&solver, budget);
        self.charge_rlimit(used);
        match result {
            SatResult::Unsat => Verdict::NoModelUpTo(self.bound),
            SatResult::Unknown => Verdict::Unknown(stop.unwrap_or_default()),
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
            if !rel.th.is_empty() {
                if std::env::var("ENDCHECK_TRACE").is_err() {
                    out.push_str(&format!("  {name}: theory arguments {:?} (not listed)\n", rel.th));
                    continue;
                }
                // Under ENDCHECK_TRACE, each element's Boolean function of the theory arguments,
                // as the model interprets it (an uninterpreted function, so the value is exact; the
                // run's sets are not printed, since a step at a theory-sorted variable is an
                // \exists that Z3's model evaluation does not decide).
                out.push_str(&format!("  {name}: theory arguments {:?}\n", rel.th));
                for (t, fs) in rel.funcs.iter().enumerate() {
                    for (e, f) in fs.iter().enumerate() {
                        if let Some(fi) = model.get_func_interp(f) {
                            let fi = fi.to_string().replace('\n', " ");
                            out.push_str(&format!("    tuple {t}, {}.{e}: {fi}\n", rel.result));
                        }
                    }
                }
                continue;
            }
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

// z3 0.22 wraps neither str.from_code nor a string literal from code points nor a regular range
// whose bounds lie outside printable ASCII, so these few calls go to z3-sys and wrap the result
// (Ast::wrap is unsafe: the AST must be of the wrapper's sort, which each call's Z3 documentation
// states).

/// seq.extract(s, offset, length): the subsequence of `length` elements from `offset`, read only
/// where the caller's guard places it inside `s`.
fn seq_extract(s: &Seq, offset: &Int, length: &Int) -> Seq {
    let ctx = s.get_ctx();
    unsafe {
        let ast = z3_sys::Z3_mk_seq_extract(
            ctx.get_z3_context(),
            s.get_z3_ast(),
            offset.get_z3_ast(),
            length.get_z3_ast(),
        )
        .expect("seq.extract");
        Seq::wrap(ctx, ast)
    }
}

/// Int2Bytes(length, i, BE) at a length of at least 0: the length low-order bytes of i in two's
/// complement, most significant first (domains.md:2065-2072; kk:t180-int2bytes-length, settled:
/// Int2Bytes(2, -1, BE) = b"\xff\xff", Int2Bytes(1, 256, BE) = b"\x00"). LE is the reverse.
fn int2bytes_be(length: usize, i: i64) -> Vec<u8> {
    (0..length)
        .rev()
        .map(|k| {
            if k < 8 {
                (i >> (8 * k)) as u8
            } else if i < 0 {
                0xff
            } else {
                0
            }
        })
        .collect()
}

/// The Bytes literal of these bytes.
fn bytes_literal(bytes: &[u8]) -> Seq {
    let units: Vec<Seq> = bytes
        .iter()
        .map(|&b| Seq::unit(&BV::from_u64(u64::from(b), 8)))
        .collect();
    match units.len() {
        0 => Seq::empty(&z3::Sort::bitvector(8)),
        1 => units[0].clone(),
        _ => Seq::concat(&units),
    }
}

/// str.from_code(n): the one-character String of code n where n is a character, "" elsewhere.
fn string_from_code(n: &Int) -> z3::ast::String {
    let ctx = n.get_ctx();
    unsafe {
        let ast = z3_sys::Z3_mk_string_from_code(ctx.get_z3_context(), n.get_z3_ast())
            .expect("str.from_code");
        z3::ast::String::wrap(ctx, ast)
    }
}

/// The String literal of these code points, unescaped (Z3_mk_u32string).
fn string_literal(codes: &[u32]) -> z3::ast::String {
    let ctx = &z3::Context::thread_local();
    unsafe {
        let ast =
            z3_sys::Z3_mk_u32string(ctx.get_z3_context(), codes.len() as u32, codes.as_ptr())
                .expect("u32 string");
        z3::ast::String::wrap(ctx, ast)
    }
}

/// The Strings with no surrogate character: (U+0000-U+D7FF | U+E000-U+2FFFF)*.
fn scalar_strings() -> z3::ast::Regexp {
    let ctx = &z3::Context::thread_local();
    let c = ctx.get_z3_context();
    // Each result is wrapped at once: wrap takes a reference, so Z3 keeps the AST alive.
    unsafe {
        let range = |lo: u32, hi: u32| {
            let lo = string_literal(&[lo]);
            let hi = string_literal(&[hi]);
            let r = z3_sys::Z3_mk_re_range(c, lo.get_z3_ast(), hi.get_z3_ast()).expect("re.range");
            z3::ast::Regexp::wrap(ctx, r)
        };
        let both = [range(0, 0xD7FF), range(0xE000, 0x2FFFF)];
        let raw = [both[0].get_z3_ast(), both[1].get_z3_ast()];
        let union = z3_sys::Z3_mk_re_union(c, 2, raw.as_ptr()).expect("re.union");
        let union = z3::ast::Regexp::wrap(ctx, union);
        let star = z3_sys::Z3_mk_re_star(c, union.get_z3_ast()).expect("re.*");
        z3::ast::Regexp::wrap(ctx, star)
    }
}

/// The sort a connective or quantifier is written at.
fn connective_sort(pattern: &Pattern) -> Option<&Sort> {
    match pattern {
        Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Not { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Exists { sort, .. }
        | Pattern::Forall { sort, .. } => Some(sort),
        _ => None,
    }
}

/// Every choice of one entry per list: the conjunction of their guards and their terms.
fn combinations(lists: &[ThDen]) -> Vec<(Bool, Vec<Dynamic>)> {
    let mut out = vec![(Bool::from_bool(true), vec![])];
    for l in lists {
        let mut next = vec![];
        for (g, ts) in &out {
            for (h, t) in l {
                let mut ts = ts.clone();
                ts.push(t.clone());
                next.push((and(&[g.clone(), h.clone()]), ts));
            }
        }
        out = next;
    }
    out
}

/// Every element of `l` is an element of `r`.
fn within(l: &ThDen, r: &ThDen) -> Bool {
    and(&l
        .iter()
        .map(|(g, t)| {
            g.implies(or(&r
                .iter()
                .map(|(h, u)| and(&[h.clone(), t.eq(u)]))
                .collect::<Vec<_>>()))
        })
        .collect::<Vec<_>>())
}
