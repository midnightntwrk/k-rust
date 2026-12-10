//! The condition reader against the meaning of its atoms: a unit test per comparison identity and
//! per atom true wherever defined, and a property test that compares `contradictory` and
//! `equalities` with brute force over integer assignments (the design's "Revision after review 1",
//! R1.7).

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use super::{contradictory, equalities, equalities_with_bounds, literal_values};
use crate::{
    definition::BackendDefinition,
    rule::Predicate,
    term::{Term, TermKind},
};

const DEFINITION: &str = r#"
[] module MAIN
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
    sort SortMyTok{} [hasDomainValues{}(), token{}()]
    hooked-sort SortMyBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt")]
    hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.le")]
    hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt")]
    hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ge")]
    hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.eq")]
    hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ne")]
    hooked-symbol notBool{}(SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.not")]
    hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
    hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.sub")]
    hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tdiv")]
    hooked-symbol absInt{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.abs")]
    hooked-symbol minInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.min")]
    hooked-symbol maxInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.max")]
    hooked-symbol ltString{}(SortString{}, SortString{}) : SortBool{} [function{}(), total{}(), hook{}("STRING.lt")]
    hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
    sort Sort8{} []
    hooked-symbol ultMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortBool{} [function{}(), total{}(), hook{}("MINT.ult")]
    hooked-symbol sltMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortBool{} [function{}(), total{}(), hook{}("MINT.slt")]
    hooked-sort SortMyInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-symbol gtMyInt{}(SortMyInt{}, SortMyInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt")]
    hooked-symbol leMyInt{}(SortMyInt{}, SortMyInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.le")]
    hooked-sort SortMap{}
        [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
    hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol mapItem{}(SortInt{}, SortInt{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
    hooked-symbol inKeys{}(SortInt{}, SortMap{}) : SortBool{} [function{}(), total{}(), hook{}("MAP.in_keys")]
    hooked-symbol mapSize{}(SortMap{}) : SortInt{} [function{}(), total{}(), hook{}("MAP.size")]
    hooked-sort SortList{}
        [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
    hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
    hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
    hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
    hooked-symbol listSize{}(SortList{}) : SortInt{} [function{}(), total{}(), hook{}("LIST.size")]
    hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.and")]
    hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.andThen")]
    hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.or")]
    hooked-symbol orElseBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.orElse")]
    symbol p{}(SortInt{}) : SortBool{} [function{}()]
    symbol q{}(SortInt{}) : SortBool{} [function{}()]
    symbol r{}(SortInt{}) : SortBool{} [function{}()]
endmodule []
"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(DEFINITION).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

fn term(definition: &BackendDefinition, source: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
        .expect("the term internalizes")
}

const OPERATORS: [&str; 6] = ["ltInt", "leInt", "gtInt", "geInt", "eqInt", "neInt"];

fn holds(operator: &str, left: i64, right: i64) -> bool {
    match operator {
        "ltInt" => left < right,
        "leInt" => left <= right,
        "gtInt" => left > right,
        "geInt" => left >= right,
        "eqInt" => left == right,
        "neInt" => left != right,
        _ => unreachable!("an operator of OPERATORS"),
    }
}

/// An operand: one of the variables `X`, `Y`, `Z`, a literal, or a variable shifted by a literal
/// (`X +Int k`, or `X -Int -k` for a negative `k`).
#[derive(Clone, Copy, Debug)]
enum Operand {
    Variable(usize),
    Literal(i64),
    Shifted(usize, i64),
    /// `X /Int Y` (truncating), undefined where `Y` is 0: a partial atom.
    Quotient(usize, usize),
    /// `absInt(X)`: an atom with the range facts of `INT.abs`.
    Abs(usize),
    /// `minInt(X, Y +Int k)` and `maxInt(X, Y +Int k)`: atoms with the range facts of `INT.min`
    /// and `INT.max`.
    Min(usize, usize, i64),
    Max(usize, usize, i64),
    /// `minInt(X, k)` and `maxInt(X, k)` with a literal `k`, or `minInt(k, X)` and `maxInt(k, X)`
    /// when the flag is set: at most, respectively at least, `k`.
    MinLiteral(usize, i64, bool),
    MaxLiteral(usize, i64, bool),
}

const NAMES: [&str; 3] = ["X", "Y", "Z"];

impl Operand {
    fn kore(self) -> String {
        match self {
            Self::Variable(index) => format!("{}:SortInt{{}}", NAMES[index]),
            Self::Literal(value) => format!(r#"\dv{{SortInt{{}}}}("{value}")"#),
            Self::Shifted(index, offset) if offset < 0 => format!(
                "subInt{{}}({}, {})",
                Self::Variable(index).kore(),
                Self::Literal(-offset).kore()
            ),
            Self::Shifted(index, offset) => format!(
                "addInt{{}}({}, {})",
                Self::Variable(index).kore(),
                Self::Literal(offset).kore()
            ),
            Self::Quotient(left, right) => format!(
                "divInt{{}}({}, {})",
                Self::Variable(left).kore(),
                Self::Variable(right).kore()
            ),
            Self::Abs(index) => format!("absInt{{}}({})", Self::Variable(index).kore()),
            Self::Min(left, right, offset) => format!(
                "minInt{{}}({}, {})",
                Self::Variable(left).kore(),
                Self::Shifted(right, offset).kore()
            ),
            Self::Max(left, right, offset) => format!(
                "maxInt{{}}({}, {})",
                Self::Variable(left).kore(),
                Self::Shifted(right, offset).kore()
            ),
            Self::MinLiteral(index, value, first) | Self::MaxLiteral(index, value, first) => {
                let name = if matches!(self, Self::MinLiteral(..)) {
                    "minInt"
                } else {
                    "maxInt"
                };
                let (variable, literal) =
                    (Self::Variable(index).kore(), Self::Literal(value).kore());
                if first {
                    format!("{name}{{}}({literal}, {variable})")
                } else {
                    format!("{name}{{}}({variable}, {literal})")
                }
            }
        }
    }

    /// The value at `assignment`, `None` where the operand is undefined.
    fn value(self, assignment: [i64; 3]) -> Option<i64> {
        match self {
            Self::Variable(index) => Some(assignment[index]),
            Self::Literal(value) => Some(value),
            Self::Shifted(index, offset) => Some(assignment[index] + offset),
            Self::Quotient(left, right) => {
                (assignment[right] != 0).then(|| assignment[left] / assignment[right])
            }
            Self::Abs(index) => Some(assignment[index].abs()),
            Self::Min(left, right, offset) => {
                Some(assignment[left].min(assignment[right] + offset))
            }
            Self::Max(left, right, offset) => {
                Some(assignment[left].max(assignment[right] + offset))
            }
            Self::MinLiteral(index, value, _) => Some(assignment[index].min(value)),
            Self::MaxLiteral(index, value, _) => Some(assignment[index].max(value)),
        }
    }
}

/// A conjunct: `operator(left, right)` required `polarity`, written under `negations` `notBool`s;
/// `\not` of `operator(left, right)` required true (which holds also where an operand is
/// undefined); or the equality `\equals(X, operand)`.
#[derive(Clone, Debug)]
enum Conjunct {
    Literal {
        operator: &'static str,
        left: Operand,
        right: Operand,
        negations: usize,
        polarity: bool,
    },
    Equality(usize, Operand),
    Negated {
        operator: &'static str,
        left: Operand,
        right: Operand,
    },
    /// `\or` of two conjuncts.
    Either(Box<Conjunct>, Box<Conjunct>),
    /// The ML `\equals(left, right)` of two operands, which holds also where both are undefined.
    Same(Operand, Operand),
}

impl Conjunct {
    fn predicate(&self, definition: &BackendDefinition) -> Predicate {
        match self {
            Self::Literal {
                operator,
                left,
                right,
                negations,
                polarity,
            } => {
                let mut text = format!("{operator}{{}}({}, {})", left.kore(), right.kore());
                for _ in 0..*negations {
                    text = format!("notBool{{}}({text})");
                }
                let boolean = term(definition, &format!(r#"\dv{{SortBool{{}}}}("{polarity}")"#));
                Predicate::Equals(term(definition, &text), boolean)
            }
            Self::Equality(variable, operand) => Predicate::Equals(
                term(definition, &Operand::Variable(*variable).kore()),
                term(definition, &operand.kore()),
            ),
            Self::Negated {
                operator,
                left,
                right,
            } => Predicate::Not(std::sync::Arc::new(
                Self::Literal {
                    operator,
                    left: *left,
                    right: *right,
                    negations: 0,
                    polarity: true,
                }
                .predicate(definition),
            )),
            Self::Either(left, right) => {
                Predicate::Or(vec![left.predicate(definition), right.predicate(definition)].into())
            }
            Self::Same(left, right) => Predicate::Equals(
                term(definition, &left.kore()),
                term(definition, &right.kore()),
            ),
        }
    }

    fn satisfied(&self, assignment: [i64; 3]) -> bool {
        match self {
            Self::Literal {
                operator,
                left,
                right,
                negations,
                polarity,
            } => match (left.value(assignment), right.value(assignment)) {
                (Some(left), Some(right)) => {
                    let value = holds(operator, left, right);
                    (value != (negations % 2 == 1)) == *polarity
                }
                // An undefined comparison is no Boolean: the conjunct does not hold.
                _ => false,
            },
            Self::Equality(variable, operand) => {
                operand.value(assignment) == Some(assignment[*variable])
            }
            Self::Negated {
                operator,
                left,
                right,
            } => !matches!(
                (left.value(assignment), right.value(assignment)),
                (Some(left), Some(right)) if holds(operator, left, right)
            ),
            Self::Either(left, right) => left.satisfied(assignment) || right.satisfied(assignment),
            Self::Same(left, right) => left.value(assignment) == right.value(assignment),
        }
    }
}

/// The assignments brute force tries: `[-5, 5]^3`. The generated literals are `-1` to `1` and the
/// offsets `-2` to `2`, so every bound a conjunct states lies in `[-4, 4]` and a conjunction
/// satisfiable over the integers has a witness here, also one bounded on one side only
/// (`X +Int -2 >Int 1` is `X >= 4`).
fn assignments() -> impl Iterator<Item = [i64; 3]> {
    (-5..=5).flat_map(|x| (-5..=5).flat_map(move |y| (-5..=5).map(move |z| [x, y, z])))
}

/// Checks one conjunction against brute force: `contradictory` only when no assignment in
/// `[-5, 5]^3` satisfies it, and each equality `equalities` returns holds in every assignment
/// that does. Returns the failure.
fn check(definition: &BackendDefinition, conjuncts: &[Conjunct]) -> Option<String> {
    let predicates = conjuncts
        .iter()
        .map(|conjunct| conjunct.predicate(definition))
        .collect::<Vec<_>>();
    let satisfying = assignments()
        .filter(|assignment| {
            conjuncts
                .iter()
                .all(|conjunct| conjunct.satisfied(*assignment))
        })
        .collect::<Vec<_>>();
    if contradictory(definition, &predicates) {
        if let Some(witness) = satisfying.first() {
            return Some(format!(
                "{conjuncts:?} is called contradictory but {witness:?} satisfies it"
            ));
        }
        return None;
    }
    // Each term the conjuncts give a literal's value has that value wherever they hold.
    for (member, literal) in literal_values(definition, &predicates) {
        for assignment in &satisfying {
            let (found, expected) = (
                evaluate(&member, *assignment),
                evaluate(&literal, *assignment),
            );
            if found.is_none() || found != expected {
                return Some(format!(
                    "{conjuncts:?}: {member:?} is given the value {literal:?} but is {found:?} at {assignment:?}"
                ));
            }
        }
    }
    let substitution = equalities_with_bounds(definition, &predicates);
    for assignment in &satisfying {
        for (variable, value) in &substitution {
            let index = NAMES
                .iter()
                .position(|name| variable.name.as_ref() == *name)
                .expect("a variable of the conjunction");
            let evaluated = evaluate(value, *assignment);
            if evaluated != Some(assignment[index]) {
                return Some(format!(
                    "{conjuncts:?}: the equality {} = {value:?} fails at {assignment:?}",
                    variable.name
                ));
            }
        }
    }
    None
}

/// The integer value of a term of the generated conjunctions (variables of `NAMES`, literals,
/// `addInt` and `subInt`) at `assignment`.
fn evaluate(term: &Term, assignment: [i64; 3]) -> Option<i64> {
    match term.kind() {
        TermKind::Variable(variable) => NAMES
            .iter()
            .position(|name| variable.name.as_ref() == *name)
            .map(|index| assignment[index]),
        TermKind::DomainValue { .. } => ground_value(term),
        TermKind::Application {
            symbol, arguments, ..
        } => {
            let left = evaluate(arguments.first()?, assignment)?;
            if symbol.name.as_ref() == "absInt" {
                return Some(left.abs());
            }
            let right = evaluate(arguments.get(1)?, assignment)?;
            match symbol.name.as_ref() {
                "minInt" => Some(left.min(right)),
                "maxInt" => Some(left.max(right)),
                "addInt" => Some(left + right),
                "subInt" => Some(left - right),
                "divInt" => (right != 0).then(|| left / right),
                _ => None,
            }
        }
        _ => None,
    }
}

fn ground_value(term: &Term) -> Option<i64> {
    match term.kind() {
        TermKind::DomainValue { value, .. } => {
            std::str::from_utf8(value.as_bytes()).ok()?.parse().ok()
        }
        _ => None,
    }
}

fn literal(operator: &'static str, left: Operand, right: Operand, polarity: bool) -> Conjunct {
    Conjunct::Literal {
        operator,
        left,
        right,
        negations: 0,
        polarity,
    }
}

const X: Operand = Operand::Variable(0);
const Y: Operand = Operand::Variable(1);

#[test]
fn each_comparison_identity_refutes_exactly_its_complement() {
    let definition = definition();
    // `a <op> b` beside the complementary comparison is contradictory; beside a compatible one
    // it is not.
    let complements = [
        ("ltInt", "geInt", false),
        ("leInt", "gtInt", false),
        ("gtInt", "leInt", false),
        ("geInt", "ltInt", false),
        ("eqInt", "neInt", false),
        ("leInt", "ltInt", true),
        ("geInt", "gtInt", true),
        ("leInt", "geInt", true),
    ];
    for (first, second, compatible) in complements {
        let conjuncts = [literal(first, X, Y, true), literal(second, X, Y, true)];
        let predicates = conjuncts
            .iter()
            .map(|conjunct| conjunct.predicate(&definition))
            .collect::<Vec<_>>();
        assert_eq!(
            contradictory(&definition, &predicates),
            !compatible,
            "{first} beside {second}"
        );
        assert_eq!(check(&definition, &conjuncts), None);
    }
    // The reversed argument order of `>` and `>=`: `X > Y` is `Y < X`, so it refutes `Y >= X`.
    let conjuncts = [literal("gtInt", X, Y, true), literal("geInt", Y, X, true)];
    let predicates = conjuncts
        .iter()
        .map(|conjunct| conjunct.predicate(&definition))
        .collect::<Vec<_>>();
    assert!(contradictory(&definition, &predicates));
}

#[test]
fn atoms_true_wherever_defined_refute_their_negation_only() {
    let definition = definition();
    let required = |text: &str, polarity: bool| {
        Predicate::Equals(
            term(&definition, text),
            term(
                &definition,
                &format!(r#"\dv{{SortBool{{}}}}("{polarity}")"#),
            ),
        )
    };
    let key_in_its_map =
        "inKeys{}(X:SortInt{}, mapConcat{}(mapItem{}(X:SortInt{}, Y:SortInt{}), M:SortMap{}))";
    assert!(contradictory(
        &definition,
        &[required(key_in_its_map, false)]
    ));
    assert!(!contradictory(
        &definition,
        &[required(key_in_its_map, true)]
    ));
    let other_key =
        "inKeys{}(Y:SortInt{}, mapConcat{}(mapItem{}(X:SortInt{}, Y:SortInt{}), M:SortMap{}))";
    assert!(!contradictory(&definition, &[required(other_key, false)]));
    // `A == A` holds wherever defined; `A < A` fails wherever defined.
    assert!(contradictory(
        &definition,
        &[required("eqInt{}(X:SortInt{}, X:SortInt{})", false)]
    ));
    assert!(contradictory(
        &definition,
        &[required("ltInt{}(X:SortInt{}, X:SortInt{})", true)]
    ));
    assert!(!contradictory(
        &definition,
        &[required("leInt{}(X:SortInt{}, X:SortInt{})", true)]
    ));
}

/// `K` with `kseq` and `dotk`, `KEQUAL.eq` (`eqK`) on it, the user sort `P` below `KItem` with
/// the constructor `c`, which kk:t400-ctor-functional's reader's test selects and no written
/// sentence gives one value, and the hookless token sort `Tok` below `KItem`. Written F1
/// sentences state the one value of `eqK`, `kseq` and `dotk`, so `eqK` of defined operands is
/// shown defined (`Definedness::defined`) and `kseq(X, dotk)` is one element, by no reading:
/// under `total{}()` or `functional{}()` alone each would rest on
/// kk:t397-functional-attribute-alone, and every contrast would rest on it too.
const IDENTITY_DEFINITION: &str = r#"
[] module MAIN
  sort SortKItem{} []
  sort SortK{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortP{} []
  sort SortTok{} [hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortP{}, SortKItem{}}(From:SortP{})))
      [subsort{SortP{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortTok{}, SortKItem{}}(From:SortTok{})))
      [subsort{SortTok{}, SortKItem{}}()]
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Result:SortK{},
      \equals{SortK{}, R}(kseq{}(K0:SortKItem{}, K1:SortK{}), Result:SortK{})) [functional{}()]
  axiom{R} \exists{R}(Result:SortK{}, \equals{SortK{}, R}(dotk{}(), Result:SortK{}))
      [functional{}()]
  symbol c{}() : SortP{} [constructor{}()]
  hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
    [function{}(), total{}(), hook{}("KEQUAL.eq")]
  axiom{R} \exists{R}(Result:SortBool{},
      \equals{SortBool{}, R}(eqK{}(K0:SortK{}, K1:SortK{}), Result:SortBool{})) [functional{}()]
endmodule []
"#;

/// `\not(A ==K A)` is refuted only where `A` denotes at most one element: `==K` applies pointwise
/// (kk:t32-keq-ite), so over an `A` of two elements `A ==K A` is `true` and `false` both, which
/// is not `true` (a8 2026-12-02 KEQUAL). At the constructor `c` that rests on
/// kk:t400-ctor-functional's `one-value`, at a hookless literal on kk:t440-hookless-token-dv's
/// sentence (b). The critical-pair check takes no reading
/// (`ReadingScope::withholding_outside_runs`), so there neither is refuted; a default-mode scope
/// refutes both and records the reading. The causes, each a contrast differing in it alone: the
/// same `\not` over an element variable, one element in every reading, is refuted in the check;
/// and `A ==K A` stated `false` is refuted there at `c` and at the literal, since `false` alone
/// is never its value whatever `A` denotes.
#[test]
fn a_negated_identity_is_refuted_only_where_its_operand_is_one_element() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(IDENTITY_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let k = |item: &str| format!("kseq{{}}({item}, dotk{{}}())");
    let identity = |item: &str| term(d, &format!("eqK{{}}({}, {})", k(item), k(item)));
    let not_true =
        |item: &str| Predicate::Not(std::sync::Arc::new(Predicate::Term(identity(item))));
    let stated_false =
        |item: &str| Predicate::Equals(identity(item), term(d, r#"\dv{SortBool{}}("false")"#));
    let constructor = "inj{SortP{}, SortKItem{}}(c{}())";
    let literal = r#"inj{SortTok{}, SortKItem{}}(\dv{SortTok{}}("t"))"#;
    let variable = "X:SortKItem{}";
    let refuted = |predicate: Predicate| contradictory(d, std::slice::from_ref(&predicate));

    let check = ReadingScope::withholding_outside_runs();
    assert!(!refuted(not_true(constructor)), "the check, at c");
    assert!(!refuted(not_true(literal)), "the check, at the literal");
    assert!(refuted(not_true(variable)), "the check, at X");
    assert!(
        refuted(stated_false(constructor)),
        "the check, c stated false"
    );
    assert!(
        refuted(stated_false(literal)),
        "the check, the literal stated false"
    );
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);

    for (item, reading) in [
        (constructor, crate::open_point::ONE_VALUE),
        (
            literal,
            crate::open_point::parameter_reading!(
                crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
                crate::open_point::DISTINCT_ELEMENTS
            ),
        ),
    ] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(not_true(item)), "default, {item}");
        assert_eq!(scope.readings(), [reading], "default, {item}");
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(refuted(not_true(variable)));
    assert!(scope.readings().is_empty());
}

/// `\not(P = true)` beside `\not(P = false)` states only that `P` is not exactly `true` and not
/// exactly `false`, which a `P` denoting both holds: `P` is `kseq(A) ==K kseq(Y)`, and `==K`
/// applies pointwise (kk:t32-keq-ite), so over an `A` of two elements, one equal to `Y`'s, `P`
/// is `true` and `false` both. The two are complements only where `A` denotes at most one
/// element: at the constructor `c` that is kk:t400-ctor-functional's `one-value`, at a hookless
/// literal kk:t440-hookless-token-dv's sentence (b), so the critical-pair check
/// (`ReadingScope::withholding_outside_runs`) refutes neither and a default-mode scope refutes
/// both, recording the reading. The causes, each a contrast differing in it alone: over an
/// element variable `A` the pair is refuted in the check, reading nothing; and `P = false`
/// beside `\not(P = false)`, one literal not under `\not`, is refuted in the check at `c`, since
/// it states `P` exactly `false`.
#[test]
fn two_negated_literals_are_complements_only_where_their_term_is_one_element() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(IDENTITY_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let p = |item: &str| {
        term(
            d,
            &format!(
                "eqK{{}}(kseq{{}}({item}, dotk{{}}()), kseq{{}}(Y:SortKItem{{}}, dotk{{}}()))"
            ),
        )
    };
    let value = |value: bool| term(d, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#));
    let is = |item: &str, value_: bool| Predicate::Equals(p(item), value(value_));
    let is_not = |item: &str, value_: bool| Predicate::Not(std::sync::Arc::new(is(item, value_)));
    let neither = |item: &str| [is_not(item, true), is_not(item, false)];
    let constructor = "inj{SortP{}, SortKItem{}}(c{}())";
    let literal = r#"inj{SortTok{}, SortKItem{}}(\dv{SortTok{}}("t"))"#;
    let variable = "X:SortKItem{}";

    let check = ReadingScope::withholding_outside_runs();
    assert!(!contradictory(d, &neither(constructor)), "the check, at c");
    assert!(
        !contradictory(d, &neither(literal)),
        "the check, at the literal"
    );
    assert!(contradictory(d, &neither(variable)), "the check, at X");
    assert!(
        contradictory(d, &[is(constructor, false), is_not(constructor, false)]),
        "the check, c stated false"
    );
    assert!(check.readings().is_empty());
    drop(check);

    for (item, reading) in [
        (constructor, crate::open_point::ONE_VALUE),
        (
            literal,
            crate::open_point::parameter_reading!(
                crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
                crate::open_point::DISTINCT_ELEMENTS
            ),
        ),
    ] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, &neither(item)), "default, {item}");
        assert_eq!(scope.readings(), [reading], "default, {item}");
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &neither(variable)));
    assert!(scope.readings().is_empty());
}

/// `Int` with `<Int`, `>=Int`, `==Int` and `+Int`, the user sort `P` with the constructor `c`,
/// which kk:t400-ctor-functional's reader's test selects and no written sentence gives one value,
/// the hookless token sort `Tok`, and the functions `f` from `P` and `g` from `Tok` to `Int`.
/// `fa` is written `functional{}()` with no written existence fact, so its one value rests on
/// kk:t397-functional-attribute-alone's `functional-axiom` alone.
/// Written F1 sentences state the one value of `f`, `g` and the integer symbols, so an
/// application of them to one element is one element by no reading, and `f(c)` and `g(t)` rest
/// on their arguments' readings alone.
const INTEGER_ELEMENT_DEFINITION: &str = r#"
[] module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortP{} []
  sort SortTok{} [hasDomainValues{}()]
  symbol c{}() : SortP{} [constructor{}()]
  symbol f{}(SortP{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \exists{R}(Result:SortInt{}, \equals{SortInt{}, R}(f{}(A:SortP{}), Result:SortInt{}))
      [functional{}()]
  symbol g{}(SortTok{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \exists{R}(Result:SortInt{}, \equals{SortInt{}, R}(g{}(A:SortTok{}), Result:SortInt{}))
      [functional{}()]
  symbol p{}(SortP{}) : SortInt{} [function{}()]
  symbol q{}(SortP{}) : SortInt{} [function{}()]
  axiom{R} \exists{R}(Result:SortInt{}, \equals{SortInt{}, R}(q{}(A:SortP{}), Result:SortInt{}))
      [functional{}()]
  symbol fa{}(SortP{}) : SortInt{} [function{}(), functional{}()]
  symbol h{}(SortInt{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \exists{R}(Result:SortInt{}, \equals{SortInt{}, R}(h{}(A:SortInt{}), Result:SortInt{}))
      [functional{}()]
  hooked-symbol mulInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.mul")]
  axiom{R} \exists{R}(Result:SortInt{},
      \equals{SortInt{}, R}(mulInt{}(A:SortInt{}, B:SortInt{}), Result:SortInt{})) [functional{}()]
  hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt")]
  axiom{R} \exists{R}(Result:SortBool{},
      \equals{SortBool{}, R}(ltInt{}(A:SortInt{}, B:SortInt{}), Result:SortBool{})) [functional{}()]
  hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ge")]
  axiom{R} \exists{R}(Result:SortBool{},
      \equals{SortBool{}, R}(geInt{}(A:SortInt{}, B:SortInt{}), Result:SortBool{})) [functional{}()]
  hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.eq")]
  axiom{R} \exists{R}(Result:SortBool{},
      \equals{SortBool{}, R}(eqInt{}(A:SortInt{}, B:SortInt{}), Result:SortBool{})) [functional{}()]
  hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
  axiom{R} \exists{R}(Result:SortInt{},
      \equals{SortInt{}, R}(addInt{}(A:SortInt{}, B:SortInt{}), Result:SortInt{})) [functional{}()]
  hooked-symbol maxInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.max")]
  axiom{R} \exists{R}(Result:SortInt{},
      \equals{SortInt{}, R}(maxInt{}(A:SortInt{}, B:SortInt{}), Result:SortInt{})) [functional{}()]
endmodule []
"#;

/// The lone positive `\equals(t, u)` names each atom of several elements once across both sides,
/// counting atoms, not subterms (a8 2026-12-03, Q19): two distinct atoms are two choices of one
/// valuation whatever subterms they share, since each occurrence of a subterm of several elements
/// ranges on its own (application is pointwise per argument). `\equals(h(f(c)), h(f(c) +Int 1))`
/// beside `h(f(c) +Int 1) <Int h(f(c))` required true, `f(c)` inside both atoms, is refuted by
/// the check asking nothing, and records nothing in a default scope. The contrasts, which the
/// check does not refute and a default scope refutes recording `one-value`:
/// - one atom on both sides: `\equals(h(f(c)) +Int 1, h(f(c)))` holds at `h(f(c))` all of Int;
/// - an atom inside a range fact's application: `\equals(maxInt(f(c), g(t)), f(c) +Int -1)`
///   holds at `f(c)` = `g(t)` = all of Int, though `maxInt(x, y) >= x` of one valuation refutes
///   it: the range fact relates the two atoms, so `f(c)` counts twice.
#[test]
fn a_lone_positive_equals_counts_atoms_not_shared_subterms() {
    use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let a = "f{}(c{}())";
    let b = r#"g{}(\dv{SortTok{}}("t"))"#;
    let equals = |left: &str, right: &str| Predicate::Equals(term(d, left), term(d, right));
    let plus = |left: &str, right: &str| format!("addInt{{}}({left}, {right})");
    let ha = format!("h{{}}({a})");
    let hb = format!("h{{}}({})", plus(a, &int("1")));
    let shared = vec![equals(&ha, &hb), required(d, "ltInt", &hb, &ha, true)];
    let contrasts = [
        vec![equals(&plus(&ha, &int("1")), &ha)],
        vec![equals(
            &format!("maxInt{{}}({a}, {b})"),
            &plus(a, &int("-1")),
        )],
    ];
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &shared), "a shared subterm");
    for conjuncts in &contrasts {
        assert!(!contradictory(d, conjuncts), "{conjuncts:?}");
    }
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &shared), "a shared subterm");
    assert!(scope.readings().is_empty());
    drop(scope);
    for conjuncts in &contrasts {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, conjuncts), "{conjuncts:?}");
        assert!(scope.readings().contains(&ONE_VALUE), "{conjuncts:?}");
    }
}

/// The lone `\not` counts atoms by the same rule as the lone positive `\equals` (a8 2026-12-04,
/// Q21): its comparison's two sides together name each atom of several elements once, two
/// distinct atoms ranging independently whatever subterms they share. `\not(h(f(c)) <Int
/// h(f(c) +Int 1) +Int 1)` beside `h(f(c)) <Int h(f(c) +Int 1)` required true, `f(c)` inside
/// both atoms, is refuted by the check asking nothing, and records nothing in a default scope.
/// The contrast, which the check does not refute and a default scope refutes recording
/// `one-value`: an atom related by a range fact, `\not(maxInt(f(c), g(t)) >=Int f(c))`, holds at
/// `f(c)` = `g(t)` = all of Int (`max(0, 0) >= 5` is false), though `maxInt(x, y) >= x` of one
/// valuation refutes it: the range fact relates the two atoms, so `f(c)` counts twice.
#[test]
fn a_lone_negative_counts_atoms_not_shared_subterms() {
    use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let a = "f{}(c{}())";
    let b = r#"g{}(\dv{SortTok{}}("t"))"#;
    let plus = |left: &str, right: &str| format!("addInt{{}}({left}, {right})");
    let ha = format!("h{{}}({a})");
    let hb = format!("h{{}}({})", plus(a, &int("1")));
    let shared = vec![
        not_required(d, "ltInt", &ha, &plus(&hb, &int("1"))),
        required(d, "ltInt", &ha, &hb, true),
    ];
    let related = vec![not_required(
        d,
        "geInt",
        &format!("maxInt{{}}({a}, {b})"),
        a,
    )];
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &shared), "a shared subterm");
    assert!(!contradictory(d, &related), "a related atom");
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &shared), "a shared subterm");
    assert!(scope.readings().is_empty());
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &related), "a related atom");
    assert!(scope.readings().contains(&ONE_VALUE));
}

/// Asserts that `conjuncts(key)` is refuted only where `key` denotes at most one element: not in
/// the critical-pair check (`ReadingScope::withholding_outside_runs`) at `f(c)`, resting on
/// kk:t400-ctor-functional's `one-value`, or at `g(t)`, resting on kk:t440-hookless-token-dv's
/// sentence (b); there at an element variable, one element in every reading; and in a
/// default-mode scope at each, recording the reading it rests on and only that.
fn refuted_only_at_one_element(
    d: &BackendDefinition,
    conjuncts: &dyn Fn(&str) -> Vec<Predicate>,
    what: &str,
) {
    use crate::open_point::{ReadingMode, ReadingScope};
    let constructor = "f{}(c{}())";
    let literal = r#"g{}(\dv{SortTok{}}("t"))"#;
    let variable = "X:SortInt{}";
    let check = ReadingScope::withholding_outside_runs();
    assert!(
        !contradictory(d, &conjuncts(constructor)),
        "{what}: the check, at f(c)"
    );
    assert!(
        !contradictory(d, &conjuncts(literal)),
        "{what}: the check, at g(t)"
    );
    assert!(
        contradictory(d, &conjuncts(variable)),
        "{what}: the check, at X"
    );
    assert!(check.readings().is_empty(), "{what}");
    assert_eq!(check.opened(), None, "{what}");
    drop(check);
    for (key, reading) in [
        (constructor, crate::open_point::ONE_VALUE),
        (
            literal,
            crate::open_point::parameter_reading!(
                crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
                crate::open_point::DISTINCT_ELEMENTS
            ),
        ),
    ] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, &conjuncts(key)), "{what}: default, {key}");
        assert_eq!(scope.readings(), [reading], "{what}: default, {key}");
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(
        contradictory(d, &conjuncts(variable)),
        "{what}: default, at X"
    );
    assert!(scope.readings().is_empty(), "{what}: default, at X");
}

/// The integer bounds read `\not(K <Int 5)` and `\not(K >=Int 5)` as `K >=Int 5` and
/// `K <Int 5` of one valuation of `K`; over a `K` of two elements, 4 and 5, both `\not`
/// literals hold (`K <Int 5` is `true` and `false` both, application being pointwise), so they
/// refute only where `K` is one element. `K <Int 100` required true shows `K` defined, so the
/// `\not` literals reach the gate (alone they are skipped as undefined), and refutes nothing by
/// itself; `K <Int 5` stated false beside `K >=Int 5` stated false is refuted wherever `K` is
/// defined, whatever it denotes: stated false each holds of every element (ruling (590)).
#[test]
fn negated_integer_bounds_refute_only_where_their_key_is_one_element() {
    use crate::open_point::ReadingScope;
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let bounds = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &int("5")),
            not_required(d, "geInt", key, &int("5")),
            required(d, "ltInt", key, &int("100"), true),
        ]
    };
    refuted_only_at_one_element(d, &bounds, "bounds");
    let check = ReadingScope::withholding_outside_runs();
    let defined_alone = |key: &str| vec![required(d, "ltInt", key, &int("100"), true)];
    assert!(!contradictory(d, &defined_alone("f{}(c{}())")));
    let stated_false = |key: &str| {
        vec![
            required(d, "ltInt", key, &int("5"), false),
            required(d, "geInt", key, &int("5"), false),
        ]
    };
    assert!(
        contradictory(d, &stated_false("f{}(c{}())")),
        "stated false, at f(c)"
    );
    assert!(check.readings().is_empty());
}

/// The linear integer arithmetic reads a `\not` comparison of two atoms as the negated
/// comparison of one valuation: `\not(K <Int Y)` beside `\not(K >=Int Y)` (difference forms,
/// which the integer bounds do not read), and `\not(K ==Int K +Int 0)`, whose form `K - K`
/// cancels, refute only where `K` is one element. `K <Int Y +Int 100` and `K <Int 100` show `K`
/// defined and refute nothing by themselves.
#[test]
fn negated_differences_refute_only_where_their_atoms_are_one_element() {
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let y = "Y:SortInt{}";
    let differences = |key: &str| {
        vec![
            not_required(d, "ltInt", key, y),
            not_required(d, "geInt", key, y),
            required(
                d,
                "ltInt",
                key,
                &format!("addInt{{}}({y}, {})", int("100")),
                true,
            ),
        ]
    };
    refuted_only_at_one_element(d, &differences, "differences");
    let cancelled = |key: &str| {
        vec![
            not_required(d, "eqInt", key, &format!("addInt{{}}({key}, {})", int("0"))),
            required(d, "ltInt", key, &int("100"), true),
        ]
    };
    refuted_only_at_one_element(d, &cancelled, "cancelled");
}

/// A `\not` literal is read as the negated literal of one valuation only where each term it
/// reads has exactly one element: at most one (asked last) and defined. Over an empty key both
/// `\not(K <Int 5)` and `\not(K >=Int 5)` hold, as do `\not(K <Int Y)` and `\not(K >=Int Y)`
/// (`K <Int 5` is then empty, not `true`). `p` is a `function{}()` with no written existence
/// fact, so `p(X)` and `p(c)` may be empty and are not refuted in any mode, asking nothing; `q`
/// differs from `p` only in its written one-value sentence, so `q(X)` is refuted asking
/// nothing, and `q(c)` where kk:t400-ctor-functional's `one-value` is taken, recording it. An
/// element variable is refuted asking nothing.
#[test]
fn negated_literals_refute_only_where_their_terms_are_exactly_one_element() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let bounds = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &int("5")),
            not_required(d, "geInt", key, &int("5")),
        ]
    };
    let differences = |key: &str| {
        vec![
            not_required(d, "ltInt", key, "Y:SortInt{}"),
            not_required(d, "geInt", key, "Y:SortInt{}"),
        ]
    };
    type Conjuncts<'a> = &'a dyn Fn(&str) -> Vec<Predicate>;
    let readers: [(&str, Conjuncts<'_>); 2] = [("bounds", &bounds), ("differences", &differences)];
    for (what, conjuncts) in readers {
        let check = ReadingScope::withholding_outside_runs();
        assert!(!contradictory(d, &conjuncts("p{}(X:SortP{})")), "{what}");
        assert!(contradictory(d, &conjuncts("q{}(X:SortP{})")), "{what}");
        assert!(contradictory(d, &conjuncts("X:SortInt{}")), "{what}");
        assert!(!contradictory(d, &conjuncts("q{}(c{}())")), "{what}");
        assert!(check.readings().is_empty(), "{what}");
        assert_eq!(check.opened(), None, "{what}");
        drop(check);
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(!contradictory(d, &conjuncts("p{}(c{}())")), "{what}");
        assert!(!contradictory(d, &conjuncts("p{}(X:SortP{})")), "{what}");
        assert!(contradictory(d, &conjuncts("q{}(X:SortP{})")), "{what}");
        assert!(contradictory(d, &conjuncts("X:SortInt{}")), "{what}");
        assert!(scope.readings().is_empty(), "{what}");
        drop(scope);
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, &conjuncts("q{}(c{}())")), "{what}");
        assert_eq!(
            scope.readings(),
            [crate::open_point::ONE_VALUE],
            "{what}: q(c)"
        );
    }
}

/// The definedness of a `\not` literal's term may rest on kk:t397's `functional-axiom`: `fa(X)`
/// is defined only where `fa`'s `functional{}()` states exactly one value. The reading is asked
/// last and recorded only where a refutation rests on it (a8 2026-12-03: record exactly the
/// readings the answer rests on). `\not(fa(X) <Int 5)` alone refutes nothing, so a default scope
/// records nothing; beside `\not(fa(X) >=Int 5)` the complementary literals refute, recording
/// the reading, and the check withholding it refutes nothing, opening nothing. The cause, a
/// contrast differing in it alone: over `q(X)`, whose one value a written sentence states, the
/// pair is refuted asking nothing.
#[test]
fn functional_axiom_definedness_is_asked_only_where_a_refutation_rests_on_it() {
    use crate::open_point::{FUNCTIONAL_AXIOM, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let lone = |key: &str| vec![not_required(d, "ltInt", key, &int("5"))];
    let pair = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &int("5")),
            not_required(d, "geInt", key, &int("5")),
        ]
    };
    let applied = "fa{}(X:SortP{})";
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(!contradictory(d, &lone(applied)));
    assert!(scope.readings().is_empty(), "no refutation, no reading");
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &pair(applied)));
    assert_eq!(scope.readings(), [FUNCTIONAL_AXIOM]);
    drop(scope);
    let check = ReadingScope::withholding_outside_runs();
    assert!(!contradictory(d, &pair(applied)));
    assert!(contradictory(d, &pair("q{}(X:SortP{})")));
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &pair("q{}(X:SortP{})")));
    assert!(scope.readings().is_empty());
    drop(scope);
    // Bounds first (a8 2026-12-03, Q9): beside `fa(X) <Int 100` required true, which shows
    // `fa(X)` defined to the integer bounds, the pair leaves `fa(X)` no integer asking nothing,
    // so nothing is recorded, though the complementary literals, tried first before, refute it
    // only under `functional-axiom`. The contrast, the pair alone, records it (above).
    let shown = |key: &str| {
        let mut conjuncts = pair(key);
        conjuncts.push(required(d, "ltInt", key, &int("100"), true));
        conjuncts
    };
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &shown(applied)));
    assert!(scope.readings().is_empty(), "refuted by the bounds");
    drop(scope);
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &shown(applied)));
    assert_eq!(check.opened(), None);
    drop(check);
    // Both readings (KEQUAL-7): `fa(c)` is defined only under `functional-axiom` and one element
    // only under kk:t400's `one-value` at `c`. Asked last, both are recorded, and the check,
    // withholding them, does not refute and opens nothing.
    let both = "fa{}(c{}())";
    let check = ReadingScope::withholding_outside_runs();
    assert!(!contradictory(d, &pair(both)));
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &pair(both)));
    let readings = scope
        .readings()
        .into_iter()
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        readings,
        [FUNCTIONAL_AXIOM, crate::open_point::ONE_VALUE].into()
    );
}

/// A positive ML `\equals(a, b)` is equality of the sets `a` and `b` denote, not of one valuation
/// of their atoms: `\equals(A +Int 1, B)` beside `\equals(B, A)` holds where `A` and `B` denote
/// all of Int, and where both are empty (application is pointwise, so `∅ +Int 1` is empty). The
/// linear integer arithmetic reads it as `A + 1 - B = 0` only where every atom on both sides has
/// exactly one element: over the variables `X` and `Y` it is refuted asking nothing; over
/// `f(c)` and `q(c)`, both defined (`ceil_free`) and at most one element only under
/// kk:t400-ctor-functional's `one-value`, the check withholding it does not refute and a
/// default scope refutes recording it; over `p(X)` and `p(Z)`, possibly empty, no mode refutes.
/// `\equals(K, 5)` beside `K <Int 3` required true (which holds of every element, so it is read
/// as it is) is refuted at `X` and at `f(c)` alike, asking nothing: `\equals(K, 5)` holds only
/// where `K` is `{5}`, so `K` is one element wherever the conjunction holds (a8 2026-12-03,
/// singleton-forcing equalities; before, `f(c)` was asked kk:t400's `one-value`).
#[test]
fn a_positive_equals_is_read_as_one_valuation_only_over_exactly_one_element() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let shifted = |a: &str, b: &str| {
        vec![
            Predicate::Equals(
                term(d, &format!("addInt{{}}({a}, {})", int("1"))),
                term(d, b),
            ),
            Predicate::Equals(term(d, b), term(d, a)),
        ]
    };
    let pinned = |key: &str| {
        vec![
            Predicate::Equals(term(d, key), term(d, &int("5"))),
            required(d, "ltInt", key, &int("3"), true),
        ]
    };
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &shifted("X:SortInt{}", "Y:SortInt{}")));
    assert!(!contradictory(d, &shifted("f{}(c{}())", "q{}(c{}())")));
    assert!(!contradictory(
        d,
        &shifted("p{}(X:SortP{})", "p{}(Z:SortP{})")
    ));
    assert!(contradictory(
        d,
        &shifted("q{}(X:SortP{})", "q{}(Z:SortP{})")
    ));
    assert!(contradictory(d, &pinned("X:SortInt{}")));
    assert!(contradictory(d, &pinned("f{}(c{}())")));
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(!contradictory(
        d,
        &shifted("p{}(X:SortP{})", "p{}(Z:SortP{})")
    ));
    assert!(contradictory(d, &shifted("X:SortInt{}", "Y:SortInt{}")));
    assert!(contradictory(d, &pinned("f{}(c{}())")));
    assert!(scope.readings().is_empty());
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &shifted("f{}(c{}())", "q{}(c{}())")));
    assert_eq!(scope.readings(), [crate::open_point::ONE_VALUE]);
}

/// A positive `\equals(t, c)`, `c` an integer literal, holds only where `t` is `{c}`; an atom
/// entering `t` with a nonzero coefficient through `+Int` is then one element too (a sum of
/// nonempty sets is a singleton only if each summand is), in every conjunct (a8 2026-12-03,
/// singleton-forcing equalities). `\equals(f(c) +Int 1, 5)` beside `f(c) <Int 3` is refuted
/// asking nothing, though `f(c)`'s at most one element otherwise rests on kk:t400's
/// `one-value`. Beside `\not(f(c) <Int 5)` and `\not(f(c) >=Int 4)`, which refute only where
/// `f(c)` is one element (both hold of an `f(c)` of 3 and 5; before the lone negative, a8
/// 2026-12-03, the second was `f(c) <Int 3` required true, which with the first now refutes
/// asking nothing whatever the equality), `\equals(f(c) +Int 1, 2)` makes the check refute
/// asking nothing; the causes, each a contrast differing in the equality alone: through
/// `*Int 0` (`\equals(f(c) *Int 0, 0)` holds of any nonempty `f(c)`) or under a function symbol
/// (`\equals(h(f(c)), 2)` makes `h(f(c))` one element, not `f(c)`) the check does not refute
/// and a default scope refutes recording `one-value`; nor under `\not`
/// (`\not(\equals(f(c) +Int 1, 2))` holds of every `f(c)` other than `{1}`, several elements
/// included) or as a comparison required under `\not` (`\not(f(c) +Int 1 ==Int 2)`).
#[test]
fn a_positive_equals_with_a_literal_forces_its_summands_to_one_element() {
    use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let key = "f{}(c{}())";
    let equals =
        |left: String, right: &str| Predicate::Equals(term(d, &left), term(d, &int(right)));
    let shifted = || equals(format!("addInt{{}}({key}, {})", int("1")), "5");
    let bounded = vec![shifted(), required(d, "ltInt", key, &int("3"), true)];
    let beside = |equality: Predicate| {
        vec![
            equality,
            not_required(d, "ltInt", key, &int("5")),
            not_required(d, "geInt", key, &int("4")),
        ]
    };
    let forcing = || equals(format!("addInt{{}}({key}, {})", int("1")), "2");
    let unforced = [
        equals(format!("mulInt{{}}({key}, {})", int("0")), "0"),
        equals(format!("h{{}}({key})"), "2"),
        Predicate::Not(std::sync::Arc::new(forcing())),
        not_required(
            d,
            "eqInt",
            &format!("addInt{{}}({key}, {})", int("1")),
            &int("2"),
        ),
    ];
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &bounded));
    assert!(contradictory(d, &beside(forcing())));
    for equality in &unforced {
        assert!(!contradictory(d, &beside(equality.clone())), "{equality:?}");
    }
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &bounded));
    assert!(contradictory(d, &beside(forcing())));
    assert!(scope.readings().is_empty());
    drop(scope);
    for equality in unforced {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, &beside(equality.clone())), "{equality:?}");
        assert_eq!(scope.readings(), [ONE_VALUE], "{equality:?}");
    }
}

/// A lone negative (a8 2026-12-03): one `\not` over terms of possibly several elements, beside
/// conjuncts that hold of every element, refutes over any number of elements, asking nothing.
/// `\not(K <Int 5)` beside `K <Int 3` required true (every element below 3, some not below 5),
/// and `\not(K <Int Y +Int 1)` beside `K <Int Y` (the linear arithmetic), are refuted by the
/// check at `f(c)` and at `g(t)`, and record nothing in a default scope. The contrasts, each
/// satisfiable over several elements, which the check does not refute and a default scope refutes
/// recording `one-value`:
/// - (a) two negatives: `\not(K <Int 5)` and `\not(K >=Int 3)` hold of a `K` of 2 and 6; the
///   cause, the second stated as a comparison required true (`K <Int 3`), is the recovered case;
/// - (b) a positive set equality: `\equals(K +Int 1, K)` holds at `K` = all of Int, beside
///   `\not(K <Int 0)`; the cause, the same relation as a comparison required true, which holds
///   of every element, is refuted asking nothing;
/// - (c) a term naming its key twice: `\not(K +Int K *Int -1 <Int 1)` holds of a `K` of 0 and 2
///   (`K - K` ranges over -2, 0 and 2), though its form cancels to `-1 >= 0`.
///
/// And (d): `\not(K +Int p(X) *Int 0 <Int 0)` beside `K <Int 0` holds where `p(X)`, which no
/// existence fact makes defined, is empty, and no mode refutes it; the cause, `q(X)` with its
/// written one-value sentence, is refuted asking nothing.
#[test]
fn a_lone_negative_beside_statements_of_every_element_refutes_asking_nothing() {
    use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let y = "Y:SortInt{}";
    let constructor = "f{}(c{}())";
    let literal = r#"g{}(\dv{SortTok{}}("t"))"#;
    let bounded = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &int("5")),
            required(d, "ltInt", key, &int("3"), true),
        ]
    };
    let linear = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &format!("addInt{{}}({y}, {})", int("1"))),
            required(d, "ltInt", key, y, true),
        ]
    };
    let two_negatives = |key: &str| {
        vec![
            not_required(d, "ltInt", key, &int("5")),
            not_required(d, "geInt", key, &int("3")),
            required(d, "ltInt", key, &int("100"), true),
        ]
    };
    let successor = |key: &str| format!("addInt{{}}({key}, {})", int("1"));
    let set_equal = |key: &str| {
        vec![
            Predicate::Equals(term(d, &successor(key)), term(d, key)),
            not_required(d, "ltInt", key, &int("0")),
        ]
    };
    let compared = |key: &str| {
        vec![
            required(d, "eqInt", &successor(key), key, true),
            not_required(d, "ltInt", key, &int("0")),
        ]
    };
    let twice = |key: &str| {
        vec![
            not_required(
                d,
                "ltInt",
                &format!("addInt{{}}({key}, mulInt{{}}({key}, {}))", int("-1")),
                &int("1"),
            ),
            required(d, "ltInt", key, &int("3"), true),
        ]
    };
    let beside_partial = |other: &str| {
        vec![
            not_required(
                d,
                "ltInt",
                &format!(
                    "addInt{{}}({constructor}, mulInt{{}}({other}, {}))",
                    int("0")
                ),
                &int("0"),
            ),
            required(d, "ltInt", constructor, &int("0"), true),
        ]
    };
    type Conjuncts<'a> = &'a dyn Fn(&str) -> Vec<Predicate>;
    let recovered: [(&str, Conjuncts<'_>); 2] = [("bounded", &bounded), ("linear", &linear)];
    let contrasts: [(&str, Conjuncts<'_>); 3] = [
        ("(a) two negatives", &two_negatives),
        ("(b) a set equality", &set_equal),
        ("(c) named twice", &twice),
    ];
    let check = ReadingScope::withholding_outside_runs();
    for (what, conjuncts) in recovered {
        assert!(contradictory(d, &conjuncts(constructor)), "{what}, f(c)");
        assert!(contradictory(d, &conjuncts(literal)), "{what}, g(t)");
    }
    for (what, conjuncts) in contrasts {
        assert!(!contradictory(d, &conjuncts(constructor)), "{what}");
    }
    assert!(contradictory(d, &compared(constructor)), "(b), its cause");
    assert!(!contradictory(d, &beside_partial("p{}(X:SortP{})")), "(d)");
    assert!(
        contradictory(d, &beside_partial("q{}(X:SortP{})")),
        "(d), its cause"
    );
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    for (what, conjuncts) in recovered {
        assert!(contradictory(d, &conjuncts(constructor)), "{what}, f(c)");
        assert!(contradictory(d, &conjuncts(literal)), "{what}, g(t)");
    }
    assert!(!contradictory(d, &beside_partial("p{}(X:SortP{})")), "(d)");
    assert!(scope.readings().is_empty());
    drop(scope);
    for (what, conjuncts) in contrasts {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, &conjuncts(constructor)), "{what}");
        assert_eq!(scope.readings(), [ONE_VALUE], "{what}");
    }
}

/// The integer bounds count the lone negative per key (a8 2026-12-03, Q10): they refute by the
/// conjuncts over one key alone, so `\not(f(c) <Int 5)` beside `f(c) <Int 3` required true is
/// refuted asking nothing beside a `\not(g(t) <Int 0)` over another key, which before made two
/// witnesses. The contrast, the second `\not` over the same key (`\not(f(c) >=Int 3)`, which
/// with the first holds of an `f(c)` of 2 and 6), is not refuted by the check.
#[test]
fn the_integer_bounds_count_a_lone_negative_per_key() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let a = "f{}(c{}())";
    let b = r#"g{}(\dv{SortTok{}}("t"))"#;
    let beside = |second: Predicate| {
        vec![
            not_required(d, "ltInt", a, &int("5")),
            required(d, "ltInt", a, &int("100"), true),
            required(d, "ltInt", a, &int("3"), true),
            second,
        ]
    };
    let other_key = beside(not_required(d, "ltInt", b, &int("0")));
    let mut same_key = beside(not_required(d, "geInt", a, &int("3")));
    same_key.remove(2);
    let check = ReadingScope::withholding_outside_runs();
    assert!(contradictory(d, &other_key), "another key");
    assert!(!contradictory(d, &same_key), "the same key");
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(contradictory(d, &other_key), "another key");
    assert!(scope.readings().is_empty());
}

/// A lone positive `\equals(t, u)` as the linear arithmetic's witness (a8 2026-12-03, KEQUAL-9):
/// with both sides nonempty, `t` and `u` are one set with some element `w`, `t` at one valuation
/// of its subterms and `u` at one of its own; naming no subterm of several elements twice across
/// both sides, those combine into one valuation at which `t = u`, and every other conjunct,
/// holding of every element, holds there. `\equals(f(c), g(t))` beside `g(t) <Int f(c)` required
/// true (the shape of `a ==Int b` beside `a >Int b` after the simplifier) and
/// `\equals(f(c), Y +Int 1)` beside `f(c) <Int Y` are refuted by the check asking nothing, and
/// record nothing in a default scope. The contrasts, each satisfiable over several elements,
/// which the check does not refute and a default scope refutes recording `one-value`:
/// - a side naming a subterm twice: `\equals(f(c) +Int 1, f(c))` alone holds at `f(c)` = all of
///   Int; its cause, the relation as a comparison required true, is pinned in
///   [`a_lone_negative_beside_statements_of_every_element_refutes_asking_nothing`] (b);
/// - two positive `\equals`: `\equals(f(c) +Int 1, g(t))` beside `\equals(g(t), f(c))` hold at
///   both all of Int (and `\equals(f(c) +Int 1, q(c))` beside `\equals(q(c), f(c))`, pinned in
///   [`a_positive_equals_is_read_as_one_valuation_only_over_exactly_one_element`]);
/// - a positive `\equals` beside a `\not`: `\equals(f(c), g(t))` beside
///   `\not(f(c) <Int g(t) +Int 1)` hold at `f(c)` = `g(t)` = {0, 1}.
///
/// And neither side shown nonempty: `\equals(f(c) +Int p(X) *Int 0, g(t) +Int p(Z) *Int 0)`
/// beside `g(t) <Int f(c)` holds where `p(X)` and `p(Z)` are empty, both sides then empty, and
/// no mode refutes it; the cause, `q` with its written one-value sentence in place of `p`, is
/// refuted asking nothing.
#[test]
fn a_lone_positive_equals_beside_statements_of_every_element_refutes_asking_nothing() {
    use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
    let syntax = parse_definition(INTEGER_ELEMENT_DEFINITION).expect("the definition parses");
    let d = &BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let a = "f{}(c{}())";
    let b = r#"g{}(\dv{SortTok{}}("t"))"#;
    let y = "Y:SortInt{}";
    let equals = |left: &str, right: &str| Predicate::Equals(term(d, left), term(d, right));
    let plus = |left: &str, right: &str| format!("addInt{{}}({left}, {right})");
    let successor = |key: &str| plus(key, &int("1"));
    let recovered = [
        vec![equals(a, b), required(d, "ltInt", b, a, true)],
        vec![equals(a, &successor(y)), required(d, "ltInt", a, y, true)],
    ];
    let contrasts = [
        vec![equals(&successor(a), a)],
        vec![equals(&successor(a), b), equals(b, a)],
        vec![equals(a, b), not_required(d, "ltInt", a, &successor(b))],
    ];
    let vanishing =
        |key: &str, other: &str| plus(key, &format!("mulInt{{}}({other}, {})", int("0")));
    let possibly_empty = |symbol: &str| {
        vec![
            equals(
                &vanishing(a, &format!("{symbol}{{}}(X:SortP{{}})")),
                &vanishing(b, &format!("{symbol}{{}}(Z:SortP{{}})")),
            ),
            required(d, "ltInt", b, a, true),
        ]
    };
    let check = ReadingScope::withholding_outside_runs();
    for conjuncts in &recovered {
        assert!(contradictory(d, conjuncts), "{conjuncts:?}");
    }
    for conjuncts in &contrasts {
        assert!(!contradictory(d, conjuncts), "{conjuncts:?}");
    }
    assert!(
        !contradictory(d, &possibly_empty("p")),
        "neither side defined"
    );
    assert!(contradictory(d, &possibly_empty("q")), "its cause");
    assert!(check.readings().is_empty());
    assert_eq!(check.opened(), None);
    drop(check);
    let scope = ReadingScope::enter(ReadingMode::Default);
    for conjuncts in &recovered {
        assert!(contradictory(d, conjuncts), "{conjuncts:?}");
    }
    assert!(
        !contradictory(d, &possibly_empty("p")),
        "neither side defined"
    );
    assert!(scope.readings().is_empty());
    drop(scope);
    // `f(c)` rests on kk:t400's `one-value`, `g(t)` on kk:t440's sentence (b).
    let literal = crate::open_point::parameter_reading!(
        crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
        crate::open_point::DISTINCT_ELEMENTS
    );
    let expected = [
        vec![ONE_VALUE],
        vec![ONE_VALUE, literal],
        vec![ONE_VALUE, literal],
    ];
    for (conjuncts, expected) in contrasts.iter().zip(expected) {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(contradictory(d, conjuncts), "{conjuncts:?}");
        let readings = scope
            .readings()
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(readings, expected.into_iter().collect(), "{conjuncts:?}");
    }
}

/// A domain value is a Boolean literal only when its sort's domain kind is the Booleans. A token
/// sort or `String` may spell a value `"true"` or `"false"`; such a value is one value of its sort
/// among others, so `T` differing from both spellings is satisfiable (`T = abc`), and the two
/// conjuncts are not complementary. A sort hooked `BOOL.Bool` has only the two values, so there
/// they are.
#[test]
fn only_a_domain_value_of_bool_kind_is_read_as_a_boolean() {
    let definition = definition();
    let differs = |variable: &str, sort: &str, spelling: &str| {
        Predicate::Not(std::sync::Arc::new(Predicate::Equals(
            term(&definition, &format!("{variable}:{sort}{{}}")),
            term(&definition, &format!(r#"\dv{{{sort}{{}}}}("{spelling}")"#)),
        )))
    };
    for (variable, sort) in [("T", "SortMyTok"), ("S", "SortString")] {
        let conjuncts = [
            differs(variable, sort, "true"),
            differs(variable, sort, "false"),
        ];
        assert!(
            !contradictory(&definition, &conjuncts),
            "{sort}: {conjuncts:?}"
        );
    }
    // Over a Bool variable the same shape is a literal: `B` required true beside `B` not
    // required true is contradictory.
    let conjuncts = [
        Predicate::Equals(
            term(&definition, "B:SortBool{}"),
            term(&definition, r#"\dv{SortBool{}}("true")"#),
        ),
        differs("B", "SortBool", "true"),
    ];
    assert!(contradictory(&definition, &conjuncts), "{conjuncts:?}");
    // A sort hooked `BOOL.Bool` holds only `true` and `false`: differing from both is no value.
    let conjuncts = [
        differs("B", "SortMyBool", "true"),
        differs("B", "SortMyBool", "false"),
    ];
    assert!(contradictory(&definition, &conjuncts), "{conjuncts:?}");
}

#[test]
fn equalities_hold_on_every_satisfying_assignment() {
    let definition = definition();
    let conjuncts = [
        Conjunct::Equality(0, Y),
        Conjunct::Equality(1, Operand::Literal(2)),
    ];
    assert_eq!(check(&definition, &conjuncts), None);
    let predicates = conjuncts
        .iter()
        .map(|conjunct| conjunct.predicate(&definition))
        .collect::<Vec<_>>();
    assert_eq!(equalities(&predicates).len(), 2);
}

/// Random conjunctions of two to four conjuncts over `X`, `Y`, `Z` and the literals `-1` to `1`,
/// against brute force. With the default count the run takes well under a second.
pub(crate) fn random_conjunctions_agree_with_brute_force(cases: usize) -> Vec<String> {
    let definition = definition();
    let mut state = 0x5eed_c0d1_u64;
    let mut next = |bound: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((state >> 33) % u64::try_from(bound).unwrap()).unwrap()
    };
    let mut failures = Vec::new();
    for _ in 0..cases {
        let operand = |next: &mut dyn FnMut(usize) -> usize| {
            if next(4) == 0 {
                Operand::Literal(i64::try_from(next(3)).unwrap() - 1)
            } else {
                Operand::Variable(next(3))
            }
        };
        // A comparison operand may also be shifted; the equalities' operands are not.
        let compared = |next: &mut dyn FnMut(usize) -> usize| {
            if next(4) == 0 {
                Operand::Shifted(next(3), i64::try_from(next(5)).unwrap() - 2)
            } else {
                operand(next)
            }
        };
        let count = 2 + next(3);
        let conjuncts = (0..count)
            .map(|_| {
                if next(6) == 0 {
                    Conjunct::Equality(next(3), operand(&mut next))
                } else {
                    Conjunct::Literal {
                        operator: OPERATORS[next(OPERATORS.len())],
                        left: compared(&mut next),
                        right: compared(&mut next),
                        negations: next(3),
                        polarity: next(2) == 0,
                    }
                }
            })
            .collect::<Vec<_>>();
        if let Some(failure) = check(&definition, &conjuncts) {
            failures.push(failure);
        }
    }
    failures
}

#[test]
fn random_conjunctions_agree_with_brute_force_by_default() {
    let failures = random_conjunctions_agree_with_brute_force(2_000);
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Random conjunctions over linear forms (differences of variables shifted by literals), partial
/// quotients, absolute values and `\not` of comparisons, against brute force: the difference
/// bounds, their definedness discipline and the range facts (module documentation, "linear
/// integer arithmetic").
pub(crate) fn random_linear_conjunctions_agree_with_brute_force(cases: usize) -> Vec<String> {
    let definition = definition();
    let mut state = 0x11ea_c0d1_u64;
    let mut next = |bound: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((state >> 33) % u64::try_from(bound).unwrap()).unwrap()
    };
    let mut failures = Vec::new();
    for _ in 0..cases {
        let operand = |next: &mut dyn FnMut(usize) -> usize| match next(9) {
            0 => Operand::Literal(i64::try_from(next(5)).unwrap() - 2),
            1 | 2 => Operand::Shifted(next(3), i64::try_from(next(5)).unwrap() - 2),
            // Two quotients by `Y`, `X /Int Y` and `Z /Int Y`, so that conjuncts meet on them
            // and both are undefined at once.
            3 | 4 => Operand::Quotient(if next(2) == 0 { 0 } else { 2 }, 1),
            5 => Operand::Abs(next(3)),
            6 => match next(4) {
                0 => Operand::Min(next(3), next(3), i64::try_from(next(3)).unwrap() - 1),
                1 => Operand::Max(next(3), next(3), i64::try_from(next(3)).unwrap() - 1),
                2 => {
                    Operand::MinLiteral(next(3), i64::try_from(next(5)).unwrap() - 2, next(2) == 0)
                }
                _ => {
                    Operand::MaxLiteral(next(3), i64::try_from(next(5)).unwrap() - 2, next(2) == 0)
                }
            },
            _ => Operand::Variable(next(3)),
        };
        let count = 2 + next(3);
        let conjunct = |next: &mut dyn FnMut(usize) -> usize| {
            let operator = OPERATORS[next(OPERATORS.len())];
            match next(6) {
                // Half of them between the two quotients, both partial at `Y = 0`.
                5 if next(2) == 0 => {
                    Conjunct::Same(Operand::Quotient(0, 1), Operand::Quotient(2, 1))
                }
                5 => Conjunct::Same(operand(next), operand(next)),
                0 | 1 => Conjunct::Negated {
                    operator,
                    left: operand(next),
                    right: operand(next),
                },
                _ => Conjunct::Literal {
                    operator,
                    left: operand(next),
                    right: operand(next),
                    negations: next(2),
                    polarity: next(2) == 0,
                },
            }
        };
        let conjuncts = (0..count)
            .map(|_| {
                if next(4) == 0 {
                    Conjunct::Either(Box::new(conjunct(&mut next)), Box::new(conjunct(&mut next)))
                } else {
                    conjunct(&mut next)
                }
            })
            .collect::<Vec<_>>();
        if let Some(failure) = check(&definition, &conjuncts) {
            failures.push(failure);
        }
    }
    failures
}

#[test]
fn random_linear_conjunctions_agree_with_brute_force_by_default() {
    let failures = random_linear_conjunctions_agree_with_brute_force(4_000);
    assert!(failures.is_empty(), "{failures:#?}");
}

/// V7: using a `\not` comparison of a partial term whose definedness no conjunct shows refutes
/// conjunctions satisfiable where the term is undefined, which the property test sees.
#[test]
fn a_dropped_difference_definedness_guard_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        drop_dbm_definedness_guard: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_linear_conjunctions_agree_with_brute_force(4_000)
    });
    assert!(!failures.is_empty());
}

/// V7: refuting a disjunction when one of its cases is contradictory refutes satisfiable
/// conjunctions, which the property test sees.
#[test]
fn a_misread_disjunction_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_disjunction: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_linear_conjunctions_agree_with_brute_force(4_000)
    });
    assert!(!failures.is_empty());
}

/// V7: reading `minInt` as at least its operands (and `maxInt` as at most them) refutes
/// satisfiable conjunctions (`minInt(X, Y) <Int X` beside `Y <Int X`), which the property test
/// sees.
#[test]
fn a_misread_min_max_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_min_max: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_linear_conjunctions_agree_with_brute_force(4_000)
    });
    assert!(!failures.is_empty());
}

/// A literal operand of `INT.max` bounds it from below, and one of `INT.min` from above: WASM's
/// `size(#empty(N))` is `maxInt(N, 0)`, so `S <Int 0` beside `maxInt(N, 0) <=Int S` is refuted
/// (`sparse-bytes.k:121/133` after the join's split on `size(SBI)`), and so is `minInt(N, 0)`
/// above 0. Without those facts both stay open. Where the bound can hold they are not refuted.
#[test]
fn a_literal_operand_of_min_or_max_bounds_it() {
    let definition = definition();
    let d = &definition;
    let conjunction = |operator, left: Operand, right: Operand| {
        [
            literal("ltInt", Y, Operand::Literal(0), true),
            literal(operator, left, right, true),
        ]
        .map(|conjunct| conjunct.predicate(d))
    };
    for first in [false, true] {
        assert!(contradictory(
            d,
            &conjunction("leInt", Operand::MaxLiteral(0, 0, first), Y)
        ));
    }
    assert!(!contradictory(
        d,
        &conjunction("leInt", Operand::MaxLiteral(0, -3, true), Y)
    ));
    assert!(contradictory(
        d,
        &[literal(
            "gtInt",
            Operand::MinLiteral(0, 0, true),
            Operand::Literal(0),
            true
        )
        .predicate(d)]
    ));
    assert!(!contradictory(
        d,
        &[literal(
            "gtInt",
            Operand::MinLiteral(0, 1, false),
            Operand::Literal(0),
            true
        )
        .predicate(d)]
    ));
}

/// V7 (review B round 2): reading an ML `\equals` of two partial terms as showing them defined
/// refutes `\equals(X /Int Y, Z /Int Y)` beside `\not(X /Int Y ==Int Z /Int Y)`, which holds at
/// `Y = 0`; the property test sees it.
#[test]
fn a_misread_equals_definedness_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_equals_definedness: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_linear_conjunctions_agree_with_brute_force(4_000)
    });
    assert!(!failures.is_empty());
}

/// V7: reading an absolute value as at least 1 refutes conjunctions satisfiable at 0, which the
/// property test sees.
#[test]
fn a_misread_range_fact_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_range_fact: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_linear_conjunctions_agree_with_brute_force(4_000)
    });
    assert!(!failures.is_empty());
}

/// V7: reading `a <=Int b` with the wrong orientation refutes satisfiable conjunctions, which the
/// property test sees.
#[test]
fn a_misread_comparison_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_int_le: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_conjunctions_agree_with_brute_force(2_000)
    });
    assert!(!failures.is_empty());
}

/// V7: reading `a <Int b` as `a <=Int b` when bounding one term refutes satisfiable conjunctions
/// (`X <Int 1` required false beside `X <=Int 1` holds at `X = 1`), which the property test sees.
#[test]
fn a_misread_interval_bound_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_interval_bound: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_conjunctions_agree_with_brute_force(2_000)
    });
    assert!(!failures.is_empty());
}

/// A literal under `\not` holds also where its term is undefined: `\not(X in_keys (X |-> Y M))`
/// holds where `M` has the key `X` (the map is undefined), so it refutes nothing alone, and is
/// read as the false literal (which the key's membership contradicts) only beside the absence of
/// `X` from `M` that makes the map defined (KOOL's `lookupMember` pair).
#[test]
fn a_negated_literal_is_read_only_where_its_term_is_shown_defined() {
    let definition = definition();
    let d = &definition;
    let not_holds =
        |text: &str| Predicate::Not(std::sync::Arc::new(Predicate::Term(term(d, text))));
    let in_own_map = not_holds(
        "inKeys{}(X:SortInt{}, mapConcat{}(mapItem{}(X:SortInt{}, Y:SortInt{}), M:SortMap{}))",
    );
    assert!(!contradictory(d, std::slice::from_ref(&in_own_map)));
    let absent = not_holds("inKeys{}(X:SortInt{}, M:SortMap{})");
    assert!(contradictory(d, &[in_own_map, absent]));
    // `\not(Q ==Int Q)` over the partial quotient `Q = X /Int Y` holds where `Y` is 0.
    let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
    let not_equal_to_itself = not_holds(&format!("eqInt{{}}({quotient}, {quotient})"));
    assert!(!contradictory(
        d,
        std::slice::from_ref(&not_equal_to_itself)
    ));
    let nonzero = Predicate::Not(std::sync::Arc::new(Predicate::Equals(
        term(d, "Y:SortInt{}"),
        term(d, &int("0")),
    )));
    assert!(contradictory(d, &[not_equal_to_itself, nonzero]));
}

/// The guards as written: one term required true and false, directly, through `notBool` or as
/// `\not` of the same requirement, holds on no instance. `\not(b = true)` beside `\not(b =
/// false)` over the partial `b = X /Int Y >Int 0` holds where `Y` is 0 (both are `\not` of a
/// literal whose term is undefined there), so it is not refuted; nor is a guard beside the
/// negation of another.
#[test]
fn complementary_guards_as_written_are_read_with_the_not_caveat() {
    use super::complementary_as_written;
    let definition = definition();
    let d = &definition;
    let b_text = r#"gtInt{}(divInt{}(X:SortInt{}, Y:SortInt{}), \dv{SortInt{}}("0"))"#;
    let c_text = "gtInt{}(X:SortInt{}, Y:SortInt{})";
    let b = term(d, b_text);
    let not_b = term(d, &format!("notBool{{}}({b_text})"));
    let bool_value = |value: &str| term(d, &format!("\\dv{{SortBool{{}}}}(\"{value}\")"));
    let requires = |t: &Term, value: &str| Predicate::Equals(t.clone(), bool_value(value));
    let not = |p: Predicate| Predicate::Not(std::sync::Arc::new(p));
    assert!(complementary_as_written(
        d,
        &[requires(&b, "true"), requires(&not_b, "true")]
    ));
    assert!(complementary_as_written(
        d,
        &[requires(&b, "true"), requires(&b, "false")]
    ));
    assert!(complementary_as_written(
        d,
        &[requires(&b, "true"), not(requires(&b, "true"))]
    ));
    assert!(!complementary_as_written(
        d,
        &[not(requires(&b, "true")), not(requires(&b, "false"))]
    ));
    let not_c = term(d, &format!("notBool{{}}({c_text})"));
    assert!(!complementary_as_written(
        d,
        &[requires(&b, "true"), requires(&not_c, "true")]
    ));
}

/// The guards as written are read as conjunctions at every depth: `(notBool p(X) andBool q(X))
/// andBool r(X)` required true holds only where each operand is true, so beside `p(X)` it holds on
/// no instance, as `notBool p(X) andBool q(X)` does. A nested conjunct that contradicts nothing
/// (`(notBool q(X) andBool p(X)) andBool r(X)` beside `p(X)`) refutes nothing, nor does a
/// conjunction required false (`notBool ((p(X) andBool q(X)) andBool r(X))` beside `p(X)` holds
/// where `q(X)` is false). A disjunction required false states each operand false at every depth.
#[test]
fn guards_as_written_are_read_through_nested_conjunctions() {
    use super::complementary_as_written;
    let definition = definition();
    let d = &definition;
    let requires =
        |text: &str| Predicate::Equals(term(d, text), term(d, r#"\dv{SortBool{}}("true")"#));
    let p = "p{}(X:SortInt{})";
    let q = "q{}(X:SortInt{})";
    let r = "r{}(X:SortInt{})";
    let not = |operand: &str| format!("notBool{{}}({operand})");
    let and = |left: &str, right: &str| format!("andBool{{}}({left}, {right})");
    let or = |left: &str, right: &str| format!("orBool{{}}({left}, {right})");
    // One level deep: refuted.
    assert!(complementary_as_written(
        d,
        &[requires(p), requires(&and(&not(p), q))]
    ));
    // Two levels deep, on either side of the outer conjunction.
    assert!(complementary_as_written(
        d,
        &[requires(p), requires(&and(&and(&not(p), q), r))]
    ));
    assert!(complementary_as_written(
        d,
        &[requires(p), requires(&and(r, &and(q, &not(p))))]
    ));
    // Under `notBool`: a disjunction required false.
    assert!(complementary_as_written(
        d,
        &[requires(r), requires(&not(&or(&or(p, q), r)))]
    ));
    // Nothing nested contradicts `p(X)`.
    assert!(!complementary_as_written(
        d,
        &[requires(p), requires(&and(&and(&not(q), p), r))]
    ));
    // A conjunction required false is a disjunction: not split.
    assert!(!complementary_as_written(
        d,
        &[requires(p), requires(&not(&and(&and(p, q), r)))]
    ));
    // A disjunction required true is not split either.
    assert!(!complementary_as_written(
        d,
        &[requires(p), requires(&or(&or(&not(p), q), r))]
    ));
}

/// A hooked collection size is a count, at least 0 on every instance where it is defined: `I <Int
/// 0 andBool 0 <=Int size(Es) +Int I` beside `size(Es) <=Int I orBool size(Es) +Int I <Int 0`
/// holds on no instance (the first disjunct puts the size below 0), for a list and a map. A
/// conjunction that needs the size at least 1 to be refuted (`size(Es) <=Int I` beside `I <Int
/// 1`, which holds where the collection is empty and `I` is 0) is not.
#[test]
fn hooked_collection_sizes_are_at_least_zero() {
    let definition = definition();
    let d = &definition;
    let truth =
        |text: &str| Predicate::Equals(term(d, text), term(d, r#"\dv{SortBool{}}("true")"#));
    let i = "I:SortInt{}";
    for size in ["listSize{}(Es:SortList{})", "mapSize{}(M:SortMap{})"] {
        let sum = format!("addInt{{}}({size}, {i})");
        let first = truth(&format!(
            "andBool{{}}(ltInt{{}}({i}, {zero}), leInt{{}}({zero}, {sum}))",
            zero = int("0")
        ));
        let second = truth(&format!(
            "orBool{{}}(leInt{{}}({size}, {i}), ltInt{{}}({sum}, {zero}))",
            zero = int("0")
        ));
        // The conjunction as the simplifier gives it: each operand of the `andBool` required true.
        let split = [
            required(d, "ltInt", i, &int("0"), true),
            required(d, "leInt", &int("0"), &sum, true),
            second.clone(),
        ];
        assert!(contradictory(d, &split), "{size}");
        assert!(contradictory(d, &[first, second]), "{size}");
        // Only the size below 0 is refuted.
        assert!(contradictory(
            d,
            &[
                required(d, "leInt", size, i, true),
                required(d, "ltInt", i, &int("0"), true),
            ]
        ));
        assert!(!contradictory(
            d,
            &[
                required(d, "leInt", size, i, true),
                required(d, "ltInt", i, &int("1"), true),
            ]
        ));
    }
}

/// Nested disjunctive connectives (`orElseBool`, `orBool`, negated `andThenBool`/`andBool`, and
/// nested `\or`) flatten recursively up to `DISJUNCT_CASES`, and each disjunctive branch expands
/// its nested conjunctions (`with_conjunction_operands`), refuting 3-way `orElseBool` chains and
/// DNF integer range guards solver-free while staying sound when a branch is satisfiable.
#[test]
fn nested_disjunctive_chains_and_dnf_range_guards_refute_soundly() {
    let definition = definition();
    let d = &definition;
    let truth =
        |text: &str| Predicate::Equals(term(d, text), term(d, r#"\dv{SortBool{}}("true")"#));
    let falsity =
        |text: &str| Predicate::Equals(term(d, text), term(d, r#"\dv{SortBool{}}("false")"#));
    let c = "C:SortInt{}";
    let ge = |v: &str, k: &str| format!("geInt{{}}({v}, {})", int(k));
    let le = |v: &str, k: &str| format!("leInt{{}}({v}, {})", int(k));
    let eq = |v: &str, k: &str| format!("eqInt{{}}({v}, {})", int(k));
    let ne = |v: &str, k: &str| format!("neInt{{}}({v}, {})", int(k));
    let and_then = |l: &str, r: &str| format!("andThenBool{{}}({l}, {r})");
    let or_else = |l: &str, r: &str| format!("orElseBool{{}}({l}, {r})");
    let not = |x: &str| format!("notBool{{}}({x})");

    // 1. 3-way left-nested `orElseBool` chain disjoint from `48 <= C <= 57`:
    //    `((C == 45 orElseBool C == 58) orElseBool C == 95)` vs `C >= 48 && C <= 57`.
    let digit_range = truth(&and_then(&ge(c, "48"), &le(c, "57")));
    let three_way_or_else = truth(&or_else(&or_else(&eq(c, "45"), &eq(c, "58")), &eq(c, "95")));
    assert!(contradictory(d, &[digit_range.clone(), three_way_or_else]));

    // Soundness check: when one of the 3 disjuncts lies inside `[48, 57]` (e.g. 50), must NOT
    // refute.
    let overlapping_three_way =
        truth(&or_else(&or_else(&eq(c, "45"), &eq(c, "50")), &eq(c, "95")));
    assert!(!contradictory(
        d,
        &[digit_range.clone(), overlapping_three_way]
    ));

    // 2. Negated 3-way `andThenBool` chain (De Morgan disjunction):
    //    `notBool ((C =/= 45 andThenBool C =/= 58) andThenBool C =/= 95)` vs `48 <= C <= 57`.
    let negated_three_way_and_then = truth(&not(&and_then(
        &and_then(&ne(c, "45"), &ne(c, "58")),
        &ne(c, "95"),
    )));
    assert!(contradictory(
        d,
        &[digit_range.clone(), negated_three_way_and_then]
    ));
    let false_three_way_and_then = falsity(&and_then(
        &and_then(&ne(c, "45"), &ne(c, "58")),
        &ne(c, "95"),
    ));
    assert!(contradictory(
        d,
        &[digit_range.clone(), false_three_way_and_then]
    ));
    // Satisfiable negative control for negated `andThenBool` (50 lies inside `[48, 57]`).
    let overlapping_negated_and_then = truth(&not(&and_then(
        &and_then(&ne(c, "45"), &ne(c, "50")),
        &ne(c, "95"),
    )));
    assert!(!contradictory(
        d,
        &[digit_range.clone(), overlapping_negated_and_then]
    ));

    // 3. 3-way DNF integer range guards (exercises both deep flattening and per-branch
    //    `with_conjunction_operands`):
    //    `((48 <= C && C <= 57) || (65 <= C && C <= 90)) || (10 <= C && C <= 20)` vs `97 <= C <= 122`.
    let dnf_ranges = truth(&or_else(
        &or_else(
            &and_then(&ge(c, "48"), &le(c, "57")),
            &and_then(&ge(c, "65"), &le(c, "90")),
        ),
        &and_then(&ge(c, "10"), &le(c, "20")),
    ));
    let lower_alpha = truth(&and_then(&ge(c, "97"), &le(c, "122")));
    assert!(contradictory(d, &[dnf_ranges.clone(), lower_alpha]));

    // Overlapping DNF range (`[85, 100]` overlaps `[65, 90]`) must NOT refute.
    let overlap_alpha = truth(&and_then(&ge(c, "85"), &le(c, "100")));
    assert!(!contradictory(d, &[dnf_ranges, overlap_alpha]));

    // 4. Nested ML `\or` (`Predicate::Or`) flattens recursively and refutes cleanly, while an
    //    overlapping nested `\or` stays satisfiable and an empty `\or` refutes as `\bottom`.
    let nested_ml_or = Predicate::Or(
        vec![
            Predicate::Or(vec![truth(&eq(c, "45")), truth(&eq(c, "58"))].into()),
            truth(&eq(c, "95")),
        ]
        .into(),
    );
    assert!(contradictory(d, &[digit_range.clone(), nested_ml_or]));
    let overlapping_ml_or = Predicate::Or(
        vec![
            Predicate::Or(vec![truth(&eq(c, "45")), truth(&eq(c, "50"))].into()),
            truth(&eq(c, "95")),
        ]
        .into(),
    );
    assert!(!contradictory(d, &[digit_range.clone(), overlapping_ml_or]));
    assert!(contradictory(d, &[digit_range, Predicate::Or(vec![].into())]));

    // 5. Boundary & cap monotonicity: 16-way chain hits `DISJUNCT_CASES` (16) and refutes;
    //    17-way chain exceeds `DISJUNCT_CASES` and fails closed without panicking; and a 2-way
    //    outer disjunction `seventeen || (C == 50)` beside `\not(seventeen)` and `C >= 100`
    //    still refutes on the 1-level pass without destroying `seventeen`.
    let mut sixteen = eq(c, "0");
    for k in 1..16 {
        sixteen = or_else(&sixteen, &eq(c, &k.to_string()));
    }
    let seventeen = or_else(&sixteen, &eq(c, "16"));
    let above = required(d, "geInt", c, &int("100"), true);
    assert!(contradictory(d, &[above.clone(), truth(&sixteen)]));
    assert!(!contradictory(d, &[above.clone(), truth(&seventeen)]));
    let outer = truth(&or_else(&seventeen, &eq(c, "50")));
    assert!(contradictory(
        d,
        &[
            above,
            Predicate::Not(std::sync::Arc::new(truth(&seventeen))),
            outer,
        ]
    ));
}

/// V7: merging the operands of a negative equality into one class refutes satisfiable
/// conjunctions (`X =/=Int Y` beside `X ==Int 0` and `Y ==Int 1`), which the property test sees.
#[test]
fn a_misread_literal_class_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        misread_literal_classes: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_conjunctions_agree_with_brute_force(2_000)
    });
    assert!(!failures.is_empty());
}

/// V7: substituting a literal through classes that merge negative equalities gives a term a value
/// it does not have where the conjuncts hold, which the property test sees.
#[test]
fn a_substitution_without_its_class_is_caught_by_the_property_test() {
    let switches = crate::confluence::switches::Switches {
        substitute_without_class: true,
        ..Default::default()
    };
    let failures = crate::confluence::switches::with(switches, || {
        random_conjunctions_agree_with_brute_force(2_000)
    });
    assert!(!failures.is_empty());
}

/// Equalities with literals form classes: two different literals in one class, or a disequality
/// between two members of one class, refute; one literal gives each member its value.
#[test]
fn equality_classes_refute_two_literals_and_give_a_members_value() {
    let definition = definition();
    let d = &definition;
    let string = |value: &str| term(d, &format!(r#"\dv{{SortString{{}}}}("{value}")"#));
    let s = term(d, "S:SortString{}");
    let t = term(d, "T:SortString{}");
    let equals = |left: &Term, right: &Term| Predicate::Equals(left.clone(), right.clone());
    let differs =
        |left: &Term, right: &Term| Predicate::Not(std::sync::Arc::new(equals(left, right)));
    // S = "t", S = "n": two literals of one sort in one class.
    assert!(contradictory(
        d,
        &[equals(&s, &string("t")), equals(&s, &string("n"))]
    ));
    // S = T, T = "t", S =/= "t": a disequality inside a class.
    assert!(contradictory(
        d,
        &[
            equals(&s, &t),
            equals(&t, &string("t")),
            differs(&s, &string("t"))
        ]
    ));
    // S = "t", T = "n", S =/= T: satisfiable.
    let open = [
        equals(&s, &string("t")),
        equals(&t, &string("n")),
        differs(&s, &t),
    ];
    assert!(!contradictory(d, &open));
    assert_eq!(
        literal_values(d, &open),
        vec![(s.clone(), string("t")), (t.clone(), string("n"))]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
    );
    // The same literal twice is one value, not a clash.
    assert!(!contradictory(
        d,
        &[
            equals(&s, &string("t")),
            equals(&t, &string("t")),
            equals(&s, &t)
        ]
    ));
}

fn int(value: &str) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

/// `operator(left, right)` required `polarity`.
fn required(
    definition: &BackendDefinition,
    operator: &str,
    left: &str,
    right: &str,
    polarity: bool,
) -> Predicate {
    Predicate::Equals(
        term(definition, &format!("{operator}{{}}({left}, {right})")),
        term(definition, &format!(r#"\dv{{SortBool{{}}}}("{polarity}")"#)),
    )
}

/// `\not` of `operator(left, right)` required true.
fn not_required(
    definition: &BackendDefinition,
    operator: &str,
    left: &str,
    right: &str,
) -> Predicate {
    Predicate::Not(std::sync::Arc::new(required(
        definition, operator, left, right, true,
    )))
}

const KEY: &str = "X:SortInt{}";

#[test]
fn comparisons_of_one_term_with_literals_are_refuted_by_their_bounds() {
    let definition = definition();
    let d = &definition;
    let refuted = |conjuncts: &[Predicate]| contradictory(d, conjuncts);
    // X >Int 5 beside X <=Int 0: no integer.
    assert!(refuted(&[
        required(d, "gtInt", KEY, &int("5"), true),
        required(d, "leInt", KEY, &int("0"), true),
    ]));
    // X >=Int -5 beside X <Int 0: -5 to -1.
    assert!(!refuted(&[
        required(d, "geInt", KEY, &int("-5"), true),
        required(d, "ltInt", KEY, &int("0"), true),
    ]));
    // X +Int 1 >Int 5 beside X <Int 3: X > 4 and X < 3.
    let shifted = format!("addInt{{}}({KEY}, {})", int("1"));
    assert!(refuted(&[
        required(d, "gtInt", &shifted, &int("5"), true),
        required(d, "ltInt", KEY, &int("3"), true),
    ]));
    // A shift on the left of `+Int` and through `-Int`: (1 +Int X) -Int 2 <Int 0 beside X >Int 0.
    let nested = format!("subInt{{}}(addInt{{}}({}, {KEY}), {})", int("1"), int("2"));
    assert!(refuted(&[
        required(d, "ltInt", &nested, &int("0"), true),
        required(d, "gtInt", KEY, &int("0"), true),
    ]));
    // A literal on the left mirrors the relation: 5 <Int X beside X <Int 6.
    assert!(refuted(&[
        required(d, "ltInt", &int("5"), KEY, true),
        required(d, "ltInt", KEY, &int("6"), true),
    ]));
    // 0 <= X <= 2 with every point excluded; with one point left, not refuted.
    let interval = |excluded: &[&str]| {
        let mut conjuncts = vec![
            required(d, "geInt", KEY, &int("0"), true),
            required(d, "leInt", KEY, &int("2"), true),
        ];
        conjuncts.extend(
            excluded
                .iter()
                .map(|point| required(d, "neInt", KEY, &int(point), true)),
        );
        conjuncts
    };
    assert!(refuted(&interval(&["0", "1", "2"])));
    assert!(!refuted(&interval(&["0", "2"])));
    // An ML equality with a literal: \equals(X, 3) beside X >Int 3.
    assert!(refuted(&[
        Predicate::Equals(term(d, KEY), term(d, &int("3"))),
        required(d, "gtInt", KEY, &int("3"), true),
    ]));
    // Literals beyond i64 are read exactly: X >Int 2^70 beside X <=Int 2^70 is empty, X >=Int 2^70
    // beside X <=Int 2^70 is the point 2^70.
    let big = "1180591620717411303424";
    assert!(refuted(&[
        required(d, "gtInt", KEY, &int(big), true),
        required(d, "leInt", KEY, &int(big), true),
    ]));
    assert!(!refuted(&[
        required(d, "geInt", KEY, &int(big), true),
        required(d, "leInt", KEY, &int(big), true),
    ]));
    // A partial key shown defined by a comparison required true: (X /Int Y) +Int 1 >Int 5 beside
    // X /Int Y <Int 3.
    let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
    let shifted_quotient = format!("addInt{{}}({quotient}, {})", int("1"));
    assert!(refuted(&[
        required(d, "gtInt", &shifted_quotient, &int("5"), true),
        required(d, "ltInt", quotient, &int("3"), true),
    ]));
    // A machine-integer or a string comparison bounds no integer. Each conjunction below is
    // satisfiable in its own sort and empty if its values were read as integers: the signed
    // `255p8` is -1, below 1; the string "10" is below "9".
    let word = |value: &str| format!(r#"\dv{{SortMInt{{Sort8{{}}}}}}("{value}")"#);
    assert!(!refuted(&[
        required(d, "sltMInt", "W:SortMInt{Sort8{}}", &word("1p8"), true),
        Predicate::Equals(term(d, "W:SortMInt{Sort8{}}"), term(d, &word("255p8"))),
    ]));
    assert!(!refuted(&[
        required(
            d,
            "ltString",
            "S:SortString{}",
            r#"\dv{SortString{}}("9")"#,
            true
        ),
        Predicate::Equals(
            term(d, "S:SortString{}"),
            term(d, r#"\dv{SortString{}}("10")"#)
        ),
    ]));
}

/// A sort hooked `INT.Int` holds the integers whatever its name, and its literals are read as
/// integers: `X >Int 5` beside `X <=Int 0` over it is refuted.
#[test]
fn comparisons_over_a_sort_hooked_int_are_bounded() {
    let definition = definition();
    let d = &definition;
    let my_int = |value: &str| format!(r#"\dv{{SortMyInt{{}}}}("{value}")"#);
    let key = "X:SortMyInt{}";
    assert!(contradictory(
        d,
        &[
            required(d, "gtMyInt", key, &my_int("5"), true),
            required(d, "leMyInt", key, &my_int("0"), true),
        ]
    ));
    assert!(!contradictory(
        d,
        &[
            required(d, "gtMyInt", key, &my_int("5"), true),
            required(d, "leMyInt", key, &my_int("6"), true),
        ]
    ));
}

/// A `\not` of a comparison also holds where its key is undefined, so it bounds a partial key only
/// where another conjunct shows the key defined; over a variable, which is always defined, it
/// bounds the key.
#[test]
fn a_negated_comparison_bounds_a_partial_term_only_where_it_is_shown_defined() {
    let definition = definition();
    let d = &definition;
    let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
    let negated = |key: &str| {
        vec![
            not_required(d, "gtInt", key, &int("5")),
            not_required(d, "ltInt", key, &int("6")),
        ]
    };
    // q <=Int 5 and q >=Int 6, each also true where q = X /Int Y is undefined (Y = 0).
    assert!(!contradictory(d, &negated(quotient)));
    let mut shown = negated(quotient);
    shown.push(required(d, "gtInt", quotient, &int("7"), true));
    assert!(contradictory(d, &shown));
    assert!(contradictory(d, &negated(KEY)));
    // The same with the shape the simplifier leaves for a `notBool` guard, `\not` of the
    // Bool-sorted comparison itself.
    let negated_term = |key: &str| {
        ["gtInt", "ltInt"]
            .into_iter()
            .zip(["5", "6"])
            .map(|(operator, bound)| {
                Predicate::Not(std::sync::Arc::new(Predicate::Term(term(
                    d,
                    &format!("{operator}{{}}({key}, {})", int(bound)),
                ))))
            })
            .collect::<Vec<_>>()
    };
    assert!(!contradictory(d, &negated_term(quotient)));
    let mut shown = negated_term(quotient);
    shown.push(required(d, "gtInt", quotient, &int("7"), true));
    assert!(contradictory(d, &shown));
    assert!(contradictory(d, &negated_term(KEY)));
}

/// A `\not` that reads as `A = 2` fixes the open variable `A` only where the comparison it negates
/// has a value at every argument, since a `\not` holds also where what it negates has none.
/// `=/=Int` and `==Int` have the row `Every` of `builtin::HOST_HOOK_DOMAINS` (kk:t405 (A), (D)):
/// `\not(\equals(A =/=Int 2, true))`, its term form `\not(A =/=Int 2)`, `\not(\equals(A ==Int 2,
/// false))` and `\not(\not(\equals(A ==Int 2, true)))` each give `A = 2`. A `notBool` between the
/// `\not` and the comparison has no row, so `\not(\equals(notBool(A ==Int 2), true))` gives
/// nothing; the cause is the `\not` over a form whose definedness no row shows: the same reading
/// without the `\not`, `\equals(notBool(A ==Int 2), false)`, holds only where `notBool(A ==Int 2)`
/// has a value and gives `A = 2`.
#[test]
fn a_negated_comparison_fixes_the_open_variable_only_where_a_row_shows_it_defined() {
    use std::sync::Arc;
    let d = &definition();
    let a = term(d, "A:SortInt{}");
    let TermKind::Variable(variable) = a.kind() else {
        panic!("{a:?}")
    };
    let open = std::collections::BTreeSet::from([variable.clone()]);
    let two = term(d, r#"\dv{SortInt{}}("2")"#);
    let boolean = |value: bool| term(d, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#));
    let compared = |operator: &str| {
        term(
            d,
            &format!(r#"{operator}{{}}(A:SortInt{{}}, \dv{{SortInt{{}}}}("2"))"#),
        )
    };
    let negated_eq = term(d, r#"notBool{}(eqInt{}(A:SortInt{}, \dv{SortInt{}}("2")))"#);
    let not = |predicate: Predicate| Predicate::Not(Arc::new(predicate));
    let solved = |conjunct: &Predicate| super::solved_unit_linear_equality(d, conjunct, &open);
    let at_two = Some((variable.clone(), two));
    for conjunct in [
        not(Predicate::Equals(compared("neInt"), boolean(true))),
        not(Predicate::Term(compared("neInt"))),
        not(Predicate::Equals(compared("eqInt"), boolean(false))),
        not(not(Predicate::Equals(compared("eqInt"), boolean(true)))),
        Predicate::Equals(negated_eq.clone(), boolean(false)),
    ] {
        assert_eq!(solved(&conjunct), at_two, "{conjunct:?}");
    }
    let through_not_bool = not(Predicate::Equals(negated_eq, boolean(true)));
    assert_eq!(solved(&through_not_bool), None, "{through_not_bool:?}");
}
