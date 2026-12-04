//! Fixture helpers shared by more than one module of the `backend` target.

use std::{cell::RefCell, collections::VecDeque};

use k_rust_backend::{
    definition::BackendDefinition,
    diagnostic::BackendDiagnostic,
    rule::{Predicate, RuleOrigin},
    simplify::BudgetSubject,
    smt::{Satisfiability, SmtError, SmtSolver, Validity},
    stop::{self, CancellationToken, Stoppable},
    substitution::Substitution,
    term::Term,
};
use k_rust_kore::kore::ast::{
    Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::query::attribute;

/// `definition` with, in each module, the sentences kompile writes for the free constructors
/// the module declares (`constructor{}()`, no sort parameters, not hooked; `kseq` and `dotk`
/// excepted, for which kompile writes none), each tagged `constructor{}()`: form F2,
/// `\not(\and(c(X̄), d(Ȳ)))`, for every two constructors of one sort, and form F3,
/// `\implies(\and(c(X̄), c(Ȳ)), c(\and(X1, Y1), ..))`, for every constructor that takes an
/// argument. A hand-written fixture whose subject is not kk:t396-ctor-attribute-alone states
/// with them what a kompiled text states, so its constructors are apart and injective by
/// written sentences (`ConstructorGround::WrittenAxiom`) and no reading of kk:t396 is taken.
pub fn with_constructor_axioms(definition: Definition) -> Definition {
    with_constructor_axioms_of(definition, |_| true)
}

/// [`with_constructor_axioms`] for the constructors whose names `chosen` accepts only: F2 for
/// every two chosen constructors of one sort, F3 for every chosen one.
pub fn with_constructor_axioms_of(
    definition: Definition,
    chosen: impl Fn(&str) -> bool,
) -> Definition {
    with_constructor_axioms_paired(definition, chosen, |_, _| true)
}

/// [`with_constructor_axioms`] with no F2 sentence for two constructors that are members of one
/// overload family: F3 for every constructor, F2 for every two constructors of one sort unless
/// both are members of one family. A family is a class of the relation the definition's
/// `symbol-overload{}(greater{}(), lesser{}())` axiom attributes state, closed under symmetry
/// and transitivity, read from the attributes' structure. This is the text a frontend writes
/// when it leaves the no-confusion of a family's members to kk:t407-overload-uncovered (kk:t228
/// scopes the constructor sentence to productions without an overload attribute), so a test of
/// t407's separation is not answered first by a written sentence.
pub fn with_constructor_axioms_outside_families(definition: Definition) -> Definition {
    // Each member's family, numbered; merging two relabels the second's members.
    let mut family: std::collections::BTreeMap<String, usize> = Default::default();
    let applied_name = |pattern: &Pattern| match pattern {
        Pattern::Application { symbol, arguments } if arguments.is_empty() => {
            Some(symbol.name.clone())
        }
        _ => None,
    };
    for module in &definition.modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { attributes, .. } = sentence else {
                continue;
            };
            let Some(Pattern::Application { arguments, .. }) =
                attribute(attributes, "symbol-overload")
            else {
                continue;
            };
            let [greater, lesser] = arguments.as_slice() else {
                continue;
            };
            let (Some(greater), Some(lesser)) = (applied_name(greater), applied_name(lesser))
            else {
                continue;
            };
            let next = family.len();
            let kept = *family.entry(greater).or_insert(next);
            let next = family.len();
            let merged = *family.entry(lesser).or_insert(next);
            for id in family.values_mut() {
                if *id == merged {
                    *id = kept;
                }
            }
        }
    }
    with_constructor_axioms_paired(
        definition,
        |_| true,
        |one, other| match (family.get(one), family.get(other)) {
            (Some(one), Some(other)) => one != other,
            _ => true,
        },
    )
}

/// [`with_constructor_axioms_of`] writing F2 only for the two chosen constructors that `paired`
/// accepts.
fn with_constructor_axioms_paired(
    mut definition: Definition,
    chosen: impl Fn(&str) -> bool,
    paired: impl Fn(&str, &str) -> bool,
) -> Definition {
    let variable = |prefix: &str, index: usize, sort: &Sort| {
        Pattern::Variable(Variable {
            kind: VariableKind::Element,
            name: format!("{prefix}{index}"),
            sort: sort.clone(),
        })
    };
    let symbol = |name: &str| Symbol {
        name: name.to_owned(),
        sort_parameters: Vec::new(),
    };
    let application = |name: &str, sorts: &[Sort], prefix: &str| Pattern::Application {
        symbol: symbol(name),
        arguments: sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| variable(prefix, index, sort))
            .collect(),
    };
    let axiom = |pattern: Pattern| Sentence::Axiom {
        parameters: Vec::new(),
        pattern: Box::new(pattern),
        attributes: Attributes(vec![Pattern::Application {
            symbol: symbol("constructor"),
            arguments: Vec::new(),
        }]),
    };
    for module in &mut definition.modules {
        let constructors: Vec<(String, Vec<Sort>, Sort)> = module
            .sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    hooked: false,
                    symbol,
                    argument_sorts,
                    result_sort,
                    attributes,
                } if symbol.sort_parameters.is_empty()
                    && attribute(attributes, "constructor").is_some()
                    && !matches!(symbol.name.as_str(), "kseq" | "dotk")
                    && chosen(&symbol.name) =>
                {
                    Some((
                        symbol.name.clone(),
                        argument_sorts.clone(),
                        result_sort.clone(),
                    ))
                }
                _ => None,
            })
            .collect();
        let mut sentences = Vec::new();
        for (index, (name, arguments, sort)) in constructors.iter().enumerate() {
            for (other, other_arguments, other_sort) in &constructors[index + 1..] {
                if other_sort == sort && paired(name, other) {
                    sentences.push(axiom(Pattern::Not {
                        sort: sort.clone(),
                        argument: Box::new(Pattern::And {
                            sort: sort.clone(),
                            arguments: vec![
                                application(name, arguments, "X"),
                                application(other, other_arguments, "Y"),
                            ],
                        }),
                    }));
                }
            }
            if !arguments.is_empty() {
                sentences.push(axiom(Pattern::Implies {
                    sort: sort.clone(),
                    left: Box::new(Pattern::And {
                        sort: sort.clone(),
                        arguments: vec![
                            application(name, arguments, "X"),
                            application(name, arguments, "Y"),
                        ],
                    }),
                    right: Box::new(Pattern::Application {
                        symbol: symbol(name),
                        arguments: arguments
                            .iter()
                            .enumerate()
                            .map(|(index, argument)| Pattern::And {
                                sort: argument.clone(),
                                arguments: vec![
                                    variable("X", index, argument),
                                    variable("Y", index, argument),
                                ],
                            })
                            .collect(),
                    }),
                }));
            }
        }
        module.sentences.extend(sentences);
    }
    definition
}

/// kk:t397-functional-attribute-alone's reading `functional-axiom`, as a scope records it.
pub const FUNCTIONAL_AXIOM: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading {
        parameter: "functional-attribute-meaning",
        reading: "functional-axiom",
    };

/// kk:t400-ctor-functional's reading `one-value`, as a scope records it: the count of an
/// application of a constructor the reader's test selects whose one-value sentence (form F1) is
/// written, whatever `functional{}()` says (ruling a8 (1), `value_count_reading`).
pub const ONE_VALUE: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading {
        parameter: "constructor-term-value-count",
        reading: "one-value",
    };

/// kk:t818-kore-anywhere-apart's reading `congruence-apart`, as a scope records it: the
/// default of row `kore-anywhere-apart`, under which a free constructor's application is apart
/// from the normal form of a production with neither `function{}()` nor `constructor{}()` that
/// heads equations carrying the axiom attribute `anywhere{}()` (kk:t816-anywhere-production-
/// apart settles the K text's case).
pub const CONGRUENCE_APART: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading {
        parameter: "kore-anywhere-apart",
        reading: "congruence-apart",
    };

/// Whether `result` is a match left open on kk:t818-kore-anywhere-apart's row alone (a free
/// constructor against an anywhere production's normal form, outside a run that takes the row's
/// reading): under `written-only` the two may share an element.
pub fn open_on_anywhere_row(result: &k_rust_backend::matching::MatchResult) -> bool {
    matches!(
        result,
        k_rust_backend::matching::MatchResult::Undecided(
            k_rust_backend::matching::UndecidedReason::ReadingPair(point),
        ) if *point == k_rust_backend::open_point::OpenPoint::KORE_ANYWHERE_APART
    )
}

/// A default-mode reading scope, for a test whose answer rests on the one value or the rigid
/// normal forms of a head declared `functional{}()` alone: outside every run that answer
/// withholds (it must hold in every reading, ticket `krust-load-claims-carry-readings`), and a
/// default run takes `functional-axiom` and records it ([`assert_took_functional_axiom`]).
pub fn default_run() -> k_rust_backend::open_point::ReadingScope {
    k_rust_backend::open_point::ReadingScope::enter(k_rust_backend::open_point::ReadingMode::Default)
}

/// A [`default_run`] that asserts, when the test leaves it, that the run took `functional-axiom`:
/// for a test whose answers rest on a head declared `functional{}()` alone, which a default run
/// keeps by taking the reading and recording it.
pub struct TakesFunctionalAxiom(k_rust_backend::open_point::ReadingScope);

impl Drop for TakesFunctionalAxiom {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            assert_took_functional_axiom(&self.0);
        }
    }
}

/// See [`TakesFunctionalAxiom`].
pub fn default_run_taking_functional_axiom() -> TakesFunctionalAxiom {
    TakesFunctionalAxiom(default_run())
}

/// `scope` recorded `functional-axiom`.
pub fn assert_took_functional_axiom(scope: &k_rust_backend::open_point::ReadingScope) {
    assert!(
        scope.readings().contains(&FUNCTIONAL_AXIOM),
        "{:?}",
        scope.readings()
    );
}

/// The first written sentence of the one axiom of `definition` whose id is `unique_id`, as a
/// diagnostic about that axiom names it.
pub fn first_origin(definition: &BackendDefinition, unique_id: &str) -> Option<RuleOrigin> {
    let mut axioms = definition
        .classified_axioms()
        .iter()
        .filter(|axiom| axiom.attributes().unique_id == unique_id);
    let axiom = axioms.next().expect("the axiom is in the definition");
    assert!(axioms.next().is_none(), "one axiom has the id {unique_id}");
    axiom.attributes().origins.first().cloned()
}

/// A definition over constructors `start`, `a`, `b`, `c`, `ok`, `held`, each with its one-value
/// sentence (form F1), with:
/// - `g(X) = g(g(X))`, a simplification equation under which simplifying any `g` application
///   exhausts every budget;
/// - `check(X) = ok requires g(X) == g(X)` (`check-ok`) and `norm(X) = c requires g(X) == g(X)`
///   (`norm-c`): simplifying the condition exhausts the budget, and the unsimplified condition
///   still holds, so the equation applies and the application reports the exhaustion;
/// - `stall(X) = ok requires g(X) == a` (`stall-ok`): the condition exhausts the budget and its
///   unsimplified form is undecided, so `stall(X)` stays unevaluated;
/// - the rewrite rules `rules`.
pub fn search_definition(rules: &str) -> BackendDefinition {
    let conditional = |symbol: &str, result: &str, right: &str, label: &str| {
        format!(
            r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortS{{}}, R}}(g{{}}(X:SortS{{}}), {right}),
                        \and{{R}}(\in{{SortS{{}}, R}}(X0:SortS{{}}, X:SortS{{}}), \top{{R}}())
                    ),
                    \equals{{SortS{{}}, R}}(
                        {symbol}{{}}(X0:SortS{{}}),
                        \and{{SortS{{}}}}({result}{{}}(), \top{{SortS{{}}}}())
                    )
                ) [label{{}}("{label}")]"#
        )
    };
    let source = format!(
        r#"[]
            module MAIN
                sort SortS{{}} []
                symbol start{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol ok{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol held{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol g{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
                symbol check{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                symbol norm{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                symbol stall{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, g{{}}(X:SortS{{}}))) []
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortS{{}}, R}}(
                        g{{}}(X:SortS{{}}),
                        \and{{SortS{{}}}}(g{{}}(g{{}}(X:SortS{{}})), \top{{SortS{{}}}}())
                    )
                ) [label{{}}("grow"), simplification{{}}()]
                {check}
                {norm}
                {stall}
                {rules}
                {one_values}
            endmodule []"#,
        check = conditional("check", "ok", "g{}(X:SortS{})", "check-ok"),
        norm = conditional("norm", "c", "g{}(X:SortS{})", "norm-c"),
        stall = conditional("stall", "ok", "a{}()", "stall-ok"),
        // Each constructor's one-value sentence (form F1), as a kompiled text writes it.
        one_values = ["start{}()", "a{}()", "b{}()", "c{}()", "ok{}()", "held{}(K0:SortS{})"]
            .map(|application| format!(
                r"axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, {application})) []"
            ))
            .join("\n                "),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

pub fn rule(label: &str, left: &str, right: &str) -> String {
    format!(
        r#"
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}({left}, \top{{SortS{{}}}}()),
                    \and{{SortS{{}}}}({right}, \top{{SortS{{}}}}())
                ) [label{{}}("{label}")]"#
    )
}

/// The two diagnostics an application attempt of `rule_id` reports when simplifying its side
/// conditions exhausts the budget `limit`: the exhaustion over `Predicates`, qualified by
/// `RuleConditionUnsimplified`.
pub fn condition_exhausted(
    definition: &BackendDefinition,
    rule_id: &str,
    limit: usize,
) -> [BackendDiagnostic; 2] {
    [
        BackendDiagnostic::SimplificationBudgetExhausted {
            limit,
            subject: BudgetSubject::Predicates,
        },
        BackendDiagnostic::RuleConditionUnsimplified {
            rule_id: rule_id.to_owned(),
            origin: first_origin(definition, rule_id),
            limit,
        },
    ]
}

/// One ordered query made to [`ScriptedSolver`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScriptedQuery {
    IsSat {
        predicates: Vec<Predicate>,
        substitution: Substitution,
    },
    CheckPredicates {
        known: Vec<Predicate>,
        substitution: Substitution,
        checked: Vec<Predicate>,
    },
}

/// An ordered SMT test double whose answers and complete query transcript are explicit fixtures.
#[derive(Debug)]
pub struct ScriptedSolver {
    pub answers: RefCell<VecDeque<Result<Satisfiability, SmtError>>>,
    pub validity: RefCell<VecDeque<Result<Validity, SmtError>>>,
    pub transcript: RefCell<Vec<ScriptedQuery>>,
    /// Zero-based query index and token to cancel after recording that query.
    pub cancel_at: Option<(usize, CancellationToken)>,
    /// Whether each query polls for a stop after it is recorded, as a solver polls before each
    /// attempt: a cancellation raised by this query or an earlier one is then its answer.
    pub polls: bool,
}

impl ScriptedSolver {
    pub fn new(
        answers: impl IntoIterator<Item = Result<Satisfiability, SmtError>>,
        validity: impl IntoIterator<Item = Result<Validity, SmtError>>,
    ) -> Self {
        Self {
            answers: RefCell::new(answers.into_iter().collect()),
            validity: RefCell::new(validity.into_iter().collect()),
            transcript: RefCell::default(),
            cancel_at: None,
            polls: false,
        }
    }

    pub fn cancelling_at(mut self, query_index: usize, token: CancellationToken) -> Self {
        self.cancel_at = Some((query_index, token));
        self
    }

    /// Poll for a stop after recording each query, so that a cancellation the query raises is
    /// observed by the solver itself rather than by a later poll.
    pub fn polling(mut self) -> Self {
        self.polls = true;
        self
    }

    fn poll(&self) -> Stoppable<()> {
        if self.polls { stop::check() } else { Ok(()) }
    }

    fn record(&self, query: ScriptedQuery) {
        let mut transcript = self.transcript.borrow_mut();
        let query_index = transcript.len();
        transcript.push(query);
        if let Some((cancel_at, token)) = &self.cancel_at
            && query_index == *cancel_at
        {
            token.cancel();
        }
    }
}

impl SmtSolver for ScriptedSolver {
    fn is_sat(
        &self,
        predicates: &[Predicate],
        substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        self.record(ScriptedQuery::IsSat {
            predicates: predicates.to_vec(),
            substitution: substitution.clone(),
        });
        self.poll()?;
        Ok(self.answers.borrow_mut().pop_front().unwrap_or_else(|| {
            panic!(
                "ScriptedSolver exhausted satisfiability answers after transcript {:#?}",
                self.transcript.borrow()
            )
        }))
    }

    fn check_predicates(
        &self,
        known: &[Predicate],
        substitution: &Substitution,
        checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        self.record(ScriptedQuery::CheckPredicates {
            known: known.to_vec(),
            substitution: substitution.clone(),
            checked: checked.to_vec(),
        });
        self.poll()?;
        Ok(self.validity.borrow_mut().pop_front().unwrap_or_else(|| {
            panic!(
                "ScriptedSolver exhausted validity answers after transcript {:#?}",
                self.transcript.borrow()
            )
        }))
    }
}

/// A single-constructor cell sort collected in a hooked set, with rewrite rules that add either
/// a distinct, unresolved cell value or an exact duplicate.
///
/// `SortValue` carries a hook the backend does not know (`BOX.Box`): the tests read its literals
/// of different texts as different values and each as one element, as generic tokens, not
/// strings. Its ordinary function `h` is not declared `injective`; declared so, it would still
/// withdraw no claim of distinct normal forms of the `anywhere` applications of `f` and `g` that
/// sort holds (kk:t493 unique-output; see
/// `spawning_beside_a_total_injective_function_into_the_value_sort_keeps_the_claim`).
pub fn ground_cell_set_definition() -> BackendDefinition {
    let syntax = parse_definition(include_str!("../fixtures/ground-cell-set.kore"))
        .expect("ground cell set fixture should parse");
    BackendDefinition::internalize(&syntax, "GROUND-CELL-SET")
        .expect("ground cell set fixture should internalize")
}

/// A strict-list overload and `isKResult` equation pair used to distinguish concrete lowering
/// from symbolic sort membership.
pub fn ground_overload_definition() -> BackendDefinition {
    let syntax = parse_definition(include_str!("../fixtures/ground-overload.kore"))
        .expect("ground overload fixture should parse");
    BackendDefinition::internalize(&syntax, "GROUND-OVERLOAD")
        .expect("ground overload fixture should internalize")
}

/// A constructor `pair(SortInt, SortInt) : SortState`, the partial hooked `divInt` (`INT.tdiv`,
/// not `total`), the total `neInt`, and the simplification axiom
/// `⌈divInt(I1, I2)⌉ = (neInt(I2, 0) = true)`, with no rewrite rule. Under it
/// `pair(X, divInt(X, 0))` has no instance, while `pair(X, divInt(10, X))` is defined exactly
/// where `X =/=Int 0`.
pub fn ceil_div_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                symbol pair{}(SortInt{}, SortInt{}) : SortState{} [constructor{}()]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
                axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                    \ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})),
                    \and{R}(
                        \equals{SortBool{}, R}(
                            neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")),
                        \top{R}())))
                    [label{}("ceil-div"), simplification{}()]
            endmodule []"#,
    )
    .expect("ceil-div definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("ceil-div definition should internalize")
}

/// Parse a KORE pattern and internalize it as a term of `definition`.
pub fn internal_term(definition: &BackendDefinition, source: &str) -> Term {
    let syntax = parse_pattern(source).expect("term should parse");
    definition
        .admit_unverified(&syntax, &[])
        .internalize_term()
        .expect("term should internalize")
}

/// The simplifier's entry points on their failure layer, for the tests that arm no stop.
///
/// Each entry point returns a layered result: a stop outside, the simplification or its failure
/// inside. A test that arms no stop asserts on the inner layer; a stop there is a test failure,
/// reported with its cause. A test that expects a stop calls `k_rust_backend::simplify` itself.
pub mod unstopped {
    use k_rust_backend::{
        definition::BackendDefinition,
        rewrite::{self, Pattern, RewriteResult},
        rule::Predicate,
        simplify::{self, Simplification, SimplificationError, SimplificationOptions},
        smt::SmtSolver,
        stop::Stoppable,
        term::Term,
    };

    /// A rewrite step's result where no stop is armed: a stop panics with its cause.
    fn unstopped_step(result: Stoppable<RewriteResult>) -> RewriteResult {
        result.unwrap_or_else(|stop| {
            panic!(
                "the rewrite step stopped although no stop was armed: {}",
                stop.into_cause()
            )
        })
    }

    pub fn rewrite_step(
        definition: &BackendDefinition,
        pattern: &Pattern,
        fresh_counter: &mut k_rust_backend::fresh::FreshCounter,
    ) -> RewriteResult {
        unstopped_step(rewrite::rewrite_step(definition, pattern, fresh_counter))
    }

    pub fn rewrite_step_with_solver(
        definition: &BackendDefinition,
        pattern: &Pattern,
        fresh_counter: &mut k_rust_backend::fresh::FreshCounter,
        solver: &dyn SmtSolver,
    ) -> RewriteResult {
        unstopped_step(rewrite::rewrite_step_with_solver(
            definition,
            pattern,
            fresh_counter,
            solver,
        ))
    }

    pub fn rewrite_step_sequential_with_solver(
        definition: &BackendDefinition,
        pattern: &Pattern,
        fresh_counter: &mut k_rust_backend::fresh::FreshCounter,
        solver: &dyn SmtSolver,
    ) -> RewriteResult {
        unstopped_step(rewrite::rewrite_step_sequential_with_solver(
            definition,
            pattern,
            fresh_counter,
            solver,
        ))
    }

    fn unstopped<T>(
        result: Stoppable<Result<T, SimplificationError>>,
    ) -> Result<T, SimplificationError> {
        result.unwrap_or_else(|stop| {
            panic!(
                "the simplification stopped although no stop was armed: {}",
                stop.into_cause()
            )
        })
    }

    pub fn simplify(
        definition: &BackendDefinition,
        term: &Term,
        options: SimplificationOptions,
    ) -> Result<Simplification, SimplificationError> {
        unstopped(simplify::simplify(definition, term, options))
    }

    pub fn simplify_with_solver(
        definition: &BackendDefinition,
        term: &Term,
        known_predicates: &[Predicate],
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Result<Simplification, SimplificationError> {
        unstopped(simplify::simplify_with_solver(
            definition,
            term,
            known_predicates,
            options,
            solver,
        ))
    }

    pub fn simplify_pattern_with_solver(
        definition: &BackendDefinition,
        pattern: &Pattern,
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Result<Pattern, SimplificationError> {
        unstopped(simplify::simplify_pattern_with_solver(
            definition, pattern, options, solver,
        ))
    }

    pub fn simplify_predicates_with_solver(
        definition: &BackendDefinition,
        predicates: &[Predicate],
        known_predicates: &[Predicate],
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Result<Vec<Predicate>, SimplificationError> {
        unstopped(simplify::simplify_predicates_with_solver(
            definition,
            predicates,
            known_predicates,
            options,
            solver,
        ))
    }

    pub fn simplify_predicate_with_solver(
        definition: &BackendDefinition,
        predicate: &Predicate,
        known_predicates: &[Predicate],
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Result<Predicate, SimplificationError> {
        unstopped(simplify::simplify_predicate_with_solver(
            definition,
            predicate,
            known_predicates,
            options,
            solver,
        ))
    }

    pub fn simplify_and_decide_predicate_with_solver(
        definition: &BackendDefinition,
        predicate: &Predicate,
        known_predicates: &[Predicate],
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Result<Predicate, SimplificationError> {
        unstopped(simplify::simplify_and_decide_predicate_with_solver(
            definition,
            predicate,
            known_predicates,
            options,
            solver,
        ))
    }
}
