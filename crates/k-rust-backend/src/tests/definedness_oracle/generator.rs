//! Random definitions and one fixed template per feature class.

use std::collections::BTreeMap;

use super::{
    Rng,
    language::{
        Definition, Kind, OWISE_PRIORITY, Pat, Symbol, app, cons, div, inj, int, int_equals,
        int_var, kitem, list, map_item, pattern_variables, undefined, var,
    },
};

const A_VARIABLES: [&str; 3] = ["VarX", "VarY", "VarZ"];
const INT_VARIABLES: [&str; 2] = ["VarI", "VarJ"];

struct Generator<'r> {
    rng: &'r mut Rng,
    /// Symbols with equations: equation heads and partial functions.
    heads: Vec<Symbol>,
    /// Symbols that occur in right-hand sides only: total functions.
    functions: Vec<Symbol>,
    /// Whether the sort `B < A` (constructors `b0`, `bk`) is declared.
    subsorts: bool,
    /// Whether the total Boolean function `isc` is declared.
    predicate: bool,
    /// Whether left-hand sides hold no application of an equation head below the root and no
    /// two equations of one head overlap at the root: such definitions have no critical pair.
    orthogonal: bool,
}

impl Generator<'_> {
    fn heads_of(&self, sort: &str) -> Vec<Symbol> {
        self.heads
            .iter()
            .filter(|head| head.result == sort)
            .cloned()
            .collect()
    }

    fn application(
        &mut self,
        head: &Symbol,
        depth: usize,
        left: bool,
        scope: &BTreeMap<String, String>,
    ) -> Pat {
        let arguments = head
            .arguments
            .iter()
            .map(|sort| {
                if left {
                    self.left(sort, depth.saturating_sub(1))
                } else {
                    self.right(sort, depth.saturating_sub(1), scope)
                }
            })
            .collect();
        app(&head.name, arguments)
    }

    /// A left-hand side argument of sort `sort`.
    fn left(&mut self, sort: &str, depth: usize) -> Pat {
        let nested = self.heads_of(sort);
        if depth > 0 && !nested.is_empty() && !self.orthogonal && self.rng.percent(15) {
            let head = self.rng.pick(&nested).clone();
            return self.application(&head, depth, true, &BTreeMap::new());
        }
        match sort {
            "Int" => {
                if self.rng.percent(55) {
                    int_var(self.rng.pick::<&str>(&INT_VARIABLES))
                } else {
                    int(i64::try_from(self.rng.below(4)).unwrap())
                }
            }
            _ => {
                if self.rng.percent(35) {
                    return var(self.rng.pick::<&str>(&A_VARIABLES), "A");
                }
                if self.subsorts && self.rng.percent(20) {
                    return if self.rng.percent(50) {
                        inj("B", "A", var("VarB", "B"))
                    } else {
                        inj("B", "A", cons("b0"))
                    };
                }
                if depth > 0 && self.rng.percent(8) {
                    let inner = self.left("A", depth - 1);
                    let alias = self.rng.pick::<&str>(&["VarW", "VarX"]);
                    return Pat::As(
                        Box::new(app("k", vec![inner])),
                        (*alias).to_owned(),
                        "A".into(),
                    );
                }
                self.constructor_term(depth, |generator, sort, depth| generator.left(sort, depth))
            }
        }
    }

    fn constructor_term(
        &mut self,
        depth: usize,
        mut argument: impl FnMut(&mut Self, &str, usize) -> Pat,
    ) -> Pat {
        if depth == 0 || self.rng.percent(30) {
            return cons(self.rng.pick::<&str>(&["c", "d"]));
        }
        match self.rng.below(4) {
            0 => app("n", vec![argument(self, "A", depth - 1)]),
            1 => app("k", vec![argument(self, "A", depth - 1)]),
            2 => app(
                "j",
                vec![
                    argument(self, "A", depth - 1),
                    argument(self, "A", depth - 1),
                ],
            ),
            _ => app("m", vec![argument(self, "Int", depth - 1)]),
        }
    }

    /// A right-hand side term of sort `sort` over the variables `scope`.
    fn right(&mut self, sort: &str, depth: usize, scope: &BTreeMap<String, String>) -> Pat {
        let in_scope = scope
            .iter()
            .filter(|(_, variable_sort)| *variable_sort == sort)
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let heads = self.heads_of(sort);
        if depth > 0 && !heads.is_empty() && self.rng.percent(30) {
            let head = self.rng.pick(&heads).clone();
            return self.application(&head, depth, false, scope);
        }
        let functions = self
            .functions
            .iter()
            .filter(|function| function.result == sort)
            .cloned()
            .collect::<Vec<_>>();
        if depth > 0 && !functions.is_empty() && self.rng.percent(15) {
            let function = self.rng.pick(&functions).clone();
            return self.application(&function, depth, false, scope);
        }
        match sort {
            "S" => {
                let argument = if depth > 0 && self.rng.percent(40) {
                    let dividend = self.right("Int", depth - 1, scope);
                    let divisor = self.divisor(scope);
                    div(dividend, divisor)
                } else {
                    self.right("Int", depth.saturating_sub(1), scope)
                };
                app("mk", vec![argument])
            }
            "Int" => {
                if !in_scope.is_empty() && self.rng.percent(50) {
                    int_var(self.rng.pick(&in_scope).as_str())
                } else if depth > 0 && self.rng.percent(10) {
                    let dividend = self.right("Int", depth - 1, scope);
                    let divisor = self.divisor(scope);
                    div(dividend, divisor)
                } else {
                    int(i64::try_from(self.rng.below(4)).unwrap())
                }
            }
            "B" => {
                if !in_scope.is_empty() && self.rng.percent(50) {
                    var(self.rng.pick(&in_scope).as_str(), "B")
                } else {
                    cons("b0")
                }
            }
            _ => {
                if !in_scope.is_empty() && self.rng.percent(35) {
                    return var(self.rng.pick(&in_scope).as_str(), "A");
                }
                let b_scope = scope
                    .iter()
                    .filter(|(_, sort)| *sort == "B")
                    .map(|(name, _)| name.clone())
                    .collect::<Vec<_>>();
                if !b_scope.is_empty() && self.rng.percent(25) {
                    return inj("B", "A", var(self.rng.pick(&b_scope).as_str(), "B"));
                }
                self.constructor_term(depth, |generator, sort, depth| {
                    generator.right(sort, depth, scope)
                })
            }
        }
    }

    fn divisor(&mut self, scope: &BTreeMap<String, String>) -> Pat {
        let integers = scope
            .iter()
            .filter(|(_, sort)| *sort == "Int")
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        if integers.is_empty() || self.rng.percent(60) {
            int(0)
        } else {
            int_var(self.rng.pick(&integers).as_str())
        }
    }

    /// A `requires` over the left-hand side's variables, if one fits.
    fn requires(&mut self, scope: &BTreeMap<String, String>) -> Option<Pat> {
        let integers = scope
            .iter()
            .filter(|(_, sort)| *sort == "Int")
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let terms = scope
            .iter()
            .filter(|(_, sort)| *sort == "A")
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        if self.predicate && !terms.is_empty() && self.rng.percent(30) {
            let term = var(self.rng.pick(&terms).as_str(), "A");
            let test = app("isc", vec![term]);
            return Some(if self.rng.percent(50) {
                test
            } else {
                app("notBool", vec![test])
            });
        }
        if integers.is_empty() {
            return None;
        }
        let variable = int_var(self.rng.pick(&integers).as_str());
        let value = int(i64::try_from(self.rng.below(4)).unwrap());
        Some(match self.rng.below(7) {
            0 => int_equals(variable, value),
            1 => app("ltInt", vec![variable, value]),
            2 => app("leInt", vec![variable, value]),
            3 => app("gtInt", vec![variable, value]),
            4 => app("geInt", vec![variable, value]),
            5 => app("neInt", vec![variable, value]),
            _ => app("notBool", vec![int_equals(variable, value)]),
        })
    }
}

/// A random definition: the base sort `A` with free constructors, two to four equation heads
/// with random equations, and a random selection of the feature templates.
pub(super) fn random_definition(rng: &mut Rng) -> (Definition, Vec<Pat>) {
    let no_head = rng.percent(12);
    let names = ["f", "g", "h", "q"];
    let count = if no_head { 0 } else { 2 + rng.below(3) };
    let mut heads = Vec::new();
    for name in &names[..count] {
        let result = if rng.percent(45) { "S" } else { "A" };
        let arity = match rng.below(100) {
            0..45 => 1,
            45..90 => 2,
            _ => 3,
        };
        let arguments = (0..arity)
            .map(|_| if rng.percent(70) { "A" } else { "Int" }.to_owned())
            .collect();
        heads.push(Symbol {
            name: (*name).into(),
            arguments,
            result: result.into(),
            kind: Kind::Head {
                value_production: rng.percent(85),
                total: false,
            },
        });
    }
    let mut functions = Vec::new();
    if !no_head && rng.percent(35) {
        heads.push(Symbol {
            name: "e".into(),
            arguments: vec!["A".into()],
            result: "A".into(),
            kind: Kind::Head {
                value_production: false,
                total: true,
            },
        });
    }
    if no_head || rng.percent(30) {
        heads.push(Symbol {
            name: "pf".into(),
            arguments: vec!["A".into()],
            result: "A".into(),
            kind: Kind::Function { total: false },
        });
    }
    if rng.percent(25) {
        functions.push(Symbol {
            name: "sz".into(),
            arguments: vec!["A".into()],
            result: "A".into(),
            kind: Kind::Function { total: true },
        });
    }
    let subsorts = rng.percent(25);
    let predicate = rng.percent(20);
    let mut definition = Definition::new(&["A"])
        .constructor("c", &[], "A")
        .constructor("d", &[], "A")
        .constructor("n", &["A"], "A")
        .constructor("k", &["A"], "A")
        .constructor("j", &["A", "A"], "A")
        .constructor("m", &["Int"], "A");
    if subsorts {
        definition = definition
            .subsort("B", "A")
            .constructor("b0", &[], "B")
            .constructor("bk", &["A"], "B");
        definition.sorts.push("B".into());
    }
    if predicate {
        definition = definition
            .total_function("isc", &["A"], "Bool")
            .equation(app("isc", vec![cons("c")]), boolean(true))
            .full(
                app("isc", vec![var("VarX", "A")]),
                boolean(false),
                None,
                None,
                OWISE_PRIORITY,
            );
    }
    definition.symbols.extend(heads.iter().cloned());
    definition.symbols.extend(functions.iter().cloned());
    let orthogonal = rng.percent(50);
    let mut generator = Generator {
        rng,
        heads,
        functions,
        subsorts,
        predicate,
        orthogonal,
    };
    let equations = 2 + generator.rng.below(4);
    let mut previous: Option<Symbol> = None;
    for _ in 0..equations {
        if generator.heads.is_empty() {
            break;
        }
        let head = match &previous {
            Some(head) if generator.rng.percent(30) => head.clone(),
            _ => generator.rng.pick(&generator.heads).clone(),
        };
        let lhs = generator.application(&head, 3, true, &BTreeMap::new());
        if generator.orthogonal
            && definition
                .equations
                .iter()
                .any(|equation| compatible(&equation.lhs, &lhs))
        {
            continue;
        }
        let mut scope = BTreeMap::new();
        pattern_variables(&lhs, &mut scope);
        let rhs = generator.right(&head.result, 3, &scope);
        let requires = if generator.rng.percent(35) {
            generator.requires(&scope)
        } else {
            None
        };
        let ensures = if generator.rng.percent(10) {
            generator.requires(&scope)
        } else {
            None
        };
        let priority = match generator.rng.below(100) {
            0..8 => 40,
            8..15 => OWISE_PRIORITY,
            _ => super::language::DEFAULT_PRIORITY,
        };
        definition = definition.full(lhs, rhs, requires, ensures, priority);
        previous = Some(head);
    }
    let mut seeds = Vec::new();
    let rng = generator.rng;
    if rng.percent(15) {
        let (with, extra) = lists(definition, rng.percent(50));
        definition = with;
        seeds.extend(extra);
    }
    if rng.percent(15) {
        let (with, extra) = family(definition, rng.percent(50));
        definition = with;
        seeds.extend(extra);
    }
    if rng.percent(8) {
        let (with, extra) = diamond(definition, rng.percent(50));
        definition = with;
        seeds.extend(extra);
    }
    if rng.percent(8) {
        let (with, extra) = non_confluent_family(definition);
        definition = with;
        seeds.extend(extra);
    }
    if rng.percent(15) {
        let (with, extra) = irrelevant_cluster(definition);
        definition = with;
        seeds.extend(extra);
    }
    if !no_head && rng.percent(7) {
        let (with, extra) = erasing(definition);
        definition = with;
        seeds.extend(extra);
    }
    if !no_head && rng.percent(10) {
        let (with, extra) = observation(definition, rng.percent(35));
        definition = with;
        seeds.extend(extra);
    }
    if !no_head && rng.percent(6) {
        let (with, extra) = through_total_function(definition);
        definition = with;
        seeds.extend(extra);
    }
    if !no_head && rng.percent(8) {
        let wrapper = WRAPPERS[rng.below(WRAPPERS.len())];
        let (with, extra) = observation_through(definition, wrapper, rng.percent(25));
        definition = with;
        seeds.extend(extra);
    }
    if !no_head && rng.percent(5) {
        let (with, extra) = stuck_total_branch(definition);
        definition = with;
        seeds.extend(extra);
    }
    (definition, seeds)
}

/// Writes some of the equation heads of `definition` that no `total` declaration covers as
/// hooked symbols ([`Definition::hooked_heads`]), each with probability `percent`, drawing from
/// `rng`. A total head is left unhooked: an application of a total hooked symbol that no
/// evaluator and no equation reduces is refused as an uncomputed value, which is not the
/// equation head's reading.
pub(super) fn hook_some_heads(definition: &mut Definition, rng: &mut Rng, percent: usize) {
    for symbol in &definition.symbols {
        if matches!(symbol.kind, Kind::Head { total: false, .. }) && rng.percent(percent) {
            definition.hooked_heads.push(symbol.name.clone());
        }
    }
}

/// Whether two left-hand sides may have a common instance, read syntactically with every
/// variable a wildcard (an over-approximation of unifiability).
fn compatible(left: &Pat, right: &Pat) -> bool {
    match (left, right) {
        (Pat::As(inner, _, _), other) | (other, Pat::As(inner, _, _)) => compatible(inner, other),
        (Pat::Var(..), _) | (_, Pat::Var(..)) => true,
        (Pat::App(left, left_arguments), Pat::App(right, right_arguments)) => {
            left == right
                && left_arguments
                    .iter()
                    .zip(right_arguments)
                    .all(|(left, right)| compatible(left, right))
        }
        (Pat::Int(left), Pat::Int(right)) => left == right,
        (Pat::Inj(from, to, left), Pat::Inj(other_from, other_to, right)) => {
            from == other_from && to == other_to && compatible(left, right)
        }
        // Lists, and an injection against an application: possibly equal.
        (Pat::List(..), _) | (_, Pat::List(..)) => true,
        (Pat::Inj(..), _) | (_, Pat::Inj(..)) => true,
        (Pat::App(..) | Pat::Int(_), Pat::App(..) | Pat::Int(_)) => false,
    }
}

/// The Bool literal `value`, written as an application the oracle and the KORE text read as
/// the domain value.
pub(super) fn boolean(value: bool) -> Pat {
    // `eqInt(0, 0)` is `true` and `eqInt(0, 1)` is `false` under every reading.
    int_equals(int(0), int(i64::from(!value)))
}

/// A head over lists: `hl([]) = mk(0)`, `hl([X, R..]) = mk(X)`, and either the suffix shape
/// `hl([R.., Y]) = mk(Y)` (an overlap the unifier does not decide) or the longer prefix
/// `hl([X, Y, R..]) = mk(Y)` (an overlap it decides).
pub(super) fn lists(definition: Definition, suffix: bool) -> (Definition, Vec<Pat>) {
    let definition = definition
        .with_lists()
        .head("hl", &["List"], "S")
        .equation(
            app("hl", vec![list(vec![], None, vec![])]),
            app("mk", vec![int(0)]),
        )
        .equation(
            app(
                "hl",
                vec![list(vec![int_var("VarI")], Some("VarR"), vec![])],
            ),
            app("mk", vec![int_var("VarI")]),
        );
    let definition = if suffix {
        definition.equation(
            app(
                "hl",
                vec![list(vec![], Some("VarR"), vec![int_var("VarJ")])],
            ),
            app("mk", vec![int_var("VarJ")]),
        )
    } else {
        definition.equation(
            app(
                "hl",
                vec![list(
                    vec![int_var("VarI"), int_var("VarJ")],
                    Some("VarR"),
                    vec![],
                )],
            ),
            app("mk", vec![int_var("VarI")]),
        )
    };
    let seeds = vec![
        app("hl", vec![list(vec![int(1), int(2)], None, vec![])]),
        app("hl", vec![list(vec![int(3)], None, vec![])]),
    ];
    (definition, seeds)
}

/// An overload family `consE`, `nilE` over `consN`, `nilN` (`N < E`, `Ns < Es`) and a head
/// `len` over it, whose equations overlap modulo the overload axioms; they join when `joining`.
pub(super) fn family(definition: Definition, joining: bool) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .subsort("N", "E")
        .subsort("Ns", "Es")
        .constructor("n0", &[], "N")
        .constructor("n1", &[], "N")
        .constructor("e0", &[], "E")
        .constructor("nilN", &[], "Ns")
        .constructor("consN", &["N", "Ns"], "Ns")
        .symbol(
            "nilE",
            &[],
            "Es",
            Kind::Head {
                value_production: false,
                total: true,
            },
        )
        .symbol(
            "consE",
            &["E", "Es"],
            "Es",
            Kind::Head {
                value_production: false,
                total: true,
            },
        )
        .overload("consE", "consN")
        .overload("nilE", "nilN")
        .head("len", &["Es"], "S")
        .equation(app("len", vec![cons("nilE")]), app("mk", vec![int(0)]))
        .equation(
            app(
                "len",
                vec![app("consE", vec![var("VarE", "E"), var("VarL", "Es")])],
            ),
            app("mk", vec![int(1)]),
        )
        .equation(
            app(
                "len",
                vec![app(
                    "consE",
                    vec![inj("N", "E", cons("n0")), var("VarL", "Es")],
                )],
            ),
            app("mk", vec![int(if joining { 1 } else { 2 })]),
        );
    for sort in ["N", "E", "Ns", "Es"] {
        definition.sorts.push(sort.into());
    }
    let seeds = vec![
        app(
            "len",
            vec![app("consE", vec![inj("N", "E", cons("n0")), cons("nilE")])],
        ),
        app("len", vec![app("consE", vec![cons("e0"), cons("nilE")])]),
    ];
    (definition, seeds)
}

/// Overloading in a diamond: `sq` over `sqI` and `sqD`, both over `sqE` (`Em < I, D < Ss`), with
/// a head `run` whose equations overlap at the common subsort; they join when `joining`.
pub(super) fn diamond(definition: Definition, joining: bool) -> (Definition, Vec<Pat>) {
    let total_head = Kind::Head {
        value_production: false,
        total: true,
    };
    let mut definition = definition
        .subsort("Em", "I")
        .subsort("Em", "D")
        .subsort("I", "Ss")
        .subsort("D", "Ss")
        .constructor("eI", &[], "I")
        .constructor("eD", &[], "D")
        .constructor("eE", &[], "Em")
        .constructor("sqE", &["Em", "Em"], "Em")
        .symbol("sqI", &["I", "I"], "I", total_head)
        .symbol("sqD", &["D", "D"], "D", total_head)
        .symbol("sq", &["Ss", "Ss"], "Ss", total_head)
        .overload("sq", "sqI")
        .overload("sq", "sqD")
        .overload("sqI", "sqE")
        .overload("sqD", "sqE")
        .head("run", &["Ss"], "S")
        .equation(
            app("run", vec![inj("I", "Ss", var("VarI0", "I"))]),
            app("mk", vec![int(1)]),
        )
        .equation(
            app("run", vec![inj("D", "Ss", var("VarD0", "D"))]),
            app("mk", vec![int(if joining { 1 } else { 2 })]),
        );
    for sort in ["Em", "I", "D", "Ss"] {
        definition.sorts.push(sort.into());
    }
    let seeds = vec![
        app("run", vec![inj("Em", "Ss", cons("eE"))]),
        app(
            "run",
            vec![app(
                "sq",
                vec![inj("Em", "Ss", cons("eE")), inj("Em", "Ss", cons("eE"))],
            )],
        ),
    ];
    (definition, seeds)
}

/// An inner position at a greater overload production whose lesser production has an equation:
/// `go` over `lo` (`Lo < Gr`), `lo(1) = lo(2)`, and `use(go(I)) = mk(I)` (`mk(1)` when
/// `joining`). The subject `use(inj(lo(1)))` matches `use`'s left-hand side only modulo the
/// overload axioms, and `lo(1)` rewrites at the position `go(I)`: an inner pair whose second
/// equation has a sort below the position's (review 2 of the check, F3). It gives `mk(1)` and,
/// after `lo(1) = lo(2)`, `mk(2)` unless `joining`.
pub(super) fn injected_inner(definition: Definition, joining: bool) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .subsort("Lo", "Gr")
        .head("lo", &["Int"], "Lo")
        .total_head("go", &["Int"], "Gr")
        .overload("go", "lo")
        .head("use", &["Gr"], "S")
        .equation(app("lo", vec![int(1)]), app("lo", vec![int(2)]))
        .equation(
            app("use", vec![app("go", vec![int_var("VarI")])]),
            app("mk", vec![if joining { int(1) } else { int_var("VarI") }]),
        );
    for sort in ["Lo", "Gr"] {
        definition.sorts.push(sort.into());
    }
    let seeds = vec![
        app("use", vec![app("go", vec![int(1)])]),
        app("use", vec![app("go", vec![int(2)])]),
        app("lo", vec![int(1)]),
    ];
    (definition, seeds)
}

/// A family that is not confluent: `g2 : Tt -> Hh` over `l1 : Aa -> Hh` and `l2 : Bb -> Hh`, with
/// `Cc < Aa, Bb < Tt` and no lesser production below both, so `g2(inj(c0))` lowers to two
/// different normal forms.
pub(super) fn non_confluent_family(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .subsort("Cc", "Aa")
        .subsort("Cc", "Bb")
        .subsort("Aa", "Tt")
        .subsort("Bb", "Tt")
        .constructor("c0", &[], "Cc")
        .constructor("a0", &[], "Aa")
        .constructor("l1", &["Aa"], "Hh")
        .constructor("l2", &["Bb"], "Hh")
        .symbol(
            "g2",
            &["Tt"],
            "Hh",
            Kind::Head {
                value_production: false,
                total: true,
            },
        )
        .overload("g2", "l1")
        .overload("g2", "l2")
        .head("use", &["Hh"], "S")
        .equation(
            app("use", vec![app("g2", vec![var("VarT", "Tt")])]),
            app("mk", vec![int(0)]),
        )
        .equation(
            app("use", vec![app("l1", vec![var("VarA", "Aa")])]),
            app("mk", vec![int(1)]),
        );
    for sort in ["Cc", "Aa", "Bb", "Tt", "Hh"] {
        definition.sorts.push(sort.into());
    }
    let seeds = vec![
        app("use", vec![app("g2", vec![inj("Cc", "Tt", cons("c0"))])]),
        app("use", vec![app("l1", vec![cons("a0")])]),
    ];
    (definition, seeds)
}

/// Functions over a sort `Z` no equation head's applications reach, whose pair does not join:
/// the pair withdraws no claim.
pub(super) fn irrelevant_cluster(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .constructor("z0", &[], "Z")
        .constructor("zs", &["Z"], "Z")
        .function("zf", &["Z"], "Z")
        .equation(app("zf", vec![cons("z0")]), cons("z0"))
        .equation(
            app("zf", vec![var("VarQ", "Z")]),
            app("zs", vec![var("VarQ", "Z")]),
        );
    definition.sorts.push("Z".into());
    let seeds = vec![app("zf", vec![cons("z0")])];
    (definition, seeds)
}

/// The shape of CS C1: `wE(Z) = pE(1)` erases its argument, `gE(5, Y) = wE(Y /Int 0)` and
/// `gE(X, Y) = pE(1)` overlap at `gE(5, Y)`.
pub(super) fn erasing(definition: Definition) -> (Definition, Vec<Pat>) {
    let definition = definition
        .head("wE", &["Int"], "A")
        .head("pE", &["Int"], "A")
        .head("gE", &["Int", "Int"], "A")
        .equation(app("wE", vec![int_var("VarZ")]), app("pE", vec![int(1)]))
        .equation(
            app("gE", vec![int(5), int_var("VarY")]),
            app("wE", vec![div(int_var("VarY"), int(0))]),
        )
        .equation(
            app("gE", vec![int_var("VarX"), int_var("VarY")]),
            app("pE", vec![int(1)]),
        );
    let seeds = vec![
        app("gE", vec![int(5), int(1)]),
        app("pE", vec![int(1)]),
        app("wE", vec![int(2)]),
    ];
    (definition, seeds)
}

/// N1: `gO(X:V) = mk(1)` beside `gO(X:V) = mk(2)` (when `clash`) over a sort `V` whose elements
/// are `v(I)` applications of an equation head: the pair observes `v` through its variable.
pub(super) fn observation(definition: Definition, clash: bool) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .head("v", &["Int"], "V")
        .head("gO", &["V"], "S")
        .equation(app("gO", vec![var("VarV", "V")]), app("mk", vec![int(1)]));
    if clash {
        definition =
            definition.equation(app("gO", vec![var("VarV", "V")]), app("mk", vec![int(2)]));
    }
    definition.sorts.push("V".into());
    let seeds = vec![
        app("gO", vec![app("v", vec![int(1)])]),
        app("v", vec![int(1)]),
    ];
    (definition, seeds)
}

/// N1 observed by a function: `fO(X:V) = mk(1)` beside `fO(X:V) = mk(2)`, `fO` a declared
/// function and `V` built only by the equation head `v`. The pair is rooted outside every class
/// the gate is asked about, so only its variable's sort (T-obs) makes it withdraw `v`'s claims,
/// and only T-obs makes its equations relevant to the load's scope (`CheckScope::Gate`).
pub(super) fn observation_by_function(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .head("v", &["Int"], "V")
        .function("fO", &["V"], "S")
        .equation(app("fO", vec![var("VarV", "V")]), app("mk", vec![int(1)]))
        .equation(app("fO", vec![var("VarV", "V")]), app("mk", vec![int(2)]));
    definition.sorts.push("V".into());
    let seeds = vec![
        app("fO", vec![app("v", vec![int(1)])]),
        app("v", vec![int(1)]),
    ];
    (definition, seeds)
}

/// A sort `W` inhabited only by applications of declared total functions without equations,
/// which are normal forms (the design's 3.13 (k)): `tw : Int -> W` and `tw2 : Y -> W`, with `Y`
/// inhabited by an equation head `hW`. The head `gW` over `W` has two equations whose sides
/// differ on every instance: the pair has instances (`W` is inhabited), and its variable does
/// not observe `hW` through the non-injective `tw2`, because `W` has a value in every model
/// (`tw(0)`), which the model of the closure reads `tw2`'s applications to new values as (the
/// design's "Revision after review 1", R1.3).
pub(super) fn through_total_function(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .total_function("tw", &["Int"], "W")
        .total_function("tw2", &["Y"], "W")
        .head("hW", &["Int"], "Y")
        .head("gW", &["W"], "S")
        .equation(app("gW", vec![var("VarW", "W")]), app("mk", vec![int(1)]))
        .equation(app("gW", vec![var("VarW", "W")]), app("mk", vec![int(2)]));
    definition.sorts.push("W".into());
    definition.sorts.push("Y".into());
    let seeds = vec![
        app("gW", vec![app("tw", vec![int(1)])]),
        app("gW", vec![app("tw2", vec![app("hW", vec![int(1)])])]),
        app("hW", vec![int(1)]),
    ];
    (definition, seeds)
}

/// How the elements of the observed sort are built from the value production's sort in
/// [`observation_through`].
#[derive(Clone, Copy, Debug)]
pub(super) enum Wrapper {
    TotalFunction,
    Functional,
    Constructor,
    Subsort,
}

pub(super) const WRAPPERS: [Wrapper; 4] = [
    Wrapper::TotalFunction,
    Wrapper::Functional,
    Wrapper::Constructor,
    Wrapper::Subsort,
];

/// N1 through a wrapper (review 1 of the check, F1): `gN(X:On) = mk(1)` and `gN(X:On) = mk(2)`,
/// the elements of `On` built from `Vn` by `wrapper`, and `Vn` built only by the value
/// production `vn`. Every model makes `On`, hence `Vn`, empty, so `vn(1)` is undefined. With
/// `inhabited`, `On` also has a constant constructor `on0`: then the definition has no model.
pub(super) fn observation_through(
    definition: Definition,
    wrapper: Wrapper,
    inhabited: bool,
) -> (Definition, Vec<Pat>) {
    let mut definition = definition.head("vn", &["Int"], "Vn").symbol(
        "gN",
        &["On"],
        "S",
        Kind::Head {
            value_production: false,
            total: false,
        },
    );
    let wrapped = |inner: Pat| match wrapper {
        Wrapper::Subsort => inj("Vn", "On", inner),
        Wrapper::TotalFunction | Wrapper::Functional | Wrapper::Constructor => {
            app("uw", vec![inner])
        }
    };
    definition = match wrapper {
        Wrapper::TotalFunction => definition.total_function("uw", &["Vn"], "On"),
        Wrapper::Functional => definition.functional("uw", &["Vn"], "On"),
        Wrapper::Constructor => definition.constructor("uw", &["Vn"], "On"),
        Wrapper::Subsort => definition.subsort("Vn", "On"),
    };
    if inhabited {
        definition = definition.constructor("on0", &[], "On");
    }
    definition = definition
        .equation(app("gN", vec![var("VarO", "On")]), app("mk", vec![int(1)]))
        .equation(app("gN", vec![var("VarO", "On")]), app("mk", vec![int(2)]));
    definition.sorts.push("On".into());
    definition.sorts.push("Vn".into());
    let mut seeds = vec![
        app("gN", vec![wrapped(app("vn", vec![int(1)]))]),
        app("vn", vec![int(1)]),
    ];
    if inhabited {
        seeds.push(app("gN", vec![cons("on0")]));
    }
    (definition, seeds)
}

/// Review 1 of the check, F2: `ft(Y) = ht(gt(Y), Y)` and `ft(Y) = vt(Y)` with
/// `gt(twt(I)) = mk(1 /Int 0)`, `twt` total and without equations. At `Y = twt(1)` the first
/// side is undefined, so every model makes `vt(twt(1))` undefined.
pub(super) fn stuck_total_branch(definition: Definition) -> (Definition, Vec<Pat>) {
    let plain = Kind::Head {
        value_production: false,
        total: false,
    };
    let mut definition = definition
        .total_function("twt", &["Int"], "Wt")
        .symbol("gt", &["Wt"], "S", plain)
        .symbol("ht", &["S", "Wt"], "S", plain)
        .symbol("ft", &["Wt"], "S", plain)
        .head("vt", &["Wt"], "S")
        .equation(
            app("gt", vec![app("twt", vec![int_var("VarI")])]),
            undefined(),
        )
        .equation(
            app("ht", vec![var("VarZ", "S"), var("VarW", "Wt")]),
            app("vt", vec![var("VarW", "Wt")]),
        )
        .equation(
            app("ft", vec![var("VarW", "Wt")]),
            app(
                "ht",
                vec![app("gt", vec![var("VarW", "Wt")]), var("VarW", "Wt")],
            ),
        )
        .equation(
            app("ft", vec![var("VarW", "Wt")]),
            app("vt", vec![var("VarW", "Wt")]),
        );
    definition.sorts.push("Wt".into());
    let seeds = vec![
        app("ft", vec![app("twt", vec![int(1)])]),
        app("vt", vec![app("twt", vec![int(1)])]),
    ];
    (definition, seeds)
}

/// The FZ-DATAEND review's round-4 repro `r4-empty` in the oracle's language: a sort `Em` with
/// no symbol, and the total function `fEm : Em -> A` with `fEm(X:Em) = c` beside
/// `fEm(X:Em) = d` when `clash`, otherwise beside `fEm(X:Em) = idEm(c)` with the total
/// `idEm(X:A) = X`; and the equation head `hEm : Em -> A` with the one equation
/// `hEm(X:Em) = c`. `definition` declares the constructors `c` and `d` of `A`. No term evaluation
/// reaches `Em`, but every model has an element of it, where `fEm`'s equations hold, so
/// the clashing pair equates `c` with `d` in every model; the definition's `D+` gives
/// `fEm(*_Em)` the normal forms `c` and `d`.
pub(super) fn empty_sort(definition: Definition, clash: bool) -> (Definition, Vec<Pat>) {
    let element = || var("VarX", "Em");
    let mut definition = definition
        .total_function("fEm", &["Em"], "A")
        .head("hEm", &["Em"], "A")
        .equation(app("fEm", vec![element()]), cons("c"))
        .equation(app("hEm", vec![element()]), cons("c"));
    definition = if clash {
        definition.equation(app("fEm", vec![element()]), cons("d"))
    } else {
        definition
            .total_function("idEm", &["A"], "A")
            .equation(app("idEm", vec![var("VarY", "A")]), var("VarY", "A"))
            .equation(app("fEm", vec![element()]), app("idEm", vec![cons("c")]))
    };
    definition.sorts.push("Em".into());
    (definition, Vec::new())
}

/// The variants of the WASM witness shape ([`witness_shape`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WitnessShape {
    /// The shape alone: its pair over `Ew` joins through one witness.
    Wasm,
    /// `Ew` inhabited by the constructor `ew`: the pair is a clash at `s(C, inj(ew))`, which no
    /// witness may join (a witness must hold a variable of a sort with no normal form).
    Inhabited,
    /// With `m(C, X:Ew) = ib(C, inj(X))` beside `m(C, X:Ew) = z(C, X)`, `z` partial without
    /// equations, `m` relevant through `C`: the witness would split `m`'s pair, which pass 1
    /// joins (both sides `\bottom`), so pass 1 is kept.
    Kept,
    /// The review's B2 (`P7-EMPTYJOIN-review.md`), on the shape without its context argument:
    /// `m(X:Ew) = ib(inj(X))` beside `m(X:Ew) = z0(X)`, `z0` partial without equations, and `m`
    /// reaching no equation head, so the load's scope never classifies its pair; the full check
    /// keeps pass 1, and both scopes must agree (V9).
    B2,
    /// The review's B1: an unrelated pair `q(I) = ib(c0, bw(I))` beside `q(I) = bw(1)` that does
    /// not join and taints `ib`, the witness's head, whose context can hold the equation head
    /// `hd`: adoption condition 4 keeps pass 1.
    TaintedHead,
}

/// The WASM shape (`#t2aStmt`'s `Defn` and `Instr` equations over the empty `EmptyStmt`,
/// `wasm-text.md:837/838`) in the oracle's language, with `#t2aStmt`'s context argument: `Ew`
/// has no symbol, `Ew < Aw`, `Ew < Bw`, `Aw < Sw`, `Bw < Sw`; the context sort `Ct` holds
/// `c0` and `ctx(Aw)`, so a context can hold the equation head `hd(I) = aw(I)`, which also makes
/// `s`'s equations relevant (N3); `s(C, inj(X:Aw)) = inj(da(C, X))` beside
/// `s(C, inj(Y:Bw)) = inj(ib(C, Y))`; `da(C, aw(I)) = aw(0)` and `da(C, Z) = Z` (`owise`);
/// `ib(C, bw(J)) = bw(0)` and no other equation of `ib`, so `ib(C, inj(X:Ew))` is stuck. Every
/// model has an element `e` of `Ew`, where `s(C, inj(e))` is `inj(e)` by `da`'s `owise` and
/// `inj(ib(C, inj(e)))` by `ib`'s; the check joins the pair through the witness
/// `ib(C, inj(X:Ew)) => inj(X)`, and `D+` with it is a model. `shape` adds a variant's
/// equations.
pub(super) fn witness_shape(shape: WitnessShape) -> Definition {
    // B2's `m` must reach no equation head, so its shape has no context: `ib`'s context would
    // make `m`'s equation, which mentions `ib`, relevant through `ib`'s equations.
    let contextual = shape != WitnessShape::B2;
    let context = || var("VarC", "Ct");
    // `head(C, arguments)`, or `head(arguments)` without the context.
    let call = |head: &str, arguments: Vec<Pat>| {
        let mut all = Vec::new();
        if contextual {
            all.push(context());
        }
        all.extend(arguments);
        app(head, all)
    };
    let arguments = |sort: &'static str| {
        let mut sorts = Vec::new();
        if contextual {
            sorts.push("Ct");
        }
        sorts.push(sort);
        sorts
    };
    let element = || var("VarX", "Ew");
    let mut definition = Definition::new(&["Ew", "Aw", "Bw", "Sw", "Ct"])
        .subsort("Ew", "Aw")
        .subsort("Ew", "Bw")
        .subsort("Aw", "Sw")
        .subsort("Bw", "Sw")
        .constructor("aw", &["Int"], "Aw")
        .constructor("bw", &["Int"], "Bw")
        .constructor("c0", &[], "Ct")
        .constructor("ctx", &["Aw"], "Ct")
        .head("hd", &["Int"], "Aw")
        .function("s", &arguments("Sw"), "Sw")
        .function("da", &arguments("Aw"), "Aw")
        .function("ib", &arguments("Bw"), "Bw")
        .equation(
            app("hd", vec![int_var("VarK")]),
            app("aw", vec![int_var("VarK")]),
        )
        .equation(
            call("s", vec![inj("Aw", "Sw", var("VarY", "Aw"))]),
            inj("Aw", "Sw", call("da", vec![var("VarY", "Aw")])),
        )
        .equation(
            call("s", vec![inj("Bw", "Sw", var("VarY", "Bw"))]),
            inj("Bw", "Sw", call("ib", vec![var("VarY", "Bw")])),
        )
        .equation(
            call("da", vec![app("aw", vec![int_var("VarI")])]),
            app("aw", vec![int(0)]),
        )
        .full(
            call("da", vec![var("VarZ", "Aw")]),
            var("VarZ", "Aw"),
            None,
            None,
            OWISE_PRIORITY,
        )
        .equation(
            call("ib", vec![app("bw", vec![int_var("VarJ")])]),
            app("bw", vec![int(0)]),
        );
    match shape {
        WitnessShape::Wasm => {}
        WitnessShape::Inhabited => definition = definition.constructor("ew", &[], "Ew"),
        WitnessShape::Kept => {
            definition = definition
                .function("m", &["Ct", "Ew"], "Bw")
                .function("z", &["Ct", "Ew"], "Bw")
                .equation(
                    call("m", vec![element()]),
                    call("ib", vec![inj("Ew", "Bw", element())]),
                )
                .equation(call("m", vec![element()]), call("z", vec![element()]));
        }
        WitnessShape::B2 => {
            definition = definition
                .function("m", &["Ew"], "Bw")
                .function("z0", &["Ew"], "Bw")
                .equation(
                    app("m", vec![element()]),
                    app("ib", vec![inj("Ew", "Bw", element())]),
                )
                .equation(app("m", vec![element()]), app("z0", vec![element()]));
        }
        WitnessShape::TaintedHead => {
            definition = definition
                .function("q", &["Int"], "Bw")
                .equation(
                    app("q", vec![int_var("VarI")]),
                    app("ib", vec![cons("c0"), app("bw", vec![int_var("VarI")])]),
                )
                .equation(app("q", vec![int_var("VarI")]), app("bw", vec![int(1)]));
        }
    }
    definition
}

/// Conflicting proposals (review S1), with the equation head `hd(I) = aw(I)` that makes every
/// pair relevant through `Y:Aw` (N3): `Ew` has no symbol, `Ew < Bw`, the constructor
/// `dw : Ew -> Bw`, the partial function `f : Ew -> Bw` without equations, and
/// `k(X:Ew, Y:Aw) = f(X)` beside `k(X, Y) = dw(X)`, which proposes the witness
/// `f(X) => dw(X)`; when `both`, also `g(X:Ew, Y:Aw) = f(X)` beside `g(X, Y) = inj(X)`, which
/// proposes `f(X) => inj(X)`. The two proposals' left-hand sides unify while their right-hand
/// sides differ, so neither is adopted and both pairs stay listed; alone, `k`'s is adopted.
pub(super) fn conflicting_witnesses(both: bool) -> Definition {
    let pair = |definition: Definition, head: &str, left: Pat, right: Pat| {
        let lhs = || app(head, vec![var("VarX", "Ew"), var("VarY", "Aw")]);
        definition
            .function(head, &["Ew", "Aw"], "Bw")
            .equation(lhs(), left)
            .equation(lhs(), right)
    };
    let element = || var("VarX", "Ew");
    let definition = Definition::new(&["Ew", "Aw", "Bw"])
        .subsort("Ew", "Bw")
        .constructor("aw", &["Int"], "Aw")
        .constructor("dw", &["Ew"], "Bw")
        .head("hd", &["Int"], "Aw")
        .function("f", &["Ew"], "Bw")
        .equation(
            app("hd", vec![int_var("VarK")]),
            app("aw", vec![int_var("VarK")]),
        );
    let definition = pair(
        definition,
        "k",
        app("f", vec![element()]),
        app("dw", vec![element()]),
    );
    if both {
        pair(
            definition,
            "g",
            app("f", vec![element()]),
            inj("Ew", "Bw", element()),
        )
    } else {
        definition
    }
}

/// The witness templates (FZ-EMPTYJOIN-ORACLE; design 4.3): the WASM shape and its variants
/// ([`witness_shape`]) and the conflicting proposals with and without the conflict
/// ([`conflicting_witnesses`]), each named.
pub(super) fn witness_templates() -> Vec<(String, Definition)> {
    let mut templates = [
        WitnessShape::Wasm,
        WitnessShape::Inhabited,
        WitnessShape::Kept,
        WitnessShape::B2,
        WitnessShape::TaintedHead,
    ]
    .into_iter()
    .map(|shape| (witness_template_name(shape), witness_shape(shape)))
    .collect::<Vec<_>>();
    for both in [false, true] {
        templates.push((
            format!("template witness conflict (both {both})"),
            conflicting_witnesses(both),
        ));
    }
    templates
}

/// The name of the template of `shape` among [`templates`].
pub(super) fn witness_template_name(shape: WitnessShape) -> String {
    format!("template witness {shape:?}")
}

/// The shapes of [`constructor_split`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Split {
    /// `gTc(X, I) = c requires I <Int 0` beside `gTc(X, I) = m(I +Int szTc(X)) requires
    /// szTc(X) <=Int I`: WASM's `sparse-bytes.k:121/133`. Every value of `szTc` is positive, so
    /// both conditions hold nowhere, but only after a split on `szTc(X)`: each branch's
    /// conditions are refuted under its unifier (F1), and the constructors cover `Tc` (F2).
    Refuted,
    /// The same with `I <Int 5` and `0 <Int I`: both hold at `I = 1`, where the reducts are `c`
    /// and `m(1 +Int szTc(X))`. No branch is refuted.
    Open,
    /// `hTc(X) = c` beside `hTc(X) = pTc(X)`, with `pTc(tc1) = c` and `pTc(tc2) = c`: the split
    /// on `pTc(X)` joins at each constructor of `Tc`, which they cover (F2).
    Covered,
    /// The same with a third constructor `tc3`, at which `pTc` is stuck, so `\bottom`.
    Uncovered,
    /// The same with an empty subsort `Ec < Tc`: every model has an element of `Ec`, so `Tc`
    /// has one that no constructor of `Tc` builds (in `D+`, `inj(junkEc)`), at which `pTc` is
    /// stuck.
    EmptySubsort,
    /// The same with an equation head `hdTc : Int -> Tc` (`hdTc(0) = tc1`), whose application
    /// `hdTc(1)` is a normal form of `Tc` that is no constructor application.
    HeadProducer,
    /// The same with a total function `tfTc : Int -> Tc` without equations, whose stuck
    /// application `tfTc(1)` is a normal form of `Tc` that is no constructor application.
    TotalProducer,
    /// `Covered` with `tc1 : Int -> Tc` and `pTc(tc1(N)) = c`: the branch binds `X` to `tc1`
    /// applied to a fresh variable of `Int`, which covers every `tc1(n)`.
    CoveredUnary,
    /// The same with `pTc(tc1(0)) = c` only: the branch binds `X` to `tc1(0)`, which leaves
    /// `tc1(1)` to the complement, where `pTc` is stuck.
    Specific,
    /// `Covered` with `tc1, tc2 : Ec -> Tc` over an empty `Ec` (`pTc(tc1(E)) = c`, the same at
    /// `tc2`): `Tc` is not surely inhabited, so `D+` gives it a constant `junkTc` that no
    /// constructor builds, at which `pTc` is stuck.
    Uninhabited,
}

impl Split {
    pub(super) const ALL: [Self; 10] = [
        Self::Refuted,
        Self::Open,
        Self::Covered,
        Self::Uncovered,
        Self::EmptySubsort,
        Self::HeadProducer,
        Self::TotalProducer,
        Self::CoveredUnary,
        Self::Specific,
        Self::Uninhabited,
    ];

    /// Whether the pair joins in `M+`, so the full check reports nothing.
    pub(super) fn joins(self) -> bool {
        matches!(self, Self::Refuted | Self::Covered | Self::CoveredUnary)
    }
}

/// A pair that joins only by a case split on a residual whose argument is a variable of the sort
/// `Tc ::= tc1 | tc2`, the class of the join's rules F1 and F2 (`confluence/join.rs`), in one of
/// the shapes of [`Split`]: three that join and seven that must not.
pub(super) fn constructor_split(split: Split) -> Definition {
    let x = || var("VarX", "Tc");
    let (tc1, tc2): (&[&str], &[&str]) = match split {
        Split::CoveredUnary | Split::Specific => (&["Int"], &[]),
        Split::Uninhabited => (&["Ec"], &["Ec"]),
        _ => (&[], &[]),
    };
    let mut definition = Definition::new(&["A", "Tc"])
        .constructor("c", &[], "A")
        .constructor("d", &[], "A")
        .constructor("m", &["Int"], "A")
        .constructor("tc1", tc1, "Tc")
        .constructor("tc2", tc2, "Tc");
    match split {
        Split::Refuted | Split::Open => {
            let size = || app("szTc", vec![x()]);
            let lhs = || app("gTc", vec![x(), int_var("VarI")]);
            let (first, second) = if split == Split::Refuted {
                (
                    app("ltInt", vec![int_var("VarI"), int(0)]),
                    app("leInt", vec![size(), int_var("VarI")]),
                )
            } else {
                (
                    app("ltInt", vec![int_var("VarI"), int(5)]),
                    app("ltInt", vec![int(0), int_var("VarI")]),
                )
            };
            definition
                .total_function("szTc", &["Tc"], "Int")
                .head("gTc", &["Tc", "Int"], "A")
                .equation(app("szTc", vec![cons("tc1")]), int(1))
                .equation(app("szTc", vec![cons("tc2")]), int(2))
                .conditional(lhs(), cons("c"), Some(first))
                .conditional(
                    lhs(),
                    app("m", vec![app("addInt", vec![int_var("VarI"), size()])]),
                    Some(second),
                )
        }
        Split::Covered
        | Split::Uncovered
        | Split::EmptySubsort
        | Split::HeadProducer
        | Split::TotalProducer
        | Split::CoveredUnary
        | Split::Specific
        | Split::Uninhabited => {
            let (first, second) = match split {
                Split::CoveredUnary => (app("tc1", vec![int_var("VarN")]), cons("tc2")),
                Split::Specific => (app("tc1", vec![int(0)]), cons("tc2")),
                Split::Uninhabited => (
                    app("tc1", vec![var("VarE", "Ec")]),
                    app("tc2", vec![var("VarE", "Ec")]),
                ),
                _ => (cons("tc1"), cons("tc2")),
            };
            definition = definition
                .function("pTc", &["Tc"], "A")
                .head("hTc", &["Tc"], "A")
                .equation(app("pTc", vec![first]), cons("c"))
                .equation(app("pTc", vec![second]), cons("c"))
                .equation(app("hTc", vec![x()]), cons("c"))
                .equation(app("hTc", vec![x()]), app("pTc", vec![x()]));
            match split {
                Split::Uncovered => definition = definition.constructor("tc3", &[], "Tc"),
                Split::EmptySubsort => {
                    definition = definition.subsort("Ec", "Tc");
                    definition.sorts.push("Ec".into());
                }
                Split::HeadProducer => {
                    definition = definition
                        .head("hdTc", &["Int"], "Tc")
                        .equation(app("hdTc", vec![int(0)]), cons("tc1"));
                }
                Split::TotalProducer => {
                    definition = definition.total_function("tfTc", &["Int"], "Tc");
                }
                Split::Uninhabited => definition.sorts.push("Ec".into()),
                Split::Covered
                | Split::CoveredUnary
                | Split::Specific
                | Split::Refuted
                | Split::Open => {}
            }
            definition
        }
    }
}

/// One fixed definition per feature class, so that every class is present in every run.
#[allow(clippy::too_many_lines, reason = "one template per feature class")]
pub(super) fn templates() -> Vec<(String, Definition, Vec<Pat>)> {
    let base = || {
        Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("d", &[], "A")
            .constructor("k", &["A"], "A")
            .constructor("m", &["Int"], "A")
            .head("f", &["A"], "A")
    };
    let mut templates = Vec::new();
    // A conditional pair refuted by its conditions, and one that is not.
    for refuted in [true, false] {
        let definition = base()
            .conditional(
                app("f", vec![app("m", vec![int_var("VarI")])]),
                cons("c"),
                Some(int_equals(int_var("VarI"), int(0))),
            )
            .conditional(
                app("f", vec![app("m", vec![int_var("VarI")])]),
                cons("d"),
                Some(if refuted {
                    app("notBool", vec![int_equals(int_var("VarI"), int(0))])
                } else {
                    app("ltInt", vec![int_var("VarI"), int(1)])
                }),
            );
        templates.push((
            format!("template conditional (refuted {refuted})"),
            definition,
            vec![
                app("f", vec![app("m", vec![int(0)])]),
                app("f", vec![app("m", vec![int(2)])]),
            ],
        ));
    }
    // Different `ensures` (R9).
    templates.push((
        "template ensures".into(),
        base()
            .full(
                app("f", vec![app("k", vec![cons("c")])]),
                cons("c"),
                None,
                Some(int_equals(int(1), int(1))),
                super::language::DEFAULT_PRIORITY,
            )
            .full(
                app("f", vec![app("k", vec![cons("c")])]),
                cons("c"),
                None,
                Some(int_equals(int(1), int(2))),
                super::language::DEFAULT_PRIORITY,
            ),
        vec![app("f", vec![app("k", vec![cons("c")])])],
    ));
    for suffix in [false, true] {
        let (definition, seeds) = lists(base(), suffix);
        templates.push((
            format!("template lists (suffix {suffix})"),
            definition,
            seeds,
        ));
    }
    // Priorities: CS M1 and CV M3.
    templates.push((
        "template priority (CS M1)".into(),
        Definition::new(&["A"])
            .constructor("a", &[], "A")
            .constructor("cc", &[], "A")
            .constructor("dd", &[], "A")
            .head("b", &[], "A")
            .head("f", &["A"], "A")
            .equation(cons("b"), cons("a"))
            .full(app("f", vec![cons("a")]), cons("cc"), None, None, 40)
            .full(app("f", vec![var("VarX", "A")]), cons("dd"), None, None, 50),
        vec![app("f", vec![cons("b")])],
    ));
    templates.push((
        "template owise (CV M3)".into(),
        Definition::new(&["A"])
            .constructor("a", &[], "A")
            .constructor("cc", &[], "A")
            .constructor("dd", &[], "A")
            .head("g", &[], "A")
            .head("f", &["A"], "A")
            .equation(cons("g"), cons("a"))
            .full(app("f", vec![cons("a")]), cons("cc"), None, None, 10)
            .full(
                app("f", vec![var("VarX", "A")]),
                cons("dd"),
                None,
                None,
                OWISE_PRIORITY,
            ),
        vec![app("f", vec![cons("g")])],
    ));
    for joining in [true, false] {
        let (definition, seeds) = family(base(), joining);
        templates.push((
            format!("template family (joining {joining})"),
            definition,
            seeds,
        ));
        let (definition, seeds) = diamond(base(), joining);
        templates.push((
            format!("template diamond (joining {joining})"),
            definition,
            seeds,
        ));
    }
    for joining in [true, false] {
        let (definition, seeds) = injected_inner(base(), joining);
        templates.push((
            format!("template injected inner (joining {joining})"),
            definition,
            seeds,
        ));
    }
    let (definition, seeds) = non_confluent_family(base());
    templates.push(("template non-confluent family".into(), definition, seeds));
    // A T1 chain: `h(3) = h(1)` below `w`.
    templates.push((
        "template chain".into(),
        Definition::new(&["H"])
            .head("h", &["Int"], "H")
            .head("w", &["H"], "S")
            .equation(app("h", vec![int(3)]), app("h", vec![int(1)]))
            .equation(app("w", vec![app("h", vec![int(3)])]), undefined())
            .head("free", &["Int"], "S"),
        vec![
            app("w", vec![app("h", vec![int(1)])]),
            app("free", vec![int(1)]),
        ],
    ));
    for clash in [true, false] {
        let (definition, seeds) = observation(base(), clash);
        templates.push((
            format!("template observation (clash {clash})"),
            definition,
            seeds,
        ));
    }
    let (definition, seeds) = observation_by_function(base());
    templates.push((
        "template observation by a function".into(),
        definition,
        seeds,
    ));
    let (definition, seeds) = erasing(base());
    templates.push(("template erasing".into(), definition, seeds));
    // T1: the pair of `h` alone does not mention `w`, whose equation observes `h` in its
    // left-hand side; its inner pairs with the `h` equations join.
    templates.push((
        "template T1 chain".into(),
        Definition::new(&["H"])
            .constructor("c1", &[], "H")
            .constructor("c2", &[], "H")
            .head("h", &["Int"], "H")
            .head("w", &["H"], "S")
            .equation(app("h", vec![int(3)]), cons("c1"))
            .equation(app("h", vec![int(3)]), cons("c2"))
            .equation(
                app("w", vec![app("h", vec![int_var("VarI")])]),
                app("mk", vec![int(1)]),
            )
            .equation(app("w", vec![cons("c1")]), app("mk", vec![int(1)]))
            .equation(app("w", vec![cons("c2")]), app("mk", vec![int(1)])),
        vec![
            app("w", vec![app("h", vec![int(3)])]),
            app("w", vec![app("h", vec![int(1)])]),
        ],
    ));
    // A higher group the join cannot refute: `f(m(I)) = c requires I ==Int 1` above
    // `f(X) = d`, and the pair of `g` whose sides are `f(m(I))` and `d`.
    templates.push((
        "template priority guard".into(),
        base()
            .head("g", &["A"], "A")
            .full(
                app("f", vec![app("m", vec![int_var("VarI")])]),
                cons("c"),
                Some(int_equals(int_var("VarI"), int(1))),
                None,
                40,
            )
            .full(app("f", vec![var("VarX", "A")]), cons("d"), None, None, 50)
            .equation(
                app("g", vec![app("m", vec![int_var("VarI")])]),
                app("f", vec![app("m", vec![int_var("VarI")])]),
            )
            .equation(app("g", vec![app("m", vec![int_var("VarI")])]), cons("d")),
        vec![
            app("g", vec![app("m", vec![int(1)])]),
            app("g", vec![app("m", vec![int(2)])]),
        ],
    ));
    // A `symbolic` equation is no step on ground terms: the root pair of `g` joins only through
    // it, so it does not join.
    templates.push((
        "template symbolic".into(),
        base()
            .constructor("e", &[], "A")
            .head("h", &["A"], "A")
            .head("g", &["A"], "A")
            .equation(app("h", vec![var("VarX", "A")]), cons("e"))
            .symbolic()
            .equation(app("g", vec![cons("c")]), app("h", vec![cons("c")]))
            .equation(app("g", vec![var("VarX", "A")]), cons("e")),
        vec![app("g", vec![cons("c")]), app("h", vec![cons("c")])],
    ));
    let (definition, seeds) = irrelevant_cluster(base());
    templates.push(("template irrelevant cluster".into(), definition, seeds));
    let (definition, seeds) = through_total_function(base());
    templates.push(("template total-function sort".into(), definition, seeds));
    for wrapper in WRAPPERS {
        for inhabited in [false, true] {
            let (definition, seeds) = observation_through(base(), wrapper, inhabited);
            templates.push((
                format!("template observation through {wrapper:?} (inhabited {inhabited})"),
                definition,
                seeds,
            ));
        }
    }
    let (definition, seeds) = stuck_total_branch(base());
    templates.push(("template stuck total branch".into(), definition, seeds));
    for clash in [true, false] {
        let (definition, seeds) = empty_sort(base(), clash);
        templates.push((
            format!("template empty sort (clash {clash})"),
            definition,
            seeds,
        ));
    }
    for (name, definition) in witness_templates() {
        templates.push((name, definition, Vec::new()));
    }
    for split in Split::ALL {
        templates.push((
            format!("template constructor split ({split:?})"),
            constructor_split(split),
            Vec::new(),
        ));
    }
    // No equation head: functions and lists only.
    templates.push((
        "template no head".into(),
        Definition::new(&["A"])
            .with_lists()
            .constructor("c", &[], "A")
            .constructor("k", &["A"], "A")
            .function("pf", &["A"], "A")
            .equation(app("pf", vec![cons("c")]), app("k", vec![cons("c")]))
            .function("first", &["List"], "Int")
            .equation(
                app(
                    "first",
                    vec![list(vec![int_var("VarI")], Some("VarR"), vec![])],
                ),
                int_var("VarI"),
            ),
        vec![
            app("pf", vec![app("k", vec![cons("c")])]),
            app("first", vec![list(vec![int(1), int(2)], None, vec![])]),
            app("k", vec![cons("c")]),
        ],
    ));
    templates
}

/// The claim-dependent refutation probe: `f(X) = c1 requires isH1(h(2))` beside `f(X) = c2`,
/// where the total `isH1` is `true` on `h(1)` and `false` otherwise (`owise`). Refuting the pair
/// needs `h(2)` to be a value other than `h(1)`. Here `h` is a value production, a plain
/// `anywhere{}()` head, whose `anywhere{}()` adds no sentence
/// (kk:t490-anywhere-symbol-attribute): `h(1)` and `h(2)` are not known apart, so no check
/// refutes the pair, with claims or without. [`claim_dependent_at_a_rigid_head`] is the contrast.
pub(super) fn claim_dependent() -> Definition {
    claim_dependent_with(false)
}

/// [`claim_dependent`] with `h` a rigid head ([`Definition::rigid_head`]): refuting the pair
/// needs `h(2)` to be a value other than `h(1)`, a claim about `h`, which the pair itself
/// withdraws (T-sym, through the `requires`). Not part of any corpus.
pub(super) fn claim_dependent_at_a_rigid_head() -> Definition {
    claim_dependent_with(true)
}

fn claim_dependent_with(rigid: bool) -> Definition {
    let definition = Definition::new(&["A", "B"])
        .constructor("c1", &[], "B")
        .constructor("c2", &[], "B");
    let definition = if rigid {
        definition.rigid_head("h", &["Int"], "A")
    } else {
        definition.head("h", &["Int"], "A")
    };
    definition
        .total_function("isH1", &["A"], "Bool")
        .equation(app("isH1", vec![app("h", vec![int(1)])]), boolean(true))
        .full(
            app("isH1", vec![var("VarY", "A")]),
            boolean(false),
            None,
            None,
            OWISE_PRIORITY,
        )
        .function("f", &["A"], "B")
        .conditional(
            app("f", vec![var("VarX", "A")]),
            cons("c1"),
            Some(app("isH1", vec![app("h", vec![int(2)])])),
        )
        .equation(app("f", vec![var("VarX", "A")]), cons("c2"))
}

/// A refutation with a claim that another pair withdraws: `f(X) = hv(1) requires isG3(g(2))`
/// beside `f(X) = hv(2)`, where the total `isG3` is `true` on `g(3)` and `false` otherwise
/// (`owise`), and `g(1) = g(3)` beside `g(1) = g(2)`. Refuting `f`'s pair needs `g(2)` to be a
/// value other than `g(3)`, a claim about `g` that `g`'s own pair withdraws: every model has
/// `g(2) = g(1) = g(3)`, so `isG3(g(2))` holds, `f(X)` is both `hv(1)` and `hv(2)`, and
/// `hv(1) = hv(2)`. So `hv` must keep no claim. Here `g` and `hv` are value productions, plain
/// `anywhere{}()` heads (kk:t490-anywhere-symbol-attribute): `g(2)` is not known apart from
/// `g(3)`, so no check refutes `f`'s pair, with claims or without.
/// [`withdrawn_claim_refutation_at_rigid_heads`] is the contrast.
///
/// The claim is about two applications of `g` itself, not `g(2)` against a constructor: a
/// constructor against an `anywhere{}()` application at which no equation applies is apart by
/// no sentence and no claim (ruling a8, KK-KRUST-L3-UNSTATED-APARTNESS), so the matcher withholds
/// it with claims or without, and a mutation of the claim switches would go unseen there.
pub(super) fn withdrawn_claim_refutation() -> Definition {
    withdrawn_claim_refutation_with(false)
}

/// [`withdrawn_claim_refutation`] with `g` and `hv` rigid heads ([`Definition::rigid_head`]):
/// `g(2)` is a value other than `g(3)` unless `g`'s own pair withdraws the claim. Not part of any
/// corpus.
pub(super) fn withdrawn_claim_refutation_at_rigid_heads() -> Definition {
    withdrawn_claim_refutation_with(true)
}

fn withdrawn_claim_refutation_with(rigid: bool) -> Definition {
    let definition = Definition::new(&["A", "B"])
        .constructor("d", &[], "A")
        .constructor("cb", &[], "B");
    let definition = if rigid {
        definition
            .rigid_head("g", &["Int"], "A")
            .rigid_head("hv", &["Int"], "S")
    } else {
        definition
            .head("g", &["Int"], "A")
            .head("hv", &["Int"], "S")
    };
    definition
        .total_function("isG3", &["A"], "Bool")
        .equation(app("isG3", vec![app("g", vec![int(3)])]), boolean(true))
        .full(
            app("isG3", vec![var("VarY", "A")]),
            boolean(false),
            None,
            None,
            OWISE_PRIORITY,
        )
        .equation(app("g", vec![int(1)]), app("g", vec![int(3)]))
        .equation(app("g", vec![int(1)]), app("g", vec![int(2)]))
        .function("f", &["B"], "S")
        .conditional(
            app("f", vec![var("VarX", "B")]),
            app("hv", vec![int(1)]),
            Some(app("isG3", vec![app("g", vec![int(2)])])),
        )
        .equation(app("f", vec![var("VarX", "B")]), app("hv", vec![int(2)]))
}

/// Two maximal common subsorts: `C1, C2 < Al, Bl < Tl`, so that `inj{Al,Tl}(Z)` and
/// `inj{Bl,Tl}(Y)` unify in two ways, one per common subsort. `gl(inj{Bl,Tl}(Y)) = kl requires
/// pl(Y)`, with `pl` true on the subsorts in `true_on`; `fl(kl) = hi`, `fl(X) = lo [owise]`; and
/// `ql(Z) = fl(gl(inj{Al,Tl}(Z)))` beside `ql(Z) = lo`. The root pair of `ql` joins on a unifier
/// whose `requires` is refuted and not on one where it holds, so it joins exactly when `pl` is
/// false on both.
pub(super) fn two_unifiers(definition: Definition, true_on: [bool; 2]) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .subsort("C1", "Al")
        .subsort("C1", "Bl")
        .subsort("C2", "Al")
        .subsort("C2", "Bl")
        .subsort("Al", "Tl")
        .subsort("Bl", "Tl")
        .constructor("c1", &[], "C1")
        .constructor("c2", &[], "C2")
        .constructor("kl", &[], "Kl")
        .constructor("hi", &[], "Rl")
        .constructor("lo", &[], "Rl")
        .total_function("pl", &["Bl"], "Bool")
        .head("gl", &["Tl"], "Kl")
        .total_function("fl", &["Kl"], "Rl")
        .head("ql", &["Al"], "Rl");
    for (sort, value) in ["C1", "C2"].into_iter().zip(true_on) {
        definition = definition.equation(
            app("pl", vec![inj(sort, "Bl", var("VarZ", sort))]),
            boolean(value),
        );
    }
    definition = definition
        .conditional(
            app("gl", vec![inj("Bl", "Tl", var("VarY", "Bl"))]),
            cons("kl"),
            Some(app("pl", vec![var("VarY", "Bl")])),
        )
        .equation(app("fl", vec![cons("kl")]), cons("hi"))
        .full(
            app("fl", vec![var("VarX", "Kl")]),
            cons("lo"),
            None,
            None,
            OWISE_PRIORITY,
        )
        .equation(
            app("ql", vec![var("VarZ", "Al")]),
            app(
                "fl",
                vec![app("gl", vec![inj("Al", "Tl", var("VarZ", "Al"))])],
            ),
        )
        .equation(app("ql", vec![var("VarZ", "Al")]), cons("lo"));
    for sort in ["C1", "C2", "Al", "Bl", "Tl", "Kl", "Rl"] {
        definition.sorts.push(sort.into());
    }
    let seeds = vec![
        app("ql", vec![inj("C1", "Al", cons("c1"))]),
        app("ql", vec![inj("C2", "Al", cons("c2"))]),
    ];
    (definition, seeds)
}

/// The patterns of [`Definition::with_collections`]: the map with the entry `key |-> value`
/// beside the rest `VarM`, and the set with the element `element` beside the rest `VarS`.
fn map_entry(key: Pat, value: Pat) -> Pat {
    app("mapConcat", vec![map_item(key, value), var("VarM", "Map")])
}

fn set_element(element: Pat) -> Pat {
    app(
        "setConcat",
        vec![app("setItem", vec![element]), var("VarS", "Set")],
    )
}

/// Maps and sets, with self pairs: `pick(K |-> V M) = mk(K)` and `pickS(SetItem(X) S) = wrap(X)`
/// match a collection with two entries in two ways and give different results (when `clash`;
/// otherwise they read only what every matching binds alike, `mk(1)` and `wrap(mv0)`), and
/// `get(1 |-> V M) = wrap(V)` matches in one way. `szM(M) = mk(1) requires size(M) ==Int 1`
/// beside `szM(M) = mk(2)` is a pair over a map variable, whose values hold `Mv`.
pub(super) fn collections(definition: Definition, clash: bool) -> (Definition, Vec<Pat>) {
    let definition = definition
        .with_collections()
        .head("pick", &["Map"], "S")
        .head("pickS", &["Set"], "S")
        .head("get", &["Map"], "S")
        .head("szM", &["Map"], "S")
        .equation(
            app("pick", vec![map_entry(int_var("VarK"), var("VarV", "Mv"))]),
            app("mk", vec![if clash { int_var("VarK") } else { int(1) }]),
        )
        .equation(
            app("pickS", vec![set_element(var("VarX", "Mv"))]),
            app(
                "wrap",
                vec![if clash {
                    var("VarX", "Mv")
                } else {
                    cons("mv0")
                }],
            ),
        )
        .equation(
            app("get", vec![map_entry(int(1), var("VarV", "Mv"))]),
            app("wrap", vec![var("VarV", "Mv")]),
        )
        .conditional(
            app("szM", vec![var("VarM", "Map")]),
            app("mk", vec![int(1)]),
            Some(int_equals(app("mapSize", vec![var("VarM", "Map")]), int(1))),
        )
        .equation(
            app("szM", vec![var("VarM", "Map")]),
            app("mk", vec![int(2)]),
        );
    (definition, Vec::new())
}

/// Equations rooted at hooked symbols that agree with their hooks: `addInt(I, 0) = I`, and
/// `mapSize(.Map) = 0`; and the list unit law `L ++ .List = L`, whose left-hand side the
/// collection laws normalize to the bare variable `L` (a precondition row the check reports).
pub(super) fn hooked_equations(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition.with_lists().with_collections();
    // The list hooks as symbols, so that an equation can be rooted at one; the oracle's own
    // definitions with lists leave them out, since its engine reads `List` patterns instead.
    for (name, arguments, result) in [
        ("listUnit", &[][..], "List"),
        ("listItem", &["Int"][..], "List"),
        ("listConcat", &["List", "List"][..], "List"),
    ] {
        if !definition.symbols.iter().any(|symbol| symbol.name == name) {
            definition.symbols.push(Symbol {
                name: name.into(),
                arguments: arguments.iter().map(|sort| (*sort).into()).collect(),
                result: result.into(),
                kind: Kind::Hook,
            });
        }
    }
    let definition = definition
        .equation(
            app("addInt", vec![int_var("VarI"), int(0)]),
            int_var("VarI"),
        )
        .equation(app("mapSize", vec![cons("mapUnit")]), int(0))
        .equation(
            app("listConcat", vec![var("VarL", "List"), cons("listUnit")]),
            var("VarL", "List"),
        );
    (definition, Vec::new())
}

/// An equation indexed at a bare variable whose sort holds an equation head:
/// `S setConcat .Set = S setConcat SetItem(mv(2)) setConcat SetItem(mv(3))
/// requires size(S) ==Int 1` over the set of `Mv` elements ([`Definition::with_collections`]),
/// whose left-hand side the collection laws normalize to the bare variable `S`. A set of one
/// element equals itself with `mv(2)` and `mv(3)` added, so in every model both are that
/// element: every `Mv` value is one element, `mv(1)`, `mv(2)` and `mv(3)` among them, and `mv`
/// keeps no claim. The definition has a model, `Mv` with the one element `mv0` (every `mv(I)` is
/// `mv0`; `mv` is no constructor), whose sets are `{mv0}` and the empty set.
///
/// The `requires` reads the elements' values, so the evaluator never decides it of the
/// right-hand side's value: where `mv` is claimed, `mv(2)` and `mv(3)` are two values and the
/// set holds two elements or more; where it is not, its size is left undecided. The equation
/// thus never applies again to its own right-hand side's value; one that did would test whether
/// evaluation ends (P0), which is not this template's subject. A `requires` on what a value
/// holds regardless of its elements' values (a map's keys, say) would not do: it holds of the
/// right-hand side's value in every model, so the evaluator decides it there too. Nor would one
/// added element: from `S := {mv(2)}` the value is `S` again.
///
/// Every right-hand side holds `mv(2)` and `mv(3)`, so an instance is compared only where they
/// are claimed values. That takes two things: `mv` rigid (`Definition::with_rigid_heads`; a
/// plain head's normal forms are claimed by no sentence, kk:t490-anywhere-symbol-attribute), and
/// `mv` left untainted by the load. Where the load withdraws `mv`, as it must, no instance is
/// compared. The constructed valuation `S := {mv0}` gives the instance that contradicts a kept
/// claim on a rigid `mv` (`{mv0}` against `{mv0, mv(2), mv(3)}`), whatever the draw. The set's
/// element is at `Mv`, not `KItem`, so it is no library sort and its value rests on the reading
/// `hook-carries` of hook-at-declared-sort (kk:t207-hook-result-sort (7)), which the harness does
/// not judge.
pub(super) fn variable_indexed_head(definition: Definition) -> (Definition, Vec<Pat>) {
    let set = || var("VarS", "Set");
    let item = |value| app("setItem", vec![app("mv", vec![int(value)])]);
    let definition = definition
        .with_collections()
        .conditional(
            app("setConcat", vec![set(), cons("setUnit")]),
            app(
                "setConcat",
                vec![set(), app("setConcat", vec![item(2), item(3)])],
            ),
            Some(int_equals(app("setSize", vec![set()]), int(1))),
        )
        .valuation(&[("VarS", app("setItem", vec![cons("mv0")]))]);
    (definition, Vec::new())
}

/// An overload family read through its lesser productions: `len2(inj{Ns,Es}(L)) = mk(2)` beside
/// `len2(consE(E, L2)) = mk(1)`, which overlap only where `consE(inj(N), inj(L))` lowers to
/// `inj(consN(N, L))` (a variable bound to a lesser production), and
/// `len3(inj{Ns,Es}(consN(N, L))) = mk(2)` beside `len3(consE(E, L2)) = mk(1)`, which overlap
/// only through the overload axioms (lifting). Both pairs differ on their overlaps.
pub(super) fn lowered_family(definition: Definition) -> (Definition, Vec<Pat>) {
    let (definition, _) = family(definition, true);
    let definition = definition
        .head("len2", &["Es"], "S")
        .head("len3", &["Es"], "S")
        .equation(
            app("len2", vec![inj("Ns", "Es", var("VarL", "Ns"))]),
            app("mk", vec![int(2)]),
        )
        .equation(
            app(
                "len2",
                vec![app("consE", vec![var("VarE", "E"), var("VarL2", "Es")])],
            ),
            app("mk", vec![int(1)]),
        )
        .equation(
            app(
                "len3",
                vec![inj(
                    "Ns",
                    "Es",
                    app("consN", vec![var("VarN", "N"), var("VarL", "Ns")]),
                )],
            ),
            app("mk", vec![int(2)]),
        )
        .equation(
            app(
                "len3",
                vec![app("consE", vec![var("VarE", "E"), var("VarL2", "Es")])],
            ),
            app("mk", vec![int(1)]),
        );
    (definition, Vec::new())
}

/// An inner pair across priority groups: `h(3) = h(1) [priority 40]` below `w(h(3)) = mk(1)`
/// beside `w(h(1)) = mk(2)`: `w(h(3))` is `mk(1)` by its own equation and `mk(2)` after `h(3)`.
pub(super) fn chain_across_priorities(definition: Definition) -> (Definition, Vec<Pat>) {
    let mut definition = definition
        .head("hp", &["Int"], "Hp")
        .head("wp", &["Hp"], "S")
        .full(
            app("hp", vec![int(3)]),
            app("hp", vec![int(1)]),
            None,
            None,
            40,
        )
        .equation(
            app("wp", vec![app("hp", vec![int(3)])]),
            app("mk", vec![int(1)]),
        )
        .equation(
            app("wp", vec![app("hp", vec![int(1)])]),
            app("mk", vec![int(2)]),
        );
    definition.sorts.push("Hp".into());
    (definition, Vec::new())
}

/// One self pair over a map with nothing else that fails to join: `pick(K |-> V M) = hv(K)`,
/// with the value production `hv : Int -> S` and `V` at the map's value sort `KItem`, so that
/// it matches every value the map holds. A map with two `Int` keys matches the left-hand side
/// in two ways, with `hv` of each key, two values a rigid `hv` keeps apart unless the self pair
/// withdraws them; with `ensures`, `pick(K |-> V M) = hv(1) ensures K <Int 3`, which is `hv(1)`
/// on one matching of `1 |-> V 5 |-> V'` and `\bottom` on the other (a bound rather than one
/// key, so that most maps of two entries the harness draws have the two matchings). Beside
/// other pairs that do not join, the full check would still name one of those, so the self pair
/// stands alone.
///
/// Here `hv` is a value production, a plain `anywhere{}()` head, whose `anywhere{}()` adds no
/// sentence (kk:t490-anywhere-symbol-attribute), so its applications are not known apart: no
/// claim keeps `hv(1)` and `hv(2)` apart, whatever the self pair does (with `ensures`, `hv(1)`
/// beside `\bottom` still contradicts). [`isolated_self_pair_at_a_rigid_head`] is the contrast.
pub(super) fn isolated_self_pair(definition: Definition, ensures: bool) -> Definition {
    isolated_self_pair_with(
        definition.with_collections().head("hv", &["Int"], "S"),
        ensures,
    )
}

/// [`isolated_self_pair`] with `hv` a rigid head ([`Definition::rigid_head`]), whose two values
/// the backend keeps apart unless the self pair withdraws them. Not part of any corpus.
pub(super) fn isolated_self_pair_at_a_rigid_head(
    definition: Definition,
    ensures: bool,
) -> Definition {
    isolated_self_pair_with(
        definition
            .with_collections()
            .rigid_head("hv", &["Int"], "S"),
        ensures,
    )
}

fn isolated_self_pair_with(definition: Definition, ensures: bool) -> Definition {
    let definition = definition.head("pick", &["Map"], "S");
    // `V` is at the map's value sort `KItem`, not an injected `Mv`: the right-hand side does not
    // read it, and a two-entry map matches in two ways only if every value matches `V`.
    let lhs = app(
        "pick",
        vec![app(
            "mapConcat",
            vec![
                app(
                    "mapItem",
                    vec![kitem("Int", int_var("VarK")), var("VarV", "KItem")],
                ),
                var("VarM", "Map"),
            ],
        )],
    );
    if ensures {
        definition.full(
            lhs,
            app("hv", vec![int(1)]),
            None,
            Some(app("ltInt", vec![int_var("VarK"), int(3)])),
            super::language::DEFAULT_PRIORITY,
        )
    } else {
        definition.equation(lhs, app("hv", vec![int_var("VarK")]))
    }
}

/// Two equations whose `requires` overlap only through `<=Int`: `fz(X) = hv(1) requires X <=Int
/// 1` beside `fz(X) = hv(2) requires X <Int 1`. Both apply where `X < 1`, with two values the
/// backend keeps apart, so the check must name the pair; read as `X >= 1`, the first `requires`
/// would be disjoint from the second.
pub(super) fn le_overlap(definition: Definition) -> Definition {
    definition
        .head("hv", &["Int"], "S")
        .head("fz", &["Int"], "S")
        .conditional(
            app("fz", vec![int_var("VarX")]),
            app("hv", vec![int(1)]),
            Some(app("leInt", vec![int_var("VarX"), int(1)])),
        )
        .conditional(
            app("fz", vec![int_var("VarX")]),
            app("hv", vec![int(2)]),
            Some(app("ltInt", vec![int_var("VarX"), int(1)])),
        )
}

/// Two equations of the hooked `hf` (whose hook the evaluator never applies) at one constructor,
/// of which only one mentions an equation head: `hf(c) = w(c)` beside `hf(c) = mk(1)`, with the
/// value production `w`. They equate `w(c)` and `mk(1)`, so `w` can keep no claim; the hooked root
/// links the two equations through no taintable symbol, so the pair is classified at the load
/// only because one of its equations is relevant.
pub(super) fn one_relevant_equation(definition: Definition) -> Definition {
    definition
        .with_opaque_hook()
        .head("w", &["A"], "S")
        .equation(app("hf", vec![cons("c")]), app("w", vec![cons("c")]))
        .equation(app("hf", vec![cons("c")]), app("mk", vec![int(1)]))
}

/// A pair over a map variable that equates elements only the map's values tell apart:
/// `gm(K, M) = km(M) requires K in_keys(M)` beside `gm(K, M) = km(M[K <- mv0])` over the map of
/// `Mv` values ([`Definition::with_own_map`]), with the constructor `km : MvMap -> S`. Every map
/// then binds each of its keys to `mv0`, so `mv(1)` is `mv0` in every model, although neither
/// equation mentions `mv` and no variable has the sort `Mv`: only the map's value sort links the
/// pair to `mv`. Over the library Map, whose values range over `KItem`, the pair would equate
/// `inj{Int, KItem}(3)` with `inj{Mv, KItem}(mv0)` at `M = 0 |-> 3`, which no model does
/// (kk:t401-inj-ctor-distinct (2)). Over `MvMap` the definition has a model, `mv` constant at
/// `mv0`; the harness shows none of it and its rigid contrast to have no model at any of 8 seeds,
/// and compares instances of the contrast at 7 of them (`mutations`' `rigid_contrast_mutation!`
/// asserts the first). The second equation's constructed valuation `K := 1, M := 1 |-> mv(1)`
/// reaches the instance that ties `mv(1)` to `mv0` whatever the draw.
pub(super) fn observed_through_a_map(definition: Definition) -> Definition {
    let lhs = || app("gm", vec![int_var("VarK"), var("VarM", "MvMap")]);
    definition
        .with_own_map()
        .constructor("km", &["MvMap"], "S")
        .head("gm", &["Int", "MvMap"], "S")
        .conditional(
            lhs(),
            app("km", vec![var("VarM", "MvMap")]),
            Some(app(
                "mvmInKeys",
                vec![int_var("VarK"), var("VarM", "MvMap")],
            )),
        )
        .equation(
            lhs(),
            app(
                "km",
                vec![app(
                    "mvmUpdate",
                    vec![var("VarM", "MvMap"), int_var("VarK"), cons("mv0")],
                )],
            ),
        )
        .valuation(&[
            ("VarK", int(1)),
            (
                "VarM",
                app("mvmItem", vec![int(1), app("mv", vec![int(1)])]),
            ),
        ])
}

/// Maps decided by the unifier's map rule (`unify.rs`, `Unifier::maps`), one pair per decision
/// whose defect would hide a real overlap with two different results (the definition then has
/// no model, and the full check must name the pair), plus pairs that only show precision:
///
/// - `sk(K |-> mv0 M, K, J) = mk(1)` beside `sk(J |-> mv(1) M, K, J) = mk(2)`: keys not written
///   alike, an overlap where `K` and `J` differ (`decompose_unifiable_keys`,
///   `last_resort_clashes`);
/// - `sa(K |-> mv0 M) = mk(1)` beside `sa(J |-> mv0 L |-> mv(1)) = mk(2)`: one entry and a rest
///   against two closed entries, an overlap at `M = L |-> mv(1)` (`size_clash_ignores_rest`);
/// - `one(K |-> V) = mk(0)` beside `one(J |-> W M) = mk(1)`: an overlap at `M = .Map`
///   (`size_counts_rest`, P7-KEVM-S2B);
/// - `sb(K |-> mv0 M, K) = mk(1)` beside `sb(K |-> mv0 J |-> mv(1) N, K) = mk(2)`: no entry
///   left on one side with a variable rest, an overlap at `M = J |-> mv(1) N`
///   (`empty_clash_ignores_rest`);
/// - `sc(K |-> mv0 M, K) = kmk(M)` beside `sc(K |-> mv0 J |-> mv(1) N, K) = kmk(J |-> mv(1))`:
///   the reducts differ exactly where `N` is not empty (`rest_binding_drops_rest`);
/// - precision only: `sv(K |-> mv0 M, K) = mk(1)` beside `sv(K |-> mv(1) M, K) = mk(2)` (a key
///   has one value: no overlap) and `em(.Map) = mk(0)` beside `em(K |-> V M) = mk(1)`;
/// - `sd(K |-> mv0 K |-> mv(1), K) = mk(1)` beside `sd(K |-> V M, K) = mk(2)`: a left-hand side
///   that repeats a key, and so has no instance.
pub(super) fn same_key_maps(definition: Definition, rows: &[&str]) -> Definition {
    let item = map_item;
    let concat = |left: Pat, right: Pat| app("mapConcat", vec![left, right]);
    let rest = |name: &str| var(name, "Map");
    let mv1 = || app("mv", vec![int(1)]);
    let mk = |value: i64| app("mk", vec![int(value)]);
    let mut definition = definition
        .with_collections()
        .constructor("kmk", &["Map"], "S");
    if rows.contains(&"sk") {
        definition = definition
            .head("sk", &["Map", "Int", "Int"], "S")
            .equation(
                app(
                    "sk",
                    vec![
                        concat(item(int_var("VarK"), cons("mv0")), rest("VarM")),
                        int_var("VarK"),
                        int_var("VarJ"),
                    ],
                ),
                mk(1),
            )
            .equation(
                app(
                    "sk",
                    vec![
                        concat(item(int_var("VarJ"), mv1()), rest("VarM")),
                        int_var("VarK"),
                        int_var("VarJ"),
                    ],
                ),
                mk(2),
            )
            // The overlap's witness `sk(2 |-> mv(1) 1 |-> mv0, 1, 2)`, whose rest holds the first
            // equation's entry: the draw need not reach a rest map that holds an `Mv` value.
            .valuation(&[
                ("VarK", int(1)),
                ("VarJ", int(2)),
                ("VarM", item(int(1), cons("mv0"))),
            ]);
    }
    if rows.contains(&"sa") {
        definition = definition
            .head("sa", &["Map"], "S")
            .equation(
                app(
                    "sa",
                    vec![concat(item(int_var("VarK"), cons("mv0")), rest("VarM"))],
                ),
                mk(1),
            )
            .equation(
                app(
                    "sa",
                    vec![concat(
                        item(int_var("VarJ"), cons("mv0")),
                        item(int_var("VarL"), mv1()),
                    )],
                ),
                mk(2),
            );
    }
    if rows.contains(&"one") {
        definition = definition
            .head("one", &["Map"], "S")
            .equation(
                app("one", vec![item(int_var("VarK"), var("VarV", "Mv"))]),
                mk(0),
            )
            .equation(
                app(
                    "one",
                    vec![concat(
                        item(int_var("VarJ"), var("VarW", "Mv")),
                        rest("VarM"),
                    )],
                ),
                mk(1),
            );
    }
    if rows.contains(&"sb") {
        definition = definition
            .head("sb", &["Map", "Int"], "S")
            .equation(
                app(
                    "sb",
                    vec![
                        concat(item(int_var("VarK"), cons("mv0")), rest("VarM")),
                        int_var("VarK"),
                    ],
                ),
                mk(1),
            )
            .equation(
                app(
                    "sb",
                    vec![
                        concat(
                            item(int_var("VarK"), cons("mv0")),
                            concat(item(int_var("VarJ"), mv1()), rest("VarN")),
                        ),
                        int_var("VarK"),
                    ],
                ),
                mk(2),
            );
    }
    if rows.contains(&"sc") {
        definition = definition
            .head("sc", &["Map", "Int"], "S")
            .equation(
                app(
                    "sc",
                    vec![
                        concat(item(int_var("VarK"), cons("mv0")), rest("VarM")),
                        int_var("VarK"),
                    ],
                ),
                app("kmk", vec![rest("VarM")]),
            )
            .equation(
                app(
                    "sc",
                    vec![
                        concat(
                            item(int_var("VarK"), cons("mv0")),
                            concat(item(int_var("VarJ"), mv1()), rest("VarN")),
                        ),
                        int_var("VarK"),
                    ],
                ),
                app("kmk", vec![item(int_var("VarJ"), mv1())]),
            );
    }
    if rows.contains(&"sv") {
        definition = definition
            .head("sv", &["Map", "Int"], "S")
            .equation(
                app(
                    "sv",
                    vec![
                        concat(item(int_var("VarK"), cons("mv0")), rest("VarM")),
                        int_var("VarK"),
                    ],
                ),
                mk(1),
            )
            .equation(
                app(
                    "sv",
                    vec![
                        concat(item(int_var("VarK"), mv1()), rest("VarM")),
                        int_var("VarK"),
                    ],
                ),
                mk(2),
            );
    }
    if rows.contains(&"em") {
        definition = definition
            .head("em", &["Map"], "S")
            .equation(app("em", vec![cons("mapUnit")]), mk(0))
            .equation(
                app(
                    "em",
                    vec![concat(
                        item(int_var("VarK"), var("VarV", "Mv")),
                        rest("VarM"),
                    )],
                ),
                mk(1),
            );
    }
    if rows.contains(&"sd") {
        definition = definition
            .head("sd", &["Map", "Int"], "S")
            .equation(
                app(
                    "sd",
                    vec![
                        concat(
                            item(int_var("VarK"), cons("mv0")),
                            item(int_var("VarK"), mv1()),
                        ),
                        int_var("VarK"),
                    ],
                ),
                mk(1),
            )
            .equation(
                app(
                    "sd",
                    vec![
                        concat(item(int_var("VarK"), var("VarV", "Mv")), rest("VarM")),
                        int_var("VarK"),
                    ],
                ),
                mk(2),
            );
    }
    definition
}

/// An equation on a hooked collection that disagrees with the hook where the claims are kept:
/// `S ++ .Set = SetItem(mv(2)) requires size(S) ==Int 1`, indexed at the bare variable `S` (the
/// unit law normalizes its left-hand side to `S`). At `S := SetItem(mv0)` the left-hand side
/// denotes `SetItem(mv0)` and the right-hand side `SetItem(mv(2))`, so `mv0` and `mv(2)` are one
/// element of every model, which a claim that keeps `mv` holds apart.
pub(super) fn hooked_disagreement() -> Definition {
    Definition::new(&[]).with_collections().conditional(
        app("setConcat", vec![var("VarS", "Set"), cons("setUnit")]),
        app("setItem", vec![app("mv", vec![int(2)])]),
        Some(int_equals(app("setSize", vec![var("VarS", "Set")]), int(1))),
    )
}

/// An equation at a symbol hooked to `KEQUAL.ite`, whose builtin the evaluator applies before
/// any equation: `selA(B, X, X) = X`, an identity of selection, or `selA(B, X, Y) = Y`, which
/// disagrees with the builtin where `B` is `true` (`selA(true, c, d)` is `c` by the hook and `d`
/// by the equation), so the definition has no model and the full check must name the equation
/// against the hook's written meaning (`confluence/hooks.rs`).
pub(super) fn written_hook_meaning(definition: Definition, agrees: bool) -> Definition {
    let rhs = if agrees {
        var("VarX", "A")
    } else {
        var("VarY", "A")
    };
    definition.with_table_hooks().equation(
        app(
            "selA",
            vec![
                var("VarB", "Bool"),
                var("VarX", "A"),
                var(if agrees { "VarX" } else { "VarY" }, "A"),
            ],
        ),
        rhs,
    )
}

/// An equation at `selA` (hooked to `KEQUAL.ite`) whose right-hand side differs from the hook's
/// value by the head `f`: `selA(B, c, c) = f(c)`. The hook makes the left-hand side `c` whatever
/// `B` is, so the equation equates `c` with `f(c)`, which a model may do while `f` is not a
/// constructor (`f(X) = X` for every `X` is one). The two are distinct normal forms, so the pair
/// against the hook's written meaning does not join and must withdraw `f`. The only variable is
/// `B`: every right value is `f(c)`, so no instance rests on no claim, and the literals `true`
/// and `false` are among the harness's Bool values whatever its draw.
pub(super) fn written_hook_meaning_under_a_head(definition: Definition) -> Definition {
    definition.with_table_hooks().equation(
        app("selA", vec![var("VarB", "Bool"), cons("c"), cons("c")]),
        app("f", vec![cons("c")]),
    )
}

/// The definitions of the classes the oracle's engine cannot evaluate, or that the oracle's
/// templates do not hold, for the axiom-instance harness (`axioms`): two maximal common
/// subsorts with `requires` that differ per unifier, maps and sets with self pairs, hooked
/// equations and an equation at a bare-variable index, an overload family read through its
/// lesser productions, an inner pair across priority groups, a map self pair alone (with and
/// without `ensures`), two `requires` that overlap only through `<=Int`, a pair at a hooked root
/// of which one equation is relevant, and a pair over a map variable that equates the map's
/// values.
pub(super) fn axiom_templates() -> Vec<(String, Definition)> {
    let base = || {
        Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("d", &[], "A")
            .constructor("k", &["A"], "A")
            .constructor("m", &["Int"], "A")
            .head("f", &["A"], "A")
    };
    let mut templates = Vec::new();
    for true_on in [[false, true], [true, false], [false, false], [true, true]] {
        templates.push((
            format!("axiom template two unifiers (pl true on {true_on:?})"),
            two_unifiers(base(), true_on).0,
        ));
    }
    for clash in [true, false] {
        templates.push((
            format!("axiom template collections (clash {clash})"),
            collections(base(), clash).0,
        ));
    }
    templates.push((
        "axiom template hooked equations".into(),
        hooked_equations(base()).0,
    ));
    for agrees in [true, false] {
        templates.push((
            format!("axiom template written hook meaning (agrees {agrees})"),
            written_hook_meaning(base(), agrees),
        ));
    }
    templates.push((
        "axiom template variable-indexed head".into(),
        variable_indexed_head(base()).0,
    ));
    templates.push((
        "axiom template lowered family".into(),
        lowered_family(base()).0,
    ));
    templates.push((
        "axiom template chain across priorities".into(),
        chain_across_priorities(base()).0,
    ));
    // Each alone: no symbol of `base` beside them.
    templates.push((
        "axiom template isolated self pair".into(),
        isolated_self_pair(Definition::new(&[]), false),
    ));
    templates.push((
        "axiom template self pair with ensures".into(),
        isolated_self_pair(Definition::new(&[]), true),
    ));
    templates.push((
        "axiom template le overlap".into(),
        le_overlap(Definition::new(&[])),
    ));
    templates.push((
        "axiom template one relevant equation".into(),
        one_relevant_equation(base()),
    ));
    templates.push((
        "axiom template observed through a map".into(),
        observed_through_a_map(Definition::new(&[])),
    ));
    // One definition per row whose defect hides an overlap: in one definition the other rows'
    // named pairs would keep the check from accepting it.
    for row in ["sk", "sa", "one", "sb", "sc"] {
        templates.push((
            format!("axiom template same-key maps ({row})"),
            same_key_maps(Definition::new(&[]), &[row]),
        ));
    }
    templates.push((
        "axiom template same-key maps (precision)".into(),
        same_key_maps(Definition::new(&[]), &["sv", "em", "sd"]),
    ));
    templates
}

/// The contrasts at rigid heads ([`Definition::with_rigid_heads`]) of the templates on which the
/// axiom-instance harness sees five defect switches, each keyed by its switch. Each switch keeps
/// a claim, or a token, of one head that its template's pair must withdraw, and only a rigid
/// head has one: a plain head's applications that no equation reduces are not known apart
/// (kk:t490-anywhere-symbol-attribute), so at the plain heads of [`templates`] and
/// [`axiom_templates`] the switches change nothing the harness judges. The harness shows no
/// contrast to have no model at any of its seeds, with the switch or without
/// (`rigid_contrast_mutation!` asserts it); that is the evidence it gives, not a model it
/// exhibits, and the oracle's engine judges no collection. A `functional` head is not a
/// constructor, so a model may identify its applications. None is part of any corpus: the
/// harness's run and its counts are those of the plain heads.
///
/// - `admit_certificates`: [`le_overlap`] with `hv` rigid. `fz(0)` is `hv(1)` and `hv(2)`, so
///   the named pair withdraws `hv`, and admitting the certificate keeps the two apart;
/// - `skip_hook_pairs`: [`written_hook_meaning_under_a_head`] with `f` rigid. The hook pair
///   withdraws `f`; without it `f(c)`, the hook's value, stays claimed apart from `f(d)`, the
///   equation's. The disagreeing [`written_hook_meaning`] itself would not do: it has no model
///   (`selA(true, c, d)` is `c` by the hook and `d` by the equation), so whether the harness
///   judges it at all turns on whether its draw reaches that instance free of claims;
/// - `relevance_needs_both`: [`one_relevant_equation`] with `w` rigid. `w(c)` is `mk(1)`, and the
///   load classifies the pair only because one of its equations is relevant;
/// - `drop_collection_edges`: [`observed_through_a_map`] with `mv` rigid. Every model has
///   `mv(I) = mv0`, and only the edge from `MvMap` to its value sort `Mv` links the pair to
///   `mv`. The contrast is on the map of `Mv` values: over the library Map at `KItem` the pair
///   has no model, and a contrast with no model shows nothing a dropped edge changes;
/// - `root_read_overloaded_patterns`: [`family`] (joining) with `len` and `nilE` rigid: only a
///   rigid `len` has tokens, and the scan reads only a rigid `nilE` by its root. `len(nilE) =
///   mk(0)` reaches `len(inj(nilN))` through the overload axiom only, so reading `nilE` by its
///   root would mint a token on a term the evaluator rewrites. The family is unclean: `len`'s
///   argument patterns are `\in` premises beside an `anywhere{}()` head, which KCore's premise
///   rule of 2026-12-05 (OVLTOP-4d, condition (1)) does not exempt, and the load refuses them in
///   the left side (`verify_function_head`), so overload-equal is not read there and the switch
///   is recorded as changing nothing (a8's ruling (1) of 2026-12-05: re-recorded not clean).
pub(super) fn rigid_contrasts() -> Vec<(&'static str, String, Definition)> {
    let base = || {
        Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("d", &[], "A")
            .constructor("k", &["A"], "A")
            .constructor("m", &["Int"], "A")
            .head("f", &["A"], "A")
    };
    vec![
        (
            "admit_certificates",
            "rigid contrast le overlap".into(),
            le_overlap(Definition::new(&[])).with_rigid_heads(&["hv"]),
        ),
        (
            "skip_hook_pairs",
            "rigid contrast written hook meaning".into(),
            written_hook_meaning_under_a_head(base()).with_rigid_heads(&["f"]),
        ),
        (
            "relevance_needs_both",
            "rigid contrast one relevant equation".into(),
            one_relevant_equation(base()).with_rigid_heads(&["w"]),
        ),
        (
            "drop_collection_edges",
            "rigid contrast observed through a map".into(),
            observed_through_a_map(Definition::new(&[])).with_rigid_heads(&["mv"]),
        ),
        (
            "root_read_overloaded_patterns",
            "rigid contrast family".into(),
            family(base(), true).0.with_rigid_heads(&["len", "nilE"]),
        ),
    ]
}

/// `definition` with the equation heads `heads`, already declared, redeclared as functions
/// (`function{}()`, no `anywhere{}()` on them or their equations), each of whose equations gets
/// a priority of its own, in the order written: a clean contrast of an overload family template
/// ([`overload_clean_contrasts`]). Such a head's equations are pairwise separated by their
/// numbers (kk:t12-eq-priority-owise's restriction), and nothing else names it, so its premises
/// are exempt (KCore's premise rule of 2026-12-05, OVLTOP-4d) where its right sides are at most
/// one element, as `mk(n)` is.
pub(super) fn clean_contrast(mut definition: Definition, heads: &[&str]) -> Definition {
    for name in heads {
        let symbol = definition
            .symbols
            .iter_mut()
            .find(|symbol| symbol.name == *name)
            .unwrap_or_else(|| panic!("{name} is declared"));
        assert!(symbol.is_head(), "{name} is an equation head");
        symbol.kind = Kind::Function { total: false };
        definition.rigid_heads.retain(|rigid| rigid != name);
        let mut priority = 10;
        for equation in &mut definition.equations {
            if equation.root() == *name && equation.overload.is_none() {
                equation.priority = priority;
                priority += 10;
            }
        }
    }
    definition
}

/// The clean contrasts of the overload family templates (a8's ruling 2 of 2026-12-05,
/// OVLTOP-4d), each with a member of its family: [`family`], [`diamond`], [`lowered_family`]
/// and [`injected_inner`] with their equation heads functions of distinct priorities
/// ([`clean_contrast`]). The rigid contrast family (`rigid_contrasts`) has none: making `len` a
/// function would remove the rigidity it tests (a8's ruling (1) of 2026-12-05, not (B)), and it
/// is recorded unclean (`mutations`). Each family must be clean (`SymbolAttributes::overload_family_clean`), so a
/// silent drift of the clean check fails. [`injected_inner`]'s contrast drops `lo(1) = lo(2)`
/// besides: an equation of a member equating two of its terms keeps any family unclean.
pub(super) fn overload_clean_contrasts() -> Vec<(&'static str, Definition, &'static str)> {
    let base = || {
        Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("d", &[], "A")
            .constructor("k", &["A"], "A")
            .constructor("m", &["Int"], "A")
            .head("f", &["A"], "A")
    };
    let mut inner = clean_contrast(injected_inner(base(), true).0, &["use"]);
    inner.equations.retain(|equation| equation.root() != "lo");
    vec![
        (
            "clean contrast family",
            clean_contrast(family(base(), true).0, &["len"]),
            "consE",
        ),
        (
            "clean contrast diamond",
            clean_contrast(diamond(base(), true).0, &["run"]),
            "sq",
        ),
        (
            "clean contrast lowered family",
            clean_contrast(lowered_family(base()).0, &["len", "len2", "len3"]),
            "consE",
        ),
        ("clean contrast injected inner", inner, "go"),
    ]
}

/// A random definition of [`random_definition`], with some of the classes of [`axiom_templates`]
/// added at random: two maximal common subsorts, maps and sets with self pairs, hooked
/// equations, an overload family read through its lesser productions, an equation whose argument
/// pattern holds an overload-greater production ([`injected_inner`]), an inner pair across
/// priority groups, and an equation at a bare-variable index. The templates that must stand
/// alone, with no other pair that fails to join, are not added. The random equations' argument
/// patterns already hold applications of the equation heads, their own head included
/// (`Generator::left`).
pub(super) fn axiom_definition(rng: &mut Rng) -> Definition {
    let (mut definition, _) = random_definition(rng);
    let has_head = definition.symbols.iter().any(Symbol::is_head);
    if rng.percent(20) && !definition.sorts.iter().any(|sort| sort == "Al") {
        let true_on = [rng.percent(50), rng.percent(50)];
        definition = two_unifiers(definition, true_on).0;
    }
    if rng.percent(20) {
        definition = collections(definition, rng.percent(50)).0;
    }
    if rng.percent(15) {
        definition = hooked_equations(definition).0;
    }
    if has_head && rng.percent(10) && !definition.sorts.iter().any(|sort| sort == "Es") {
        definition = lowered_family(definition).0;
    }
    if rng.percent(10)
        && !definition.sorts.iter().any(|sort| sort == "Gr")
        && !definition.symbols.iter().any(|symbol| symbol.name == "use")
    {
        definition = injected_inner(definition, rng.percent(50)).0;
    }
    if rng.percent(10) {
        definition = chain_across_priorities(definition).0;
    }
    if rng.percent(10) {
        definition = variable_indexed_head(definition).0;
    }
    definition
}
