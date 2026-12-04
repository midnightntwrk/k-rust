//! A symbolic step keeps the definedness of the partial terms a builtin hook consumed.
//!
//! Every hook is strict: `f(t1, .., tn)` is `\bottom` wherever some `ti` is, so a hook that
//! evaluates `f(t1, .., tn)` to `v` without inspecting a symbolic `ti` (`t ==Int t`,
//! `t <=Int t`, `true orBool b`, `true orElseBool b`, `#if true #then a #else b #fi`) must return
//! `\ceil(t1) /\ .. /\ \ceil(tn) /\ v`. With `10 /Int X` as such an argument, every leaf a rule
//! reaches from a symbolic `X` must imply `X =/=Int 0`, which is what ground execution on `0`
//! shows: the rule does not apply (Stuck) or its successor is empty (Trivial).
//!
//! A rule or equation condition holds on an instance only where its terms are defined, so the
//! same holds for a condition that no hook shortcuts but a solver decides (`10 /Int A <=Int
//! 10 /Int A +Int 1`, which a solver that gives `/Int` a value at `0` finds valid) and for a
//! condition the predicate simplifier splits into a disjunction (`a orBool b` into `a \/ b`).
//! The solver reads each atom with its operands' domains, so a leaf of such a condition may state
//! `X =/=Int 0` through the atom itself ([`states_defined`]).

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, HaltReasonOutput, ImplicationRequest,
        KoreExecutionLeaf, ResultModalityOutput,
    },
    builtin::embedded,
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    kore::{
        ast::{Pattern as KorePattern, VariableKind},
        parser::parse_pattern,
        printer::Printer,
    },
    outer::{LoadOptions, ResolvedSource, load_with_options},
};

#[path = "../support/shared.rs"]
mod shared;

#[path = "../support/wire_answers.rs"]
mod wire_answers;
use wire_answers::WireAnswers;

#[path = "../support/proof_sources.rs"]
#[allow(dead_code)]
mod proof_sources;

const SOURCE: &str = r#"module DEFPROBE-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Op ::= half(Int)   [symbol(half)]
              | orb(Int)    [symbol(orb)]
              | orelse(Int) [symbol(orelse)]
              | andthen(Int) [symbol(andthen)]
              | keq(Int)    [symbol(keq)]
              | ifte(Int)   [symbol(ifte)]
              | rhseq(Int)  [symbol(rhseq)]
              | ens(Int)    [symbol(ens)]
              | rhsdiv(Int) [symbol(rhsdiv)]
              | nopb(Bool)  [symbol(nopb)]
              | lt(Int)     [symbol(lt)]
              | orx(Int)    [symbol(orx)]
              | andx(Int)   [symbol(andx)]
              | enslt(Int)  [symbol(enslt)]
              | divok(Int)  [symbol(divok)]
              | eqf(Int)    [symbol(eqf)]
              | eqfk(Int)   [symbol(eqfk)]
              | gnd(Int)    [symbol(gnd)]
              | val(Int)    [symbol(val)]
              | flag(Bool)  [symbol(flag)]
              | ltp(Int)    [symbol(ltp)]
              | nlt(Int)    [symbol(nlt)]
              | ltf(Int)    [symbol(ltf)]
  syntax Prog ::= "halt" [symbol(halt)]
                | seq(Op, Prog) [symbol(seq)]
  syntax Int ::= f(Int) [function, symbol(f)]
endmodule

module DEFPROBE
  imports DEFPROBE-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> .K </k>

  rule [half]:    seq(half(A), P) => P requires 10 /Int A ==Int 10 /Int A
  rule [orb]:     seq(orb(A), P) => P requires true orBool (10 /Int A >Int 0)
  rule [orelse]:  seq(orelse(A), P) => P requires true orElseBool (10 /Int A >Int 0)
  rule [andthen]: seq(andthen(A), P) => P requires notBool (false andThenBool (10 /Int A >Int 0))
  rule [keq]:     seq(keq(A), P) => P requires 10 /Int A ==K 10 /Int A
  rule [ifte]:    seq(ifte(A), P) => seq(val(#if true #then 1 #else 10 /Int A #fi), P)
  rule [rhseq]:   seq(rhseq(A), P) => seq(flag(10 /Int A ==Int 10 /Int A), P)
  rule [ens]:     seq(ens(A), P) => P ensures 10 /Int A ==Int 10 /Int A
  rule [rhsdiv]:  seq(rhsdiv(A), P) => seq(val(10 /Int A), P)
  rule [nopb]:    seq(nopb(_), P) => P
  rule [lt]:      seq(lt(A), P) => P requires 10 /Int A <=Int 10 /Int A
  rule [orx]:     seq(orx(A), P) => P requires A >Int -1 orBool 10 /Int A >Int 0
  rule [andx]:    seq(andx(A), P) => P requires notBool (A <=Int -1 andBool 10 /Int A <=Int 0)
  rule [enslt]:   seq(enslt(A), P) => P ensures 10 /Int A <=Int 10 /Int A
  rule [divok]:   seq(divok(A), P) => seq(val(10 /Int A), P) requires A =/=Int 0
  rule [eqf]:     seq(eqf(A), P) => seq(val(f(A)), P)
  rule [eqfk]:    seq(eqfk(A), P) => seq(val(f(A)), P) requires A =/=Int 0
  rule [gnd]:     seq(gnd(_), P) => P requires f(0) <=Int f(0)
  rule [ltp]:     seq(ltp(A), P) => P requires 10 /Int A <=Int 10 /Int A +Int 1
  rule [nlt]:     seq(nlt(A), P) => P requires notBool (10 /Int A <Int 10 /Int A)
  rule [ltf]:     seq(ltf(A), P) => P requires 10 /Int A <Int 10 /Int A
  rule f(X) => 1 requires 10 /Int X <=Int 10 /Int X [simplification]
endmodule
"#;

const X: &str = "X:SortInt{}";
const ZERO: &str = "\\dv{SortInt{}}(\"0\")";
/// `X =/=Int 0` as the leaf predicate states it.
const X_NONZERO: &str = "\\not{SortGeneratedTopCell{}}(\\equals{SortInt{}, SortGeneratedTopCell{}}(X:SortInt{}, \\dv{SortInt{}}(\"0\")))";
/// `X ==Int 0` as the leaf predicate states it (a substring of `X_NONZERO`).
const X_ZERO: &str =
    "\\equals{SortInt{}, SortGeneratedTopCell{}}(X:SortInt{}, \\dv{SortInt{}}(\"0\"))";

/// Operations whose rule relies on the definedness of `10 /Int A` only through a hook that
/// returns without inspecting it.
const HOOK_SHORTCUTS: [&str; 8] = [
    "half", "orb", "orelse", "andthen", "keq", "ifte", "rhseq", "ens",
];
/// Operations whose rule excludes `A = 0` through its `requires`, so `A = 0` is Stuck.
const REQUIRES: [&str; 5] = ["half", "orb", "orelse", "andthen", "keq"];

/// A fresh backend over the KORE of `SOURCE`, which is compiled once per process and inference
/// mode; no test observes another's backend state.
fn backend() -> Backend {
    static KORE: shared::Shared<String> = shared::Shared::new();
    backend_over(&KORE.get(|| compile(SOURCE)))
}

fn backend_over(definition_kore: &str) -> Backend {
    Backend::new(definition_kore, "DEFPROBE", BackendOptions::DEFAULT).unwrap()
}

fn compile(source: &str) -> String {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("defprobe.k", source),
        "DEFPROBE",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .unwrap();
    compile_loaded_definition(&loaded, CompileOptions::default())
        .unwrap()
        .definition_kore
}

fn top(program: &str) -> String {
    format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortProg{{}}, SortKItem{{}}}}({program}), dotk{{}}())), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))"
    )
}

fn seq(op: &str) -> String {
    format!("Lblseq{{}}({op}, Lblhalt{{}}())")
}

fn div(argument: &str) -> String {
    format!("Lbl'UndsSlsh'Int'Unds'{{}}(\\dv{{SortInt{{}}}}(\"10\"), {argument})")
}

struct Leaf {
    depth: u64,
    reason: HaltReasonOutput,
    text: String,
}

impl std::fmt::Debug for Leaf {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "depth {} {:?}: {}",
            self.depth, self.reason, self.text
        )
    }
}

fn leaf(leaf: KoreExecutionLeaf) -> Leaf {
    let pattern = leaf.state.clone();
    Leaf {
        depth: leaf.depth,
        reason: leaf.reason,
        text: Printer::compact().print_pattern(&pattern),
    }
}

fn execute(backend: &mut Backend, program: &str, assume_state_defined: bool) -> Vec<Leaf> {
    let state = parse_pattern(&top(program)).unwrap();
    backend
        .execute_kore(ExecuteRequest {
            assume_state_defined,
            result_modality: ResultModalityOutput::PathSet,
            max_depth: Some(4),
            ..ExecuteRequest::new(state)
        })
        .unwrap()
        .leaves
        .into_iter()
        .map(leaf)
        .collect()
}

fn op(name: &str, argument: &str) -> String {
    seq(&format!("Lbl{name}{{}}({argument})"))
}

/// Whether the printed leaf `text` implies `\ceil(subterm)` through one of its top-level
/// conjuncts: `guard`, the definedness as a leaf states it, or an equality one of whose sides is
/// a domain value or an element variable and whose other side is a term (symbol applications
/// over element variables and domain values) that holds `subterm`. An application is
/// `\bottom` wherever one of its arguments is, so such a term is `\bottom` wherever `subterm`
/// is, and an equality of a defined side with `\bottom` is false: the equality implies
/// `\ceil(subterm)`.
fn states_defined(text: &str, guard: &str, subterm: &str) -> bool {
    fn conjuncts<'p>(pattern: &'p KorePattern, found: &mut Vec<&'p KorePattern>) {
        if let KorePattern::And { arguments, .. } = pattern {
            for argument in arguments {
                conjuncts(argument, found);
            }
        } else {
            found.push(pattern);
        }
    }
    fn defined(pattern: &KorePattern) -> bool {
        match pattern {
            KorePattern::DomainValue { .. } => true,
            KorePattern::Variable(variable) => variable.kind == VariableKind::Element,
            _ => false,
        }
    }
    fn term(pattern: &KorePattern) -> bool {
        match pattern {
            KorePattern::Application { arguments, .. }
            | KorePattern::AssociativeApplication { arguments, .. } => arguments.iter().all(term),
            _ => defined(pattern),
        }
    }
    let printer = Printer::compact();
    let leaf = parse_pattern(text).unwrap();
    let mut found = Vec::new();
    conjuncts(&leaf, &mut found);
    found.into_iter().any(|conjunct| match conjunct {
        KorePattern::Equals { left, right, .. } => {
            [(left, right), (right, left)]
                .into_iter()
                .any(|(side, other)| {
                    defined(side) && term(other) && printer.print_pattern(other).contains(subterm)
                })
        }
        _ => printer.print_pattern(conjunct) == guard,
    })
}

/// Whether `leaf` implies `X =/=Int 0` ([`states_defined`] of `10 /Int X`).
fn implies_nonzero(leaf: &Leaf) -> bool {
    states_defined(&leaf.text, X_NONZERO, &div(X))
}

/// Whether the solver refutes `leaf` at `X = 0`: `implies(leaf /\ X = 0, \bottom)` is valid.
fn refuted_at_zero(backend: &mut Backend, leaf: &Leaf) -> bool {
    let antecedent = format!("\\and{{SortGeneratedTopCell{{}}}}({}, {X_ZERO})", leaf.text);
    backend
        .implies_answer(ImplicationRequest::new(
            parse_pattern(&antecedent).unwrap(),
            parse_pattern("\\bottom{SortGeneratedTopCell{}}()").unwrap(),
        ))
        .unwrap()["status"]
        == "valid"
}

/// Whether one of the top-level conjuncts of the printed leaf `text` is printed as `conjunct`.
fn has_top_conjunct(text: &str, conjunct: &str) -> bool {
    fn conjuncts<'p>(pattern: &'p KorePattern, found: &mut Vec<&'p KorePattern>) {
        if let KorePattern::And { arguments, .. } = pattern {
            for argument in arguments {
                conjuncts(argument, found);
            }
        } else {
            found.push(pattern);
        }
    }
    let leaf = parse_pattern(text).unwrap();
    let mut found = Vec::new();
    conjuncts(&leaf, &mut found);
    let printer = Printer::compact();
    found
        .into_iter()
        .any(|found| printer.print_pattern(found) == conjunct)
}

/// Whether `leaf` is the remainder of a split on `X =/=Int 0` that admits `X = 0`: it negates an
/// applicability whose first conjunct is `X =/=Int 0`, or, where the condition simplified to
/// `X =/=Int 0` itself (a hook shortcut), it states `X = 0`.
fn admits_zero(leaf: &Leaf) -> bool {
    let negated = format!(
        "\\not{{SortGeneratedTopCell{{}}}}(\\and{{SortGeneratedTopCell{{}}}}({X_NONZERO}, "
    );
    leaf.text.contains(&negated) || has_top_conjunct(&leaf.text, X_ZERO)
}

/// Why `leaves` fail the contract, if they do: every leaf past the rule's step implies
/// `X =/=Int 0`, and the rule either steps or halts Indeterminate.
fn nonzero_violation(case: &str, leaves: &[Leaf]) -> Option<String> {
    let dropped = leaves
        .iter()
        .any(|leaf| leaf.depth > 0 && !leaf.text.contains(X_NONZERO));
    let stepped_or_indeterminate = leaves.iter().any(|leaf| leaf.depth > 0)
        || leaves
            .iter()
            .all(|leaf| leaf.reason == HaltReasonOutput::Indeterminate);
    (dropped || !stepped_or_indeterminate).then(|| {
        format!(
            "{case}: {}: {leaves:#?}",
            if dropped {
                "a leaf past the step drops X =/=Int 0"
            } else {
                "neither a step nor an Indeterminate halt"
            }
        )
    })
}

fn assert_no_violation(violations: &[String]) {
    assert!(violations.is_empty(), "{}", violations.join("\n"));
}

#[test]
fn hook_shortcuts_keep_the_definedness_of_a_symbolic_argument() {
    let mut backend = backend();
    let mut violations = Vec::new();
    for name in HOOK_SHORTCUTS {
        for assume in [false, true] {
            let leaves = execute(&mut backend, &op(name, X), assume);
            violations.extend(nonzero_violation(
                &format!("{name}(X) assume={assume}"),
                &leaves,
            ));
        }
    }
    assert_no_violation(&violations);
}

#[test]
fn a_hook_shortcut_in_the_initial_state_keeps_its_argument_definedness() {
    let mut backend = backend();
    let program = seq(&format!(
        "Lblnopb{{}}(Lbl'UndsEqlsEqls'Int'Unds'{{}}({}, {}))",
        div(X),
        div(X)
    ));
    let leaves = execute(&mut backend, &program, false);
    assert_no_violation(&Vec::from_iter(nonzero_violation(
        "nopb(10/X ==Int 10/X)",
        &leaves,
    )));
}

#[test]
fn a_plain_partial_right_hand_side_keeps_its_obligation() {
    let mut backend = backend();
    let mut violations = Vec::new();
    for assume in [false, true] {
        let leaves = execute(&mut backend, &op("rhsdiv", X), assume);
        violations.extend(nonzero_violation(
            &format!("rhsdiv(X) assume={assume}"),
            &leaves,
        ));
    }
    assert_no_violation(&violations);
}

#[test]
fn a_solver_splits_a_requires_hook_shortcut_like_the_ground_run() {
    let mut backend = backend();
    if !backend.capabilities().smt {
        return;
    }
    let mut violations = Vec::new();
    for name in REQUIRES {
        let leaves = execute(&mut backend, &op(name, X), false);
        let stuck_at_zero = leaves.iter().any(|leaf| {
            leaf.depth == 0
                && leaf.reason == HaltReasonOutput::Stuck
                && leaf.text.contains(X_ZERO)
                && !leaf.text.contains(X_NONZERO)
        });
        let stepped = leaves
            .iter()
            .any(|leaf| leaf.depth == 1 && leaf.text.contains(X_NONZERO));
        if !stuck_at_zero || !stepped {
            violations.push(format!(
                "{name}(X): expected a Stuck leaf under X = 0 and a step under X =/=Int 0: \
                 {leaves:#?}"
            ));
        }
    }
    assert_no_violation(&violations);
}

/// Operations whose condition relies on the definedness of `10 /Int A`: `lt`, `enslt` and `nlt`
/// compare it with itself (`<=Int`, which the hook decides to `true` where it is defined, and
/// `<Int`, to `false`, so `notBool` of it is `true` there: each step states `X =/=Int 0`), and the
/// simplifier splits the conditions of `orx` and `andx` into a disjunction. `ltp`'s condition
/// only a solver decides (`a_condition_only_a_solver_decides_keeps_the_definedness_of_its_terms`).
const CONDITIONS: [&str; 5] = ["lt", "orx", "andx", "enslt", "nlt"];
/// Of those, the ones whose `requires` excludes `A = 0`.
const CONDITION_REQUIRES: [&str; 4] = ["lt", "orx", "andx", "nlt"];

#[test]
fn a_condition_keeps_the_definedness_of_its_terms() {
    let mut backend = backend();
    let mut violations = Vec::new();
    for name in CONDITIONS {
        for assume in [false, true] {
            let leaves = execute(&mut backend, &op(name, X), assume);
            violations.extend(nonzero_violation(
                &format!("{name}(X) assume={assume}"),
                &leaves,
            ));
        }
    }
    assert_no_violation(&violations);
}

#[test]
fn a_solver_splits_a_partial_requires_like_the_ground_run() {
    let mut backend = backend();
    if !backend.capabilities().smt {
        return;
    }
    let mut violations = Vec::new();
    for name in CONDITION_REQUIRES {
        let leaves = execute(&mut backend, &op(name, X), false);
        let stuck_at_zero = leaves.iter().any(|leaf| {
            leaf.depth == 0 && leaf.reason == HaltReasonOutput::Stuck && admits_zero(leaf)
        });
        let stepped = leaves
            .iter()
            .any(|leaf| leaf.depth == 1 && leaf.text.contains(X_NONZERO));
        if !stuck_at_zero || !stepped {
            violations.push(format!(
                "{name}(X): expected a Stuck remainder admitting X = 0 and a step under \
                 X =/=Int 0: {leaves:#?}"
            ));
        }
    }
    assert_no_violation(&violations);
}

/// `ltp`'s `requires 10 /Int A <=Int 10 /Int A +Int 1` holds wherever it is defined, and no hook
/// decides it (its operands differ): a solver does. A solver that gave `/Int` a value at `0`
/// would find it valid. Every leaf past the step implies `X =/=Int 0` ([`implies_nonzero`]: the
/// solver reads the atom with its operands' domains, so the leaf may state it through the atom)
/// and is refuted at `X = 0`, and the remainder admits `X = 0`, which ground execution on `0`
/// shows Stuck. Without a solver the step is Indeterminate.
#[test]
fn a_condition_only_a_solver_decides_keeps_the_definedness_of_its_terms() {
    let mut backend = backend();
    for assume in [false, true] {
        let leaves = execute(&mut backend, &op("ltp", X), assume);
        assert!(
            leaves
                .iter()
                .all(|leaf| leaf.depth == 0 || implies_nonzero(leaf))
                && (leaves.iter().any(|leaf| leaf.depth > 0)
                    || leaves
                        .iter()
                        .all(|leaf| leaf.reason == HaltReasonOutput::Indeterminate)),
            "ltp(X) assume={assume}: a leaf past the step does not imply X =/=Int 0, or neither \
             a step nor an Indeterminate halt: {leaves:#?}"
        );
        if backend.capabilities().smt {
            assert!(
                leaves.iter().any(|leaf| leaf.depth == 1)
                    && leaves.iter().all(|leaf| leaf.depth == 0
                        || (implies_nonzero(leaf) && refuted_at_zero(&mut backend, leaf)))
                    && leaves.iter().any(|leaf| leaf.depth == 0
                        && leaf.reason == HaltReasonOutput::Stuck
                        && admits_zero(leaf)),
                "ltp(X) assume={assume}: expected a Stuck remainder admitting X = 0 and a step \
                 refuted at X = 0: {leaves:#?}"
            );
        }
    }
    let ground = execute(&mut backend, &op("ltp", ZERO), false);
    assert!(
        matches!(ground.as_slice(), [leaf] if leaf.depth == 0
            && leaf.reason == HaltReasonOutput::Stuck),
        "ltp(0): expected one Stuck leaf at depth 0: {ground:#?}"
    );
}

/// `ltf`'s `requires 10 /Int A <Int 10 /Int A` is `false` wherever the quotient is defined and
/// `\bottom` elsewhere, so `true = (10 /Int A <Int 10 /Int A)` holds on no instance: the rule
/// never applies, in either solver profile, and the run is the initial state, Stuck, with no
/// constraint.
#[test]
fn a_strict_comparison_of_a_term_with_itself_never_holds() {
    let mut backend = backend();
    for argument in [X, ZERO] {
        for assume in [false, true] {
            let leaves = execute(&mut backend, &op("ltf", argument), assume);
            assert!(
                matches!(leaves.as_slice(), [leaf] if leaf.depth == 0
                    && leaf.reason == HaltReasonOutput::Stuck
                    && !leaf.text.contains("\\and")),
                "ltf({argument}) assume={assume}: expected one unconstrained Stuck leaf at depth \
                 0: {leaves:#?}"
            );
        }
    }
}

#[test]
fn a_ceil_free_requires_yields_the_same_leaves() {
    let mut backend = backend();
    let leaves = execute(&mut backend, &op("divok", X), false);
    if backend.capabilities().smt {
        // `X =/=Int 0` is the requires itself: the step carries it once and nothing else, and
        // the remainder is `X = 0`.
        assert!(
            matches!(leaves.as_slice(), [stuck, step]
                if stuck.depth == 0 && stuck.reason == HaltReasonOutput::Stuck
                    && step.depth == 1 && step.text.matches(X_NONZERO).count() == 1)
                || matches!(leaves.as_slice(), [step, stuck]
                if stuck.depth == 0 && stuck.reason == HaltReasonOutput::Stuck
                    && step.depth == 1 && step.text.matches(X_NONZERO).count() == 1),
            "divok(X): expected a step under X =/=Int 0 and a Stuck remainder: {leaves:#?}"
        );
    } else {
        // No solver decides `X =/=Int 0`.
        assert!(
            matches!(leaves.as_slice(), [leaf] if leaf.depth == 0
                && leaf.reason == HaltReasonOutput::Indeterminate),
            "divok(X): expected an Indeterminate requires: {leaves:#?}"
        );
    }
    let ground = execute(&mut backend, &op("divok", "\\dv{SortInt{}}(\"5\")"), false);
    assert!(
        matches!(ground.as_slice(), [leaf] if leaf.depth == 1
            && leaf.text.contains("Lblval{}(\\dv{SortInt{}}(\"2\"))")),
        "divok(5): expected one step to val(2): {ground:#?}"
    );
}

/// `f(X) => 1 requires 10 /Int X <=Int 10 /Int X` holds only on `X =/=Int 0`, so it rewrites
/// `f(X)` where that is known and leaves `f(X)` alone otherwise.
#[test]
fn an_equation_requires_keeps_the_definedness_of_its_terms() {
    let mut backend = backend();
    let one = "Lblval{}(\\dv{SortInt{}}(\"1\"))";
    let unevaluated = "Lblval{}(Lblf{}(X:SortInt{}))";
    for assume in [false, true] {
        let leaves = execute(&mut backend, &op("eqf", X), assume);
        assert!(
            leaves
                .iter()
                .any(|leaf| leaf.depth == 1 && leaf.text.contains(unevaluated))
                && !leaves.iter().any(|leaf| leaf.text.contains(one)),
            "eqf(X) assume={assume}: f(X) must stay unevaluated: {leaves:#?}"
        );
        // The rule's own `requires A =/=Int 0` needs a solver to be decided.
        if backend.capabilities().smt {
            let leaves = execute(&mut backend, &op("eqfk", X), assume);
            assert!(
                leaves
                    .iter()
                    .any(|leaf| leaf.depth == 1 && leaf.text.contains(one))
                    && !leaves.iter().any(|leaf| leaf.text.contains(unevaluated)),
                "eqfk(X) assume={assume}: f(X) must become 1 under X =/=Int 0: {leaves:#?}"
            );
        }
    }
}

/// `f(0)` is left unevaluated (its only equation needs `10 /Int 0` defined), so the ground
/// `requires f(0) <=Int f(0)` is undecided by evaluation and must reach any solver with
/// `\ceil(f(0))`: no step may happen without it.
#[test]
fn a_ground_condition_over_an_unevaluated_partial_term_keeps_its_obligation() {
    let mut backend = backend();
    for assume in [false, true] {
        let leaves = execute(&mut backend, &op("gnd", X), assume);
        assert!(
            leaves
                .iter()
                .all(|leaf| leaf.depth == 0 || leaf.text.contains("\\ceil")),
            "gnd(X) assume={assume}: a step dropped \\ceil(f(0)): {leaves:#?}"
        );
    }
}

#[test]
fn ground_zero_is_stuck_or_trivial() {
    let mut backend = backend();
    for name in HOOK_SHORTCUTS.into_iter().chain(CONDITIONS) {
        let leaves = execute(&mut backend, &op(name, ZERO), false);
        let expected = if REQUIRES.contains(&name) || CONDITION_REQUIRES.contains(&name) {
            HaltReasonOutput::Stuck
        } else {
            HaltReasonOutput::Trivial
        };
        assert!(
            matches!(leaves.as_slice(), [leaf] if leaf.depth == 0 && leaf.reason == expected),
            "{name}(0): expected one {expected:?} leaf at depth 0: {leaves:#?}"
        );
    }
}

/// A `#let` binds its argument through a generated lambda whose only equation equates the
/// application with the body, so a condition or right-hand side over `#let Y = A #in 10 /Int Y`
/// is defined exactly where `10 /Int A` is: its leaves must keep `X =/=Int 0` as the plain
/// operations `lt` and `rhsdiv` do. The instances `X = 0` do not step: `letlt(0)` is Stuck (the
/// `requires` is undefined, so the rule does not apply) and `letrhs(0)` is an undefined step
/// (Trivial), as is the symbolic `letrhs(X)` under `X = 0`.
///
/// Both builds' rule grammars parse `#let`, so these operations are compiled with and without
/// Z3 inference; only the solver-dependent test needs Z3.
mod generated_lambda {
    use super::*;

    const LET_RULES: &str = r#"  syntax Op ::= letlt(Int)  [symbol(letlt)]
              | letrhs(Int) [symbol(letrhs)]
  rule [letlt]:   seq(letlt(A), P) => P requires (#let Y = A #in 10 /Int Y) <=Int (#let Y = A #in 10 /Int Y)
  rule [letrhs]:  seq(letrhs(A), P) => seq(val(#let Y = A #in 10 /Int Y), P)
endmodule
"#;

    /// As the outer `backend`, over `SOURCE` extended by `LET_RULES`.
    fn backend() -> Backend {
        static KORE: shared::Shared<String> = shared::Shared::new();
        backend_over(&KORE.get(|| {
            let source = SOURCE
                .trim_end()
                .strip_suffix("endmodule")
                .expect("the probe source ends with its main module");
            compile(&format!("{source}{LET_RULES}"))
        }))
    }

    #[test]
    fn a_let_bound_partial_body_keeps_its_definedness() {
        let mut backend = backend();
        let mut violations = Vec::new();
        for name in ["letlt", "letrhs"] {
            for assume in [false, true] {
                let leaves = execute(&mut backend, &op(name, X), assume);
                violations.extend(nonzero_violation(
                    &format!("{name}(X) assume={assume}"),
                    &leaves,
                ));
            }
        }
        assert_no_violation(&violations);
    }

    #[test]
    fn a_solver_splits_a_let_bound_partial_requires_like_the_ground_run() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let leaves = execute(&mut backend, &op("letlt", X), false);
        assert!(
            leaves.iter().any(|leaf| leaf.depth == 0
                && leaf.reason == HaltReasonOutput::Stuck
                && admits_zero(leaf))
                && leaves
                    .iter()
                    .any(|leaf| leaf.depth == 1 && leaf.text.contains(X_NONZERO)),
            "letlt(X): expected a Stuck remainder admitting X = 0 and a step under X =/=Int 0: \
             {leaves:#?}"
        );
        let ground = execute(&mut backend, &op("letlt", ZERO), false);
        assert!(
            matches!(ground.as_slice(), [leaf] if leaf.depth == 0
                && leaf.reason == HaltReasonOutput::Stuck),
            "letlt(0): expected one Stuck leaf at depth 0: {ground:#?}"
        );
    }
}

/// A request's own constraints are read with the definedness of each atom stated where the atom
/// stands, an equivalence (`Admitted`), so k-rust decides nothing on the instances where a term
/// of the constraint is undefined as a solver that reads `/Int` as a total operation would.
///
/// In `pos(X, Y) /\ \not(X /Int Y >Int 5) /\ \not(X /Int Y <=Int 5)` each atom `\equals(true, b)`
/// is `\bottom` where `Y = 0`, so its negation holds there: the pattern denotes the `Y = 0`
/// instances of `pos(X, Y)`, on which the rule's `requires` is undefined, so they are stuck.
/// `\equals(X /Int Y, X /Int Y +Int 1)` holds exactly where both sides are undefined (`Y = 0`).
mod request_constraints {
    use k_rust::{
        backend::{
            Backend, BackendError, ExecuteRequest, HaltReasonOutput, ImplicationRequest,
            PatternRequest, ResultModalityOutput, SearchRequest,
        },
        kore::{ast::Pattern as KorePattern, parser::parse_pattern, printer::Printer},
    };
    use k_rust_backend::{
        definition::Admission, externalize, smt::Satisfiability, stop::StopCause,
        substitution::Substitution,
    };

    use super::{WireAnswers, shared};

    /// The probe definition of the request (`UNSATDEF`), named as `super::compile` expects.
    const SOURCE: &str = r#"module DEFPROBE-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Res ::= yes(Int) [symbol(yes)]
               | done() [symbol(done)]
               | pos(Int, Int) [symbol(pos)]
               | pos3(Int, Int, Int) [symbol(pos3)]
               | ens(Int, Int) [symbol(ens)]
               | rhs(Int, Int) [symbol(rhs)]
               | sti(Int) [symbol(sti)]
               | a() [symbol(a)] | b() [symbol(b)] | c() [symbol(c)]
endmodule

module DEFPROBE
  imports DEFPROBE-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> .K </k>

  rule [pos]: pos(X, Y) => yes(X /Int Y) requires X /Int Y >Int 0
  rule [pos3]: pos3(X, Y, _Z) => yes(X /Int Y) requires X /Int Y >Int 0
  rule [ens]: ens(X, Y) => done() ensures X /Int Y >Int 0
  rule [rhs]: rhs(X, Y) => yes(X /Int Y)
  rule [sti-a]: sti(I) => a() requires I >Int 5
  rule [sti-b]: sti(I) => b() requires I <=Int 5
  rule [sti-c]: sti(_) => c() [owise]
endmodule
"#;

    const SORT: &str = "SortGeneratedTopCell{}";
    const X: &str = "X:SortInt{}";
    const Y: &str = "Y:SortInt{}";

    fn backend() -> Backend {
        static KORE: shared::Shared<String> = shared::Shared::new();
        super::backend_over(&KORE.get(|| super::compile(SOURCE)))
    }

    fn top(program: &str) -> String {
        format!(
            "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortRes{{}}, SortKItem{{}}}}({program}), dotk{{}}())), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))"
        )
    }

    fn and(left: &str, right: &str) -> String {
        format!("\\and{{{SORT}}}({left}, {right})")
    }

    fn not(predicate: &str) -> String {
        format!("\\not{{{SORT}}}({predicate})")
    }

    fn holds(term: &str) -> String {
        format!("\\equals{{SortBool{{}}, {SORT}}}(\\dv{{SortBool{{}}}}(\"true\"), {term})")
    }

    fn int(value: i64) -> String {
        format!("\\dv{{SortInt{{}}}}(\"{value}\")")
    }

    fn quotient() -> String {
        format!("Lbl'UndsSlsh'Int'Unds'{{}}({X}, {Y})")
    }

    fn greater(left: &str, right: &str) -> String {
        format!("Lbl'Unds-GT-'Int'Unds'{{}}({left}, {right})")
    }

    fn at_most(left: &str, right: &str) -> String {
        format!("Lbl'Unds-LT-Eqls'Int'Unds'{{}}({left}, {right})")
    }

    fn pos() -> String {
        top(&format!("Lblpos{{}}({X}, {Y})"))
    }

    /// `\not(X /Int Y >Int 5) /\ \not(X /Int Y <=Int 5)`, which holds exactly where `Y = 0`.
    fn negated_atoms() -> String {
        and(
            &not(&holds(&greater(&quotient(), &int(5)))),
            &not(&holds(&at_most(&quotient(), &int(5)))),
        )
    }

    /// `\equals(X /Int Y, X /Int Y +Int 1)`, which holds exactly where `Y = 0`.
    fn undefined_equality() -> String {
        format!(
            "\\equals{{SortInt{{}}, {SORT}}}({}, Lbl'UndsPlus'Int'Unds'{{}}({}, {}))",
            quotient(),
            quotient(),
            int(1)
        )
    }

    /// The caller pattern: `pos(X, Y)` under [`negated_atoms`].
    fn caller_pattern() -> String {
        and(&pos(), &negated_atoms())
    }

    fn parse(text: &str) -> KorePattern {
        parse_pattern(text).unwrap()
    }

    fn print(pattern: &KorePattern) -> String {
        Printer::compact().print_pattern(pattern)
    }

    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "the payload is read through Debug in a failure message"
    )]
    enum ProbeError {
        Backend(BackendError),
        Stop(StopCause),
    }

    impl From<BackendError> for ProbeError {
        fn from(error: BackendError) -> Self {
            Self::Backend(error)
        }
    }

    impl From<StopCause> for ProbeError {
        fn from(cause: StopCause) -> Self {
            Self::Stop(cause)
        }
    }

    /// The solver's answer on the constraints of `pattern` as a client reads them back:
    /// admitted, internalized, and given to `is_sat`.
    fn satisfiability(backend: &mut Backend, pattern: &KorePattern) -> String {
        backend
            .with_solver(None, |definition, solver| -> Result<String, ProbeError> {
                let internal = definition
                    .admit_unverified(pattern, &[])
                    .internalize_pattern()
                    .map_err(|error| BackendError::new(error.to_string()))?;
                if internal.constraints.is_empty() {
                    return Ok("no constraints".into());
                }
                Ok(
                    match solver.is_sat(&internal.constraints, &Substitution::new()) {
                        Ok(Ok(Satisfiability::Sat)) => "sat".into(),
                        Ok(Ok(Satisfiability::Unsat)) => "unsat".into(),
                        Ok(Ok(Satisfiability::Unknown(reason))) => format!("unknown {reason}"),
                        Ok(Err(error)) => format!("error {error:?}"),
                        Err(stop) => {
                            stop.forgo_refinement();
                            "stopped".into()
                        }
                    },
                )
            })
            .unwrap()
    }

    struct Leaf {
        depth: u64,
        reason: HaltReasonOutput,
        state: KorePattern,
    }

    impl std::fmt::Debug for Leaf {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                formatter,
                "depth {} {:?}: {}",
                self.depth,
                self.reason,
                print(&self.state)
            )
        }
    }

    fn execute(backend: &mut Backend, pattern: &str, assume_state_defined: bool) -> Vec<Leaf> {
        backend
            .execute_kore(ExecuteRequest {
                assume_state_defined,
                result_modality: ResultModalityOutput::PathSet,
                max_depth: Some(4),
                ..ExecuteRequest::new(parse(pattern))
            })
            .unwrap()
            .leaves
            .into_iter()
            .map(|leaf| Leaf {
                depth: leaf.depth,
                reason: leaf.reason,
                state: leaf.state.clone(),
            })
            .collect()
    }

    fn implies_bottom(backend: &mut Backend, antecedent: &str) -> String {
        backend
            .implies_answer(ImplicationRequest::new(
                parse(antecedent),
                parse(&format!("\\bottom{{{SORT}}}()")),
            ))
            .unwrap()["status"]
            .as_str()
            .expect("a status")
            .to_owned()
    }

    /// `pattern` executed with both `assume_state_defined` values is one Stuck leaf at depth 0
    /// whose constraints the solver finds satisfiable.
    fn assert_one_stuck_initial_leaf(backend: &mut Backend, case: &str, pattern: &str) {
        for assume in [false, true] {
            let leaves = execute(backend, pattern, assume);
            let [leaf] = leaves.as_slice() else {
                panic!("{case} assume={assume}: expected one leaf: {leaves:#?}");
            };
            assert!(
                leaf.depth == 0 && leaf.reason == HaltReasonOutput::Stuck,
                "{case} assume={assume}: expected a Stuck leaf at depth 0: {leaves:#?}"
            );
            let answer = satisfiability(backend, &leaf.state);
            assert_eq!(answer, "sat", "{case} assume={assume}: {leaves:#?}");
        }
    }

    #[test]
    fn a_negated_partial_atom_in_the_request_keeps_its_undefined_instances() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        assert_one_stuck_initial_leaf(&mut backend, "caller pattern", &caller_pattern());
    }

    #[test]
    fn the_same_request_searched_returns_its_stuck_state() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let response = backend
            .search_kore(SearchRequest::new(parse(&caller_pattern())))
            .unwrap();
        assert!(
            response.states.len() == 1 && response.incomplete.is_empty(),
            "expected one final state and no incomplete entry: {response:#?}"
        );
        let state: KorePattern = response.states[0].state.clone();
        assert!(
            response.states[0].depth == 0 && print(&state).contains("Lblpos{}"),
            "expected the stuck pos(X, Y): {}",
            print(&state)
        );
    }

    #[test]
    fn an_implication_from_a_negated_partial_atom_is_not_vacuously_valid() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let status = implies_bottom(&mut backend, &caller_pattern());
        assert_ne!(status, "valid", "pos(X, Y) has instances where Y = 0");
        // Control: `yes(X /Int Y)` is undefined exactly where the constraints hold.
        let control = and(
            &top(&format!("Lblyes{{}}({})", quotient())),
            &negated_atoms(),
        );
        assert_eq!(implies_bottom(&mut backend, &control), "valid");
    }

    #[test]
    fn simplify_keeps_a_request_with_a_negated_partial_atom() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let simplified = backend
            .simplify_kore(None, &parse(&caller_pattern()), Admission::Unverified)
            .unwrap()
            .value;
        assert!(
            !matches!(simplified, KorePattern::Bottom { .. }),
            "the pattern has instances where Y = 0: {}",
            print(&simplified)
        );
    }

    /// The value the model `model` gives the variable `name`, from its substitution's
    /// equalities.
    fn model_value(model: &serde_json::Value, name: &str) -> Option<String> {
        let substitution = model.get("substitution")?;
        let term = &substitution["term"];
        let equalities = match term["tag"].as_str() {
            Some("And") => term["patterns"].as_array()?.clone(),
            _ => vec![term.clone()],
        };
        equalities
            .iter()
            .find(|equality| equality["first"]["name"] == name)
            .and_then(|equality| equality["second"]["value"].as_str().map(str::to_owned))
    }

    /// The negated atoms hold exactly where `Y = 0`. `X /Int Y`'s domain is the closed
    /// `Y =/=Int 0` of `INT`'s ceil equation, so the query is exact (GAP K29) and its model
    /// is a K valuation: `get-model` gives one with `Y = 0`.
    #[test]
    fn get_model_of_a_negated_partial_atom_gives_its_undefined_instance() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        for (case, pattern) in [
            ("pattern", caller_pattern()),
            ("predicate", negated_atoms()),
        ] {
            let model = backend
                .model_answer(PatternRequest::new(parse(&pattern)))
                .unwrap();
            assert_eq!(model["satisfiable"], "sat", "{case}: {model:?}");
            assert_eq!(
                model_value(&model, "Y").as_deref(),
                Some("0"),
                "{case}: {model:?}"
            );
        }
    }

    #[test]
    fn a_request_equality_of_two_undefined_terms_holds_where_both_are_undefined() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let pattern = and(&pos(), &undefined_equality());
        assert_one_stuck_initial_leaf(&mut backend, "pos(X, Y) /\\ X/Y = X/Y + 1", &pattern);
        let status = implies_bottom(&mut backend, &pattern);
        assert_ne!(status, "valid", "pos(X, Y) has instances where Y = 0");
    }

    /// The one request route that internalizes outside `Admitted`: the argument of a `\not`
    /// consequent. `pos(X, Y)` and `pos(X, Y) /\ X/Y = X/Y + 1` share the instances `Y = 0`, so
    /// `pos(X, Y) -> \not(pos(X, Y) /\ X/Y = X/Y + 1)` is not valid.
    #[test]
    fn a_negated_consequent_with_a_request_equality_is_not_vacuously_valid() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let consequent = not(&and(&pos(), &undefined_equality()));
        let result = backend
            .implies_answer(ImplicationRequest::new(parse(&pos()), parse(&consequent)))
            .unwrap();
        assert_ne!(result["status"], "valid", "{result:?}");
    }

    #[test]
    fn a_positive_partial_atom_in_the_request_leaves_no_empty_remainder() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let pattern = and(&pos(), &holds(&greater(&quotient(), &int(0))));
        for assume in [false, true] {
            let leaves = execute(&mut backend, &pattern, assume);
            assert!(
                matches!(leaves.as_slice(), [leaf] if leaf.depth == 1
                    && print(&leaf.state).contains("Lblyes{}")),
                "assume={assume}: expected the one step to yes(X /Int Y): {leaves:#?}"
            );
        }
    }

    /// Admitting a leaf a run printed gives internal constraints that admitting their printed
    /// form again leaves unchanged: the definedness-explicit form is a fixed point.
    #[test]
    fn a_printed_leaf_admits_back_to_its_own_constraints() {
        let mut backend = backend();
        let mut programs = ["pos", "ens", "rhs"]
            .map(|name| top(&format!("Lbl{name}{{}}({X}, {Y})")))
            .to_vec();
        programs.push(top(&format!("Lblsti{{}}({})", quotient())));
        programs.push(caller_pattern());
        programs.push(and(&pos(), &undefined_equality()));
        programs.push(and(&pos(), &holds(&greater(&quotient(), &int(0)))));
        let mut checked = 0;
        for program in &programs {
            for assume in [false, true] {
                for leaf in execute(&mut backend, program, assume) {
                    // An empty leaf has no term to admit.
                    if matches!(leaf.state, KorePattern::Bottom { .. }) {
                        continue;
                    }
                    let (first, second) = backend
                        .with_solver(None, |definition, _| -> Result<_, ProbeError> {
                            let admit = |pattern: &KorePattern| {
                                definition
                                    .admit_unverified(pattern, &[])
                                    .internalize_pattern()
                                    .map_err(|error| BackendError::new(error.to_string()))
                            };
                            let first = admit(&leaf.state)?;
                            let second = admit(&externalize::constrained_pattern(&first))?;
                            Ok((
                                format!("{:?}", first.constraints),
                                format!("{:?}", second.constraints),
                            ))
                        })
                        .unwrap();
                    assert_eq!(first, second, "{leaf:?}");
                    checked += 1;
                }
            }
        }
        assert!(checked >= programs.len(), "{checked}");
    }

    /// GAP K40: a set variable denotes any set of elements, and the simplifier and the solver
    /// read each term as denoting at most one. With `P = Q = {true, false}`, `c = @P /\ @Q` is
    /// `{true, false}`, so `true = notBool c` is false, while `kore-simplify` gave the rewrite
    /// `\not(true = c)` beside it, which is true; and with `g = c andBool true`,
    /// `⌈g⌉ /\ ⌈notBool c⌉ /\ \not(true = g) /\ \not(true = notBool c)` has that instance,
    /// though get-model answered `Unsat`. Every route refuses such a request, naming the
    /// variable; the same request over element variables is answered.
    #[test]
    fn a_request_holding_a_free_set_variable_is_refused_on_every_route() {
        let mut backend = backend();
        for (p, q, refused) in [("@P", "@Q", true), ("P", "Q", false)] {
            let c = format!("\\and{{SortBool{{}}}}({p}:SortBool{{}}, {q}:SortBool{{}})");
            let n = format!("LblnotBool'Unds'{{}}({c})");
            let g = format!("Lbl'Unds'andBool'Unds'{{}}({c}, \\dv{{SortBool{{}}}}(\"true\"))");
            let ceil = |term: &str| format!("\\ceil{{SortBool{{}}, {SORT}}}({term})");
            let model = and(
                &pos(),
                &and(
                    &and(&ceil(&g), &ceil(&n)),
                    &and(&not(&holds(&g)), &not(&holds(&n))),
                ),
            );
            let simplified = and(&pos(), &not(&holds(&n)));
            let outcome = |result: Result<(), BackendError>| match result {
                Ok(()) => false,
                Err(error) => {
                    assert!(error.to_string().contains("set variable `@P`"), "{error}");
                    true
                }
            };
            let simplify = backend
                .simplify_kore(None, &parse(&simplified), Admission::Unverified)
                .map(drop);
            assert_eq!(outcome(simplify), refused, "simplify {p}");
            let implies = backend
                .implies_answer(ImplicationRequest::new(parse(&simplified), parse(&pos())))
                .map(drop);
            assert_eq!(outcome(implies), refused, "implies {p}");
            let implied = backend
                .implies_answer(ImplicationRequest::new(parse(&pos()), parse(&simplified)))
                .map(drop);
            assert_eq!(outcome(implied), refused, "implies, consequent {p}");
            let execute = backend
                .execute_kore(ExecuteRequest::new(parse(&simplified)))
                .map(drop);
            assert_eq!(outcome(execute), refused, "execute {p}");
            if backend.capabilities().smt {
                let model = backend.model_answer(PatternRequest::new(parse(&model)));
                if refused {
                    assert!(outcome(model.map(drop)), "get-model {p}");
                } else {
                    let model = model.unwrap();
                    assert_eq!(model["satisfiable"], "unsat", "{model:?}");
                }
            }
        }
    }

    const Z: &str = "Z:SortInt{}";
    const W: &str = "W:SortInt{}";

    fn equals(left: &str, right: &str) -> String {
        format!("\\equals{{SortInt{{}}, {SORT}}}({left}, {right})")
    }

    fn times_zero(term: &str) -> String {
        format!("Lbl'UndsStar'Int'Unds'{{}}({term}, {})", int(0))
    }

    fn pos3() -> String {
        top(&format!("Lblpos3{{}}({X}, {Y}, {Z})"))
    }

    /// `\not(X /Int Z *Int 0 = X /Int Y *Int 0)` beside `\not(Z = 0)`, which shows its left side
    /// defined: where `Z` is 1 and `Y` is 0 the left side is 0 and the right side undefined, so
    /// the equality is false and its negation holds.
    fn one_side_shown() -> String {
        and(
            &not(&equals(Z, &int(0))),
            &not(&equals(
                &times_zero(&format!("Lbl'UndsSlsh'Int'Unds'{{}}({X}, {Z})")),
                &times_zero(&quotient()),
            )),
        )
    }

    /// An equality of which only one side is shown defined by the conjuncts beside it is stated
    /// in its faithful form, so `pos3(X, Y, Z)` under [`one_side_shown`] keeps its stuck
    /// instances where `Z` is 1 and `Y` is 0 on every route: alone, under a disjunction, and as
    /// the argument of a `\not` consequent.
    #[test]
    fn an_equality_with_one_side_shown_defined_keeps_its_undefined_instances() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let pattern = and(&pos3(), &one_side_shown());
        assert_ne!(implies_bottom(&mut backend, &pattern), "valid");
        assert_one_stuck_initial_leaf(&mut backend, "pos3 under one side shown", &pattern);
        let simplified = backend
            .simplify_kore(None, &parse(&pattern), Admission::Unverified)
            .unwrap()
            .value;
        assert!(
            !matches!(simplified, KorePattern::Bottom { .. }),
            "{}",
            print(&simplified)
        );
        // The negated equality holds exactly where `Z` is nonzero and `Y` is 0, and the query
        // is exact (GAP K29): its model is such an instance.
        let model = backend
            .model_answer(PatternRequest::new(parse(&pattern)))
            .unwrap();
        assert_eq!(model["satisfiable"], "sat", "{model:?}");
        assert_eq!(model_value(&model, "Y").as_deref(), Some("0"), "{model:?}");
        assert_ne!(model_value(&model, "Z").as_deref(), Some("0"), "{model:?}");
        // Under a disjunction: the instances where `Z` is 1 and `Y` is 0 lie outside `Y = 5`.
        let five = equals(Y, &int(5));
        let disjunction = and(
            &pos3(),
            &format!("\\or{{{SORT}}}({five}, {})", one_side_shown()),
        );
        let result = backend
            .implies_answer(ImplicationRequest::new(
                parse(&disjunction),
                parse(&and(&pos3(), &five)),
            ))
            .unwrap();
        assert_ne!(result["status"], "valid", "{result:?}");
        // As the argument of a `\not` consequent: `pos3(X, 0, 1)` lies inside it.
        let instance = and(&and(&pos3(), &equals(Y, &int(0))), &equals(Z, &int(1)));
        let result = backend
            .implies_answer(ImplicationRequest::new(
                parse(&instance),
                parse(&not(&pattern)),
            ))
            .unwrap();
        assert_ne!(result["status"], "valid", "{result:?}");
    }

    /// `X /Int D ==Int 3` is undefined exactly where `D` is 0, so
    /// `\not(true = X /Int D ==Int 3) /\ \not(false = X /Int D ==Int 3)` holds exactly there.
    fn undefined_only(divisor: &str) -> String {
        let atom = format!(
            "Lbl'UndsEqlsEqls'Int'Unds'{{}}(Lbl'UndsSlsh'Int'Unds'{{}}({X}, {divisor}), {})",
            int(3)
        );
        and(
            &not(&holds(&atom)),
            &not(&format!(
                "\\equals{{SortBool{{}}, {SORT}}}(\\dv{{SortBool{{}}}}(\"false\"), {atom})"
            )),
        )
    }

    /// Requests with instances, each of which a solver that read `/Int` as a total operation
    /// found empty: a quantifier over the partial term, a guard beside a binder that shadows its
    /// variable, implications whose premises are undefined atoms, and an equality over two
    /// different partial terms.
    #[test]
    fn requests_over_quantifiers_implications_and_two_partial_terms_are_not_vacuously_valid() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let premise = |atom: &str| format!("\\implies{{{SORT}}}({atom}, {})", equals(Y, &int(1)));
        let quotient_is_three =
            format!("Lbl'UndsEqlsEqls'Int'Unds'{{}}({}, {})", quotient(), int(3));
        let cases = [
            (
                "a guard beside a binder that shadows it",
                and(
                    &and(&pos(), &not(&equals(W, &int(0)))),
                    &format!("\\exists{{{SORT}}}({W}, {})", undefined_only(W)),
                ),
            ),
            (
                "a universal over the partial term",
                and(
                    &pos(),
                    &format!("\\forall{{{SORT}}}({W}, {})", not(&equals(W, &quotient()))),
                ),
            ),
            (
                "implications with undefined premises",
                and(
                    &and(
                        &and(&pos(), &premise(&holds(&quotient_is_three))),
                        &premise(&format!(
                            "\\equals{{SortBool{{}}, {SORT}}}(\\dv{{SortBool{{}}}}(\"false\"), {quotient_is_three})"
                        )),
                    ),
                    &equals(Y, &int(0)),
                ),
            ),
            (
                "an equality over two different partial terms",
                and(
                    &pos3(),
                    &not(&equals(
                        &times_zero(&format!("Lbl'UndsSlsh'Int'Unds'{{}}({X}, {Z})")),
                        &times_zero(&quotient()),
                    )),
                ),
            ),
        ];
        let wrong = cases
            .iter()
            .filter_map(|(case, antecedent)| {
                let status = implies_bottom(&mut backend, antecedent);
                (status == "valid").then(|| format!("{case}: {status}"))
            })
            .collect::<Vec<_>>();
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    /// A term-level `\and` denotes the intersection of its operands, `\bottom` where they differ,
    /// so an atom over one owes the equality of its operands beside their own definedness
    /// (`Z /\ W` of two variables is empty unless `Z = W`). Such a request is admitted with that
    /// obligation stated where the atom stands (GAP K30): under the negation here, so the
    /// pattern keeps its instances where `Z` and `W` differ and is not shown empty.
    #[test]
    fn a_request_atom_over_a_term_conjunction_keeps_its_undefined_instances() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let intersection = format!(
            "Lbl'UndsPlus'Int'Unds'{{}}(\\and{{SortInt{{}}}}({Z}, {W}), {})",
            int(0)
        );
        let pattern = and(&pos3(), &not(&equals(&intersection, &int(0))));
        assert_ne!(implies_bottom(&mut backend, &pattern), "valid");
    }

    /// GAP K36: an atom over an Int `\and` is decided by the solver. With `l = Z +Int 1` and
    /// `r = W *Int 2`, `(l /\ r) >Int 0` holds exactly where `l = r` and `l > 0`: elsewhere the
    /// intersection is `\bottom`, and so is the comparison. Admission states `l = r` beside the
    /// atom, which the simplifier cannot use as a substitution, so the solver reads the
    /// conjunction: as defined exactly where `l = r` (its domain plan) with `l`'s value there. So
    /// the atom implies `l > 0`, follows from `l = r /\ l > 0`, and its negation beside `l = r`
    /// implies `\not(l > 0)` and beside `l > 0` implies `l =/= r`; `l > 0` alone does not imply
    /// it. Before GAP K36 the solver had no translation of a non-Boolean `\and`
    /// (`MayDenoteSeveral`), and each of these was `unknown`.
    #[test]
    fn a_request_atom_over_an_integer_term_conjunction_is_decided_by_its_definedness() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let positive =
            |term: &str| holds(&format!("Lbl'Unds-GT-'Int'Unds'{{}}({term}, {})", int(0)));
        let l = format!("Lbl'UndsPlus'Int'Unds'{{}}({Z}, {})", int(1));
        let r = format!("Lbl'UndsStar'Int'Unds'{{}}({W}, {})", int(2));
        let atom = positive(&format!("\\and{{SortInt{{}}}}({l}, {r})"));
        let mut implies = |antecedent: &str, consequent: &str| {
            backend
                .implies_answer(ImplicationRequest::new(
                    parse(&and(&pos3(), antecedent)),
                    parse(&and(&pos3(), consequent)),
                ))
                .map(|result| result["status"].as_str().expect("a status").to_owned())
        };
        for (case, antecedent, consequent) in [
            ("the atom implies l > 0", atom.clone(), positive(&l)),
            (
                "l = r and l > 0 imply the atom",
                and(&equals(&l, &r), &positive(&l)),
                atom.clone(),
            ),
            (
                "its negation beside l = r implies not l > 0",
                and(&not(&atom), &equals(&l, &r)),
                not(&positive(&l)),
            ),
            (
                "its negation beside l > 0 implies l =/= r",
                and(&not(&atom), &positive(&l)),
                not(&equals(&l, &r)),
            ),
        ] {
            let status = implies(&antecedent, &consequent);
            assert_eq!(status.as_deref().ok(), Some("valid"), "{case}: {status:?}");
        }
        let status = implies(&positive(&l), &atom);
        assert_ne!(status.as_deref().ok(), Some("valid"), "{status:?}");
    }

    /// GAP K30: `B /\ true ==Bool true` holds exactly where `B` is `true`, where the intersection
    /// is `true`; elsewhere the intersection is `\bottom` and the atom is false. A request with
    /// it is admitted, and `implies_json` decides it as `B = true` both ways, and its negation as
    /// `B = false` both ways: since GAP K35 the solver reads the intersection as defined exactly
    /// where `B = true` (its sides' equality) with `B`'s value there, so the negation, which
    /// holds exactly where the intersection is undefined, implies `B = false` (before, the
    /// solver read the intersection and its definedness as opaque, and that query was
    /// `unknown`).
    #[test]
    fn a_request_atom_over_a_boolean_term_conjunction_is_decided_by_its_definedness() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let atom = holds(
            r#"Lbl'UndsEqlsEqls'Bool'Unds'{}(\and{SortBool{}}(B:SortBool{}, \dv{SortBool{}}("true")), \dv{SortBool{}}("true"))"#,
        );
        let is = |value: &str| {
            format!(
                "\\equals{{SortBool{{}}, {SORT}}}(B:SortBool{{}}, \\dv{{SortBool{{}}}}(\"{value}\"))"
            )
        };
        let mut implies = |antecedent: &str, consequent: &str| {
            backend
                .implies_answer(ImplicationRequest::new(
                    parse(&and(&pos(), antecedent)),
                    parse(&and(&pos(), consequent)),
                ))
                .map(|result| result["status"].as_str().expect("a status").to_owned())
        };
        for (case, antecedent, consequent) in [
            ("the atom implies B = true", atom.clone(), is("true")),
            ("B = true implies the atom", is("true"), atom.clone()),
            ("B = false implies its negation", is("false"), not(&atom)),
            ("its negation implies B = false", not(&atom), is("false")),
        ] {
            let status = implies(&antecedent, &consequent);
            assert_eq!(status.as_deref().ok(), Some("valid"), "{case}: {status:?}");
        }
        let status = implies(&is("false"), &atom);
        assert_ne!(status.as_deref().ok(), Some("valid"), "{status:?}");
    }

    /// An `\equals` whose operands are not both terms would be read as the `\iff` of its
    /// operands taken as predicates, with a term read as `t = true`. That is not what
    /// `\equals(B1 /\ B2, false)` (the intersection of two Boolean values, `\bottom` where they
    /// differ) or `\equals(B, \top)` (false, since `Bool` has two elements) mean, so in both
    /// builds such a request is refused, by `execute_kore`, `simplify_kore` and `implies_json`
    /// alike.
    #[test]
    fn a_request_that_equates_a_term_read_as_a_predicate_is_refused() {
        let mut backend = backend();
        let boolean =
            |left: &str, right: &str| format!("\\equals{{SortBool{{}}, {SORT}}}({left}, {right})");
        let (b1, b2) = ("B1:SortBool{}", "B2:SortBool{}");
        let (yes, no) = ("\\dv{SortBool{}}(\"true\")", "\\dv{SortBool{}}(\"false\")");
        let cases = [
            (
                "an intersection equated to false",
                and(
                    &and(&and(&pos(), &boolean(b1, yes)), &boolean(b2, no)),
                    &not(&boolean(&format!("\\and{{SortBool{{}}}}({b1}, {b2})"), no)),
                ),
            ),
            (
                "a variable equated to top",
                and(&pos(), &boolean(b1, "\\top{SortBool{}}()")),
            ),
        ];
        let refused = |result: Result<String, BackendError>| {
            result.is_err_and(|error| error.message().contains("cannot be read faithfully"))
        };
        for (case, pattern) in cases {
            let implies = backend
                .implies_answer(ImplicationRequest::new(
                    parse(&pattern),
                    parse(&format!("\\bottom{{{SORT}}}()")),
                ))
                .map(|result| result["status"].as_str().expect("a status").to_owned());
            let execute = backend
                .execute_kore(ExecuteRequest::new(parse(&pattern)))
                .map(|result| format!("{} leaves", result.leaves.len()));
            let simplify = backend
                .simplify_kore(None, &parse(&pattern), Admission::Unverified)
                .map(|result| result.value.to_string());
            for (route, result) in [
                ("implies", implies),
                ("execute", execute),
                ("simplify", simplify),
            ] {
                let shown = format!("{result:?}");
                assert!(refused(result), "{case}, {route}: {shown}");
            }
        }
    }

    /// An alias applied in a request is read as its body. With `both(X, Y) := X /\ Y` and
    /// `eqfalse(X, Y) := \equals(X /\ Y, false)` added to the definition, a request whose alias
    /// unfolds to an `\equals` that reads a term as a predicate is refused by `simplify_kore` and
    /// `get_model_json`, the routes that accept aliases, as the unfolded request is.
    #[test]
    fn a_request_whose_alias_unfolds_to_a_term_read_as_a_predicate_is_refused() {
        static KORE: shared::Shared<String> = shared::Shared::new();
        let kore = KORE.get(|| {
            use k_rust::kore::{
                ast::Sentence,
                parser::{parse_definition, parse_sentence},
                printer::Printer,
            };
            let aliases = [
                r#"alias both{}(SortBool{}, SortBool{}) : SortBool{} where both{}(X:SortBool{}, Y:SortBool{}) := \and{SortBool{}}(X:SortBool{}, Y:SortBool{}) []"#,
                r#"alias eqfalse{R}(SortBool{}, SortBool{}) : R where eqfalse{R}(X:SortBool{}, Y:SortBool{}) := \equals{SortBool{}, R}(\and{SortBool{}}(X:SortBool{}, Y:SortBool{}), \dv{SortBool{}}("false")) []"#,
            ];
            // The aliases go after the main module's imports: an import follows no declaration
            // of its module (kore-syntax.md, "Validity", 6b).
            let mut definition = parse_definition(&super::compile(SOURCE)).unwrap();
            let module = definition
                .modules
                .iter_mut()
                .find(|module| module.name == "DEFPROBE")
                .expect("the main module");
            let imports = module
                .sentences
                .iter()
                .take_while(|sentence| matches!(sentence, Sentence::Import { .. }))
                .count();
            for (offset, alias) in aliases.into_iter().enumerate() {
                module
                    .sentences
                    .insert(imports + offset, parse_sentence(alias).unwrap());
            }
            Printer::compact().print_definition(&definition)
        });
        let mut backend = super::backend_over(&kore);
        let boolean =
            |left: &str, right: &str| format!("\\equals{{SortBool{{}}, {SORT}}}({left}, {right})");
        let (b1, b2) = ("B1:SortBool{}", "B2:SortBool{}");
        let (yes, no) = ("\\dv{SortBool{}}(\"true\")", "\\dv{SortBool{}}(\"false\")");
        let facts = and(&and(&pos(), &boolean(b1, yes)), &boolean(b2, no));
        for (case, constraint) in [
            (
                "an alias for the intersection",
                not(&boolean(&format!("both{{}}({b1}, {b2})"), no)),
            ),
            (
                "an alias for the equality",
                not(&format!("eqfalse{{{SORT}}}({b1}, {b2})")),
            ),
        ] {
            let pattern = and(&facts, &constraint);
            let simplify = backend
                .simplify_kore(None, &parse(&pattern), Admission::Unverified)
                .map(|result| result.value.to_string());
            let mut routes = vec![("simplify", simplify)];
            // Without a solver `get_model_json` answers no request.
            if backend.capabilities().smt {
                let model = backend
                    .model_answer(PatternRequest::new(parse(&pattern)))
                    .map(|result| format!("{result:?}"));
                routes.push(("get_model", model));
            }
            for (route, result) in routes {
                let shown = format!("{result:?}");
                assert!(
                    result
                        .is_err_and(|error| error.message().contains("cannot be read faithfully")),
                    "{case}, {route}: {shown}"
                );
            }
        }
    }

    /// A leaf's halt and the rules its path applied, as a ground run that reaches it reports
    /// them: depth, reason, the unique ids of its rewrite steps, and the rule of a `Trivial`
    /// halt.
    #[derive(Debug, PartialEq)]
    struct Route {
        depth: u64,
        reason: HaltReasonOutput,
        rewrites: Vec<String>,
        rule_id: Option<String>,
    }

    fn routes(
        backend: &mut Backend,
        pattern: &str,
        assume_state_defined: bool,
    ) -> Vec<(Route, KorePattern)> {
        backend
            .execute_kore(ExecuteRequest {
                assume_state_defined,
                result_modality: ResultModalityOutput::PathSet,
                max_depth: Some(4),
                ..ExecuteRequest::new(parse(pattern))
            })
            .unwrap()
            .leaves
            .into_iter()
            .map(|leaf| {
                let rewrites = leaf
                    .trace
                    .iter()
                    .map(|entry| serde_json::to_value(entry).unwrap())
                    .filter(|entry| entry["kind"] == "rewrite")
                    .map(|entry| entry["uniqueId"].as_str().unwrap().to_owned())
                    .collect();
                (
                    Route {
                        depth: leaf.depth,
                        reason: leaf.reason,
                        rewrites,
                        rule_id: leaf.rule_id.clone(),
                    },
                    leaf.state.clone(),
                )
            })
            .collect()
    }

    /// Whether `pattern` holds an application of `/Int`.
    fn holds_quotient(pattern: &KorePattern) -> bool {
        print(pattern).contains("Lbl'UndsSlsh'Int'Unds'{}")
    }

    /// The atoms over a quotient in the constraints of the printed leaf `state` that are not in
    /// definedness-explicit form (docs/compatibility.md, "Solver decisions over partial
    /// operations"): neither a conjunct of a conjunction enclosing them that also holds `guard`
    /// (the leaf's top-level constraints count as one conjunction), nor a top-level equality
    /// whose other side is a domain value or a variable, such as `true = X /Int Y >Int 0`, which
    /// holds only where the quotient is defined.
    fn unguarded_atoms(state: &KorePattern, guard: &str) -> Vec<String> {
        fn shown(pattern: &KorePattern) -> bool {
            matches!(
                pattern,
                KorePattern::DomainValue { .. } | KorePattern::Variable(_)
            )
        }
        fn visit(
            pattern: &KorePattern,
            guard: &str,
            guarded: bool,
            top: bool,
            found: &mut Vec<String>,
        ) {
            match pattern {
                KorePattern::Equals { left, right, .. }
                    if (holds_quotient(left) || holds_quotient(right))
                        && !guarded
                        && !(top && (shown(left) || shown(right))) =>
                {
                    found.push(print(pattern));
                }
                KorePattern::And { arguments, .. } => {
                    let guarded =
                        guarded || arguments.iter().any(|argument| print(argument) == guard);
                    for argument in arguments {
                        visit(argument, guard, guarded, top, found);
                    }
                }
                KorePattern::Or { arguments, .. } => {
                    for argument in arguments {
                        visit(argument, guard, guarded, false, found);
                    }
                }
                KorePattern::Not { argument, .. } => visit(argument, guard, guarded, false, found),
                KorePattern::Exists { body, .. } | KorePattern::Forall { body, .. } => {
                    visit(body, guard, guarded, false, found);
                }
                KorePattern::Implies { left, right, .. } | KorePattern::Iff { left, right, .. } => {
                    visit(left, guard, guarded, false, found);
                    visit(right, guard, guarded, false, found);
                }
                _ => {}
            }
        }
        let mut found = Vec::new();
        visit(state, guard, false, true, &mut found);
        found
    }

    /// With `assume_state_defined: true` the subject `sti(X /Int Y)` is assumed defined, so
    /// `Y =/=Int 0` holds on every instance, and on each of them `X /Int Y >Int 5` or
    /// `X /Int Y <=Int 5` holds: the `owise` rule `sti-c` applies to none. The conditions of
    /// `sti-a` and `sti-b` are decided knowing the assumption, and so is the remainder they leave
    /// to `sti-c`; without it, `\not(true = X /Int Y >Int 5) /\ \not(true = X /Int Y <=Int 5)`
    /// is satisfiable at `Y = 0` alone, where the subject is `\bottom`. Without the assumption
    /// the run states `Y =/=Int 0` itself and the same two leaves remain.
    #[test]
    fn an_owise_rule_takes_no_instance_the_assumed_definedness_excludes() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        let program = top(&format!("Lblsti{{}}({})", quotient()));
        for assume in [false, true] {
            let reached = routes(&mut backend, &program, assume)
                .into_iter()
                .map(|(route, state)| (route.depth, print(&state)))
                .collect::<Vec<_>>();
            assert!(
                reached.len() == 2
                    && reached.iter().all(|(depth, state)| *depth == 1
                        && (state.contains("Lbla{}()") || state.contains("Lblb{}()"))),
                "sti(X /Int Y) assume={assume}: expected the a and b leaves only: {reached:#?}"
            );
        }
    }

    /// The leaf contract (docs/backend-port.md, `KoreExecutionLeaf`): the constraints of every leaf
    /// are definedness-explicit, so a solver `Unsat` on them would show that the leaf has no
    /// instance. For the rule-produced programs and the requests above, every leaf has an
    /// instance (a ground run at `X = 7` and `Y` in {0, 1, -1} reaches the same halt through the
    /// same rules), the solver finds its re-admitted constraints satisfiable, and every atom
    /// over `X /Int Y` in the printed leaf has `\not(Y = 0)` as a conjunct of a conjunction
    /// enclosing it or shows the quotient defined itself. With `assume_state_defined: true` the
    /// initial term's definedness is assumed, which the ground witnesses share.
    #[test]
    fn every_leaf_constraint_is_satisfiable_when_the_leaf_has_an_instance() {
        let mut backend = backend();
        if !backend.capabilities().smt {
            return;
        }
        // The guard as k-rust prints it on a leaf.
        let guard = print(&parse(&not(&format!(
            "\\equals{{SortInt{{}}, {SORT}}}({Y}, {})",
            int(0)
        ))));
        // The check sees a lost guard: the request as written has two.
        assert_eq!(unguarded_atoms(&parse(&caller_pattern()), &guard).len(), 2);
        let mut programs = ["pos", "ens", "rhs"]
            .map(|name| top(&format!("Lbl{name}{{}}({X}, {Y})")))
            .to_vec();
        programs.push(top(&format!("Lblsti{{}}({})", quotient())));
        programs.push(caller_pattern());
        programs.push(and(&pos(), &undefined_equality()));
        programs.push(and(&pos(), &holds(&greater(&quotient(), &int(0)))));
        let mut violations = Vec::new();
        let mut checked = 0;
        for program in &programs {
            for assume in [false, true] {
                let witnesses = [0, 1, -1]
                    .into_iter()
                    .flat_map(|y| {
                        let ground = program.replace(X, &int(7)).replace(Y, &int(y));
                        routes(&mut backend, &ground, assume)
                    })
                    .map(|(route, _)| route)
                    .collect::<Vec<_>>();
                for (route, state) in routes(&mut backend, program, assume) {
                    let case = format!("{} assume={assume}: {route:?}", print(&state));
                    if !witnesses.contains(&route) {
                        violations.push(format!("{case}: no ground run reaches it"));
                    }
                    if matches!(state, KorePattern::Bottom { .. }) {
                        violations.push(format!("{case}: an empty leaf"));
                        continue;
                    }
                    let answer = satisfiability(&mut backend, &state);
                    if answer != "sat" && answer != "no constraints" {
                        violations.push(format!("{case}: the solver answers {answer}"));
                    }
                    // The printed leaf, before re-admission would restate a lost guard.
                    let unguarded = unguarded_atoms(&state, &guard);
                    if !unguarded.is_empty() {
                        violations.push(format!("{case}: unguarded atoms {unguarded:?}"));
                    }
                    checked += 1;
                }
            }
        }
        assert!(violations.is_empty(), "{}", violations.join("\n"));
        assert!(checked >= programs.len() * 2, "{checked}");
    }
}

/// A value-production application that no rule reduces is defined, so a run over it does not
/// stop at the initial configuration: the ground and `V, W` programs of `SYMWRAP` reach `halt`
/// in two steps with no constraint in both builds, and the symbolic `wrap(s(X))` reaches it under
/// the obligation `\ceil(wrap(s(X)))`, which the run names as `UndefinedInitialInstances`, with
/// no leaf left at depth 0 (Z3 build) or, with `assume_state_defined: true`, under none.
mod symwrap {
    use k_rust::{
        backend::{Backend, ExecuteRequest, HaltReasonOutput, ResultModalityOutput},
        kore::{ast::Pattern as KorePattern, parser::parse_pattern, printer::Printer},
    };

    use super::shared;

    /// The probe definition of the request (`SYMWRAP`), named as `super::compile` expects.
    const SOURCE: &str = r#"module DEFPROBE-SYNTAX
  syntax Nat ::= "z" [symbol(z)] | s(Nat) [symbol(s)]
  syntax Address ::= addr(Nat) [symbol(addr)] | wrap(Nat) [symbol(wrap)]
  syntax Op ::= write(Address, Nat) [symbol(write)]
              | load(Address, Nat) [symbol(load)]
  syntax Prog ::= "halt" [symbol(halt)]
                | seq(Op, Prog) [symbol(seq)]
endmodule

module DEFPROBE
  imports DEFPROBE-SYNTAX
  imports BASIC-K
  imports INT-SYNTAX
  configuration <k> .K </k>

  rule [collapse]: wrap(s(z)) => wrap(z) [anywhere]
  rule [write]: seq(write(A, V), P) => P
  rule [load]:  seq(load(A, V), P) => P
endmodule
"#;

    fn backend() -> Backend {
        static KORE: shared::Shared<String> = shared::Shared::new();
        super::backend_over(&KORE.get(|| super::compile(SOURCE)))
    }

    fn program(first: &str, v: &str, w: &str) -> String {
        super::top(&format!(
            "Lblseq{{}}(Lblwrite{{}}(Lblwrap{{}}({first}), {v}), Lblseq{{}}(Lblload{{}}(Lblwrap{{}}(Lblz{{}}()), {w}), Lblhalt{{}}()))"
        ))
    }

    struct Leaf {
        depth: u64,
        reason: HaltReasonOutput,
        state: KorePattern,
        diagnostics: Vec<String>,
        /// The readings the leaf rests on, as `parameter=reading`.
        readings: Vec<String>,
    }

    impl std::fmt::Debug for Leaf {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                formatter,
                "depth {} {:?} {:?} {:?}: {}",
                self.depth,
                self.reason,
                self.diagnostics,
                self.readings,
                Printer::compact().print_pattern(&self.state)
            )
        }
    }

    fn execute(backend: &mut Backend, pattern: &str, assume_state_defined: bool) -> Vec<Leaf> {
        backend
            .execute_kore(ExecuteRequest {
                assume_state_defined,
                result_modality: ResultModalityOutput::PathSet,
                max_depth: Some(8),
                ..ExecuteRequest::new(parse_pattern(pattern).unwrap())
            })
            .unwrap()
            .leaves
            .into_iter()
            .map(|leaf| Leaf {
                depth: leaf.depth,
                reason: leaf.reason,
                state: leaf.state.clone(),
                diagnostics: leaf
                    .diagnostics
                    .iter()
                    .map(|diagnostic| {
                        serde_json::to_value(diagnostic).unwrap()["kind"]
                            .as_str()
                            .unwrap_or_default()
                            .to_owned()
                    })
                    .collect(),
                readings: leaf
                    .readings
                    .iter()
                    .map(|reading| format!("{}={}", reading.parameter, reading.reading))
                    .collect(),
            })
            .collect()
    }

    /// One Stuck leaf at depth 2 at `halt`, whose constraint is `constraint` (none when `None`).
    fn is_one_stuck_halt(leaves: &[Leaf], constraint: Option<&str>) -> bool {
        let [leaf] = leaves else {
            return false;
        };
        let text = Printer::compact().print_pattern(&leaf.state);
        leaf.depth == 2
            && leaf.reason == HaltReasonOutput::Stuck
            && text.contains("Lblhalt{}()")
            && match constraint {
                None => !matches!(leaf.state, KorePattern::And { .. }),
                Some(constraint) => text.contains(constraint),
            }
    }

    #[test]
    fn the_symwrap_program_ends_in_one_stuck_leaf() {
        let mut backend = backend();
        let z = "Lblz{}()";
        let sz = format!("Lbls{{}}({z})");
        for (case, pattern) in [
            ("ground", program(&sz, z, z)),
            ("V, W", program(&sz, "V:SortNat{}", "W:SortNat{}")),
        ] {
            for assume in [false, true] {
                let leaves = execute(&mut backend, &pattern, assume);
                assert!(
                    is_one_stuck_halt(&leaves, None),
                    "{case} assume={assume}: {leaves:#?}"
                );
            }
        }
        if !backend.capabilities().smt {
            return;
        }
        let symbolic = program("Lbls{}(X:SortNat{})", "V:SortNat{}", "W:SortNat{}");
        // Moved: the leaf kept `\ceil(wrap(s(X)))` with an undefined-initial-instances
        // diagnostic, wrap a partial value production (cause: 93a00a142f VPROD-B, re-pinned at
        // the declaration level by 6ee85a9dad): wrap, an anywhere base head, now states its value
        // by its declaration's functional{}() (kk:t491-anywhere-production-value#is-value), so
        // wrap(s(X)) is defined and the leaf owes nothing. That rests on readings, and the leaf
        // records them: kk:t400-ctor-functional's one-value and
        // kk:t397-functional-attribute-alone's functional-axiom.
        let leaves = execute(&mut backend, &symbolic, false);
        assert!(
            is_one_stuck_halt(&leaves, None)
                && leaves[0].diagnostics.is_empty()
                && [
                    "constructor-term-value-count=one-value",
                    "functional-attribute-meaning=functional-axiom",
                ]
                .iter()
                .all(|reading| leaves[0].readings.iter().any(|taken| taken == reading)),
            "wrap(s(X)) assume=false: {leaves:#?}"
        );
        let leaves = execute(&mut backend, &symbolic, true);
        assert!(
            is_one_stuck_halt(&leaves, None),
            "wrap(s(X)) assume=true: {leaves:#?}"
        );
    }
}

/// Claims whose own constraints hold a partial term, proved in either build
/// (`support/proof_sources.rs`, `DEFPROBE`). Without a solver the prover decides less, but a
/// claim's constraints keep their meaning: no claim is proven whose answer with Z3 is not
/// (`proof_semantics.rs`), and `cposctl`, whose strict `requires` the simplifier alone decides once
/// its definedness is stated, is proven.
mod claim_constraints {
    use k_rust::{
        backend::{Backend, BackendOptions, ProveRequest},
        builtin::embedded,
        definition::CheckMode,
        kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
        outer::{LoadOptions, ResolvedSource, load_with_options},
    };

    use super::proof_sources::{DEFPROBE, DEFPROBE_SPEC};

    fn compile() -> String {
        let source = format!("{DEFPROBE}{DEFPROBE_SPEC}");
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("spec.k", &source),
            "DEFPROBE-SPEC",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                configuration_module: Some("DEFPROBE".to_owned()),
                ..CompilationBackend::Rust.load_options()
            },
        )
        .unwrap();
        compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend: CompilationBackend::Rust,
                default_claims_to_all_path: true,
                check_mode: CheckMode::Proof {
                    definition_module: "DEFPROBE".to_owned(),
                },
                ..CompileOptions::default()
            },
        )
        .unwrap()
        .definition_kore
    }

    #[test]
    fn a_claim_is_proven_only_where_its_constraints_meaning_makes_it_hold() {
        let kore = compile();
        let mut backend = Backend::new(&kore, "DEFPROBE-SPEC", BackendOptions::DEFAULT).unwrap();
        let mut statuses = Vec::new();
        for claim in [
            "cpos", "cposctl", "cneg", "cnoteq", "cnegml", "cmeq", "crhs", "crhsatom", "cens",
            "cdiv",
        ] {
            let result = backend
                .prove_kore(ProveRequest {
                    claim: Some(format!("DEFPROBE-SPEC.{claim}")),
                    max_depth: Some(8),
                    ..ProveRequest::default()
                })
                .unwrap_or_else(|error| panic!("{claim}: {error:?}"));
            statuses.push((claim, result.status));
        }
        for (claim, status) in &statuses {
            if ["cnoteq", "cnegml", "cmeq", "crhs", "crhsatom"].contains(claim) {
                assert_ne!(status, "proven", "{claim}: {statuses:?}");
            }
        }
        assert!(
            statuses.contains(&("cposctl", "proven".to_owned())),
            "{statuses:?}"
        );
    }
}

/// The probe definition of the observation domain routes (kink27 R2-DOMAIN-ROUTES), named as
/// `compile` expects. Each operation's rule is feasible on a symbolic argument only under a
/// domain condition no stronger than the definedness of the partial term it reads: a sort
/// projection (`selv`, `selb`), a hooked map lookup (`look`), a product field (`fld`), a fixed
/// list access and drop (`lget`, `ldrop`), and a stated ceil equation (`hv`).
const ROUTES: &str = r#"module DEFPROBE-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  imports MAP
  imports LIST
  syntax Small ::= sm(Int) [symbol(sm)]
  syntax Val ::= Small | vb(Bool) [symbol(vb)]
  syntax C ::= c(Int) [symbol(c)]
  syntax A ::= C | a0() [symbol(a0)]
  syntax B ::= C | b0() [symbol(b0)]
  syntax Pair ::= pair(Int, Int) [symbol(pair)]
  syntax Int ::= first(Pair) [function, symbol(first)]
               | second(Pair) [function, symbol(second)]
               | half(Int) [function, symbol(half)]
  syntax Op ::= selv(KItem) [symbol(selv)]
              | selb(KItem) [symbol(selb)]
              | look(Map, Int, Int) [symbol(look)]
              | fld(Pair) [symbol(fld)]
              | lget(List) [symbol(lget)]
              | ldrop(List) [symbol(ldrop)]
              | hv(Int) [symbol(hv)]
  syntax Prog ::= "halt" [symbol(halt)]
                | seq(Op, Prog) [symbol(seq)]
endmodule

module DEFPROBE
  imports DEFPROBE-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> .K </k>

  rule first(pair(X, _)) => X
  rule second(pair(_, Y)) => Y
  rule half(X) => X /Int 2 requires X %Int 2 ==Int 0
  rule #Ceil(half(X)) => {X %Int 2 #Equals 0} [simplification]

  rule [selv]:  seq(selv(X), R) => R requires {X}:>Val =/=K vb(true)
  rule [selb]:  seq(selb(X), R) => R requires {X}:>B =/=K b0()
  rule [look]:  seq(look(M, I, N), R) => R
                  requires notBool (N in_keys(M)) andBool M[I <- 5][N] ==K 5
  rule [fld]:   seq(fld(P), R) => R requires first(P) >Int second(P)
  rule [lget]:  seq(lget(L), R) => R requires L[1] ==K 2 andBool size(L) <=Int 2
  rule [ldrop]: seq(ldrop(L), R) => R requires size(L) <=Int 2 andBool size(range(L, 2, 0)) ==Int 0
  rule [hv]:    seq(hv(X), R) => R requires half(X) ==Int 3
endmodule
"#;

/// A fresh backend over the KORE of `ROUTES`, compiled once per process and inference mode.
fn routes_backend() -> Backend {
    static KORE: shared::Shared<String> = shared::Shared::new();
    backend_over(&KORE.get(|| compile(ROUTES)))
}

fn int(value: i64) -> String {
    format!("\\dv{{SortInt{{}}}}(\"{value}\")")
}

fn list_item(value: i64) -> String {
    format!(
        "LblListItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
        int(value)
    )
}

/// The two-item list `ListItem(1) ListItem(2)`.
fn two_items() -> String {
    format!(
        "Lbl'Unds'List'Unds'{{}}({}, {})",
        list_item(1),
        list_item(2)
    )
}

/// Why the symbolic run of `name` shows its route refuting a defined instance, if it does.
/// With a solver, the step to `halt` is a depth-1 leaf and no leaf is `Vacuous`; without one,
/// the step is a depth-1 leaf or there are leaves and every one is `Indeterminate`.
fn route_refuted(backend: &mut Backend, name: &str, symbolic: &str) -> Option<String> {
    let leaves = execute(backend, &op(name, symbolic), false);
    let stepped = leaves.iter().any(|leaf| leaf.depth == 1);
    let fine = if backend.capabilities().smt {
        stepped
            && leaves
                .iter()
                .all(|leaf| leaf.reason != HaltReasonOutput::Vacuous)
    } else {
        stepped
            || (!leaves.is_empty()
                && leaves
                    .iter()
                    .all(|leaf| leaf.reason == HaltReasonOutput::Indeterminate))
    };
    (!fine).then(|| format!("{name}({symbolic}): the step to halt is refuted: {leaves:#?}"))
}

/// Why the ground runs of `name` do not show the route's obligation, if they do not: `ground`
/// halts at depth 1 (`Stuck` on `halt`), and `negative`, where the read term is undefined, is
/// `Stuck` at depth 0, so the route still owes its condition.
fn ground_violation(
    backend: &mut Backend,
    name: &str,
    ground: &str,
    negative: Option<&str>,
) -> Vec<String> {
    let mut violations = Vec::new();
    let leaves = execute(backend, &op(name, ground), false);
    if leaves.is_empty()
        || !leaves.iter().all(|leaf| {
            leaf.depth == 1
                && leaf.reason == HaltReasonOutput::Stuck
                && leaf.text.contains("Lblhalt{}()")
                && !leaf.text.contains(&format!("Lbl{name}{{}}"))
        })
    {
        violations.push(format!(
            "{name}({ground}): expected a halt at depth 1: {leaves:#?}"
        ));
    }
    if let Some(negative) = negative {
        let leaves = execute(backend, &op(name, negative), false);
        if leaves.is_empty()
            || !leaves
                .iter()
                .all(|leaf| leaf.depth == 0 && leaf.reason == HaltReasonOutput::Stuck)
        {
            violations.push(format!(
                "{name}({negative}): expected Stuck at depth 0: {leaves:#?}"
            ));
        }
    }
    violations
}

fn assert_route(name: &str, symbolic: &str, ground: &str, negative: Option<&str>) {
    let mut backend = routes_backend();
    let mut violations = Vec::from_iter(route_refuted(&mut backend, name, symbolic));
    violations.extend(ground_violation(&mut backend, name, ground, negative));
    assert_no_violation(&violations);
}

/// `project:Val(inj{Small, KItem}(S))` is defined (`Small < Val`): the matcher exhibits the
/// image `inj{Val, KItem}(V)` at `V = inj{Small, Val}(S)`, so the selector route gives `\top`;
/// a same-source test would give `\bottom`. Both profiles step, with no leaf at depth 0.
#[test]
fn observation_domain_routes_a_projection_onto_a_supersort_holds() {
    let mut backend = routes_backend();
    let symbolic = "inj{SortSmall{}, SortKItem{}}(S:SortSmall{})";
    let leaves = execute(&mut backend, &op("selv", symbolic), false);
    let mut violations = Vec::new();
    if !leaves.iter().any(|leaf| leaf.depth == 1) || leaves.iter().any(|leaf| leaf.depth == 0) {
        violations.push(format!(
            "selv({symbolic}): expected a step and no leaf at depth 0: {leaves:#?}"
        ));
    }
    violations.extend(ground_violation(
        &mut backend,
        "selv",
        &format!("inj{{SortSmall{{}}, SortKItem{{}}}}(Lblsm{{}}({}))", int(3)),
        Some("inj{SortBool{}, SortKItem{}}(\\dv{SortBool{}}(\"true\"))"),
    ));
    assert_no_violation(&violations);
}

/// `A` and `B` are incomparable with the common subsort `C`, so `project:B(inj{A, KItem}(Z))`
/// is defined exactly where `Z` is a `C`: the matcher defers and the solver reads the row's
/// existential; `\bottom` (distinct injection sources) would refute the step.
#[test]
fn observation_domain_routes_a_projection_through_a_common_subsort_stays_feasible() {
    assert_route(
        "selb",
        "inj{SortA{}, SortKItem{}}(Z:SortA{})",
        &format!("inj{{SortC{{}}, SortKItem{{}}}}(Lblc{{}}({}))", int(1)),
        Some("inj{SortA{}, SortKItem{}}(Lbla0{}())"),
    );
}

/// `M[I <- 5][N]` is defined where `N = I` although `N` is not a key of `M`: a domain
/// `N in_keys(M)` that ignored the update would contradict `notBool N in_keys(M)`.
#[test]
fn observation_domain_routes_a_lookup_defined_by_an_update_stays_feasible() {
    assert_route(
        "look",
        "M:SortMap{}, I:SortInt{}, N:SortInt{}",
        &format!("Lbl'Stop'Map{{}}(), {}, {}", int(3), int(3)),
        Some(&format!("Lbl'Stop'Map{{}}(), {}, {}", int(3), int(4))),
    );
}

/// `first(P)` is defined for every `P`: `\bottom`, or a demand that `P` be a literal, would
/// refute the step.
#[test]
fn observation_domain_routes_a_field_of_a_symbolic_product_stays_feasible() {
    assert_route(
        "fld",
        "P:SortPair{}",
        &format!("Lblpair{{}}({}, {})", int(2), int(1)),
        None,
    );
}

/// `L[1]` is defined where `size(L) >= 2`: an off-by-one `size(L) >= 3` would contradict
/// `size(L) <=Int 2`.
#[test]
fn observation_domain_routes_a_fixed_list_access_stays_feasible() {
    assert_route("lget", "L:SortList{}", &two_items(), Some(&list_item(1)));
}

/// `range(L, 2, 0)` is defined where `size(L) >= 2`: an off-by-one `size(L) >= 3` would
/// contradict `size(L) <=Int 2`. Past the end it is class `outside-domain` (GAP K2): the
/// negative run `ldrop(ListItem(1))` is an execution, which takes k-rust's `\bottom` (marked).
#[test]
fn observation_domain_routes_a_fixed_list_drop_stays_feasible() {
    assert_route("ldrop", "L:SortList{}", &two_items(), Some(&list_item(1)));
}

/// The general walk reads the lemma's stated `X %Int 2 = 0` and the strict child's domain; the
/// step is feasible at `X = 6`.
///
/// Moved, a precision loss: at `X = 7` the run was stuck at depth 0, the lemma stating `half(7)`
/// undefined. The lemma is a `simplification` ceil claim at a head no hook carries, and half's
/// one equation, guarded by an even argument, does not prove it, so the gate withholds it (cause:
/// 65e48f94df MAINFIX-2, a8 Q-M1/Q49; CLAIMVAL's validator proves `\ceil(f(..)) = \top` claims
/// only). Without it no sentence states half(7)'s value or its absence, and the run keeps both
/// branches: a step at depth 1 under `half(7) = 3` and a stuck leaf at depth 0 under its negation.
#[test]
fn observation_domain_routes_a_stated_ceil_condition_stays_feasible() {
    assert_route("hv", X, &int(6), None);
    let leaves = execute(&mut routes_backend(), &op("hv", &int(7)), false);
    let mut depths: Vec<_> = leaves
        .iter()
        .map(|leaf| (leaf.depth, leaf.reason))
        .collect();
    depths.sort_by_key(|(depth, _)| *depth);
    assert_eq!(
        depths,
        [(0, HaltReasonOutput::Stuck), (1, HaltReasonOutput::Stuck)],
        "hv(7): {leaves:#?}"
    );
}
