//! Randomized tests of the value contract and of the load-time check it rests on.
//!
//! The contract (`docs/compatibility.md`, "Anywhere rules"; the unit design
//! `value-contract-design.md`) reads a definition by its normal-form model `M_NF`: the ground
//! normal forms of the innermost relation `->E`, priority decided on normal-form arguments. Every
//! value claim of the backend (an instance-normal token, a normal-form certificate, an apartness
//! decision between certified terms, a `\ceil` discharge through a `value-production` head) is
//! made only at term indexes the load-time critical-pair check leaves untainted, and must hold
//! in one model of the definition.
//!
//! [`axioms`] judges the claims against the axioms they rest on, with the backend's own
//! evaluation as the judge and no second engine: on the templates and probes below and their
//! variants, on its own templates of the classes the oracle's language does not write (maps and
//! sets, hooked equations, an equation indexed at a bare variable whose sort holds an equation
//! head, two maximal common subsorts), on random definitions with those classes added, and on
//! the FUN fixtures. `KRUST_AXIOM_HARNESS_CASES` (default [`AXIOM_CASES`]) sets its random run.
//!
//! The oracle ([`language`], [`engine`]) evaluates a definition's axioms with no backend code
//! below its interface: its own matching modulo the injection and overload axioms and its own
//! evaluator of `M_NF`. It is the reference of the checks that compare the load-time check's
//! own steps with the axioms, which a claim-level judge cannot replace: a pair the check fails
//! to enumerate, or a unifier it misses, can leave every claim unchanged when another pair
//! withdraws the same heads (`mutations::the_overload_switches_withdraw_no_fewer_claims`), and
//! is still a defect of the check.
//!
//! - **V2, V2b** ([`unifier`]). The check's unifier and the matcher against the oracle's reading
//!   of the axioms.
//! - **V3** ([`completeness`]). The check enumerates every overlap of the oracle's `->E`.
//!
//! [`checks`] compares the backend's verdicts with each other and asks the reviewers' probes:
//!
//! - **V9.** On every definition, the load's verdict (`CheckScope::Gate`, which classifies only
//!   the pairs that can change a claim) and the full check's (`CheckScope::All`) admit the same
//!   claims at every gate site and warn about the same pairs.
//! - **Memo.** On every definition, the full check with and without its memo of condition
//!   simplifications (`ConditionMemo`) reaches the same verdict and the same counts but the
//!   memo's hits; a second default run loads every definition without the memo.
//! - **Probes.** The reviewers' probes ([`probes`]), whose queries every model makes undefined,
//!   keep their `\ceil` obligations and get no token, also in variants that write the same
//!   axioms with other variable names and equation orders. A probe's expectation is stated
//!   inside the preconditions P0 and P2, or about the violation of one, so the oracle measures
//!   them around the probe: a query whose evaluation does not end within the bounds is outside
//!   P0, a definition that reaches a total symbol undefined on defined arguments is outside P2.
//! - **M+** ([`checks::junk_check`]). On every definition, the sorts with an element in every
//!   model, computed in the oracle's language, are the backend's (`Sorts::surely_inhabited`);
//!   the axiom-instance harness compares them too. Where the full check reports nothing, the
//!   oracle's evaluator shows `D+`, the definition with a free constant in every other sort and
//!   the verdict's witness equations at the lowest priority, a model: at every instance of an
//!   equation or a witness over values, constants included, each side has one normal form, the
//!   two are equal where the premise holds, and a term free of constants evaluates as in the
//!   definition without witnesses. On every definition each witness is well formed and its head
//!   untainted in the full check's closure (`checks::witness_failures`).
//!
//! A definition the backend does not internalize is a failure. The definitions are the probes,
//! one fixed template per feature class ([`generator::templates`]), and seeded random ones.
//! `KRUST_DEFINEDNESS_ORACLE_CASES` (default [`DEFAULT_CASES`]), `KRUST_DEFINEDNESS_ORACLE_FIRST`
//! and `KRUST_DEFINEDNESS_ORACLE_SEED` set the random run, `KRUST_DEFINEDNESS_ORACLE_VARIANTS`
//! the variants per probe; each accepts decimal or `0x`-prefixed hexadecimal. Run with
//! `--nocapture` for the summaries, `KRUST_DEFINEDNESS_ORACLE_VERBOSE` for each probe query,
//! `KRUST_DEFINEDNESS_ORACLE_KORE` for each definition's KORE text,
//! `KRUST_DEFINEDNESS_ORACLE_PROGRESS` for each definition's label as it starts.
//!
//! The mutation tests ([`mutations`]) show, for each defect switch of `confluence::switches`, a
//! test that fails with it.

mod axioms;
mod checks;
mod completeness;
mod corpus;
mod engine;
mod generator;
mod language;
mod mutations;
mod probes;
mod unifier;

use std::collections::BTreeMap;

use checks::{Class, Tally, ask_probes, check_definition};
use language::{Definition, pattern_variables, renamed};
use probes::Expect;

/// Random definitions in the default run.
const DEFAULT_CASES: u64 = 24;

/// The seed of the default run.
const DEFAULT_SEED: u64 = 0x5eed_0006;

/// Runs at least this long enforce the floors.
const FLOOR_CASES: u64 = 1_000;

pub(super) struct Rng(pub(super) u64);

impl Rng {
    pub(super) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    pub(super) fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).unwrap()).unwrap()
    }

    pub(super) fn percent(&mut self, chance: usize) -> bool {
        self.below(100) < chance
    }

    pub(super) fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

/// A number written in decimal or with the `0x` prefix in hexadecimal (underscores allowed).
fn parse_number(text: &str) -> Result<u64, String> {
    let cleaned = text.trim().replace('_', "");
    let parsed = match cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        Some(digits) => u64::from_str_radix(digits, 16),
        None => cleaned.parse(),
    };
    parsed
        .map_err(|_| format!("`{text}` is neither a decimal nor a 0x-prefixed hexadecimal number"))
}

/// The value of the environment variable `name`, or `default` when it is unset; any other text
/// than a number fails the run.
fn environment(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Err(_) => default,
        Ok(text) => parse_number(&text).unwrap_or_else(|error| panic!("{name}: {error}")),
    }
}

/// Runs `body` on a thread with a large stack: deep simplifications must not abort the run.
fn on_large_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(body)
        .expect("the test thread starts")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
}

#[test]
fn the_seed_variables_accept_decimal_and_hexadecimal_numbers_only() {
    assert_eq!(parse_number("0x5eed0006"), Ok(0x5eed_0006));
    assert_eq!(parse_number("0x5eed_0006"), Ok(0x5eed_0006));
    assert_eq!(parse_number("7"), Ok(7));
    assert!(parse_number("seven").is_err());
    assert!(parse_number("0x").is_err());
    assert!(parse_number("").is_err());
}

/// The ceilings every run enforces, and the floors of the long runs.
fn assert_bounds(tally: &Tally, cases: u64, failures: &mut Vec<String>) {
    if tally.rejected > 0 {
        failures.push(format!(
            "{} definitions rejected (ceiling 0)",
            tally.rejected
        ));
    }
    for class in Class::ALL {
        let count = tally.classes.get(&class).copied().unwrap_or(0);
        if count == 0 {
            failures.push(format!("no definition of class {class:?}"));
        }
        if cases >= FLOOR_CASES && count * 20 < tally.definitions {
            failures.push(format!(
                "{count} of {} definitions of class {class:?} (floor 5 %)",
                tally.definitions
            ));
        }
    }
    // The constants check judges some instance over a constant (the empty-sort templates
    // guarantee one), so it stays able to see a pair the check sets aside.
    if tally.junk_constant_instances == 0 {
        failures.push("no axiom instance over constants judged in D+".into());
    }
    // The constants check judges some definition with witness equations, instances of them
    // included (the WASM witness template guarantees one), so it stays able to see a witness
    // the check adopts that `D+` refutes.
    if tally.junk_witnessed == 0 || tally.junk_witness_instances == 0 {
        failures.push("no witness equation judged in D+".into());
    }
    if cases >= FLOOR_CASES {
        if tally.accepted * 10 < tally.definitions * 3 {
            failures.push(format!(
                "{} of {} definitions accepted (floor 30 %)",
                tally.accepted, tally.definitions
            ));
        }
        if tally.partially_tainted * 5 < tally.definitions {
            failures.push(format!(
                "{} of {} definitions partially tainted (floor 20 %)",
                tally.partially_tainted, tally.definitions
            ));
        }
    }
}

/// The share of the equation heads of a random definition, in percent, written as hooked symbols
/// ([`generator::hook_some_heads`]).
const HOOKED_HEADS: usize = 20;

/// Runs the checks on the templates, each also with its equation heads hooked, and `cases`
/// random definitions from `seed`, some of whose heads are hooked.
fn run_random(first: u64, cases: u64, seed: u64) -> Tally {
    let mut total = Tally::default();
    for (name, definition, _) in generator::templates() {
        let (tally, _) = check_definition(&name, &definition);
        total.add(tally);
        let mut hooked = definition;
        generator::hook_some_heads(&mut hooked, &mut Rng(seed), 100);
        if !hooked.hooked_heads.is_empty() {
            let (tally, _) = check_definition(&format!("{name}, heads hooked"), &hooked);
            total.add(tally);
        }
    }
    for case in first..first + cases {
        let mut rng = Rng(seed ^ case.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut definition, _) = generator::random_definition(&mut rng);
        // Drawn from a stream of its own, so that the definitions of the run are those of the
        // same seed without hooked heads.
        generator::hook_some_heads(&mut definition, &mut Rng(rng.0 ^ 0x5eed_400c), HOOKED_HEADS);
        let (tally, _) = check_definition(&format!("case {case} (seed {seed:#x})"), &definition);
        total.add(tally);
        if total.failures.len() >= 20 {
            break;
        }
    }
    total
}

#[test]
fn the_load_and_the_full_check_agree_on_random_definitions() {
    on_large_stack(|| {
        let cases = environment("KRUST_DEFINEDNESS_ORACLE_CASES", DEFAULT_CASES);
        let first = environment("KRUST_DEFINEDNESS_ORACLE_FIRST", 0);
        let seed = environment("KRUST_DEFINEDNESS_ORACLE_SEED", DEFAULT_SEED);
        let total = run_random(first, cases, seed);
        eprintln!(
            "{}",
            total.summary(&format!("definedness oracle (seed {seed:#x})"))
        );
        let mut failures = total.failures.clone();
        assert_bounds(&total, cases, &mut failures);
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    });
}

/// The default random run with the check's memo of condition simplifications off at every load
/// (`switches::no_condition_memo`): the load without it admits the claims the full check does
/// too. The default run above loads with the memo and compares each full check with one without
/// it.
#[test]
fn the_load_and_the_full_check_agree_on_random_definitions_without_the_condition_memo() {
    use crate::confluence::switches::{self, Switches};
    on_large_stack(|| {
        let off = Switches {
            no_condition_memo: true,
            ..Switches::default()
        };
        let total = switches::with(off, || run_random(0, DEFAULT_CASES, DEFAULT_SEED));
        eprintln!(
            "{}",
            total.summary("definedness oracle without the condition memo")
        );
        let mut failures = total.failures.clone();
        assert_bounds(&total, DEFAULT_CASES, &mut failures);
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    });
}

/// Runs every probe; returns the tally and the probes whose expectation failed.
fn run_probes() -> (Tally, Vec<String>) {
    let mut total = Tally::default();
    let mut unmet = Vec::new();
    for probe in probes::probes() {
        let (mut tally, _) = check_definition(&probe.name, &probe.definition);
        let (asked, answers) = ask_probes(
            &probe.name,
            &probe.definition,
            &probe.seeds,
            &probe.undefined,
            &mut Rng(DEFAULT_SEED),
        );
        tally.add(asked);
        match probe.expect {
            Expect::Kept => {
                if tally.outside_totality > 0 {
                    unmet.push(format!("{}: the oracle finds it outside P2", probe.name));
                }
                if answers.len() != probe.undefined.len() {
                    unmet.push(format!(
                        "{}: {} of {} queries asked",
                        probe.name,
                        answers.len(),
                        probe.undefined.len()
                    ));
                }
                for (query, (kept, token)) in probe.undefined.iter().zip(&answers) {
                    let query = checks::show(query);
                    if !kept {
                        unmet.push(format!("{}: \\ceil({query}) is discharged", probe.name));
                    }
                    if *token {
                        unmet.push(format!("{}: {query} is instance-normal", probe.name));
                    }
                }
            }
            Expect::OutsideTotality => {
                if tally.outside_totality == 0 {
                    unmet.push(format!(
                        "{}: the oracle does not find it outside P2",
                        probe.name
                    ));
                }
            }
            Expect::OutsideTermination => {
                if tally.nonterminating == 0 {
                    unmet.push(format!(
                        "{}: the oracle does not find it outside P0",
                        probe.name
                    ));
                }
            }
        }
        total.add(tally);
    }
    (total, unmet)
}

/// Every reviewer probe: its queries keep their obligations (or the oracle places the
/// definition outside the precondition the probe violates), and every check holds.
#[test]
fn the_reviewers_probes_keep_their_obligations() {
    on_large_stack(|| {
        let (total, unmet) = run_probes();
        eprintln!("{}", total.summary("definedness oracle, probes"));
        assert!(unmet.is_empty(), "{}", unmet.join("\n"));
        assert!(total.failures.is_empty(), "{}", total.failures.join("\n"));
    });
}

/// The variable names [`variant`] draws from: few, so that equations often share them.
const VARIANT_NAMES: [&str; 5] = ["VarX", "VarY", "VarZ", "VarU", "VarW"];

/// A definition with the axioms of `definition`, written differently: each equation's variables
/// renamed one-to-one to names drawn from [`VARIANT_NAMES`] (so that independent variables of
/// different equations often share a name), and the equations in another order. Each equation
/// quantifies its variables on its own, so this denotes the same theory.
fn variant(definition: &Definition, rng: &mut Rng) -> Definition {
    let mut variant = definition.clone();
    for equation in &mut variant.equations {
        if equation.overload.is_some() {
            continue;
        }
        let mut variables = BTreeMap::new();
        pattern_variables(&equation.lhs, &mut variables);
        pattern_variables(&equation.rhs, &mut variables);
        if variables.len() > VARIANT_NAMES.len() {
            continue;
        }
        let mut names = VARIANT_NAMES.to_vec();
        let renaming = variables
            .keys()
            .map(|name| {
                let chosen = names.remove(rng.below(names.len()));
                (name.clone(), chosen.to_owned())
            })
            .collect::<BTreeMap<_, _>>();
        equation.lhs = renamed(&equation.lhs, &renaming);
        equation.rhs = renamed(&equation.rhs, &renaming);
        for condition in [&mut equation.requires, &mut equation.ensures]
            .into_iter()
            .flatten()
        {
            *condition = renamed(condition, &renaming);
        }
    }
    for index in (1..variant.equations.len()).rev() {
        variant.equations.swap(index, rng.below(index + 1));
    }
    variant
}

/// Variants of every reviewer probe ([`variant`]): the checks hold for any way of writing the
/// same axioms. `KRUST_DEFINEDNESS_ORACLE_VARIANTS` (default 2) variants per probe.
#[test]
fn variants_of_the_reviewers_probes_keep_their_obligations() {
    on_large_stack(|| {
        let variants = environment("KRUST_DEFINEDNESS_ORACLE_VARIANTS", 2);
        let seed = environment("KRUST_DEFINEDNESS_ORACLE_SEED", DEFAULT_SEED);
        let mut total = Tally::default();
        let mut unmet = Vec::new();
        for (index, probe) in probes::probes().into_iter().enumerate() {
            for number in 0..variants {
                let mut rng = Rng(seed
                    ^ u64::try_from(index)
                        .unwrap()
                        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    ^ number.wrapping_mul(0xbf58_476d_1ce4_e5b9));
                let definition = variant(&probe.definition, &mut rng);
                let label = format!("{} (variant {number})", probe.name);
                let (mut tally, _) = check_definition(&label, &definition);
                let (asked, answers) = ask_probes(
                    &label,
                    &definition,
                    &probe.seeds,
                    &probe.undefined,
                    &mut rng,
                );
                tally.add(asked);
                if probe.expect == Expect::Kept {
                    for (query, (kept, token)) in probe.undefined.iter().zip(&answers) {
                        if !kept || *token {
                            unmet.push(format!(
                                "{} (variant {number}): {} claimed",
                                probe.name,
                                checks::show(query)
                            ));
                        }
                    }
                }
                total.add(tally);
            }
            if total.failures.len() >= 20 {
                break;
            }
        }
        eprintln!("{}", total.summary("definedness oracle, probe variants"));
        assert!(unmet.is_empty(), "{}", unmet.join("\n"));
        assert!(total.failures.is_empty(), "{}", total.failures.join("\n"));
    });
}

/// A definition outside P0 whose pair has a condition that evaluates without end
/// (`pf(Y) = pf(k(Y))`, and `h(X) = mk(1) requires pf(c) ==K c` beside `h(X) = mk(2)`) still
/// loads: the check's simplification of the condition stops at its deadline, decides nothing,
/// and the pair is not joined.
#[test]
fn a_condition_whose_evaluation_does_not_end_does_not_keep_a_definition_from_loading() {
    use language::{app, cons, int, var};
    on_large_stack(|| {
        let definition = Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("k", &["A"], "A")
            .function("pf", &["A"], "A")
            .equation(
                app("pf", vec![var("VarY", "A")]),
                app("pf", vec![app("k", vec![var("VarY", "A")])]),
            )
            .head("h", &["A"], "S")
            .conditional(
                app("h", vec![var("VarX", "A")]),
                app("mk", vec![int(1)]),
                Some(app("eqA", vec![app("pf", vec![cons("c")]), cons("c")])),
            )
            .equation(app("h", vec![var("VarX", "A")]), app("mk", vec![int(2)]));
        let started = std::time::Instant::now();
        let backend = checks::backend(&definition).expect("the definition loads");
        assert!(
            started.elapsed() < std::time::Duration::from_secs(60),
            "loading took {:?}",
            started.elapsed()
        );
        assert!(
            backend
                .value_claims()
                .tainted_symbols()
                .iter()
                .any(|symbol| symbol.as_ref() == "h"),
            "{:?}",
            backend.value_claims().unjoined()
        );
    });
}

/// The definition of [`a_condition_whose_evaluation_does_not_end_does_not_keep_a_definition_from_loading`],
/// with the second equation conditional too (`h(X) = mk(2) requires X ==K c`), so that the
/// condition that evaluates without end is simplified beside the sibling equality
/// `(X ==K c) = true`. A sibling equality with a value side is a replacement of the path
/// condition, which the simplifier looks for in the whole term at every round of the term's
/// simplification; the term grows by one `k` per round. The check's poll budget still ends that
/// simplification after a bounded amount of work, because each such walk is charged to the budget
/// by the nodes it visits.
#[test]
fn a_condition_that_does_not_end_beside_a_sibling_equality_does_not_keep_a_definition_from_loading()
{
    use language::{app, cons, int, var};
    on_large_stack(|| {
        let definition = Definition::new(&["A"])
            .constructor("c", &[], "A")
            .constructor("k", &["A"], "A")
            .total_function("pf", &["A"], "A")
            .equation(
                app("pf", vec![var("VarY", "A")]),
                app("pf", vec![app("k", vec![var("VarY", "A")])]),
            )
            .head("h", &["A"], "S")
            .conditional(
                app("h", vec![var("VarX", "A")]),
                app("mk", vec![int(1)]),
                Some(app("eqA", vec![app("pf", vec![cons("c")]), cons("c")])),
            )
            .conditional(
                app("h", vec![var("VarX", "A")]),
                app("mk", vec![int(2)]),
                Some(app("eqA", vec![var("VarX", "A"), cons("c")])),
            );
        let started = std::time::Instant::now();
        let backend = checks::backend(&definition).expect("the definition loads");
        assert!(
            started.elapsed() < std::time::Duration::from_secs(60),
            "loading took {:?}",
            started.elapsed()
        );
        assert!(
            backend
                .value_claims()
                .tainted_symbols()
                .iter()
                .any(|symbol| symbol.as_ref() == "h"),
            "{:?}",
            backend.value_claims().unjoined()
        );
    });
}

/// Random definitions in the axiom-instance harness's default run.
const AXIOM_CASES: u64 = 24;

/// The labelled definitions of the axiom-instance harness's run: the oracle's templates, each
/// also with its heads hooked, and the harness's own (`generator::axiom_templates`), the
/// reviewers' probes with two variants each, the claim-dependent refutation probe, and `cases`
/// random definitions from `seed` (`generator::axiom_definition`), some of whose heads are
/// hooked.
fn axiom_definitions(cases: u64, seed: u64) -> Vec<(String, Definition)> {
    // An equation head written as a hooked symbol keeps or loses its claims as any other head
    // does (its hook may be partial), so each template is also judged with its heads hooked, and
    // some heads of the random definitions are hooked.
    let mut definitions = Vec::new();
    for (name, definition, _) in generator::templates() {
        let mut hooked = definition.clone();
        generator::hook_some_heads(&mut hooked, &mut Rng(seed), 100);
        definitions.push((name.clone(), definition));
        if !hooked.hooked_heads.is_empty() {
            definitions.push((format!("{name}, heads hooked"), hooked));
        }
    }
    definitions.extend(generator::axiom_templates());
    for (index, probe) in probes::probes().into_iter().enumerate() {
        for number in 0..2u64 {
            let mut rng = Rng(seed
                ^ u64::try_from(index)
                    .unwrap()
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                ^ number.wrapping_mul(0xbf58_476d_1ce4_e5b9));
            definitions.push((
                format!("{} (variant {number})", probe.name),
                variant(&probe.definition, &mut rng),
            ));
        }
        definitions.push((probe.name, probe.definition));
    }
    definitions.push((
        "claim-dependent refutation".into(),
        generator::claim_dependent(),
    ));
    for case in 0..cases {
        let mut rng = Rng(seed ^ case.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut definition = generator::axiom_definition(&mut rng);
        generator::hook_some_heads(&mut definition, &mut Rng(rng.0 ^ 0x5eed_400c), HOOKED_HEADS);
        definitions.push((format!("case {case} (seed {seed:#x})"), definition));
    }
    definitions
}

/// Runs the axiom-instance harness on [`axiom_definitions`], each also without the equations that
/// show it to have no model ([`axioms::check_with_a_model`]), and on the checked-in FUN fixtures.
fn run_axioms(cases: u64, seed: u64) -> axioms::AxiomTally {
    let mut total = axioms::AxiomTally::default();
    let progress = std::env::var_os("KRUST_DEFINEDNESS_ORACLE_PROGRESS").is_some();
    for (label, definition) in axiom_definitions(cases, seed) {
        let mut rng = Rng(seed);
        let started = std::time::Instant::now();
        total.add(axioms::check_with_a_model(&label, &definition, &mut rng));
        if progress {
            eprintln!("{label}: {:?}", started.elapsed());
        }
    }
    for (label, loaded) in corpus::fixtures() {
        let mut rng = Rng(seed);
        total.add(axioms::check_axioms(label, &loaded, None, &[], &mut rng));
    }
    total
}

/// The axiom-instance harness's default run (`axioms`): every instance it judges holds in the
/// backend's evaluation, and each kind of judgement it makes occurs.
#[test]
fn every_axiom_instance_holds_in_the_backends_evaluation() {
    on_large_stack(|| {
        let cases = environment("KRUST_AXIOM_HARNESS_CASES", AXIOM_CASES);
        let seed = environment("KRUST_DEFINEDNESS_ORACLE_SEED", DEFAULT_SEED);
        let started = std::time::Instant::now();
        let total = run_axioms(cases, seed);
        eprintln!(
            "{} in {:?}",
            total.summary(&format!("axiom-instance harness (seed {seed:#x})")),
            started.elapsed()
        );
        let mut failures = total.failures.clone();
        for (count, what) in [
            (total.compared, "instance compared"),
            (total.hooked, "instance at a hooked root"),
            (total.without_model, "definition shown to have no model"),
            (
                total.judged_without_model,
                "definition judged without the equations that show it has no model",
            ),
            (total.withheld_decided, "result decided without claims"),
            (total.reordered, "term evaluated in two axiom orders"),
            (total.generalizations, "generalization checked"),
            (
                total.valued_instances,
                "instance over values asked for a token",
            ),
        ] {
            if count == 0 {
                failures.push(format!("no {what}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    });
}

/// The axiom-instance harness on an equation indexed at a bare variable whose sort holds an
/// equation head (`generator::variable_indexed_head`): every model makes `mv0`, `mv(2)` and
/// `mv(3)` one element, so a kept claim on `mv` is contradicted by an instance, and the load must
/// withdraw it.
///
/// Every right-hand side holds `mv(2)` and `mv(3)`, so an instance is compared exactly where
/// they are claimed values: `mv` rigid and left untainted. The four runs show each cause apart,
/// at each of four seeds, and no run falls outside P0: the template's right-hand side's value
/// never satisfies the `requires` the evaluator decides, so the equation never applies again to
/// it. The constructed instance `{mv0}` is judged or counted undecided in every run (with `mv`
/// unclaimed the backend may leave its `requires` undecided):
///
/// - plain `mv`, load as is: `mv` tainted, nothing compared, no failure;
/// - plain `mv`, `seed_heads_only` (the closure seeds no equation not rooted at a symbol, so `mv`
///   stays untainted): still nothing compared, since a plain head's normal forms are claimed by
///   no sentence (kk:t490-anywhere-symbol-attribute);
/// - rigid `mv`, load as is: `mv` tainted, nothing compared, no failure. This is the template's
///   verdict, and the withdrawal is its cause;
/// - rigid `mv`, `seed_heads_only`: `mv` kept, the constructed instance is compared, and the
///   harness reports its contradiction.
///
/// Where the load is right no instance of this equation is compared. The pin is that the
/// harness compares and fails as soon as the claim is kept.
#[test]
fn an_equation_indexed_at_a_bare_variable_keeps_no_claim_on_the_heads_its_sort_holds() {
    use crate::confluence::switches::{self, Switches};
    on_large_stack(|| {
        let (plain, _) =
            generator::variable_indexed_head(Definition::new(&["A"]).constructor("c", &[], "A"));
        let rigid = plain.clone().with_rigid_heads(&["mv"]);
        let kept = Switches {
            seed_heads_only: true,
            ..Switches::default()
        };
        let constructed = r#"the instance setItem{}(mv0{}()) of eq0"#;
        for seed in (0..4).map(|offset| DEFAULT_SEED + offset) {
            for (is_rigid, keeps_claim) in
                [(false, false), (false, true), (true, false), (true, true)]
            {
                let definition = if is_rigid { &rigid } else { &plain };
                let label = format!(
                    "variable-indexed head (rigid {is_rigid}, claim kept {keeps_claim}, seed {seed:#x})"
                );
                let switches = if keeps_claim {
                    kept
                } else {
                    Switches::default()
                };
                let (tally, tainted) = switches::with(switches, || {
                    let tally = axioms::check_definition(&label, definition, &mut Rng(seed));
                    let tainted = checks::backend(definition)
                        .expect("the template loads")
                        .value_claims()
                        .tainted_symbols()
                        .iter()
                        .any(|symbol| symbol.as_ref() == "mv");
                    (tally, tainted)
                });
                let summary = tally.summary(&label);
                assert_eq!(tainted, !keeps_claim, "{summary}");
                // The set of `Mv` elements is no library sort: its hooks' values rest on
                // `hook-carries` (kk:t207-hook-result-sort (7)), so the template is judged in a
                // default-mode scope and the tally shows the reading, not a decision unrecorded.
                // The scope reads the other points its instances meet as a default run does and
                // records them too: kk:t400's `one-value` and kk:t397's `functional-axiom`. The
                // verdicts below are unchanged from the run in no scope.
                assert!(definition.rests_on_hook_carries());
                assert_eq!(
                    tally.readings,
                    [
                        "constructor-term-value-count/one-value",
                        "functional-attribute-meaning/functional-axiom",
                        "hook-at-declared-sort/hook-carries",
                    ]
                    .map(str::to_owned)
                    .into(),
                    "{summary}"
                );
                assert_eq!(
                    (
                        tally.rejected,
                        tally.without_model,
                        tally.outside_totality,
                        tally.outside_termination
                    ),
                    (0, 0, 0, 0),
                    "{summary}"
                );
                assert!(
                    tally.instances + tally.undecided >= 1,
                    "the constructed instance: {summary}"
                );
                let compares = is_rigid && keeps_claim;
                assert_eq!(tally.compared > 0, compares, "{summary}");
                if compares {
                    assert!(
                        tally
                            .failures
                            .iter()
                            .any(|failure| failure.contains(constructed)),
                        "{summary}\n{}",
                        tally.failures.join("\n")
                    );
                } else {
                    assert!(
                        tally.failures.is_empty(),
                        "{summary}\n{}",
                        tally.failures.join("\n")
                    );
                }
            }
        }
    });
}

/// `MAP.in_keys` and `MAP.update` at `MvMap`, a `MAP.Map` sort of the text's own whose element
/// takes `Int` and `Mv` ([`Definition::with_own_map`]): K's text does not state the MAP hooks
/// there (kk:t207-hook-result-sort (7); kk:t405-hook-attribute [ruling.kore] (2) states them at
/// the library's sort, element at `KItem, KItem`). Their values rest on hook-at-declared-sort's
/// default `hook-carries`: a default run takes that reading and records it, and a strict run
/// stops there ([`OWN_MAP_HOOKS`]).
///
/// The library Map is the contrast. It is the same terms at the sort where K's text states the
/// hooks, decided with nothing recorded and no stop in both modes.
#[test]
fn the_map_hooks_at_a_map_sort_of_the_texts_own_rest_on_hook_carries() {
    use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
    use crate::term::{CollectionSortKind, TermKind};
    use language::{app, cons, int, kitem, map_item, pattern_kore};
    /// What a run in each mode gives at `MvMap`: decided, the readings recorded, and the point
    /// it stopped at. Rests on kk:t207 (hook-carries).
    const OWN_MAP_HOOKS: [(ReadingMode, bool, &[&str], Option<OpenPoint>); 2] = [
        (
            ReadingMode::Default,
            true,
            &["hook-at-declared-sort/hook-carries"],
            None,
        ),
        (
            ReadingMode::Strict,
            false,
            &[],
            Some(OpenPoint::HOOK_AT_DECLARED_SORT),
        ),
    ];
    on_large_stack(|| {
        let definition = Definition::new(&["A"])
            .constructor("c", &[], "A")
            .with_own_map();
        let backend = checks::backend(&definition).expect("the definition loads");
        let term = |pattern| {
            backend
                .internalize_term(
                    &k_rust_kore::kore::parser::parse_pattern(&pattern_kore(&pattern))
                        .expect("parses"),
                    &[],
                )
                .expect("internalizes")
        };
        let own = app("mvmItem", vec![int(0), cons("mv0")]);
        let library = map_item(int(0), cons("mv0"));
        let map_kind = |map: &crate::term::Term| match map.kind() {
            TermKind::Map { definition, .. } => definition.map_kind,
            other => panic!("not a map: {other:?}"),
        };
        assert_eq!(
            map_kind(&term(own.clone())),
            CollectionSortKind::Other {
                element_value_written: true
            }
        );
        assert_eq!(
            map_kind(&term(library.clone())),
            CollectionSortKind::Library
        );
        let cases = [
            (
                true,
                app("mvmInKeys", vec![int(0), own.clone()]),
                r#"\dv{SortBool{}}("true")"#.to_owned(),
            ),
            (
                true,
                app("mvmUpdate", vec![own.clone(), int(0), cons("mv0")]),
                axioms::show(&term(own.clone())),
            ),
            (
                false,
                app("mapInKeys", vec![kitem("Int", int(0)), library.clone()]),
                r#"\dv{SortBool{}}("true")"#.to_owned(),
            ),
            (
                false,
                app(
                    "mapUpdate",
                    vec![
                        library.clone(),
                        kitem("Int", int(0)),
                        kitem("Mv", cons("mv0")),
                    ],
                ),
                axioms::show(&term(library.clone())),
            ),
        ];
        for (at_own_sort, pattern, value) in cases {
            let term = term(pattern);
            for (mode, decided_at_own, recorded_at_own, stopped_at_own) in OWN_MAP_HOOKS {
                let (decided, recorded, stopped) = if at_own_sort {
                    (decided_at_own, recorded_at_own.to_vec(), stopped_at_own)
                } else {
                    (true, Vec::new(), None)
                };
                let scope = ReadingScope::enter(mode);
                let result = crate::simplify::simplify(
                    &backend,
                    &term,
                    crate::simplify::SimplificationOptions {
                        max_iterations: 64,
                        ..Default::default()
                    },
                );
                let readings = scope
                    .readings()
                    .iter()
                    .map(|reading| format!("{}/{}", reading.parameter, reading.reading))
                    .collect::<Vec<_>>();
                let opened = scope.opened().and_then(|points| points.single());
                let shown = axioms::show(&term);
                // A stop decides nothing; whether it is one at the point is `opened`.
                let is_value = matches!(&result, Ok(Ok(result))
                    if result.constraints().is_empty()
                        && result.undefined_term.is_none()
                        && axioms::show(&result.term) == value);
                assert_eq!(
                    (is_value, readings, opened),
                    (
                        decided,
                        recorded.iter().map(|r| (*r).to_owned()).collect(),
                        stopped
                    ),
                    "{shown} in {mode:?}"
                );
            }
        }
    });
}

/// Default and Strict may differ only where a reading is taken: Default records it, Strict stops
/// at its point. Over the bare-variable template (`generator::variable_indexed_head`, `mv` plain
/// and rigid, with and without `seed_heads_only`), the terms of the set of `Mv` elements the
/// template's instances evaluate (its element, unit, concatenation and size, and the template's
/// own left-hand side at a ground set) are simplified in both modes: each gives the same outcome
/// in both, with nothing recorded and no stop, or Default records `hook-carries` of
/// hook-at-declared-sort (the SET hooks at a set whose element sort is `Mv`, a sort of kind
/// Other, kk:t207-hook-result-sort (7)) and Strict either stops there, where the hook decides a
/// value (`size(.Set)`), or gives the same outcome with the point held open, where only the
/// set's definedness rests on it (an opaque `\ceil`, which holds in every reading). The pin first stood over the
/// template's earlier map of `Mv` values, where under `seed_heads_only`
/// `mvmUpdate(0 |-> mv(1), 0, mv(2))` once gave no constraint in Default and one in Strict with
/// nothing recorded in either: a default taken silently, at the hook.
#[test]
fn the_modes_differ_over_the_set_of_mv_only_where_hook_carries_is_recorded() {
    use crate::confluence::switches::{self, Switches};
    use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
    use language::{app, cons, int, int_equals, pattern_kore, var};
    on_large_stack(|| {
        let mut stopped = std::collections::BTreeSet::new();
        let mut held_open = std::collections::BTreeSet::new();
        let (plain, _) =
            generator::variable_indexed_head(Definition::new(&["A"]).constructor("c", &[], "A"));
        let rigid = plain.clone().with_rigid_heads(&["mv"]);
        for (label, definition) in [("plain", &plain), ("rigid", &rigid)] {
            for heads_only in [false, true] {
                let switches_now = Switches {
                    seed_heads_only: heads_only,
                    ..Switches::default()
                };
                switches::with(switches_now, || {
                    let backend = checks::backend(definition).expect("loads");
                    let term = |pattern| {
                        backend
                            .internalize_term(
                                &k_rust_kore::kore::parser::parse_pattern(&pattern_kore(&pattern))
                                    .expect("parses"),
                                &[],
                            )
                            .expect("internalizes")
                    };
                    let item = |i| app("setItem", vec![app("mv", vec![int(i)])]);
                    let concat = |left, right| app("setConcat", vec![left, right]);
                    let size = |set| app("setSize", vec![set]);
                    let patterns = [
                        app("mv", vec![int(2)]),
                        item(2),
                        cons("setUnit"),
                        concat(item(1), cons("setUnit")),
                        concat(item(1), item(2)),
                        concat(var("VarS", "Set"), item(2)),
                        size(cons("setUnit")),
                        size(item(1)),
                        size(concat(item(1), item(2))),
                        int_equals(size(concat(item(1), item(2))), int(1)),
                        concat(item(0), concat(item(2), item(3))),
                    ];
                    for pattern in patterns {
                        let term = term(pattern);
                        let [default, strict] =
                            [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
                                let scope = ReadingScope::enter(mode);
                                let result = crate::simplify::simplify(
                                    &backend,
                                    &term,
                                    crate::simplify::SimplificationOptions {
                                        max_iterations: 64,
                                        ..Default::default()
                                    },
                                );
                                let outcome = match &result {
                                    Ok(Ok(result)) => Some((
                                        axioms::show(&result.term),
                                        result.constraints().len(),
                                        result.undefined_term.is_some(),
                                    )),
                                    _ => None,
                                };
                                let readings = scope
                                    .readings()
                                    .iter()
                                    .map(|reading| {
                                        format!("{}/{}", reading.parameter, reading.reading)
                                    })
                                    .collect::<Vec<_>>();
                                let opened = scope.opened().and_then(|points| points.single());
                                (outcome, readings, opened)
                            });
                        let shown = format!(
                            "{label}, seed_heads_only {heads_only}: {}",
                            axioms::show(&term)
                        );
                        // Strict takes no reading, and stops only at the point Default records.
                        assert_eq!(strict.1, Vec::<String>::new(), "{shown}");
                        if default == (strict.0.clone(), Vec::new(), None) {
                            continue;
                        }
                        // Default records `hook-carries` and nothing else, and stops nowhere.
                        assert_eq!(
                            (default.1.clone(), default.2),
                            (vec!["hook-at-declared-sort/hook-carries".to_owned()], None),
                            "{shown}: the modes differ with nothing recorded, or at another \
                             point: default {default:?}, strict {strict:?}"
                        );
                        // Strict either stops at that point, or gives Default's outcome with
                        // the point held open: a set's definedness that rests on the point stays
                        // one opaque `\ceil` there, which holds in every reading, and the
                        // outcome does not depend on it.
                        match strict.2 {
                            Some(point) => {
                                assert_eq!(
                                    (strict.0.clone(), point),
                                    (None, OpenPoint::HOOK_AT_DECLARED_SORT),
                                    "{shown}: strict stops elsewhere: {strict:?}"
                                );
                                stopped.insert(shown);
                            }
                            None => {
                                assert_eq!(
                                    strict.0, default.0,
                                    "{shown}: the outcomes differ with no stop in strict"
                                );
                                held_open.insert(shown);
                            }
                        }
                    }
                });
            }
        }
        // `size(.Set)` is a SET hook at the set's sort that decides a value, `0`: Default takes
        // `hook-carries` and records it, Strict stops there, plain or rigid, with or without the
        // switch. Nothing else stops.
        let heads = [
            ("plain", false),
            ("plain", true),
            ("rigid", false),
            ("rigid", true),
        ];
        assert_eq!(
            stopped,
            heads
                .iter()
                .map(|(label, heads_only)| format!(
                    "{label}, seed_heads_only {heads_only}: setSize{{}}(setUnit{{}}())"
                ))
                .collect(),
        );
        // A set of two elements a rigid `mv` keeps apart is defined under `hook-carries` (its
        // concatenation's point), which Default records where it reads the set's definedness;
        // Strict leaves that definedness one opaque `\ceil` and gives the same outcome. With a
        // plain `mv` the elements are not known apart and neither mode reads the point.
        // TODO(COLLKIND-3H, k-rust-a8's ruling 2026-12-04): a record holds exactly the readings
        // the answer consumes. If Default's answer here still carries the same `\ceil` condition,
        // its hook-carries reading is consumed by nothing and should not be recorded; if Default
        // discharges the `\ceil` under it, the record is right and this pin should say so.
        let two = r#"setConcat{}(setItem{}(mv{}(\dv{SortInt{}}("1"))), setItem{}(mv{}(\dv{SortInt{}}("2"))))"#;
        for heads_only in [false, true] {
            assert!(
                held_open.contains(&format!("rigid, seed_heads_only {heads_only}: {two}")),
                "{held_open:#?}"
            );
        }
        assert!(
            held_open.iter().all(|shown| shown.starts_with("rigid")),
            "{held_open:#?}"
        );
    });
}

/// The axiom-instance harness sees an equation on a hooked collection that disagrees with the
/// hook where the claims are kept (`generator::hooked_disagreement`): the left-hand side's
/// instance denotes itself, the right-hand side the collection of its evaluated entries, and the
/// two hold values the claims keep apart.
#[test]
fn an_equation_on_a_hooked_collection_agrees_with_the_hook_where_claims_are_kept() {
    on_large_stack(|| {
        let mut rng = Rng(DEFAULT_SEED);
        let tally = axioms::check_definition(
            "hooked disagreement",
            &generator::hooked_disagreement(),
            &mut rng,
        );
        eprintln!("{}", tally.summary("hooked disagreement"));
        assert!(tally.failures.is_empty(), "{}", tally.failures.join("\n"));
    });
}

/// A definition without a model is judged without the equations that show it has none
/// (`axioms::check_with_a_model`): `g(5) = c1` beside `g(5) = c2` has no model, and beside it a
/// map self pair whose claims the load must withdraw. With the self pair dropped from the check
/// (`drop_several_matches`), a rigid `hv` (`generator::isolated_self_pair_at_a_rigid_head`)
/// keeps a false claim, which the harness sees only once `g`'s refuted equation is dropped. With
/// `hv` a plain value production (`generator::isolated_self_pair`) there is no such claim to
/// see: `anywhere{}()` adds no sentence (kk:t490-anywhere-symbol-attribute), so `hv(0)` and
/// `hv(1)` are not known apart, and the reduced definition is judged without a failure.
#[test]
fn a_definition_without_a_model_is_judged_without_the_equations_that_show_it() {
    use crate::confluence::switches::{self, Switches};
    use language::{app, cons, int};
    on_large_stack(|| {
        for rigid in [false, true] {
            let base = Definition::new(&["A"])
                .constructor("c1", &[], "A")
                .constructor("c2", &[], "A")
                .head("g", &["Int"], "A")
                .equation(app("g", vec![int(5)]), cons("c1"))
                .equation(app("g", vec![int(5)]), cons("c2"));
            let definition = if rigid {
                generator::isolated_self_pair_at_a_rigid_head(base, false)
            } else {
                generator::isolated_self_pair(base, false)
            };
            let label = &format!("no model beside a self pair (rigid {rigid})");
            let tally = axioms::check_with_a_model(label, &definition, &mut Rng(DEFAULT_SEED));
            assert_eq!(
                (tally.without_model, tally.judged_without_model),
                (1, 1),
                "{}",
                tally.summary(label)
            );
            assert!(tally.failures.is_empty(), "{}", tally.failures.join("\n"));
            let switches = Switches {
                drop_several_matches: true,
                ..Switches::default()
            };
            let whole = switches::with(switches, || {
                axioms::check_definition(label, &definition, &mut Rng(DEFAULT_SEED))
            });
            assert_eq!(whole.without_model, 1, "{}", whole.summary(label));
            assert!(whole.failures.is_empty(), "{}", whole.failures.join("\n"));
            let reduced = switches::with(switches, || {
                axioms::check_with_a_model(label, &definition, &mut Rng(DEFAULT_SEED))
            });
            let hv0 = app("hv", vec![int(0)]);
            let token = switches::with(switches, || {
                checks::token(&definition, &hv0).expect("the definition loads")
            });
            if rigid {
                assert!(token, "the rigid hv(0) gets no token");
                assert!(
                    !reduced.failures.is_empty(),
                    "the false claim on hv went unnoticed: {}",
                    reduced.summary(label)
                );
            } else {
                assert!(!token, "the plain hv(0) gets a token");
                assert!(
                    reduced.failures.is_empty(),
                    "{}",
                    reduced.failures.join("\n")
                );
            }
        }
    });
}

/// The axiom-instance harness judges P2 through the oracle's evaluator, not through the
/// backend's evaluation: `e(f(X)) = m(1 /Int 0)` with `e` total makes `e(f(c))` undefined on
/// the defined `f(c)` (the probe "round 7 total head of another equation"), so the definition
/// has no model and is outside P2, though the backend leaves `e(f(c))` unevaluated and so never
/// reaches the violation. Beside it, `e(f(X)) = m(1 /Int 1)` has a model (every `e(f(_))` is
/// `m(1)`), so it is inside P2 and its instances are judged (the backend leaves them undecided).
/// With `f` a constructor, whose applications the backend evaluates under `e`, the definition
/// with a model is compared instance by instance.
#[test]
fn the_axiom_harness_judges_totality_with_the_oracles_evaluator() {
    use language::{app, div, int, var};
    on_large_stack(|| {
        for (divisor, constructor, outside) in
            [(0, false, true), (1, false, false), (1, true, false)]
        {
            let definition = Definition::new(&["A"])
                .constructor("c", &[], "A")
                .constructor("m", &["Int"], "A")
                .total_head("e", &["A"], "A");
            let definition = if constructor {
                definition.constructor("f", &["A"], "A")
            } else {
                definition.head("f", &["A"], "A")
            };
            let definition = definition.equation(
                app("e", vec![app("f", vec![var("VarX", "A")])]),
                app("m", vec![div(int(1), int(divisor))]),
            );
            assert_eq!(
                checks::oracle_outside_totality(&definition, &mut Rng(DEFAULT_SEED)),
                outside
            );
            let label = &format!(
                "a total head of another equation, 1 /Int {divisor}, constructor {constructor}"
            );
            let tally = axioms::check_with_a_model(label, &definition, &mut Rng(DEFAULT_SEED));
            assert!(tally.failures.is_empty(), "{}", tally.failures.join("\n"));
            assert_eq!(
                tally.outside_totality,
                usize::from(outside),
                "{}",
                tally.summary(label)
            );
            if !outside {
                assert!(tally.instances > 0, "{}", tally.summary(label));
            }
            if constructor {
                assert!(tally.compared > 0, "{}", tally.summary(label));
            }
        }
    });
}

/// A valuation under which a left-hand side's map pattern binds a key twice is no instance:
/// `get(1 |-> V M) = wrap(V)` says nothing where `M` binds `1`, since `1 |-> V M` is `\bottom`
/// there and the axiom's argument is an element of its pattern. Judging it would read `\bottom`
/// as the left value, against `wrap(V)`.
#[test]
fn a_valuation_under_which_a_map_pattern_repeats_a_key_is_no_instance() {
    use language::{app, int, map_item, var};
    on_large_stack(|| {
        let definition = Definition::new(&["A"])
            .with_collections()
            .head("get", &["Map"], "S")
            .equation(
                app(
                    "get",
                    vec![app(
                        "mapConcat",
                        vec![map_item(int(1), var("VarV", "Mv")), var("VarM", "Map")],
                    )],
                ),
                app("wrap", vec![var("VarV", "Mv")]),
            );
        let label = "a map pattern at a fixed key";
        let mut total = axioms::AxiomTally::default();
        for seed in 0..8 {
            total.add(axioms::check_definition(
                label,
                &definition,
                &mut Rng(DEFAULT_SEED ^ seed),
            ));
        }
        eprintln!("{}", total.summary(label));
        assert!(total.failures.is_empty(), "{}", total.failures.join("\n"));
        assert_eq!(
            (total.without_model, total.repeating > 0, total.compared > 0),
            (0, true, true),
            "{}",
            total.summary(label)
        );
    });
}

/// Each overload family template's clean contrast (`generator::overload_clean_contrasts`; a8's
/// ruling 2 of 2026-12-05, OVLTOP-4d) loads with its family clean
/// (`SymbolAttributes::overload_family_clean`): its equation heads are functions of distinct
/// priorities, named by nothing but their own equations, whose right sides `mk(n)` are at most
/// one element, so their premises are exempt (KCore's premise rule) and nothing else reaches a
/// member's term. A drift of the clean check that makes any of them unclean fails here rather
/// than silently turning the oracle's overload runs away from `overload-equal`.
#[test]
fn every_overload_family_templates_clean_contrast_keeps_its_family_clean() {
    on_large_stack(|| {
        let mut wrong = Vec::new();
        for (label, definition, member) in generator::overload_clean_contrasts() {
            let clean = checks::backend(&definition).map(|backend| {
                backend
                    .symbols()
                    .get(&crate::term::Name::from(member))
                    .map(|symbol| symbol.attributes.overload_family_clean)
            });
            if clean != Ok(Some(true)) {
                wrong.push(format!("{label}: {member} clean {clean:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    });
}
