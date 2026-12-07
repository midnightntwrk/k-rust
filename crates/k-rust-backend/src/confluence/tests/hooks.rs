//! Hook pairs: an executable equation at a symbol whose hook the evaluator applies before any
//! equation, against the hook's written meaning (`confluence/hooks.rs`).

use k_rust_kore::kore::parser::parse_definition;

use super::super::{CheckScope, UnjoinedReason, ValueClaims};
use crate::definition::BackendDefinition;

/// `sel : Bool AB AB -> AB` hooked to `KEQUAL.ite`, `addAB : AB AB -> AB` hooked to `INT.add`
/// (evaluated, no written meaning), `opq : AB -> AB` hooked to a hook no evaluator implements,
/// the constructors `a` and `bb`, and `equations`.
fn definition(equations: &str) -> BackendDefinition {
    let source = format!(
        r#"[] module MAIN
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortAB{{}} []
            symbol a{{}}() : SortAB{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol bb{{}}() : SortAB{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
            hooked-symbol sel{{}}(SortBool{{}}, SortAB{{}}, SortAB{{}}) : SortAB{{}}
                [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
            hooked-symbol addAB{{}}(SortAB{{}}, SortAB{{}}) : SortAB{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.add")]
            hooked-symbol opq{{}}(SortAB{{}}) : SortAB{{}} [function{{}}(), hook{{}}("ORACLE.function")]
            {equations}
        endmodule []"#
    );
    BackendDefinition::internalize(&parse_definition(&source).expect("parses"), "MAIN")
        .expect("internalizes")
}

/// The equation `head(X0, ..., Xn) = right` over the variables `variables` (`name:sort`),
/// labelled `label`.
fn equation(head: &str, variables: &[&str], right: &str, label: &str) -> String {
    let binders =
        variables
            .iter()
            .enumerate()
            .fold(r"\top{R}()".to_owned(), |rest, (index, variable)| {
                let sort = variable.split_once(':').expect("name:sort").1;
                format!(r"\and{{R}}(\in{{{sort}, R}}(X{index}:{sort}, {variable}), {rest})")
            });
    let arguments = variables
        .iter()
        .enumerate()
        .map(|(index, variable)| format!("X{index}:{}", variable.split_once(':').unwrap().1))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        r#"axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(), {binders}),
            \equals{{SortAB{{}}, R}}({head}{{}}({arguments}), \and{{SortAB{{}}}}({right}, \top{{SortAB{{}}}}()))
        ) [label{{}}("{label}")]"#
    )
}

fn all(definition: &BackendDefinition) -> ValueClaims {
    definition.value_claims_in_scope(CheckScope::All)
}

/// r4-hookite: `sel(_, _, Y) = Y` disagrees with `KEQUAL.ite`, whose builtin gives
/// `sel(true, a, bb) = a`; the full check names it against the hook's first meaning.
#[test]
fn an_equation_that_disagrees_with_its_hook_is_named_against_the_hooks_meaning() {
    let definition = definition(&equation(
        "sel",
        &["B:SortBool{}", "X:SortAB{}", "Y:SortAB{}"],
        "Y:SortAB{}",
        "sel-last",
    ));
    let claims = all(&definition);
    let unjoined = claims.unjoined();
    assert_eq!(unjoined.len(), 1, "{unjoined:#?}");
    let pair = &unjoined[0];
    assert_eq!(pair.reason, UnjoinedReason::DifferentResults);
    assert_eq!(pair.hook.as_deref(), Some("KEQUAL.ite"));
    assert_eq!(pair.first.attributes.label.as_deref(), Some("sel-last"));
    assert_eq!(
        pair.second.attributes.label.as_deref(),
        Some("KEQUAL.ite meaning 1")
    );
    // `sel` is hooked, so not taintable: the pair withdraws no claim and is not named at load.
    assert!(!pair.reported());
    let counts = claims.counts();
    assert_eq!((counts.hook.equations, counts.hook.pairs), (1, 2));
    assert_eq!((counts.hook.not_joined, counts.hook.refuted), (1, 0));
    // Hook pairs are counted apart: the definition has no pair of its own equations.
    assert_eq!((counts.pairs, counts.overlaps, counts.unjoined), (0, 0, 1));
}

/// `sel(B, X, X) = X` is an identity of selection: both hook pairs join.
#[test]
fn an_equation_that_agrees_with_its_hook_joins_its_meaning() {
    // `X` binds both branches.
    let definition = definition(
        r#"axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortBool{}, R}(X0:SortBool{}, B:SortBool{}),
                \and{R}(\in{SortAB{}, R}(X1:SortAB{}, X:SortAB{}), \and{R}(\in{SortAB{}, R}(X2:SortAB{}, X:SortAB{}), \top{R}())))),
            \equals{SortAB{}, R}(sel{}(X0:SortBool{}, X1:SortAB{}, X2:SortAB{}), \and{SortAB{}}(X:SortAB{}, \top{SortAB{}}()))
        ) [label{}("sel-same")]"#,
    );
    let claims = all(&definition);
    assert!(claims.unjoined().is_empty(), "{:#?}", claims.unjoined());
    let counts = claims.counts();
    assert_eq!((counts.hook.pairs, counts.hook.joined), (2, 2));
}

/// An equation at a hook the evaluator applies but the table writes no meaning for is reported
/// on its own, whatever the scope; an equation at a hook no evaluator implements is an ordinary
/// equation.
#[test]
fn an_unmodelled_hook_is_reported_and_an_unevaluated_one_is_not() {
    let definition = definition(&format!(
        "{} {}",
        equation(
            "addAB",
            &["X:SortAB{}", "Y:SortAB{}"],
            "X:SortAB{}",
            "add-left"
        ),
        equation("opq", &["X:SortAB{}"], "X:SortAB{}", "opq-id"),
    ));
    for claims in [definition.value_claims().clone(), all(&definition)] {
        let unjoined = claims.unjoined();
        assert_eq!(unjoined.len(), 1, "{unjoined:#?}");
        assert_eq!(
            unjoined[0].reason,
            UnjoinedReason::UnmodelledHook("INT.add".into())
        );
        assert!(unjoined[0].reason.describes_one_equation());
        assert_eq!(
            unjoined[0].first.attributes.label.as_deref(),
            Some("add-left")
        );
        let counts = claims.counts();
        assert_eq!(
            (
                counts.hook.equations,
                counts.hook.unevaluated,
                counts.hook.unmodelled
            ),
            (2, 1, 1)
        );
    }
}

/// The load's scope pairs an equation with its hook's meaning only where the equation is
/// relevant: `sel`'s equation reaches no symbol the gate is asked about, so the load names no
/// hook pair, and the full check does.
#[test]
fn the_load_pairs_only_relevant_equations_with_their_hooks() {
    let definition = definition(&equation(
        "sel",
        &["B:SortBool{}", "X:SortAB{}", "Y:SortAB{}"],
        "Y:SortAB{}",
        "sel-last",
    ));
    assert!(definition.value_claims().unjoined().is_empty());
    assert_eq!(all(&definition).unjoined().len(), 1);
}

/// FUN's prelude holds every equation of `domains.md` at a hooked symbol (with the source
/// locations stripped): each one at an evaluated hook joins every equation of its hook's
/// meaning. `replaceAll(S, T, R) => replace(S, T, R, countAllOccurrences(S, T))` joins the
/// guarded lemma: the guard reads the content of `replace`'s equations, which are domains.md's two
/// rows here, not where they came from.
#[test]
fn the_preludes_hooked_equations_join_their_hooks_meanings() {
    let definition = prelude();
    let claims = all(&definition);
    let named = claims
        .unjoined()
        .iter()
        .filter(|pair| {
            pair.hook.is_some() || matches!(pair.reason, UnjoinedReason::UnmodelledHook(_))
        })
        .collect::<Vec<_>>();
    assert!(named.is_empty(), "{named:#?}");
    assert_eq!(
        crate::confluence::hooks::replace_symbols(&definition).len(),
        1
    );
    let counts = claims.counts();
    assert!(counts.hook.pairs > 0, "{counts:?}");
    assert_eq!(counts.hook.not_joined, 0);
    assert_eq!(counts.hook.unmodelled, 0);
}

/// The prelude with one more hooked symbol, `declaration`, declared in its main module.
fn prelude_with(declaration: &str) -> BackendDefinition {
    let header = "module FUN-UNTYPED\n  import K []\n";
    let source = include_str!("../../../tests/fixtures/fun-prelude-hooked-equations.kore")
        .replacen(header, &format!("{header}  {declaration}\n"), 1);
    BackendDefinition::internalize(&parse_definition(&source).expect("parses"), "FUN-UNTYPED")
        .expect("internalizes")
}

/// The hook pairs `definition`'s full check leaves unjoined: the first equation's unique id,
/// the second's label, and the reason.
fn unjoined_hook_pairs(
    definition: &BackendDefinition,
) -> Vec<(String, Option<String>, UnjoinedReason)> {
    all(definition)
        .unjoined()
        .iter()
        .filter(|pair| pair.hook.is_some())
        .map(|pair| {
            (
                pair.first.attributes.unique_id.clone(),
                pair.second.attributes.label.clone(),
                pair.reason.clone(),
            )
        })
        .collect()
}

/// A second symbol carrying a hook at the signature of the prelude's own denotes the same
/// function, the hook's (a hooked symbol is interpreted by its hook's function): a written
/// meaning built at a prelude equation names, among the symbols of one hook and signature, the
/// one the equation writes, so the prelude's equations still join their meanings. `LaltSubstr`
/// (`STRING.substr`) sorts before the prelude's `substr`, which `countAllOccurrences`'s second
/// equation writes in its right-hand side. Built with no paired equation, the meaning names the
/// first by name, `LaltSubstr`; built at an equation writing the prelude's `substr`, it names
/// that one. The contrast, the prelude alone (one symbol per hook), joins as well
/// (`the_preludes_hooked_equations_join_their_hooks_meanings`).
#[test]
fn a_second_symbol_of_a_hook_leaves_the_preludes_hooked_equations_joined() {
    use crate::{
        confluence::hooks::{HookSymbols, Meaning, meaning},
        rule::RuleRhs,
        term::{Sort, Term, Variable},
    };
    let definition = prelude_with(concat!(
        "hooked-symbol LaltSubstr{}(SortString{}, SortInt{}, SortInt{}) : SortString{} ",
        "[function{}(), functional{}(), hook{}(\"STRING.substr\"), total{}()]",
    ));
    let named = unjoined_hook_pairs(&definition);
    assert!(named.is_empty(), "{named:#?}");
    let counts = all(&definition).counts();
    assert!(counts.hook.pairs > 0, "{counts:?}");
    assert_eq!(counts.hook.not_joined, 0);

    let hooked = |hook: &str| {
        definition
            .symbols()
            .values()
            .filter(|symbol| symbol.attributes.hook.as_deref() == Some(hook))
            .collect::<Vec<_>>()
    };
    let [count] = hooked("STRING.countAllOccurrences")[..] else {
        panic!("one countAllOccurrences");
    };
    let substrs = hooked("STRING.substr");
    let prelude_substr = substrs
        .iter()
        .find(|symbol| &*symbol.name != "LaltSubstr")
        .expect("the prelude's substr");
    let variable = |name: &str, sort: Sort| Term::variable(Variable::new(name, sort));
    let (string, int) = (count.argument_sorts[0], count.result_sort);
    let lhs = Term::application(
        std::sync::Arc::clone(count),
        Vec::<Sort>::new(),
        vec![variable("S", string), variable("T", string)],
    );
    let rhs = Term::application(
        std::sync::Arc::clone(prelude_substr),
        Vec::<Sort>::new(),
        vec![
            variable("S", string),
            variable("I", int),
            variable("J", int),
        ],
    );
    let symbols = HookSymbols::of(&definition);
    let substr_named = |rhs: Option<&Term>| {
        let Meaning::Built(rules) = meaning(&symbols, "STRING.countAllOccurrences", &lhs, rhs, &[])
        else {
            panic!("countAllOccurrences has a written meaning");
        };
        let mut named = std::collections::BTreeSet::new();
        for rule in rules {
            if let RuleRhs::Term(rhs) = &rule.rhs {
                rhs.visit_symbols(&mut |symbol| {
                    if symbol.attributes.hook.as_deref() == Some("STRING.substr") {
                        named.insert(symbol.name.to_string());
                    }
                });
            }
        }
        named.into_iter().collect::<Vec<_>>()
    };
    assert_eq!(substr_named(None), ["LaltSubstr"]);
    assert_eq!(substr_named(Some(&rhs)), [prelude_substr.name.to_string()]);
}

/// The same in a condition: `LaltGe` (`INT.ge`) sorts before the prelude's `>=Int`, which
/// `countAllOccurrences`'s second equation writes only in its condition. The meaning built at
/// that equation names `>=Int`; the one built at the first equation (which writes `<Int`, no
/// `INT.ge`) names `LaltGe`, and its condition is still refuted against `find(S, T, 0) <Int 0`.
/// Unlike the right-hand side above, these pairs join (or are refuted) whichever symbol the
/// meaning names; the direct reading of the meaning pins the choice.
#[test]
fn a_second_symbol_of_a_condition_hook_leaves_the_preludes_hooked_equations_joined() {
    use crate::{
        confluence::hooks::{HookSymbols, Meaning, meaning},
        rule::Predicate,
        term::{Sort, Term, Variable},
    };
    let definition = prelude_with(concat!(
        "hooked-symbol LaltGe{}(SortInt{}, SortInt{}) : SortBool{} ",
        "[function{}(), functional{}(), hook{}(\"INT.ge\"), total{}()]",
    ));
    let named = unjoined_hook_pairs(&definition);
    assert!(named.is_empty(), "{named:#?}");

    let hooked = |hook: &str| {
        definition
            .symbols()
            .values()
            .filter(|symbol| symbol.attributes.hook.as_deref() == Some(hook))
            .collect::<Vec<_>>()
    };
    let [count] = hooked("STRING.countAllOccurrences")[..] else {
        panic!("one countAllOccurrences");
    };
    let prelude_ge = hooked("INT.ge")
        .into_iter()
        .find(|symbol| &*symbol.name != "LaltGe")
        .expect("the prelude's >=Int");
    let variable = |name: &str, sort: Sort| Term::variable(Variable::new(name, sort));
    let (string, int) = (count.argument_sorts[0], count.result_sort);
    let lhs = Term::application(
        std::sync::Arc::clone(count),
        Vec::<Sort>::new(),
        vec![variable("S", string), variable("T", string)],
    );
    let condition = [Predicate::Term(Term::application(
        std::sync::Arc::clone(prelude_ge),
        Vec::<Sort>::new(),
        vec![variable("I", int), variable("J", int)],
    ))];
    let symbols = HookSymbols::of(&definition);
    let ge_named = |requires: &[Predicate]| {
        let Meaning::Built(rules) =
            meaning(&symbols, "STRING.countAllOccurrences", &lhs, None, requires)
        else {
            panic!("countAllOccurrences has a written meaning");
        };
        let mut named = std::collections::BTreeSet::new();
        for rule in rules {
            for predicate in rule.requires.iter() {
                predicate.visit_terms(&mut |term| {
                    term.visit_symbols(&mut |symbol| {
                        if symbol.attributes.hook.as_deref() == Some("INT.ge") {
                            named.insert(symbol.name.to_string());
                        }
                    });
                });
            }
        }
        named.into_iter().collect::<Vec<_>>()
    };
    assert_eq!(ge_named(&[]), ["LaltGe"]);
    assert_eq!(ge_named(&condition), [prelude_ge.name.to_string()]);
}

fn prelude() -> BackendDefinition {
    let source = include_str!("../../../tests/fixtures/fun-prelude-hooked-equations.kore");
    BackendDefinition::internalize(&parse_definition(source).expect("parses"), "FUN-UNTYPED")
        .expect("internalizes")
}

/// Review A, B1: a written meaning is a fixed identity of a builtin, so besides the hooked symbol
/// itself it names only constructors, literals and symbols whose hook the evaluator applies,
/// never a symbol whose meaning the definition's equations supply (`STRING.replace`), except
/// a `replace` whose equations are exactly domains.md's two rows by content
/// (`hooks::replace_symbols`), which the guarded lemma of `replaceAll` names.
#[test]
fn every_written_meaning_names_only_evaluated_builtins() {
    use crate::{
        confluence::hooks::{HookSymbols, Meaning, WRITTEN, meaning},
        term::{HeadRole, Term, TermKind, Variable},
    };
    let definition = prelude();
    let symbols = HookSymbols::of(&definition);
    for hook in WRITTEN {
        let symbol = definition
            .symbols()
            .values()
            .find(|symbol| symbol.attributes.hook.as_deref() == Some(hook))
            .expect("the prelude declares the hook");
        let sort_arguments = if symbol.sort_variables.is_empty() {
            Vec::new()
        } else {
            vec![crate::term::Sort::simple("SortK")]
        };
        let arguments = symbol
            .argument_sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| {
                let sort = if matches!(sort.node(), crate::term::SortNode::Variable(_)) {
                    crate::term::Sort::simple("SortK")
                } else {
                    *sort
                };
                Term::variable(Variable::new(format!("Z{index}"), sort))
            })
            .collect();
        let lhs = Term::application(std::sync::Arc::clone(symbol), sort_arguments, arguments);
        let guarded = crate::confluence::hooks::replace_symbols(&definition);
        let Meaning::Built(rules) = meaning(&symbols, hook, &lhs, None, &[]) else {
            panic!("{hook} has no written meaning in the prelude");
        };
        for rule in rules {
            let mut terms = vec![rule.lhs.clone()];
            if let crate::rule::RuleRhs::Term(rhs) = &rule.rhs {
                terms.push(rhs.clone());
            }
            for predicate in rule.requires.iter() {
                if let crate::rule::Predicate::Equals(left, right) = predicate {
                    terms.extend([left.clone(), right.clone()]);
                }
            }
            for term in terms {
                term.visit_symbols(&mut |used| {
                    let fixed = used.name == symbol.name
                        || guarded.iter().any(|replace| replace.name == used.name)
                        || used.attributes.head_role() == HeadRole::FreeConstructor
                        || matches!(term.kind(), TermKind::DomainValue { .. })
                        || used
                            .attributes
                            .hook
                            .as_deref()
                            .is_some_and(crate::builtin::evaluates);
                    assert!(fixed, "{hook}'s meaning names `{}`", used.name);
                });
            }
        }
    }
}

/// `BackendDefinition::hook_value_claims()` agrees with `value_claims_in_scope(CheckScope::All)`
/// on every hook pair and `UnmodelledHook` report, both on the hook-only fast path and after
/// `CheckScope::All` has populated the shared `OnceLock`.
#[test]
fn hook_value_claims_matches_all_and_reuses_cached_all() {
    let hook_findings = |claims: &ValueClaims| -> Vec<(String, Option<String>, String)> {
        claims
            .unjoined()
            .iter()
            .filter(|pair| {
                pair.hook.is_some() || matches!(pair.reason, UnjoinedReason::UnmodelledHook(_))
            })
            .map(|pair| {
                (
                    pair.first.attributes.unique_id.clone(),
                    pair.hook.as_ref().map(ToString::to_string),
                    pair.reason.to_string(),
                )
            })
            .collect()
    };

    // 1. All hooked equations join (prelude): fast path matches CheckScope::All, and calling
    //    CheckScope::All afterwards populates the shared cache for subsequent hook_value_claims.
    let joined_def = prelude_with("");
    let fast = joined_def.hook_value_claims();
    let full = joined_def.value_claims_in_scope(CheckScope::All);
    assert_eq!(hook_findings(&fast), hook_findings(&full));
    assert!(hook_findings(&fast).is_empty());
    let cached = joined_def.hook_value_claims();
    assert_eq!(hook_findings(&cached), hook_findings(&full));

    // 2. A disagreeing hooked equation: fast path sees an unjoined hook pair and falls back to
    //    CheckScope::All, matching it exactly.
    let bad_def = definition(&equation(
        "sel",
        &["B:SortBool{}", "X:SortAB{}", "Y:SortAB{}"],
        "Y:SortAB{}",
        "bad-sel",
    ));
    let fast_bad = bad_def.hook_value_claims();
    let full_bad = bad_def.value_claims_in_scope(CheckScope::All);
    assert_eq!(hook_findings(&fast_bad), hook_findings(&full_bad));
    assert!(!hook_findings(&fast_bad).is_empty());

    // 3. An unmodelled evaluated hook (`addAB` hooked to INT.add on SortAB): fast path reports
    //    UnmodelledHook identically.
    let unmodelled_def = definition(&equation(
        "addAB",
        &["X:SortAB{}", "Y:SortAB{}"],
        "X:SortAB{}",
        "unmodelled-add",
    ));
    let fast_unmod = unmodelled_def.hook_value_claims();
    let full_unmod = unmodelled_def.value_claims_in_scope(CheckScope::All);
    assert_eq!(hook_findings(&fast_unmod), hook_findings(&full_unmod));
    assert!(!hook_findings(&fast_unmod).is_empty());
}

/// `hook_value_claims()` applies `restricted_by` using sibling `attributes.priority` (matching
/// `CheckScope::All` on `owise` equations at a hooked symbol) and `is_cache_bypassed()` keeps
/// test hooks (`without_replace_lemma`, `recording_overlaps`, `switches::with`) from reading or
/// poisoning the shared `all_value_claims` cache.
#[test]
fn hook_value_claims_respects_owise_priority_and_bypass_hooks() {
    let owise_def = definition(
        r#"
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(
                \in{SortBool{}, R}(X0:SortBool{}, \dv{SortBool{}}("true")),
                \and{R}(
                    \in{SortAB{}, R}(X1:SortAB{}, X:SortAB{}),
                    \and{R}(\in{SortAB{}, R}(X2:SortAB{}, Y:SortAB{}), \top{R}())
                )
            )),
            \equals{SortAB{}, R}(sel{}(X0:SortBool{}, X1:SortAB{}, X2:SortAB{}), \and{SortAB{}}(X:SortAB{}, \top{SortAB{}}()))
        ) [label{}("sel-true"), priority{}("50")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(
                \in{SortBool{}, R}(X0:SortBool{}, B:SortBool{}),
                \and{R}(
                    \in{SortAB{}, R}(X1:SortAB{}, X:SortAB{}),
                    \and{R}(\in{SortAB{}, R}(X2:SortAB{}, Y:SortAB{}), \top{R}())
                )
            )),
            \equals{SortAB{}, R}(sel{}(X0:SortBool{}, X1:SortAB{}, X2:SortAB{}), \and{SortAB{}}(Y:SortAB{}, \top{SortAB{}}()))
        ) [label{}("sel-owise"), owise{}(), priority{}("200")]
        "#,
    );
    let fast = owise_def.hook_value_claims();
    let full = owise_def.value_claims_in_scope(CheckScope::All);
    assert!(
        fast.unjoined()
            .iter()
            .all(|pair| pair.hook.is_none() && !matches!(pair.reason, UnjoinedReason::UnmodelledHook(_))),
        "owise fallback restricted by priority 50 sibling should join its hook meaning: {:#?}",
        fast.unjoined()
    );
    assert!(
        full.unjoined()
            .iter()
            .all(|pair| pair.hook.is_none() && !matches!(pair.reason, UnjoinedReason::UnmodelledHook(_))),
        "{:#?}",
        full.unjoined()
    );

    // `without_replace_lemma`, `recording_overlaps`, and `switches::with` bypass the cache:
    // running inside them must neither poison `all_value_claims` nor read a cached verdict.
    let prelude_def = prelude_with("");
    let without_lemma_claims = crate::confluence::hooks::without_replace_lemma(|| {
        prelude_def.value_claims_in_scope(CheckScope::All)
    });
    assert!(
        without_lemma_claims
            .unjoined()
            .iter()
            .any(|pair| pair.hook.is_some()),
        "without_replace_lemma should leave replaceAll unjoined"
    );
    // Subsequent normal call must see all prelude hook equations joined (cache not poisoned).
    let clean_claims = prelude_def.value_claims_in_scope(CheckScope::All);
    assert!(
        clean_claims
            .unjoined()
            .iter()
            .all(|pair| pair.hook.is_none()),
        "normal CheckScope::All must not inherit poisoned without_replace_lemma result"
    );
    // Now that `all_value_claims` IS populated, calling inside `without_replace_lemma`,
    // `recording_overlaps`, or `switches::with` must bypass the cached clean verdict.
    let bypassed_lemma = crate::confluence::hooks::without_replace_lemma(|| {
        prelude_def.hook_value_claims()
    });
    assert!(
        bypassed_lemma
            .unjoined()
            .iter()
            .any(|pair| pair.hook.is_some()),
        "hook_value_claims under without_replace_lemma must bypass cached clean verdict"
    );
    let (_, recorded) = crate::confluence::recording_overlaps(|| {
        owise_def.value_claims_in_scope(CheckScope::All)
    });
    assert!(
        !recorded.is_empty(),
        "recording_overlaps must run live instead of returning cached all_value_claims"
    );
    let switches = crate::confluence::switches::Switches {
        refute_every_condition: true,
        ..Default::default()
    };
    let switched = crate::confluence::switches::with(switches, || {
        let bad = definition(&equation(
            "sel",
            &["B:SortBool{}", "X:SortAB{}", "Y:SortAB{}"],
            "Y:SortAB{}",
            "bad-sel",
        ));
        let _ = bad.value_claims_in_scope(CheckScope::All);
        bad
    });
    // Because `switches` was non-default, `bad`'s cache was not populated by the switched run;
    // a clean run afterwards must still report the unjoined hook pair.
    let normal_bad = switched.value_claims_in_scope(CheckScope::All);
    assert!(
        normal_bad.unjoined().iter().any(|pair| pair.hook.is_some()),
        "switched run must not poison all_value_claims"
    );
}
