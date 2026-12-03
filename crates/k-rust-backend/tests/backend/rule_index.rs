use k_rust_backend::{
    definition::BackendDefinition,
    matching::{MatchMode, MatchResult, match_terms_in_definition},
    rewrite::Pattern,
    rule::{
        CellIndex, IndexedRewriteRule, TermIndex, applicable_rewrite_groups, rule_index,
        subject_index, term_index,
    },
    term::Name,
};
use k_rust_kore::kore::{
    ast::KoreString,
    parser::{parse_definition, parse_pattern},
};
use proptest::prelude::*;

use super::support::internal_term;

fn definition() -> BackendDefinition {
    definition_with("")
}

/// The K-shaped index fixture: [`index_syntax`] with kompile's F2/F3 sentences, so its
/// constructors are apart and injective by written sentences and the index drops by them.
fn definition_with(extra_axioms: &str) -> BackendDefinition {
    BackendDefinition::internalize(
        &super::support::with_constructor_axioms(index_syntax(extra_axioms)),
        "MAIN",
    )
    .expect("index definition should internalize")
}

/// The index fixture with F3 for `top` and `<k>` only: the path to the `<k>` head is decomposed
/// by written sentences, and the heads `A` and `B` are apart by `constructor{}()` alone.
fn bare_definition_with(extra_axioms: &str) -> BackendDefinition {
    BackendDefinition::internalize(
        &super::support::with_constructor_axioms_of(index_syntax(extra_axioms), |name| {
            matches!(name, "top" | "Lbl'-LT-'k'-GT-'")
        }),
        "MAIN",
    )
    .expect("index definition should internalize")
}

fn index_syntax(extra_axioms: &str) -> k_rust_kore::kore::ast::Definition {
    parse_definition(
        &(r#"[]
        module MAIN
          sort SortK{} []
          sort SortKItem{} []
          sort SortToken{} [hasDomainValues{}()]
          hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
          sort SortKCell{} []
          sort SortGeneratedTopCell{} []
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
          symbol dotk{}() : SortK{} [constructor{}(), total{}()]
          symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), total{}()]
          symbol top{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
          symbol other{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
          symbol unknown{}() : SortGeneratedTopCell{} [function{}(), total{}(), no-evaluators{}()]
          symbol A{}() : SortKItem{} [constructor{}(), total{}()]
          symbol B{}() : SortKItem{} [constructor{}(), total{}()]
          symbol f{}() : SortKItem{} [function{}(), total{}()]
          axiom{R} \exists{R}(Val:SortKItem{},
            \equals{SortKItem{}, R}(Val:SortKItem{},
              inj{SortToken{}, SortKItem{}}(From:SortToken{})))
            [subsort{SortToken{}, SortKItem{}}()]
          axiom{R} \exists{R}(Val:SortKItem{},
            \equals{SortKItem{}, R}(Val:SortKItem{},
              inj{SortString{}, SortKItem{}}(From:SortString{})))
            [subsort{SortString{}, SortKItem{}}()]
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(B{}(), dotk{}())))
          ) [label{}("A-first"), priority{}("50")]
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(B{}(), dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}())))
          ) [label{}("B-only"), priority{}("50")]
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}())))
          ) [label{}("A-second"), priority{}("50")]
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(X:SortKItem{}, dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(X:SortKItem{}, dotk{}())))
          ) [label{}("wild"), priority{}("50")]
        "#
        .to_owned()
            + extra_axioms
            + "endmodule []"),
    )
    .expect("index definition should parse")
}

fn old_candidates<'a>(
    definition: &'a BackendDefinition,
    index: &TermIndex,
) -> Vec<&'a IndexedRewriteRule> {
    let covered = if index == &TermIndex::Variable {
        vec![index]
    } else {
        vec![index, &TermIndex::Variable]
    };
    covered
        .into_iter()
        .filter_map(|covered| definition.rewrite_theory().get(covered))
        .flat_map(|groups| groups.values())
        .flatten()
        .collect()
}

fn candidate_ids(
    definition: &BackendDefinition,
    subject: &k_rust_backend::term::Term,
) -> Vec<String> {
    applicable_rewrite_groups(definition, &subject_index(definition, subject))
        .into_values()
        .flatten()
        .map(|rule| rule.attributes.unique_id.clone())
        .collect()
}

fn indexed(definition: &BackendDefinition, head: &str) -> k_rust_backend::term::Term {
    internal_term(
        definition,
        &format!("top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, dotk{{}}())))"),
    )
}

#[test]
fn non_rigid_top_selects_rules_under_every_symbol() {
    let definition = definition_with(
        r#"
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              other{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(B{}(), dotk{}())))
          ) [label{}("other"), priority{}("50")]
        "#,
    );
    let expected = ["other", "A-first", "B-only", "A-second", "wild"];
    let variable = internal_term(&definition, "C:SortGeneratedTopCell{}");
    let function = internal_term(&definition, "unknown{}()");
    assert_eq!(candidate_ids(&definition, &variable), expected);
    assert_eq!(candidate_ids(&definition, &function), expected);
    assert_eq!(
        candidate_ids(&definition, &indexed(&definition, "A{}()")),
        ["A-first", "A-second", "wild"]
    );
}

#[test]
fn anything_on_either_side_disables_filtering_and_none_covers_only_anything() {
    let concrete = CellIndex::Constructor(Name::from("A"));
    assert!(CellIndex::Anything.covers(&concrete));
    assert!(concrete.covers(&CellIndex::Anything));
    assert!(concrete.covers(&concrete));
    assert!(!CellIndex::None.covers(&CellIndex::None));
    assert!(!CellIndex::None.covers(&concrete));
    assert!(CellIndex::None.covers(&CellIndex::Anything));
}

/// Two hooked values of different texts are refuted by the matcher with no reading, so their
/// keys do not cover each other. Two hookless literals are apart only under a reading of
/// kk:t440-hookless-token-dv, so a hookless literal's key covers every value key, and a value
/// key covers it; against a constructor it is still a value, refuted.
#[test]
fn a_hookless_literal_key_covers_every_value_key_and_no_constructor() {
    let one = CellIndex::Value(KoreString::from("1"));
    let two = CellIndex::Value(KoreString::from("2"));
    let constructor = CellIndex::Constructor(Name::from("A"));
    assert!(!one.covers(&two));
    for value in [&one, &two, &CellIndex::HooklessValue] {
        assert!(CellIndex::HooklessValue.covers(value), "{value:?}");
        assert!(value.covers(&CellIndex::HooklessValue), "{value:?}");
    }
    assert!(!CellIndex::HooklessValue.covers(&constructor));
    assert!(!constructor.covers(&CellIndex::HooklessValue));
}

#[test]
fn meet_is_commutative_idempotent_and_rejects_conflicts() {
    let a = CellIndex::Constructor(Name::from("A"));
    let b = CellIndex::Constructor(Name::from("B"));
    assert_eq!(a.clone().meet(a.clone()), a);
    assert_eq!(CellIndex::Anything.meet(a.clone()), a);
    assert_eq!(a.clone().meet(b.clone()), CellIndex::None);
    assert_eq!(
        a.meet(b.clone()),
        b.meet(CellIndex::Constructor(Name::from("A")))
    );
}

/// A conjunction's key covers every subject key both conjuncts' keys cover, and a function
/// conjunct, keyed `Anything` since the matcher evaluates or defers it, leaves the other key.
#[test]
fn meet_covers_what_both_conjuncts_cover() {
    let keys = [
        CellIndex::None,
        CellIndex::Anything,
        CellIndex::Constructor(Name::from("A")),
        CellIndex::Constructor(Name::from("B")),
        CellIndex::Overloaded,
        CellIndex::Anywhere(Name::from("h")),
        CellIndex::Anywhere(Name::from("i")),
        CellIndex::Value(KoreString::from(b"1".to_vec())),
        CellIndex::Value(KoreString::from(b"2".to_vec())),
        CellIndex::HooklessValue,
        CellIndex::Map,
        CellIndex::List,
        CellIndex::Set,
    ];
    for left in &keys {
        for right in &keys {
            let meet = left.clone().meet(right.clone());
            assert_eq!(
                meet,
                right.clone().meet(left.clone()),
                "{left:?} /\\ {right:?}"
            );
            for subject in &keys {
                if left.covers(subject) && right.covers(subject) {
                    assert!(
                        meet.covers(subject),
                        "{left:?} /\\ {right:?} = {meet:?} drops {subject:?}"
                    );
                }
            }
        }
    }
    let a = CellIndex::Constructor(Name::from("A"));
    assert_eq!(CellIndex::Anything.meet(a.clone()), a);
    assert_eq!(
        CellIndex::Overloaded.meet(CellIndex::Anywhere(Name::from("h"))),
        CellIndex::Overloaded
    );
}

#[test]
fn indexes_the_injection_stripped_k_sequence_head() {
    let definition = definition();
    let term = indexed(&definition, "inj{SortKItem{}, SortKItem{}}(A{}())");
    assert_eq!(
        rule_index(&definition, &term).cells(),
        &[CellIndex::Constructor(Name::from("A")), CellIndex::Anything]
    );
}

#[test]
fn functions_are_wildcards_and_anywhere_heads_are_rigid_only_in_rules() {
    // The anywhere head's rigid normal forms rest on `functional{}()` alone: outside a run they
    // withhold (krust-load-claims-carry-readings); a default run takes `functional-axiom`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = definition();
    let term = indexed(&definition, "f{}()");
    assert_eq!(
        rule_index(&definition, &term).cells(),
        &[CellIndex::Anything, CellIndex::Anything]
    );
    assert_eq!(
        subject_index(&definition, &term).cells(),
        &[CellIndex::Anything, CellIndex::Anything]
    );
    assert_eq!(
        candidate_ids(&definition, &term),
        ["A-first", "B-only", "A-second", "wild"]
    );
    let definition = shape_definition();
    let anywhere = internal_term(
        &definition,
        "top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS1{}, SortKItem{}}(h1{}()), dotk{}())))",
    );
    assert_eq!(
        rule_index(&definition, &anywhere).cells(),
        &[CellIndex::Anywhere(Name::from("h1")), CellIndex::Anything]
    );
    assert_eq!(
        subject_index(&definition, &anywhere).cells(),
        &[CellIndex::Anything, CellIndex::Anything]
    );
}

/// A hooked value is keyed by its text, byte for byte. The contrast, the same text at the
/// hookless `SortToken`, is keyed without it (`CellIndex::HooklessValue`).
#[test]
fn indexes_domain_values_without_losing_bytes() {
    let definition = definition();
    let keyed = |sort: &str| {
        let syntax = parse_pattern(&format!(
            r#"top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{{sort}{{}}, SortKItem{{}}}}(\dv{{{sort}{{}}}}("\xff")), dotk{{}}())))"#,
        ))
        .expect("byte-preserving subject should parse");
        let term = definition
            .admit_unverified(&syntax, &[])
            .internalize_term()
            .expect("licensed injection should internalize");
        rule_index(&definition, &term).cells().to_vec()
    };
    assert_eq!(
        keyed("SortString"),
        [
            // The literal's code point U+00FF, stored as UTF-8 as every non-`Bytes` value is.
            CellIndex::Value(KoreString::from("\u{ff}")),
            CellIndex::Anything
        ]
    );
    assert_eq!(
        keyed("SortToken"),
        [CellIndex::HooklessValue, CellIndex::Anything]
    );
}

#[test]
fn absent_or_unstructured_k_cells_are_wildcards() {
    let definition = definition();
    let absent = internal_term(&definition, "A{}()");
    let malformed = internal_term(&definition, "top{}(Lbl'-LT-'k'-GT-'{}(dotk{}()))");
    assert_eq!(
        rule_index(&definition, &absent).cells(),
        &[CellIndex::Anything, CellIndex::Anything]
    );
    assert_eq!(
        rule_index(&definition, &malformed).cells(),
        &[
            CellIndex::Constructor(Name::from("dotk")),
            CellIndex::Anything
        ]
    );
}

/// A rule `<k> X ~> NEXT ~> R </k>` with a rigid `NEXT`, as a cooling rule is.
fn next_item_rule(label: &str, next: &str) -> String {
    format!(
        r#"axiom{{}} \rewrites{{SortGeneratedTopCell{{}}}}(
            \and{{SortGeneratedTopCell{{}}}}(
              top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(X:SortKItem{{}}, kseq{{}}({next}, R:SortK{{}})))),
              \top{{SortGeneratedTopCell{{}}}}()
            ),
            top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(X:SortKItem{{}}, R:SortK{{}})))
          ) [label{{}}("{label}"), priority{{}}("50")]
        "#
    )
}

/// The next-item rules, with kompile's F2/F3 where `written`, else with F3 for the path only.
fn next_item_definition(written: bool) -> BackendDefinition {
    let rules = next_item_rule("then-A", "A{}()")
        + &next_item_rule("then-B", "B{}()")
        + &next_item_rule("then-f", "f{}()");
    if written {
        definition_with(&rules)
    } else {
        bare_definition_with(&rules)
    }
}

#[test]
fn indexes_the_item_after_the_k_sequence_head() {
    let definition = next_item_definition(true);
    let then_a = |head: &str, next: &str| {
        internal_term(
            &definition,
            &format!(
                "top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, kseq{{}}({next}, dotk{{}}()))))"
            ),
        )
    };
    assert_eq!(
        subject_index(&definition, &then_a("B{}()", "A{}()")).cells(),
        &[
            CellIndex::Constructor(Name::from("B")),
            CellIndex::Constructor(Name::from("A"))
        ]
    );
    assert_eq!(
        candidate_ids(&definition, &then_a("B{}()", "A{}()")),
        ["B-only", "wild", "then-A", "then-f"]
    );
    // A subject-side function in the next position may still evaluate to anything.
    assert_eq!(
        candidate_ids(&definition, &then_a("B{}()", "f{}()")),
        ["B-only", "wild", "then-A", "then-B", "then-f"]
    );
}

#[test]
fn filtering_keeps_priority_and_declaration_order() {
    let definition = definition();
    let subject = indexed(&definition, "A{}()");
    assert_eq!(
        candidate_ids(&definition, &subject),
        ["A-first", "A-second", "wild"]
    );
}

/// The recording path of the index pre-filter. The rule `B-only` is apart from a subject whose
/// `<k>` head is `A` in every reading of kk:t396-ctor-attribute-alone: by kompile's F2, and in
/// [`bare_definition_with`] (no F2 for `A`, `B`) because no sentence equates them (t396 (4)),
/// so the index drops it in both. The contrast is the cause: the rule `cell-only`, whose head
/// `cell(B, B)` is of a constructor carrying `unit{}()`, is apart from `A` only under
/// `no-confusion`, which the default `constructors-unless-equated` does not state (t396 (11),
/// ruling a8), so the index keeps it and the matcher decides it: a strict scope stops at
/// kk:t396, a default scope records `constructors-unless-equated` and leaves the match
/// undecided.
#[test]
fn the_index_keeps_a_rule_apart_from_the_subject_only_by_the_constructor_attribute() {
    use k_rust_backend::{
        matching::UndecidedReason,
        open_point::{OpenPoint, ReadingMode, ReadingScope},
    };
    let ids = |definition: &BackendDefinition| {
        candidate_ids(definition, &indexed(definition, "A{}()"))
    };
    assert_eq!(ids(&definition()), ["A-first", "A-second", "wild"]);
    assert_eq!(
        ids(&bare_definition_with("")),
        ["A-first", "A-second", "wild"]
    );
    let definition = bare_definition_with(
        r#"
          symbol cell{}(SortKItem{}, SortKItem{}) : SortKItem{} [constructor{}(), unit{}(A{}())]
          axiom{} \rewrites{SortGeneratedTopCell{}}(
            \and{SortGeneratedTopCell{}}(
              top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(cell{}(B{}(), B{}()), dotk{}()))),
              \top{SortGeneratedTopCell{}}()
            ),
            top{}(Lbl'-LT-'k'-GT-'{}(kseq{}(A{}(), dotk{}())))
          ) [label{}("cell-only"), priority{}("50")]
        "#,
    );
    assert_eq!(
        ids(&definition),
        ["A-first", "A-second", "wild", "cell-only"]
    );
    let subject = indexed(&definition, "A{}()");
    let b_only = old_candidates(&definition, &TermIndex::Symbol(Name::from("top")))
        .into_iter()
        .find(|stored| stored.attributes.label.as_deref() == Some("cell-only"))
        .expect("cell-only is stored")
        .rule
        .clone();
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let result =
            match_terms_in_definition(MatchMode::Rewrite, &definition, &b_only.lhs, &subject);
        assert!(
            matches!(
                result,
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
            ),
            "{result:?}"
        );
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
        );
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    let result = match_terms_in_definition(MatchMode::Rewrite, &definition, &b_only.lhs, &subject);
    assert!(
        matches!(
            result,
            MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
        ),
        "{result:?}"
    );
    let readings = scope
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect::<Vec<_>>();
    assert_eq!(
        readings,
        [("constructor-attribute-meaning", "constructors-unless-equated")]
    );
}

proptest! {
    #[test]
    fn indexed_candidates_equal_the_old_sequence_filtered_by_coverage(use_a in any::<bool>()) {
        let definition = definition();
        let subject = indexed(&definition, if use_a { "A{}()" } else { "B{}()" });
        let subject_index = subject_index(&definition, &subject);
        let expected = old_candidates(&definition, &term_index(&subject))
            .into_iter()
            .filter(|stored| stored.index.covers(&subject_index))
            .map(|stored| stored.attributes.unique_id.clone())
            .collect::<Vec<_>>();
        prop_assert_eq!(candidate_ids(&definition, &subject), expected);
    }

    #[test]
    fn every_filtered_rigid_next_item_would_have_failed_matching(
        head_a in any::<bool>(),
        next in prop::sample::select(vec!["A{}()", "B{}()", "f{}()"]),
        written in any::<bool>(),
    ) {
        let definition = next_item_definition(written);
        let head = if head_a { "A{}()" } else { "B{}()" };
        let subject = internal_term(
            &definition,
            &format!("top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, kseq{{}}({next}, dotk{{}}()))))"),
        );
        let subject_index = subject_index(&definition, &subject);
        for stored in old_candidates(&definition, &term_index(&subject)) {
            if !stored.index.covers(&subject_index) {
                prop_assert!(matches!(
                    match_terms_in_definition(
                        MatchMode::Rewrite,
                        &definition,
                        &stored.lhs,
                        &subject,
                    ),
                    MatchResult::Failed(_)
                ));
            }
        }
    }

    #[test]
    fn every_filtered_rigid_head_would_have_failed_matching(
        use_a in any::<bool>(),
        written in any::<bool>(),
    ) {
        let definition = if written { definition() } else { bare_definition_with("") };
        let subject = indexed(&definition, if use_a { "A{}()" } else { "B{}()" });
        let subject_index = subject_index(&definition, &subject);
        for stored in old_candidates(&definition, &term_index(&subject)) {
            if !stored.index.covers(&subject_index) {
                prop_assert!(matches!(
                    match_terms_in_definition(
                        MatchMode::Rewrite,
                        &definition,
                        &stored.lhs,
                        &subject,
                    ),
                    MatchResult::Failed(_)
                ));
            }
        }
    }
}

/// `app` (with only `anywhere` equations) overloads the constructor `appv`; `plus` and `v` are in
/// no overload relation. The family `{app, appv}` has no function production and `appv` sits at
/// the meet of the two, so it is closed under meets.
fn overload_definition() -> BackendDefinition {
    overload_definition_with("anywhere{}(), functional{}(), injective{}(), no-evaluators{}()")
}

/// [`overload_definition`] with `app` declared by `app_attributes`.
fn overload_definition_with(app_attributes: &str) -> BackendDefinition {
    let rule = |label: &str, head: &str| {
        format!(
            r#"axiom{{}} \rewrites{{SortGeneratedTopCell{{}}}}(
                \and{{SortGeneratedTopCell{{}}}}(
                  top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, R:SortK{{}}))),
                  \top{{SortGeneratedTopCell{{}}}}()
                ),
                top{{}}(Lbl'-LT-'k'-GT-'{{}}(R:SortK{{}}))
              ) [label{{}}("{label}"), priority{{}}("50")]
            "#
        )
    };
    let syntax = parse_definition(
        &(r#"[]
        module MAIN
          sort SortK{} []
          sort SortKItem{} []
          sort SortExp{} []
          sort SortVal{} []
          sort SortKCell{} []
          sort SortGeneratedTopCell{} []
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
          symbol dotk{}() : SortK{} [constructor{}(), total{}()]
          symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), total{}()]
          symbol top{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
          symbol v{}() : SortVal{} [constructor{}(), total{}()]
          symbol appv{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), total{}()]
          symbol app{}(SortExp{}, SortExp{}) : SortExp{}
            ["#
        .to_owned()
            + app_attributes
            + r#"]
          symbol plus{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), total{}()]
          axiom{R} \exists{R}(
              Value:SortExp{},
              \equals{SortExp{}, R}(Value:SortExp{}, inj{SortVal{}, SortExp{}}(From:SortVal{}))
          ) [subsort{SortVal{}, SortExp{}}()]
          axiom{R} \exists{R}(
              Value:SortKItem{},
              \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortExp{}, SortKItem{}}(From:SortExp{}))
          ) [subsort{SortExp{}, SortKItem{}}()]
          axiom{R} \exists{R}(
              Value:SortKItem{},
              \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortVal{}, SortKItem{}}(From:SortVal{}))
          ) [subsort{SortVal{}, SortKItem{}}()]
          axiom{} \equals{SortExp{}, SortExp{}}(
              app{}(inj{SortVal{}, SortExp{}}(V1:SortVal{}), inj{SortVal{}, SortExp{}}(V2:SortVal{})),
              inj{SortVal{}, SortExp{}}(appv{}(V1:SortVal{}, V2:SortVal{}))
          ) [symbol-overload{}(app{}(), appv{}())]
        "#
            + &rule(
                "plus",
                "inj{SortExp{}, SortKItem{}}(plus{}(X:SortExp{}, Y:SortExp{}))",
            )
            + &rule(
                "app",
                "inj{SortExp{}, SortKItem{}}(app{}(X:SortExp{}, Y:SortExp{}))",
            )
            + &rule(
                "appv",
                "inj{SortVal{}, SortKItem{}}(appv{}(X:SortVal{}, Y:SortVal{}))",
            )
            + &rule("v", "inj{SortVal{}, SortKItem{}}(v{}())")
            + "endmodule []"),
    )
    .expect("overload definition should parse");
    BackendDefinition::internalize(&super::support::with_constructor_axioms(syntax), "MAIN")
        .expect("overload definition should internalize")
}

/// Subject heads: a constructor outside every overload, an `app` redex of the overload equation,
/// an `app` no equation rewrites (its first argument is not an injection), a symbolic `app`
/// that the overload equation rewrites for some instances, the overloaded constructor `appv`,
/// and a constant.
const OVERLOAD_SUBJECT_HEADS: [&str; 6] = [
    "inj{SortExp{}, SortKItem{}}(plus{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortExp{}, SortKItem{}}(app{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortExp{}, SortKItem{}}(app{}(plus{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}())), inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortExp{}, SortKItem{}}(app{}(E:SortExp{}, inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortVal{}, SortKItem{}}(appv{}(v{}(), v{}()))",
    "inj{SortVal{}, SortKItem{}}(v{}())",
];

/// A rigid head of a production of a family that overload-uncovered-arguments rules (here a
/// family of constructor productions closed under meets) is told apart from a head outside the
/// family only by `overload-equal`'s distinctness at uncovered arguments, which the matcher reads
/// and records, so the index keys nothing for it, on the subject side or the rule side.
/// Contrast: in a family with a function production the row has no say, and a rigid overloaded
/// head is still keyed apart from the heads outside every overload
/// ([`rigid_heads_of_an_unruled_overload_family_are_keyed_apart_from_heads_outside_every_overload`]).
#[test]
fn rigid_heads_of_a_ruled_overload_family_key_nothing() {
    let definition = overload_definition();
    for head in [OVERLOAD_SUBJECT_HEADS[2], OVERLOAD_SUBJECT_HEADS[4]] {
        let rigid = indexed(&definition, head);
        assert_eq!(
            subject_index(&definition, &rigid).cells(),
            &[CellIndex::Anything, CellIndex::Anything]
        );
        assert_eq!(
            candidate_ids(&definition, &rigid),
            ["plus", "app", "appv", "v"]
        );
    }
    // The rules rooted at `app` and `appv` key nothing either, so a subject outside the family
    // is offered them.
    let plus = indexed(&definition, OVERLOAD_SUBJECT_HEADS[0]);
    assert_eq!(candidate_ids(&definition, &plus), ["plus", "app", "appv"]);
    assert!(CellIndex::Overloaded.covers(&CellIndex::Anywhere(Name::from("h"))));
    assert!(!CellIndex::Overloaded.covers(&CellIndex::Constructor(Name::from("A"))));
}

/// `appv`'s family has the function production `app`, so overload-uncovered-arguments has no say
/// there, and a rigid `appv` head is keyed apart from the heads outside every overload: overload
/// resolution needs both heads in one relation, and the matcher fails two distinct roots
/// otherwise.
#[test]
fn rigid_heads_of_an_unruled_overload_family_are_keyed_apart_from_heads_outside_every_overload() {
    let definition = overload_definition_with("function{}(), functional{}(), no-evaluators{}()");
    let appv = indexed(&definition, OVERLOAD_SUBJECT_HEADS[4]);
    assert_eq!(
        subject_index(&definition, &appv).cells(),
        &[CellIndex::Overloaded, CellIndex::Anything]
    );
    assert_eq!(candidate_ids(&definition, &appv), ["app", "appv"]);
    let plus = indexed(&definition, OVERLOAD_SUBJECT_HEADS[0]);
    assert_eq!(candidate_ids(&definition, &plus), ["plus", "app"]);
}

#[test]
fn applications_an_overload_equation_rewrites_key_nothing() {
    let definition = overload_definition();
    // An `app` application that an equation rewrites, for every instance or only for some, may
    // denote a value with another head, so it keys nothing.
    for head in [OVERLOAD_SUBJECT_HEADS[1], OVERLOAD_SUBJECT_HEADS[3]] {
        let app = indexed(&definition, head);
        assert_eq!(
            subject_index(&definition, &app).cells(),
            &[CellIndex::Anything, CellIndex::Anything]
        );
        assert_eq!(
            candidate_ids(&definition, &app),
            ["plus", "app", "appv", "v"]
        );
    }
}

proptest! {
    #[test]
    fn every_rule_an_overload_key_filters_would_have_failed_matching(
        head in prop::sample::select(OVERLOAD_SUBJECT_HEADS.to_vec()),
        app_is_a_function in any::<bool>(),
    ) {
        // With `app` a constructor production the family is closed under meets and no rigid head
        // keys `Overloaded`; with `app` a function the family is outside the row and `appv` does.
        let definition = if app_is_a_function {
            overload_definition_with("function{}(), functional{}(), no-evaluators{}()")
        } else {
            overload_definition()
        };
        let subject = indexed(&definition, head);
        let subject_index = subject_index(&definition, &subject);
        // `app` overloads `appv`, a family closed under meets: separating an overloaded root
        // from another is overload-equal's distinctness (overload-uncovered-arguments), which
        // a match makes only in a default-mode scope, the run's, where the index is used.
        let _scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Default,
        );
        for stored in old_candidates(&definition, &term_index(&subject)) {
            if !stored.index.covers(&subject_index) {
                prop_assert!(matches!(
                    match_terms_in_definition(
                        MatchMode::Rewrite,
                        &definition,
                        &stored.lhs,
                        &subject,
                    ),
                    MatchResult::Failed(_)
                ));
            }
        }
    }
}

/// `<k>` items of every shape the index keys: constructors of a sort, of its supersort and of
/// an unrelated sort, a function, domain values, map and list units, variables (of `KItem` and
/// under an injection), an overloaded constructor and an overloaded `anywhere` production, and
/// `anywhere` productions of two sorts that are in no overload relation, a symbolic `app` that
/// the overload equation rewrites for some instances, and applications of `w1`, whose equation
/// is `w1(s(z)) = w1(z)`: normal and redex, ground and symbolic. The domain values are hookless
/// (`SortInt` has no hook here) and hooked (`SortHInt`, `INT.Int`), two texts each. The rule side
/// adds conjunctions: an `#as` pattern, two conflicting constructors, and a constructor with a
/// function.
const SHAPE_ITEMS: [&str; 22] = [
    "inj{SortS1{}, SortKItem{}}(a1{}())",
    "inj{SortS1{}, SortKItem{}}(b1{}())",
    "inj{SortS2{}, SortKItem{}}(a2{}())",
    "inj{SortS3{}, SortKItem{}}(a3{}())",
    "inj{SortS1{}, SortKItem{}}(f1{}())",
    r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))"#,
    r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))"#,
    "inj{SortMap{}, SortKItem{}}(mapUnit{}())",
    "inj{SortList{}, SortKItem{}}(listUnit{}())",
    "VAR:SortKItem{}",
    "inj{SortS1{}, SortKItem{}}(VARS1:SortS1{})",
    "inj{SortVal{}, SortKItem{}}(appv{}(v{}(), v{}()))",
    "inj{SortExp{}, SortKItem{}}(app{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortS1{}, SortKItem{}}(h1{}())",
    "inj{SortS3{}, SortKItem{}}(h3{}())",
    "inj{SortExp{}, SortKItem{}}(app{}(VARE:SortExp{}, inj{SortVal{}, SortExp{}}(v{}())))",
    "inj{SortS1{}, SortKItem{}}(w1{}(z{}()))",
    "inj{SortS1{}, SortKItem{}}(w1{}(s{}(z{}())))",
    "inj{SortS1{}, SortKItem{}}(w1{}(s{}(VARN:SortNat{})))",
    "inj{SortS1{}, SortKItem{}}(w1{}(s{}(s{}(VARN:SortNat{}))))",
    r#"inj{SortHInt{}, SortKItem{}}(\dv{SortHInt{}}("1"))"#,
    r#"inj{SortHInt{}, SortKItem{}}(\dv{SortHInt{}}("2"))"#,
];

const SHAPE_RULE_CONJUNCTIONS: [&str; 5] = [
    r"\and{SortKItem{}}(inj{SortS1{}, SortKItem{}}(a1{}()), VARAS:SortKItem{})",
    r"\and{SortKItem{}}(inj{SortS1{}, SortKItem{}}(a1{}()), inj{SortS1{}, SortKItem{}}(b1{}()))",
    r"\and{SortKItem{}}(inj{SortS1{}, SortKItem{}}(a1{}()), inj{SortS1{}, SortKItem{}}(f1{}()))",
    r"\and{SortKItem{}}(inj{SortS1{}, SortKItem{}}(h1{}()), inj{SortS3{}, SortKItem{}}(h3{}()))",
    r"\and{SortKItem{}}(inj{SortS1{}, SortKItem{}}(h1{}()), inj{SortVal{}, SortKItem{}}(appv{}(v{}(), v{}())))",
];

/// The text of [`shape_definition`], parsed.
fn shape_syntax() -> k_rust_kore::kore::ast::Definition {
    let rule =|label: String, contents: String| {
        format!(
            r#"axiom{{}} \rewrites{{SortGeneratedTopCell{{}}}}(
                \and{{SortGeneratedTopCell{{}}}}(
                  top{{}}(Lbl'-LT-'k'-GT-'{{}}({contents})),
                  \top{{SortGeneratedTopCell{{}}}}()
                ),
                top{{}}(Lbl'-LT-'k'-GT-'{{}}(dotk{{}}()))
              ) [label{{}}("{label}"), priority{{}}("50")]
            "#
        )
    };
    let mut rules = String::new();
    for (position, item) in SHAPE_ITEMS
        .iter()
        .chain(&SHAPE_RULE_CONJUNCTIONS)
        .enumerate()
    {
        let item = item.replace("VAR", "RULEVAR");
        rules += &rule(
            format!("head-{position}"),
            format!("kseq{{}}({item}, REST:SortK{{}})"),
        );
        rules += &rule(
            format!("next-{position}"),
            format!("kseq{{}}(FIRST:SortKItem{{}}, kseq{{}}({item}, REST:SortK{{}}))"),
        );
    }
    let subsort = |sub: &str, sup: &str| {
        format!(
            r"axiom{{R}} \exists{{R}}(
                Value:Sort{sup}{{}},
                \equals{{Sort{sup}{{}}, R}}(Value:Sort{sup}{{}}, inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}}))
            ) [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]
            "
        )
    };
    let subsorts = [
        ("S1", "S2"),
        ("S1", "KItem"),
        ("S2", "KItem"),
        ("S3", "KItem"),
        ("Int", "KItem"),
        ("HInt", "KItem"),
        ("Map", "KItem"),
        ("List", "KItem"),
        ("Val", "Exp"),
        ("Val", "KItem"),
        ("Exp", "KItem"),
    ]
    .iter()
    .map(|(sub, sup)| subsort(sub, sup))
    .collect::<String>();
    parse_definition(
        &(r#"[]
        module MAIN
          sort SortK{} []
          sort SortKItem{} []
          sort SortKCell{} []
          sort SortGeneratedTopCell{} []
          sort SortS1{} []
          sort SortS2{} []
          sort SortS3{} []
          sort SortVal{} []
          sort SortExp{} []
          sort SortNat{} []
          sort SortInt{} [hasDomainValues{}()]
          hooked-sort SortHInt{} [hook{}("INT.Int"), hasDomainValues{}()]
          hooked-sort SortMap{}
            [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
          hooked-sort SortList{}
            [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
          symbol dotk{}() : SortK{} [constructor{}(), total{}()]
          symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), total{}()]
          symbol top{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
          symbol a1{}() : SortS1{} [constructor{}(), total{}()]
          symbol b1{}() : SortS1{} [constructor{}(), total{}()]
          symbol a2{}() : SortS2{} [constructor{}(), total{}()]
          symbol a3{}() : SortS3{} [constructor{}(), total{}()]
          symbol f1{}() : SortS1{} [function{}(), total{}()]
          symbol h1{}() : SortS1{} [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
          symbol h3{}() : SortS3{} [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
          symbol z{}() : SortNat{} [constructor{}(), total{}()]
          symbol s{}(SortNat{}) : SortNat{} [constructor{}(), total{}()]
          symbol w1{}(SortNat{}) : SortS1{} [anywhere{}(), functional{}(), injective{}()]
          axiom{R} \implies{R}(
              \and{R}(
                  \top{R}(),
                  \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
              ),
              \equals{SortS1{}, R}(
                  w1{}(X0:SortNat{}),
                  \and{SortS1{}}(w1{}(z{}()), \top{SortS1{}}())
              )
          ) [anywhere{}()]
          symbol v{}() : SortVal{} [constructor{}(), total{}()]
          symbol appv{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), total{}()]
          symbol app{}(SortExp{}, SortExp{}) : SortExp{}
            [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
          hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
          hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
            [function{}(), total{}(), hook{}("MAP.element")]
          hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
            [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
          hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
          hooked-symbol listItem{}(SortKItem{}) : SortList{}
            [function{}(), total{}(), hook{}("LIST.element")]
          hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
            [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
          axiom{} \equals{SortExp{}, SortExp{}}(
              app{}(inj{SortVal{}, SortExp{}}(V1:SortVal{}), inj{SortVal{}, SortExp{}}(V2:SortVal{})),
              inj{SortVal{}, SortExp{}}(appv{}(V1:SortVal{}, V2:SortVal{}))
          ) [symbol-overload{}(app{}(), appv{}())]
        "#
        .to_owned()
            + &subsorts
            + &rules
            + "endmodule []"),
    )
    .expect("shape definition should parse")
}

/// The shape fixture as kompile writes it, with its F2/F3 sentences.
fn shape_definition() -> BackendDefinition {
    BackendDefinition::internalize(
        &super::support::with_constructor_axioms(shape_syntax()),
        "MAIN",
    )
        .expect("shape definition should internalize")
}

/// Every rule the index drops for a subject fails to match it, over every pair of item shapes
/// at the `<k>` head and after it, on both sides.
#[test]
fn every_rule_the_index_drops_fails_to_match_for_every_item_shape() {
    use super::support::with_constructor_axioms_of;
    // Kompile-shaped: every constructor apart and injective by written sentences. The index
    // keeps a candidate the keys alone (`CellIndex::covers` per cell) drop only where the keys
    // differ on a ground no sentence writes and no reading-free fact gives, which the matcher,
    // not the index, decides: a constructor against a domain value or a collection of its sort
    // (kk:t396's point, AttributeOnly), or against a function or anywhere head (ruling a8,
    // withheld naming its entry). Any other kept separation would be a selectivity defect. A
    // rule item `\and(inj(a1), inj(b1))`, two constructors a written F2 states apart, denotes
    // nothing (`HeadRoot::Empty`), so its candidates are dropped, and each fails to match. In
    // this fixture every subject key the keys alone separate from a rule's is a constructor,
    // a value or a collection the rule's constructor key is apart from by a written sentence,
    // so the index keeps nothing beyond the keys.
    let definition = shape_definition();
    let (dropped, _) = item_shape_drops(&definition);
    assert!(dropped > 1000, "only {dropped} dropped candidates");
    let (kept, other) = item_shape_kept_separations(&definition);
    assert!(other.is_empty(), "kept for no named ground: {kept:?}, first: {other:?}");
    assert_eq!(
        kept,
        std::collections::BTreeMap::new(),
        "the separations a kompiled text's index keeps, by ground"
    );
    // Written F3 on the path only: the heads have no written F2, but no sentence equates them,
    // so they are apart in every reading of kk:t396 (t396 (4)) and the index drops them too,
    // keeping none for the attribute. A head the default states nothing of is kept and left to
    // the matcher
    // (`the_index_keeps_a_rule_apart_from_the_subject_only_by_the_constructor_attribute`).
    let path_only = BackendDefinition::internalize(
        &with_constructor_axioms_of(shape_syntax(), |name| {
            matches!(name, "top" | "Lbl'-LT-'k'-GT-'")
        }),
        "MAIN",
    )
    .expect("shape definition should internalize");
    let (dropped, attribute_kept) = item_shape_drops(&path_only);
    assert!(dropped > 1000, "only {dropped} dropped candidates");
    assert_eq!(attribute_kept, 0, "{dropped} dropped");
}

/// The separations the index keeps over every pair of item shapes where the keys alone would
/// drop the candidate, counted by the ground each rests on, and the first few that rest on no
/// named ground (rule label, subject head and next item, separation).
fn item_shape_kept_separations(
    definition: &BackendDefinition,
) -> (std::collections::BTreeMap<String, usize>, Vec<String>) {
    use k_rust_backend::rule::KeptSeparation;
    let mut kept = std::collections::BTreeMap::new();
    let mut other = Vec::new();
    for head in SHAPE_ITEMS {
        for next in SHAPE_ITEMS {
            let head = head.replace("VAR", "SUBJECTHEAD");
            let next = next.replace("VAR", "SUBJECTNEXT");
            let subject = internal_term(
                definition,
                &format!(
                    "top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, kseq{{}}({next}, dotk{{}}()))))"
                ),
            );
            let subject_index = subject_index(definition, &subject);
            let [cell] = subject_index.cell_keys() else {
                panic!("the shape subject is keyed by one <k> cell");
            };
            for stored in old_candidates(definition, &term_index(&subject)) {
                if !stored.index.covers(&subject_index) {
                    continue;
                }
                for separation in stored.index.kept_separations(cell) {
                    let name = match &separation {
                        KeptSeparation::ConstructorAgainstValue => {
                            "kk:t396 constructor against a value".to_owned()
                        }
                        KeptSeparation::ConstructorAgainstUnvaluedHead(case) => {
                            format!("a8 {}", case.entry())
                        }
                        _ => {
                            if other.len() < 10 {
                                other.push(format!(
                                    "{} for <k> {head} ~> {next}: {separation:?}",
                                    stored.attributes.label.as_deref().unwrap_or("?"),
                                ));
                            }
                            "other".to_owned()
                        }
                    };
                    *kept.entry(name).or_insert(0) += 1;
                }
            }
        }
    }
    (kept, other)
}

/// The candidates the index drops over every pair of item shapes, each asserted to fail to
/// match, and the candidates the keys alone would drop that the index keeps.
fn item_shape_drops(definition: &BackendDefinition) -> (usize, usize) {
    let mut dropped = 0;
    let mut attribute_kept = 0;
    for head in SHAPE_ITEMS {
        for next in SHAPE_ITEMS {
            let head = head.replace("VAR", "SUBJECTHEAD");
            let next = next.replace("VAR", "SUBJECTNEXT");
            let subject = internal_term(
                definition,
                &format!(
                    "top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, kseq{{}}({next}, dotk{{}}()))))"
                ),
            );
            let subject_index = subject_index(definition, &subject);
            for stored in old_candidates(definition, &term_index(&subject)) {
                let keys_cover = subject_index.cell_keys().iter().any(|cell| {
                    stored.index.cells().len() == cell.cells().len()
                        && stored
                            .index
                            .cells()
                            .iter()
                            .zip(cell.cells())
                            .all(|(rule, subject)| rule.covers(subject))
                });
                if stored.index.covers(&subject_index) {
                    attribute_kept += usize::from(!keys_cover);
                    continue;
                }
                dropped += 1;
                let result = match_terms_in_definition(
                    MatchMode::Rewrite,
                    definition,
                    &stored.lhs,
                    &subject,
                );
                assert!(
                    matches!(result, MatchResult::Failed(_)),
                    "{} dropped for <k> {head} ~> {next}, but matching gives {result:?}",
                    stored.attributes.label.as_deref().unwrap_or("?"),
                );
            }
        }
    }
    (dropped, attribute_kept)
}

/// The rule `head-6`, whose `<k>` head is the hookless literal `2` (`SortInt` has no hook in
/// the shape definition), is a candidate for a subject whose head is the hookless `1`: the two
/// differ only at hookless literals, apart only under a reading of kk:t440-hookless-token-dv,
/// which the index takes in no mode. The matcher answers the point: a strict scope stops there
/// and the match is undecided, a default-mode scope reads `distinct-elements`, records it, and
/// the match fails. The contrast is the hooked `SortHInt` pair, `head-21` (`2`) against `1`: the
/// index drops it, and the matcher refutes it in both modes with no reading. The definition
/// holds kompile's injectivity sentences for `top` and `<k>`, which the match decomposes above
/// the literals, so the refutation rests on the literals alone and reads nothing of
/// kk:t396-ctor-attribute-alone.
#[test]
fn the_index_keeps_a_rule_apart_from_the_subject_only_at_hookless_literals() {
    use k_rust_backend::{
        matching::UndecidedReason,
        open_point::{OpenPoint, ReadingMode, ReadingScope},
    };
    let definition = BackendDefinition::internalize(
        &super::support::with_constructor_axioms_of(shape_syntax(), |name| {
            matches!(name, "top" | "Lbl'-LT-'k'-GT-'")
        }),
        "MAIN",
    )
    .expect("shape definition should internalize");
    let subject_at = |item: &str| {
        internal_term(
            &definition,
            &format!("top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({item}, dotk{{}}())))"),
        )
    };
    let rule = |label: &str| {
        old_candidates(&definition, &TermIndex::Symbol(Name::from("top")))
            .into_iter()
            .find(|stored| stored.attributes.label.as_deref() == Some(label))
            .unwrap_or_else(|| panic!("{label} is stored"))
            .rule
            .clone()
    };
    let selected = |subject: &k_rust_backend::term::Term, label: &str| {
        applicable_rewrite_groups(&definition, &subject_index(&definition, subject))
            .into_values()
            .flatten()
            .any(|candidate| candidate.attributes.label.as_deref() == Some(label))
    };
    let hookless = subject_at(SHAPE_ITEMS[5]);
    assert!(selected(&hookless, "head-6"));
    let hookless_rule = rule("head-6");
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let result = match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &hookless_rule.lhs,
            &hookless,
        );
        assert!(
            matches!(
                result,
                MatchResult::Undecided(UndecidedReason::HooklessLiteral)
            ),
            "{result:?}"
        );
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::HOOKLESS_TOKEN_LITERAL.into())
        );
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let result = match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &hookless_rule.lhs,
            &hookless,
        );
        assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
        let readings = scope
            .readings()
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>();
        assert_eq!(readings, [("hookless-token-literal", "distinct-elements")]);
    }
    let hooked = subject_at(SHAPE_ITEMS[20]);
    assert!(!selected(&hooked, "head-21"));
    let hooked_rule = rule("head-21");
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        let scope = ReadingScope::enter(mode);
        let result =
            match_terms_in_definition(MatchMode::Rewrite, &definition, &hooked_rule.lhs, &hooked);
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{mode:?}: {result:?}"
        );
        assert!(scope.readings().is_empty(), "{mode:?}");
        assert_eq!(scope.opened(), None, "{mode:?}");
    }
}

/// A `<T>` configuration whose `<k>` cells live in the values of a thread cell map, beside a
/// second cell `KCell` slot that no rule reads, so that a subject can hold one more `<k>` cell
/// without changing which rules match it. `on-b` rewrites a thread whose `<k>` head is `b`, at
/// priority 40; `fallback` rewrites any state, at priority 50. `SortKey` carries a hook the
/// backend does not know: the thread keys are distinct values.
fn thread_map_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
        module MAIN
          sort SortK{} []
          sort SortKItem{} []
          sort SortKCell{} []
          sort SortS{} []
          hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
          sort SortThread{} []
          sort SortState{} []
          hooked-sort SortThreadMap{}
            [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
          symbol inj{From, To}(From) : To [sortInjection{}()]
          symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
          symbol dotk{}() : SortK{} [constructor{}(), total{}()]
          symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), total{}()]
          symbol noK{}() : SortKCell{} [constructor{}(), total{}()]
          symbol a{}() : SortS{} [constructor{}(), total{}()]
          symbol b{}() : SortS{} [constructor{}(), total{}()]
          symbol thread{}(SortKey{}, SortKCell{}) : SortThread{} [constructor{}(), total{}()]
          hooked-symbol mapUnit{}() : SortThreadMap{} [function{}(), total{}(), hook{}("MAP.unit")]
          hooked-symbol mapItem{}(SortKey{}, SortThread{}) : SortThreadMap{}
            [function{}(), total{}(), hook{}("MAP.element")]
          hooked-symbol mapConcat{}(SortThreadMap{}, SortThreadMap{}) : SortThreadMap{}
            [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
          symbol cellState{}(SortThreadMap{}, SortKCell{}) : SortState{} [constructor{}(), total{}()]
          symbol done{}() : SortState{} [constructor{}(), total{}()]
          symbol fallback{}() : SortState{} [constructor{}(), total{}()]
          axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
            K:SortKItem{}, inj{SortS{}, SortKItem{}}(S:SortS{})
          )) [subsort{SortS{}, SortKItem{}}()]
          axiom{} \rewrites{SortState{}}(
            \and{SortState{}}(
              cellState{}(
                mapConcat{}(
                  mapItem{}(
                    KEY:SortKey{},
                    thread{}(
                      KEY:SortKey{},
                      Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(b{}()), REST:SortK{}))
                    )
                  ),
                  FRAME:SortThreadMap{}
                ),
                OTHER:SortKCell{}
              ),
              \top{SortState{}}()
            ),
            done{}()
          ) [label{}("on-b"), priority{}("40")]
          axiom{} \rewrites{SortState{}}(
            \and{SortState{}}(cellState{}(M:SortThreadMap{}, O:SortKCell{}), \top{SortState{}}()),
            fallback{}()
          ) [label{}("fallback"), priority{}("50")]
        endmodule []"#,
    )
    .expect("thread-map definition should parse");
    BackendDefinition::internalize(&super::support::with_constructor_axioms(syntax), "MAIN")
        .expect("thread-map definition should internalize")
}

/// The thread map `{"t0" |-> thread("t0", <k> a ~> .K </k>)} REST`, under `cellState` with the
/// spare slot `spare`.
fn thread_map_subject(definition: &BackendDefinition, spare: &str) -> Pattern {
    Pattern {
        term: internal_term(
            definition,
            &format!(
                r#"cellState{{}}(
                    mapConcat{{}}(
                      mapItem{{}}(\dv{{SortKey{{}}}}("t0"), thread{{}}(\dv{{SortKey{{}}}}("t0"),
                        Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortS{{}}, SortKItem{{}}}}(a{{}}()), dotk{{}}())))),
                      REST:SortThreadMap{{}}
                    ),
                    {spare}
                  )"#
            ),
        ),
        constraints: Vec::new(),
    }
}

/// The index keys a subject's one `<k>` cell, and drops a rule whose `<k>` head differs from
/// it, only when every instance of the subject has that cell as its only `<k>` cell. A cell map
/// with a rest variable does not: the rest may hold further threads, each with its own `<k>`
/// cell, so the rule `on-b` may match an instance through the rest, and the matcher leaves the
/// pair open. The index must therefore keep `on-b`.
#[test]
fn a_cell_map_rest_keeps_the_rules_another_thread_could_match() {
    let definition = thread_map_definition();
    let subject = thread_map_subject(&definition, "noK{}()");
    let on_b = old_candidates(&definition, &term_index(&subject.term))
        .into_iter()
        .find(|stored| stored.attributes.label.as_deref() == Some("on-b"))
        .expect("on-b is stored under cellState");
    let matched =
        match_terms_in_definition(MatchMode::Rewrite, &definition, &on_b.lhs, &subject.term);
    assert!(
        !matches!(matched, MatchResult::Failed(_)),
        "the matcher leaves on-b open against a thread map with a rest: {matched:?}"
    );
    assert!(
        on_b.index
            .covers(&subject_index(&definition, &subject.term)),
        "the index drops on-b, which the matcher leaves open"
    );
    // A rest-free map whose other threads are ground keeps the key: there the visible cell is
    // the only one, and the matcher refutes `on-b` by its head.
    let ground = Pattern {
        term: internal_term(
            &definition,
            r#"cellState{}(
                mapItem{}(\dv{SortKey{}}("t0"), thread{}(\dv{SortKey{}}("t0"),
                  Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(a{}()), K:SortK{})))),
                noK{}()
              )"#,
        ),
        constraints: Vec::new(),
    };
    assert!(!on_b.index.covers(&subject_index(&definition, &ground.term)));
    assert!(matches!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &on_b.lhs, &ground.term),
        MatchResult::Failed(_)
    ));
}

/// The rule the index kept above applies: the step on the thread map with a rest has the same
/// successors as the step on the same subject with one more `<k>` cell in the slot no rule reads,
/// which the index keys by no `<k>` cell, and `on-b` is among them (it narrows the rest to hold a
/// thread whose head is `b`).
#[cfg(feature = "z3")]
#[test]
fn a_cell_map_rest_steps_like_a_subject_the_index_does_not_key() {
    use k_rust_backend::{fresh::FreshCounter, rewrite::RewriteResult, smt::Z3Solver};

    use super::support::unstopped::rewrite_step_with_solver;

    let definition = thread_map_definition();
    let solver = Z3Solver::new(&definition).expect("Z3 should start");
    let labels = |spare: &str| {
        let subject = thread_map_subject(&definition, spare);
        let result =
            rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
        let mut labels = match result {
            RewriteResult::Finished(applied) => vec![applied.unique_id.clone()],
            RewriteResult::Branch { branches, .. } => branches
                .iter()
                .map(|applied| applied.unique_id.clone())
                .collect(),
            other => panic!("unexpected step result {other:?}"),
        };
        labels.sort();
        labels
    };
    let one_cell = labels("noK{}()");
    assert_eq!(one_cell, labels("Lbl'-LT-'k'-GT-'{}(dotk{}())"));
    assert!(one_cell.iter().any(|label| label == "on-b"), "{one_cell:?}");
}

/// A ground, rest-free thread map with the given `<k>` heads, one thread per head, under
/// `cellState` with no spare cell.
fn ground_threads(definition: &BackendDefinition, heads: &[&str]) -> k_rust_backend::term::Term {
    let items = heads
        .iter()
        .enumerate()
        .map(|(index, head)| {
            format!(
                r#"mapItem{{}}(\dv{{SortKey{{}}}}("t{index}"), thread{{}}(\dv{{SortKey{{}}}}("t{index}"),
                  Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortS{{}}, SortKItem{{}}}}({head}{{}}()), dotk{{}}()))))"#
            )
        })
        .reduce(|left, right| format!("mapConcat{{}}({left}, {right})"))
        .expect("at least one thread");
    internal_term(definition, &format!("cellState{{}}({items}, noK{{}}())"))
}

/// The thread-map shapes the multi-thread tests read: two or three threads with heads `a` or `b`.
const THREAD_SHAPES: &[&[&str]] = &[
    &["a", "a"],
    &["a", "b"],
    &["b", "a"],
    &["b", "b"],
    &["a", "a", "a"],
    &["a", "a", "b"],
    &["a", "b", "a"],
];

/// A variable-free subject with several threads is keyed by the `<k>` cell of every thread, and
/// `on-b` is offered exactly when some thread's head is `b`. A rule the index drops fails against
/// every thread alone: the subject is its only instance, so the rule's thread pattern, whose map
/// rest takes the other threads, matches it only through one of its threads.
#[test]
fn every_thread_of_a_ground_thread_map_keys_the_subject() {
    let definition = thread_map_definition();
    let mut dropped = 0;
    for heads in THREAD_SHAPES {
        let subject = ground_threads(&definition, heads);
        assert_eq!(subject.attributes().k_cells(), 2, "{heads:?}");
        let key = subject_index(&definition, &subject);
        let has_b = heads.contains(&"b");
        assert_eq!(
            key.cell_keys().len(),
            if has_b && heads.contains(&"a") { 2 } else { 1 }
        );
        for stored in old_candidates(&definition, &term_index(&subject)) {
            let label = stored.attributes.label.as_deref().unwrap_or("?");
            if label == "on-b" {
                assert_eq!(
                    stored.index.covers(&key),
                    has_b,
                    "on-b for threads {heads:?}"
                );
            }
            if stored.index.covers(&key) {
                continue;
            }
            dropped += 1;
            for head in *heads {
                let alone = ground_threads(&definition, &[head]);
                let matched =
                    match_terms_in_definition(MatchMode::Rewrite, &definition, &stored.lhs, &alone);
                assert!(
                    matches!(matched, MatchResult::Failed(_)),
                    "{label} dropped for threads {heads:?}, but matches the thread {head}: {matched:?}"
                );
            }
        }
    }
    // `on-b` for each of the two shapes with no `b` thread; `fallback` covers every subject.
    assert_eq!(dropped, 2);
}

/// The step on a ground thread map applies `on-b` exactly when some thread's head is `b`, and
/// `fallback` otherwise (it has the lower priority): the index keeps the rules the step needs.
#[cfg(feature = "z3")]
#[test]
fn a_ground_thread_map_steps_by_the_heads_of_its_threads() {
    use k_rust_backend::{fresh::FreshCounter, rewrite::RewriteResult, smt::Z3Solver};

    use super::support::unstopped::rewrite_step_with_solver;

    let definition = thread_map_definition();
    let solver = Z3Solver::new(&definition).expect("Z3 should start");
    for heads in THREAD_SHAPES {
        let subject = Pattern {
            term: ground_threads(&definition, heads),
            constraints: Vec::new(),
        };
        let result =
            rewrite_step_with_solver(&definition, &subject, &mut FreshCounter::default(), &solver);
        let mut labels = match result {
            RewriteResult::Finished(applied) => vec![applied.unique_id.clone()],
            RewriteResult::Branch { branches, .. } => branches
                .iter()
                .map(|applied| applied.unique_id.clone())
                .collect(),
            other => panic!("unexpected step result {other:?} for threads {heads:?}"),
        };
        labels.dedup();
        let expected = if heads.contains(&"b") {
            "on-b"
        } else {
            "fallback"
        };
        assert_eq!(labels, [expected], "threads {heads:?}");
    }
}

/// A thread map with a variable anywhere in it keeps the single unkeyed entry: an instance may be
/// another term, so the written cells need not be the ones a rule meets.
#[test]
fn a_thread_map_with_a_variable_is_not_keyed_by_its_threads() {
    let definition = thread_map_definition();
    let subject = internal_term(
        &definition,
        r#"cellState{}(
            mapConcat{}(
              mapItem{}(\dv{SortKey{}}("t0"), thread{}(\dv{SortKey{}}("t0"),
                Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(a{}()), dotk{}())))),
              mapItem{}(\dv{SortKey{}}("t1"), thread{}(\dv{SortKey{}}("t1"),
                Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(a{}()), K:SortK{}))))
            ),
            noK{}()
          )"#,
    );
    let key = subject_index(&definition, &subject);
    assert_eq!(key.cells(), &[CellIndex::Anything, CellIndex::Anything]);
}
