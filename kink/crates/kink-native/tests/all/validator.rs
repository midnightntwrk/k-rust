//! `NativeValidator` over `testdata/k/counter.k`: kink-patch application
//! followed by k-rust compilation, publishing nothing unless both succeed.

use crate::support;

use k_rust::kompile::{CompileOptions, compile_loaded_definition};
use kink_native::{MutantRejection, NativeValidator};
use kink_patch::{Edit, Patch, PatchFailureKind, SentenceOrigin, TermRef, apply};
use serde_json::Value;

fn validator() -> NativeValidator {
    NativeValidator::bind(support::load("counter.k"), CompileOptions::default())
}

/// `increment` with `s(N)` on its right-hand side replaced by `N`.
fn increment_mutant(validator: &NativeValidator) -> Patch {
    let at = |path: &[u32]| {
        TermRef::new(
            support::rule(validator.baseline(), "COUNTER.increment"),
            path,
        )
    };
    let term = |path: &[u32]| validator.baseline().term(&at(path)).expect("term").clone();
    Patch::new(vec![Edit::ReplaceTerm {
        at: at(&[0, 1, 0]),
        expected: term(&[0, 1, 0]),
        replacement: term(&[0, 1, 0, 0]),
    }])
    .expect("one edit")
}

#[test]
fn validator_publishes_a_compiled_mutant_only_after_patch_and_compile_succeed() {
    let validator = validator();
    let baseline = validator.compile_baseline().expect("counter.k compiles");
    assert!(baseline.origins().is_none());
    assert_eq!(
        baseline.definition(),
        validator.baseline().definition(),
        "the baseline side compiles the loaded baseline"
    );

    let patch = increment_mutant(&validator);
    let mutant = validator.validate(&patch).expect("the mutant compiles");
    let applied = apply(validator.baseline(), &patch).expect("the patch applies");
    assert_eq!(mutant.definition(), applied.definition());
    assert_eq!(mutant.origins(), Some(applied.origins()));
    assert!(
        mutant
            .origins()
            .expect("mutant origins")
            .values()
            .all(|origin| matches!(origin, SentenceOrigin::Baseline(_))),
        "a replacement keeps every sentence in place"
    );
    assert_eq!(mutant.compile_options(), &CompileOptions::default());
    assert_ne!(
        mutant.artifacts().definition_kore,
        baseline.artifacts().definition_kore,
        "the mutant's KORE is compiled from the patched definition"
    );
}

#[test]
fn compile_rejection_publishes_nothing() {
    let validator = validator();
    let patch = Patch::new(vec![Edit::AddAttribute {
        at: support::rule(validator.baseline(), "COUNTER.increment"),
        key: "foo".to_owned(),
        value: Value::String(String::new()),
    }])
    .expect("one edit");
    assert!(
        apply(validator.baseline(), &patch).is_ok(),
        "kink-patch does not know which attributes k-rust recognizes"
    );
    match validator.validate(&patch) {
        Err(MutantRejection::Compilation(error)) => {
            assert_eq!(error.stage, "definition checks");
            assert!(
                error.diagnostics.iter().any(|diagnostic| diagnostic
                    .message
                    .contains("Unrecognized attributes: [foo]")),
                "{:?}",
                error.diagnostics
            );
        }
        other => panic!("expected a compilation rejection, got {other:?}"),
    }
}

#[test]
fn patch_failure_never_reaches_compilation() {
    let validator = validator();
    let at = TermRef::new(
        support::rule(validator.baseline(), "COUNTER.increment"),
        [0, 1, 0],
    );
    let current = validator.baseline().term(&at).expect("term").clone();
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        at,
        expected: k_rust::kast::Term::apply("z", vec![]),
        replacement: current,
    }])
    .expect("one edit");
    match validator.validate(&patch) {
        Err(MutantRejection::Patch(failure)) => {
            assert_eq!(failure.kind(), PatchFailureKind::StalePrecondition);
        }
        other => panic!("expected a patch rejection, got {other:?}"),
    }
}

#[test]
fn stale_fingerprint_is_rejected_before_compilation() {
    let baseline = support::load("counter.k");
    let at = TermRef::new(support::rule(&baseline, "COUNTER.increment"), [1]);
    let expected = baseline.term(&at).expect("requires").clone();
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        at,
        expected,
        replacement: k_rust::kast::Term::Token {
            token: "false".to_owned(),
            sort: k_rust::kast::Sort::new("Bool"),
        },
    }])
    .expect("patch")
    .pinned(&baseline)
    .expect("pins");
    let text = std::fs::read_to_string(support::dir().join("counter.k")).expect("source");
    let directory =
        std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("validator-stale-fingerprint");
    std::fs::create_dir_all(&directory).expect("directory");
    let path = directory.join("counter.k");
    std::fs::write(
        &path,
        text.replace("counter(s(N), L)", "counter(s(s(N)), L)"),
    )
    .expect("variant");
    let validator = NativeValidator::bind(
        support::load_path(&path, "COUNTER"),
        CompileOptions::default(),
    );
    match validator.validate(&patch) {
        Err(MutantRejection::Patch(failure)) => {
            assert_eq!(failure.kind(), PatchFailureKind::StalePrecondition)
        }
        other => panic!("expected a stale patch rejection, got {other:?}"),
    }
}

mod kink_tier {
    use super::*;

    /// NJROUTES (k-rust-a8's ruling of 2026-12-05, `80f611673c`): kink's two routes that load a
    /// side's KORE and answer without reading the text, `ValidatedDefinition::backend` and
    /// `internalize_for_source_execution`, refuse before the load an axiom the load sets aside
    /// and no reader reads: here a `constructor{}()` `\or` one of whose operands is `g`'s
    /// diagonal, which lists no generator's whole image (`constructor-axiom-unread`). The
    /// contrast: the same text with the listing of `a`, `f` and `g`'s whole images loads.
    #[test]
    #[ignore = "kink"]
    fn a_side_route_refuses_an_axiom_the_load_sets_aside_unread() {
        use kink_native::BACKEND_OPTIONS;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let module = k_rust::kast::identifier::encode("COUNTER");
        let text = |no_junk: &str| {
            format!(
                r"[]
module {module}
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]
  symbol Lblg{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblf{{}}(K0:SortS{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblg{{}}(K0:SortS{{}}, K1:SortS{{}}))) []
  axiom{{}} \or{{SortS{{}}}} (Lbla{{}}(), \exists{{SortS{{}}}} (X:SortS{{}}, Lblf{{}}(X:SortS{{}})), {no_junk}, \bottom{{SortS{{}}}}()) [constructor{{}}()]
endmodule []
"
            )
        };
        let diagonal = text(r"\exists{SortS{}} (X:SortS{}, Lblg{}(X:SortS{}, X:SortS{}))");
        let listed = text(
            r"\exists{SortS{}} (X:SortS{}, \exists{SortS{}} (Y:SortS{}, Lblg{}(X:SortS{}, Y:SortS{})))",
        );
        let parse = |text: &str| k_rust::kore::parser::parse_definition(text).expect("KORE parses");
        let refused = compiled
            .backend(parse(&diagonal), module.clone(), BACKEND_OPTIONS)
            .map(drop)
            .expect_err("the diagonal is set aside unread")
            .to_string();
        assert!(refused.contains("constructor-axiom-unread"), "{refused}");
        let refused = compiled
            .internalize_for_source_execution(&parse(&diagonal))
            .map(drop)
            .expect_err("the diagonal is set aside unread");
        assert!(refused.contains("constructor-axiom-unread"), "{refused}");
        compiled
            .backend(parse(&listed), module, BACKEND_OPTIONS)
            .expect("the listing loads");
    }

    /// KPERF-1: the compiled baseline's equations and its representation check are read once
    /// per validator and shared after: every later call, and a clone made after, gives the same
    /// `Arc`, and what is shared is what a fresh read of the compiled baseline gives.
    #[test]
    #[ignore = "kink"]
    fn baseline_equations_and_representation_memos_are_fresh_reads() {
        use kink_native::consistency::CompiledEquations;
        use kink_native::representation::validate_representation;
        use std::sync::Arc;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let fresh = CompiledEquations::of(&compiled).expect("counter.k's equations");
        let first = validator
            .baseline_equations()
            .expect("counter.k's equations");
        assert_eq!(format!("{first:?}"), format!("{fresh:?}"));
        let again = validator.baseline_equations().expect("memoised");
        assert!(Arc::ptr_eq(&first, &again));
        let cloned = validator.clone().baseline_equations().expect("clone");
        assert!(Arc::ptr_eq(&first, &cloned));
        assert_eq!(
            validator.baseline_representation(),
            Some(validate_representation(&compiled))
        );
        assert_eq!(validator.baseline_representation(), Some(Ok(())));
        assert_eq!(validator.clone().baseline_representation(), Some(Ok(())));
    }

    /// KPERF-3: the compiled baseline's KORE reads, and the reads of a load of it that met no
    /// stack stop, are made once per validator and shared after, on any thread, by a clone made
    /// after, and by every other load with no stack stop for the same module and solver options;
    /// and what is shared is what fresh reads of the compiled baseline and of each load give.
    #[test]
    #[ignore = "kink"]
    fn baseline_kore_and_load_reads_memos_are_fresh_reads() {
        use kink_native::exclusion::DefinitionExclusions;
        use kink_native::{BACKEND_OPTIONS, KoreReads, LoadReads};
        use std::sync::Arc;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let fresh = k_rust::kore::parser::parse_definition(&compiled.artifacts().definition_kore)
            .expect("counter.k's KORE parses");
        let kore = validator.baseline_kore().expect("counter.k's KORE reads");
        let expected = KoreReads::of(fresh.clone());
        assert_eq!(kore.parsed, expected.parsed);
        assert_eq!(kore.symbol_sorts, expected.symbol_sorts);
        assert_eq!(kore.functions, expected.functions);
        let elsewhere = std::thread::scope(|scope| {
            scope
                .spawn(|| validator.baseline_kore().expect("memoised"))
                .join()
                .expect("the thread")
        });
        assert!(Arc::ptr_eq(&kore, &elsewhere));
        assert!(Arc::ptr_eq(
            &kore,
            &validator.clone().baseline_kore().expect("clone")
        ));

        let module = k_rust::kast::identifier::encode("COUNTER");
        let load = |solver| {
            let mut backend = compiled
                .backend(fresh.clone(), module.clone(), solver)
                .expect("counter.k loads");
            backend.select_definition(None).expect("its default module")
        };
        let first = load(BACKEND_OPTIONS);
        assert_eq!(DefinitionExclusions::load_stack_stops(&first), 0);
        let reads = validator
            .baseline_load_reads(&module, BACKEND_OPTIONS, &first)
            .expect("the first load's reads");
        assert_eq!(*reads, LoadReads::of(&compiled, &fresh, &first));
        // Another load, on another thread: no stack stop, so the reads are shared, and they are
        // what that load gives.
        let (second, shared) = std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    let second = load(BACKEND_OPTIONS);
                    let shared = validator
                        .baseline_load_reads(&module, BACKEND_OPTIONS, &second)
                        .expect("memoised");
                    (second, shared)
                })
                .join()
                .expect("the thread")
        });
        assert_eq!(DefinitionExclusions::load_stack_stops(&second), 0);
        assert!(Arc::ptr_eq(&reads, &shared));
        assert_eq!(*shared, LoadReads::of(&compiled, &fresh, &second));
        assert!(Arc::ptr_eq(
            &reads,
            &validator
                .clone()
                .baseline_load_reads(&module, BACKEND_OPTIONS, &first)
                .expect("clone")
        ));
        // Other solver options are another key.
        let units = kink_native::backend_options(std::num::NonZeroU32::new(7).expect("nonzero"));
        let other = validator
            .baseline_load_reads(&module, units, &load(units))
            .expect("another key's reads");
        assert!(!Arc::ptr_eq(&reads, &other));
    }

    /// KPERF-4: the compiled baseline itself, its `kore_sha256`, its rule authors and the
    /// baseline's claim support are each read once per validator and shared after, on any thread
    /// and by a clone made after; and what is shared is what a fresh read of the compiled
    /// baseline (or of the baseline) gives.
    #[test]
    #[ignore = "kink"]
    fn baseline_digest_authors_and_support_memos_are_fresh_reads() {
        use kink_native::coverage::RuleAuthors;
        use std::sync::Arc;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let shared = validator.shared_baseline().expect("counter.k compiles");
        assert_eq!(*shared, compiled);
        let digest = validator
            .baseline_kore_sha256()
            .expect("counter.k compiles");
        assert_eq!(digest, compiled.kore_sha256());
        let authors = validator
            .baseline_rule_authors()
            .expect("counter.k compiles");
        assert_eq!(*authors, RuleAuthors::of(&compiled));
        let support = validator.baseline_claim_support();
        assert_eq!(
            format!("{support:?}"),
            format!("{:?}", kink_patch::ClaimSupport::new(validator.baseline()))
        );
        let elsewhere = std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    (
                        validator.shared_baseline().expect("memoised"),
                        validator.baseline_kore_sha256().expect("memoised"),
                        validator.baseline_rule_authors().expect("memoised"),
                        validator.baseline_claim_support(),
                    )
                })
                .join()
                .expect("the thread")
        });
        assert!(Arc::ptr_eq(&shared, &elsewhere.0));
        assert_eq!(digest, elsewhere.1);
        assert!(Arc::ptr_eq(&authors, &elsewhere.2));
        assert!(Arc::ptr_eq(&support, &elsewhere.3));
        let clone = validator.clone();
        assert!(Arc::ptr_eq(
            &shared,
            &clone.shared_baseline().expect("clone")
        ));
        assert_eq!(digest, clone.baseline_kore_sha256().expect("clone"));
        assert!(Arc::ptr_eq(
            &authors,
            &clone.baseline_rule_authors().expect("clone")
        ));
        assert!(Arc::ptr_eq(&support, &clone.baseline_claim_support()));
    }

    /// KPERF-5: the plain symbols and the data facts of a load of the compiled baseline that met
    /// no stack stop (and whose check met none) are read once per validator and key (module,
    /// solver options and, for the facts, the assumed names in order) and shared after, on any
    /// thread, by a clone made after and by every other such load; and what is shared is what a
    /// fresh read of each load gives.
    #[test]
    #[ignore = "kink"]
    fn baseline_plain_and_data_facts_memos_are_fresh_reads() {
        use kink_native::BACKEND_OPTIONS;
        use kink_native::data::DataFacts;
        use kink_native::exclusion::DefinitionExclusions;
        use kink_native::plain::plain_without_one_value;
        use std::sync::Arc;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let module = k_rust::kast::identifier::encode("COUNTER");
        let load = |solver| {
            let fresh =
                k_rust::kore::parser::parse_definition(&compiled.artifacts().definition_kore)
                    .expect("counter.k's KORE parses");
            let mut backend = compiled
                .backend(fresh, module.clone(), solver)
                .expect("counter.k loads");
            backend.select_definition(None).expect("its default module")
        };
        // The facts as a fresh read gives them: every reading a caller makes of them.
        let same = |memo: &DataFacts, fresh: &DataFacts| {
            assert_eq!(format!("{memo:?}"), format!("{fresh:?}"));
            assert!(!memo.differs(fresh) && !fresh.differs(memo));
            assert_eq!(memo.refused_names(), fresh.refused_names());
            assert_eq!(memo.assume_joined(), fresh.assume_joined());
            assert_eq!(memo.has_data(), fresh.has_data());
        };
        let first = load(BACKEND_OPTIONS);
        assert_eq!(DefinitionExclusions::load_stack_stops(&first), 0);
        let plain = validator.baseline_plain(&module, BACKEND_OPTIONS, &first);
        assert_eq!(*plain, *plain_without_one_value(&first));
        let none: Vec<String> = Vec::new();
        let named = vec!["no-such-finding".to_owned()];
        let facts = validator.baseline_data_facts(&module, BACKEND_OPTIONS, &first, &none);
        assert!(!facts.stack_stopped());
        same(&facts, &DataFacts::of(&first, &none));
        let assumed = validator.baseline_data_facts(&module, BACKEND_OPTIONS, &first, &named);
        same(&assumed, &DataFacts::of(&first, &named));
        assert!(!Arc::ptr_eq(&facts, &assumed), "the names are part of the key");
        assert_ne!(assumed.refused_names(), facts.refused_names());
        // Another load, on another thread: no stack stop, so both reads are shared, and they are
        // what that load gives.
        let (second, shared_plain, shared_facts) = std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    let second = load(BACKEND_OPTIONS);
                    let plain = validator.baseline_plain(&module, BACKEND_OPTIONS, &second);
                    let facts =
                        validator.baseline_data_facts(&module, BACKEND_OPTIONS, &second, &none);
                    (second, plain, facts)
                })
                .join()
                .expect("the thread")
        });
        assert_eq!(DefinitionExclusions::load_stack_stops(&second), 0);
        assert!(Arc::ptr_eq(&plain, &shared_plain));
        assert_eq!(*shared_plain, *plain_without_one_value(&second));
        assert!(Arc::ptr_eq(&facts, &shared_facts));
        same(&shared_facts, &DataFacts::of(&second, &none));
        let clone = validator.clone();
        assert!(Arc::ptr_eq(
            &plain,
            &clone.baseline_plain(&module, BACKEND_OPTIONS, &first)
        ));
        assert!(Arc::ptr_eq(
            &facts,
            &clone.baseline_data_facts(&module, BACKEND_OPTIONS, &first, &none)
        ));
        assert!(Arc::ptr_eq(
            &assumed,
            &clone.baseline_data_facts(&module, BACKEND_OPTIONS, &first, &named)
        ));
        // Other solver options are another key.
        let units = kink_native::backend_options(std::num::NonZeroU32::new(7).expect("nonzero"));
        let other = load(units);
        let other_facts = validator.baseline_data_facts(&module, units, &other, &none);
        assert!(!Arc::ptr_eq(&facts, &other_facts));
        same(&other_facts, &DataFacts::of(&other, &none));
        assert!(!Arc::ptr_eq(
            &plain,
            &validator.baseline_plain(&module, units, &other)
        ));
    }

    /// KPERF-4's `baseline_validated_load` is `DefinitionExclusions::load_validated` of the
    /// compiled baseline: the same parse, the same exclusions, and a backend whose selected
    /// definition reads the same (its plain symbols and its data facts).
    #[test]
    #[ignore = "kink"]
    fn baseline_validated_load_is_load_validated_of_the_compiled_baseline() {
        use kink_native::BACKEND_OPTIONS;
        use kink_native::data::DataFacts;
        use kink_native::exclusion::DefinitionExclusions;
        use kink_native::plain::plain_without_one_value;
        let validator = validator();
        let compiled = validator.compile_baseline().expect("counter.k compiles");
        let module = k_rust::kast::identifier::encode("COUNTER");
        let units = kink_native::backend_options(std::num::NonZeroU32::new(7).expect("nonzero"));
        for solver in [BACKEND_OPTIONS, units] {
            let mut fresh = DefinitionExclusions::load_validated(&compiled, &module, solver)
                .expect("counter.k loads");
            let mut memo = validator
                .baseline_validated_load(&module, solver)
                .expect("counter.k loads");
            assert_eq!(memo.kore, fresh.kore);
            assert_eq!(memo.exclusions, fresh.exclusions);
            let fresh = fresh.backend.select_definition(None).expect("selects");
            let memo = memo.backend.select_definition(None).expect("selects");
            assert_eq!(
                DefinitionExclusions::load_stack_stops(&memo),
                DefinitionExclusions::load_stack_stops(&fresh)
            );
            assert_eq!(
                plain_without_one_value(&memo),
                plain_without_one_value(&fresh)
            );
            assert_eq!(
                format!("{:?}", DataFacts::of(&memo, &[])),
                format!("{:?}", DataFacts::of(&fresh, &[]))
            );
        }
    }

    /// F-01: `compile_baseline` memoises its result inside the validator. The memo returns
    /// exactly what a fresh k-rust compile of that validator's own baseline under its own
    /// options returns, never the result of another baseline or of other options, and a
    /// clone carries the result its source holds.
    #[test]
    #[ignore = "kink"]
    fn compile_baseline_memo_is_the_validators_own_compile() {
        let fresh = |validator: &NativeValidator, options: CompileOptions| {
            compile_loaded_definition(validator.baseline().loaded(), options)
                .expect("fresh compile")
        };
        let default = validator();
        let narrow_options = CompileOptions {
            kore_width: 40,
            ..CompileOptions::default()
        };
        let narrow = NativeValidator::bind(support::load("counter.k"), narrow_options.clone());
        let memory = NativeValidator::bind(support::load("memory.k"), CompileOptions::default());

        let first = default.compile_baseline().expect("counter.k compiles");
        assert_eq!(
            first.artifacts(),
            &fresh(&default, CompileOptions::default())
        );
        assert_eq!(first.compile_options(), &CompileOptions::default());
        assert_eq!(first.definition(), default.baseline().definition());
        assert!(first.origins().is_none());
        assert_eq!(default.compile_baseline().expect("memoised"), first);

        let narrowed = narrow
            .compile_baseline()
            .expect("counter.k compiles narrow");
        assert_eq!(narrowed.compile_options(), &narrow_options);
        assert_eq!(narrowed.artifacts(), &fresh(&narrow, narrow_options));
        assert_ne!(
            narrowed.artifacts().definition_kore,
            first.artifacts().definition_kore,
            "the options reach the compile"
        );
        assert_eq!(default.compile_baseline().expect("memoised"), first);

        let other = memory.compile_baseline().expect("memory.k compiles");
        assert_ne!(other.definition(), first.definition());
        assert_eq!(
            other.artifacts(),
            &fresh(&memory, CompileOptions::default())
        );

        let before = validator();
        let cloned_before = before.clone();
        let cloned_after = default.clone();
        assert_eq!(cloned_after.compile_baseline().expect("clone"), first);
        assert_eq!(cloned_before.compile_baseline().expect("clone"), first);
        assert_eq!(before.compile_baseline().expect("source"), first);

        // A mutant compile is never memoised: it compiles the patched definition.
        let patch = increment_mutant(&default);
        let mutant = default.validate(&patch).expect("mutant");
        assert_ne!(mutant.artifacts(), first.artifacts());
        assert_eq!(default.compile_baseline().expect("memoised"), first);
    }
}
