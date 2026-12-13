//! Re-pin adoption A-1, which adopts the run-level facts k-rust 58720d2e5 added: every
//! adapted run carries k-rust's run-level facts (`RunFacts`: the lists of open values read,
//! contradicted claims, allowance refusals and unsupported hooks, and the count of undecided
//! solver answers), and each non-empty list excludes the run, fail-closed, where no leaf shows
//! what the list holds. The fixtures are `testdata/k/a1/*.k`; the k-rust passages the rules rest
//! on are pinned by digest. Since CF-03 the facts also carry the `shortCircuitReadings` list as
//! the run's backend recorded it, and whether the run started from a ground state.

use crate::passage;
use crate::support;

use std::path::PathBuf;
use std::time::Duration;

use k_rust::backend::{
    Backend, BackendDiagnosticOutput, BackendOptions, ContradictedClaimKind, ObservedInOutput,
};
use k_rust::kompile::CompileOptions;
use k_rust::kore::ast::Pattern;
use kink_native::exclusion::{
    DefinitionExclusions, Exclusion, state_references_implementation_chosen,
};
use kink_native::execution::{
    AdaptedExecution, AdaptedLeaf, ExecutionAdapter, ExecutionBudget, HaltClass, ResultModality,
    ResultRun, RunFacts, SolverProfile,
};
use kink_native::{NativeValidator, ValidatedDefinition};

/// `(symbol, contradicting equation, observing rule, ground, observed in)` of a record.
type Record = (
    Option<String>,
    String,
    Option<String>,
    bool,
    ObservedInOutput,
);

fn root() -> PathBuf {
    kink_patch::repo::kink_root()
}

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// The fixture `testdata/k/a1/<name>.k`, compiled, and its encoded main module (the upper-cased
/// name).
fn fixture(name: &str) -> (ValidatedDefinition, String) {
    let module = name.to_ascii_uppercase();
    let loaded = support::load_path(&support::dir().join(format!("a1/{name}.k")), &module);
    let side = NativeValidator::bind(loaded, CompileOptions::default())
        .compile_baseline()
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    (side, k_rust::kast::identifier::encode(&module))
}

fn budget() -> ExecutionBudget {
    ExecutionBudget {
        time: Duration::from_secs(60),
        max_simplification_iterations: 10_000,
        max_depth: Some(100),
        max_breadth: None,
    }
}

fn backend(side: &ValidatedDefinition, module: &str) -> Backend {
    Backend::new(
        &side.artifacts().definition_kore,
        module,
        BackendOptions::default(),
    )
    .unwrap()
}

fn state(program: Pattern) -> Pattern {
    support::initial_state(program, "SortProg")
}

fn call(symbol: &str, argument: i64) -> Pattern {
    support::app(&format!("Lbl{symbol}"), vec![support::int(argument)])
}

/// One default result run (a state set) of `program`, in kink's reading mode
/// (`execution::READING_MODE`).
fn run(side: &ValidatedDefinition, module: &str, program: Pattern) -> AdaptedExecution {
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .execute(&mut backend(side, module), &state(program), budget())
        .unwrap()
}

/// [`run`] in strict mode, which takes no reading of any parameter it reads.
fn strict_run(side: &ValidatedDefinition, module: &str, program: Pattern) -> AdaptedExecution {
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .with_reading_mode(k_rust::backend::ReadingModeArg::Strict)
        .execute(&mut backend(side, module), &state(program), budget())
        .unwrap()
}

/// How many of the leaf's own diagnostics are path facts: contradicted-claim records and marks.
fn path_facts(leaf: &AdaptedLeaf) -> usize {
    leaf.diagnostics
        .iter()
        .filter(|diagnostic| {
            matches!(
                diagnostic,
                BackendDiagnosticOutput::ContradictedClaim(_)
                    | BackendDiagnosticOutput::ImplementationChosenValue { .. }
            )
        })
        .count()
}

/// The readings a default-mode end at a rule-written selected constructor declared
/// `functional{}()` records since INTEG9 (T400-END (C), main 3cd3079e18), in the order k-rust
/// lists them: the end's claim that each element of its pattern is a reached state rests on the
/// count its path owes, t400's `one-value` beside t397's `functional-axiom`. Both are decided, so
/// no verdict moves; a strict run stops at that end instead, one open-point leaf at the pair.
const END_COUNT: [&str; 2] = [
    "kk:t400-ctor-functional#one-value",
    "kk:t397-functional-attribute-alone#functional-axiom",
];

/// Whether the leaf's configuration holds the symbol `symbol`.
fn holds(leaf: &AdaptedLeaf, symbol: &str) -> bool {
    let mut found = false;
    k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
        found |=
            matches!(node, Pattern::Application { symbol: applied, .. } if applied.name == symbol);
    });
    found
}

/// Whether the leaf's state holds a domain value whose text is `value`.
fn holds_value(leaf: &AdaptedLeaf, value: &str) -> bool {
    let mut found = false;
    k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
        found |= matches!(node, Pattern::DomainValue { value: held, .. } if held.as_bytes() == value.as_bytes());
    });
    found
}

/// Each record of the run's list, every one a `total` record.
fn records(execution: &AdaptedExecution) -> Vec<Record> {
    execution
        .facts()
        .contradicted_claims
        .iter()
        .map(|record| {
            assert_eq!(record.claim, ContradictedClaimKind::Total);
            (
                record.symbol.clone(),
                record.rule_label.clone().unwrap_or_default(),
                record.rewrite_rule_label.clone(),
                record.ground,
                record.observed_in,
            )
        })
        .collect()
}

/// The ground record of `td`'s `total`, contradicted by `tdeq` at `td(0)`.
fn td_record(module: &str, observing: Option<&str>, observed_in: ObservedInOutput) -> Record {
    (
        Some("Lbltd".to_owned()),
        format!("{module}.tdeq"),
        observing.map(|rule| format!("{module}.{rule}")),
        true,
        observed_in,
    )
}

/// The facts reach every run kink judges (ADOPTION.md A-1 deliverable 1): a result run (a state
/// set), a path-set result run, a stepped run (an observed path set) and the unobserved run of the
/// stepped request all list `sibtd`'s record on `sib(0)`, whose one leaf `done` carries none
/// (k-rust's own example, compat 1544: `sibok` covers every instance). A timed-out run has no
/// facts.
#[test]
fn every_adapted_run_carries_the_run_level_facts() {
    on_a_big_stack(|| {
        let (side, module) = fixture("a1claims");
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let initial = state(call("sib", 0));
        let expected = [td_record("A1CLAIMS", Some("sibtd"), ObservedInOutput::Run)];
        let state_set = adapter
            .execute(&mut backend(&side, &module), &initial, budget())
            .unwrap();
        assert_eq!(state_set.modality(), ResultModality::StateSet);
        let path_set = adapter
            .execute_result(
                &mut backend(&side, &module),
                &initial,
                budget(),
                ResultRun {
                    guards: false,
                    bindings: false,
                    modality: ResultModality::PathSet,
                    max_work: None,
                    max_polls: None,
                },
            )
            .unwrap();
        let stepped = adapter
            .execute_steps(&mut backend(&side, &module), &initial, budget())
            .unwrap()
            .expect("the run is observable");
        for (name, execution) in [
            ("state set", &state_set),
            ("path set", &path_set),
            ("stepped", &stepped.adapted),
        ] {
            assert_eq!(records(execution), expected, "{name}");
            let [leaf] = execution.leaves() else {
                panic!("{name}: one leaf: {execution:?}")
            };
            assert!(holds(leaf, "Lbldone"), "{name}");
            assert_eq!(path_facts(leaf), 0, "{name}: {leaf:?}");
            assert_eq!(execution.facts().smt_unknowns, 0, "{name}");
        }
        let unobserved = adapter
            .execute_unobserved(&mut backend(&side, &module), &initial, budget())
            .unwrap();
        assert_eq!(&unobserved.facts, stepped.adapted.facts());
        let timed_out = adapter
            .execute(
                &mut backend(&side, &module),
                &initial,
                ExecutionBudget {
                    time: Duration::ZERO,
                    ..budget()
                },
            )
            .unwrap();
        assert!(timed_out.timed_out());
        assert_eq!(timed_out.facts(), &Default::default());
    });
}

/// The k-rust passages A-1's exclusions rest on, by digest, at
/// `0068938b1` (`docs/compatibility.md`; re-pin P-1: the seven
/// passages are byte-identical to 8f8ad57c5's, and every one but 92 moved down 6 to 124 lines,
/// with round D's text and the correctness sweep's above them, so only the lines are re-pinned;
/// fz26 FZ-G7 then added 22 lines to "Run coverage", above two of them, which only moved again, and
/// fz26 FZ-17 added 16 more there ("Applied counts"), which moved the same two down 16;
/// fz26 FZ-DATAEND added 6 lines to "Anywhere rules" (the data-term paragraph), above all but
/// 92 and 859, which moved those five down 6, re-pinned at the fz26 phase-5 integration by digest;
/// fz26 FZ-CONFLUENCE added 5 lines after "The contract states, and does not check" (the checked
/// hook premise), which moved the same five down 5, re-pinned by digest; the fz26 phase-6
/// integration (INT8) added FZ-EMPTYSORT's one line on sorts with no normal form to "Anywhere
/// rules", which moved the same five down 1, byte-identical, re-pinned by their text; round 3's
/// FZ-STATESET and FZ-STATESET-MATCH grew "Work budget" and the sections above the allowance
/// passage, which moved 2396-2399 down 12 and 2509 down 42, byte-identical, re-pinned by digest at
/// fz26 FZ-COMPARABLE-B's fix round, where the test was found red at main `d24fb2857`; fz26
/// FZ-FRESH added 12 lines after 1029, of which one, inside the mark passage, states where a
/// `fresh-association` mark is noted, so that passage alone is re-pinned by digest, at its own
/// lines; every other range after 1029 moved down 8 to 12 lines with the lines it named, which at
/// the branch base `16014aab4` already did not hold its pinned text, the test being red there
/// (MAIN-KINK-GATE-RED: those passages moved, byte-identical, and are not re-pinned here); its
/// fix round restated, in place, that sentence for the classification as built (an
/// association-open rule, every rule with two or more names among them, failing closed), so the
/// mark passage is re-pinned by digest again at the same lines; MAIN-KINK-GATE-RED's five moved
/// passages were re-pinned by digest before the kink hand-over (fz26 KINK-REPINS, main `602746a9d`:
/// 859 down 5, the other four down 22, byte-identical; the mark passage still at its lines);
/// the stop-rule sentence of the mark passage gained a link to the new "Passed stops" section
/// (k-rust `8d953bb45`), its statement unchanged (a cut-point or terminal rule stops the run only
/// as the state's one successor), so the mark passage is re-pinned by digest at its lines):
/// - 92: the run-level record keeps what the diagnostic channel drops (`allowanceRefusals`,
///   `unsupportedHooks`, of the run and of the load);
/// - 879: a result whose `allowanceRefusals` is empty is the result under every allowance of at
///   least as many bytes, so a refusal-free record may be reused on any host (decision 5 stands);
/// - 1710-1718: a record is a path fact; the load's records are on every run's list and on no
///   leaf; the list holds those of work that ended on no reported leaf; it is complete for ground
///   contradictions and says nothing about a symbolic run;
/// - 1961-1985: a mark is noted where the evaluator takes the value, and a `fresh-association`
///   mark where a rewrite step builds a candidate of an association-open rule (every rule with two
///   or more `!` names, and any whose compiled counter k-rust cannot read as an advance by 0 or 1:
///   fail closed, so the list only grows), kept through undone work and memos; the run's list holds every mark, absorbed and vanished work
///   included; the guarantee for a run whose list is empty (FZ-FRESH: the association of such a
///   rule's names with counter offsets is open, so a run on whose list it is not noted is the
///   same under every association, which A-1's exclusion of a non-empty list relies on);
/// - 2602: a run under another allowance is outside the determinism contract when a bounded
///   `Bytes` hook may refuse;
/// - 2459-2462 (KINK-22 fact 1, "Work budget"): every leaf before the `work-bound` leaf is a leaf
///   of every run with a larger budget, at the same position, which the one-sided kill rests on;
/// - 2190-2195 (KINK-22 fact 2, "Search results"): a `state-set` result whose bound or undecided
///   leaves were all merged into an earlier stuck leaf of their configuration is complete, which
///   README route 3 rests on.
///
/// kink27 INT1: the passages are byte-identical (same digests) and only moved, compatibility.md down 15 lines between 552 and 2367 (R1-PINS 1 line after 418, R1-BRACKET 14 lines of bracket exemption at 547-565), 17 from 2368 (R1-PINS 2 lines after 2367) and 18 after 2977 (R1-SOUND 1 line); re-pinned at their new lines.
///
/// Re-pin kink27 R2-PIN-BY-ANCHOR: each passage is located by its anchor and opening (`testdata/k/passage.rs`), not by line; every digest is unchanged, each passage found at 3ebd1f8f6 at the lines it was pinned at. Line numbers in the history above are those of the revisions it names.
///
/// GAP K1 re-pin of the mark passage (kink27's gap round, ticket K1): two sentences changed, and each only adds marks. A mark is noted where the evaluator takes the value or, for class `curve`, its `\bottom`; and the definedness check of a classified application no longer drops the mark of a `curve` or `outside-domain` application of a partial symbol, whose definedness is the pick. The list only grows, so A-1's exclusion of a run with a non-empty list excludes at least what it did, and the guarantee for a run whose list is empty (the passage's last sentence) is unchanged.
///
/// GAP K2 re-pin of the mark passage (ticket K2): only the guarantee sentence changed. The models it quantifies over no longer need to agree with k-rust's `\bottom` of a partial hook outside the inputs its description covers, which is now class `outside-domain`, taken only by an execution and marked there (the step that writes it, a condition or a discarded operand that reads its definedness, a list-update pattern whose match it refutes); they still agree with the two readings k-rust keeps (a literal's value where the literal rule leaves it open, the order of console effects of operands none of which is irrelevant). So the guarantee holds over more models, and the marks that make it hold only grow: A-1's exclusion of a run with a non-empty list excludes at least what it did, and a run whose list is empty has the same leaves in every model the guarantee named before, and in more.
///
/// GAP K2 fix round 1 re-pin of the mark passage (26 lines, one added): its first sentence now
/// names `outside-domain` beside `curve` as a class whose `\bottom` is noted, which K2's code
/// already did (`builtin::evaluate_composed` notes every classified outcome it takes, a `\bottom`
/// included), and a new sentence names the one mark site outside the evaluator K2 added, the
/// matcher's refutation of a list-update pattern (`outside-domain` on `LIST.update`, in
/// `Execution` at a partial symbol, attributed like the match it decides). Both describe marks
/// the code noted at K2's head; `BYTES.replaceAt`'s open outcomes (fix round 1) are noted at the
/// same evaluator site. So the list only grows: A-1's exclusion of a run with a non-empty list
/// excludes at least what it did, and the guarantee for a run whose list is empty is the K2
/// sentence, unchanged.
///
/// GAP integration C re-pin of the mark passage (K2 composed with K3, kink27's gap round): only
/// the guarantee sentence changed. K2 wrote it while a literal's value where the literal rules
/// leave it open was still a reading k-rust kept; K3 made that element class `literal`, which an
/// execution marks on every attempt of a rule or an equation holding such a literal and on every
/// leaf of a request holding one, and which no other route takes. So the sentence now names one
/// kept reading (the order of console effects of operands none of which is irrelevant) and says
/// that the open literal, like the outside-domain `\bottom`, is a pick an execution marks. The
/// guarantee holds over more models (they need not agree with k-rust's literal elements), and the
/// marks that make it hold only grow: A-1's exclusion of a run with a non-empty list excludes at
/// least what it did, and a run whose list is empty has the same leaves in every model the
/// guarantee named before, and in more. The digest is that of the integrated passage, the
/// composition of the K1, K2 and K3 texts.
///
/// GAP final fix round re-pin of the mark passage (text only, 483ad577 -> ed6562af): the
/// guarantee sentence names the order of console effects as k-rust's order ("not a value but an
/// order k-rust fixes"), as the rest of the document does, instead of as a reading k-rust keeps;
/// the models it quantifies over are the same (those that agree with the request's inputs and
/// with that order), and so are the marks, so A-1's exclusions read the same.
///
/// GAP A1 re-pin of the mark passage (kink27's gap round, ticket A1): two sentences changed, both
/// by dropping classes k-rust no longer has. The first now names `outside-domain` alone as the
/// class whose `\bottom` is noted (the BN128 `\bottom` of a non-point, which was `curve`, is
/// `outside-domain` now) and no longer names `read-count` in a backend execution with default
/// options; the definedness-check exception names `outside-domain` alone. The marks that go are
/// those of values that are now determined: a `#read`'s count, which is the file's and given by
/// k-rust's console contract (kink's requests have no console, so they never read one), the byte
/// conversions (one byte per code point, k-rust `docs/amendments.md` AM-1), a hex output's
/// letter case (lowercase, AM-2), a BN128 outcome on points (alt_bn128, AM-3) and `replaceAtBytes`
/// up to the end (AM-7). So a run's list loses exactly marks of values every model of the
/// definition read with those amendments gives alike, and the guarantee for a run whose list is
/// empty (the passage's last sentence, unchanged) holds over those models: A-1's exclusion of a
/// run with a non-empty list now admits runs that read only such values, which agree in every
/// such model. Whether kink adopts the amendments' models as its own is the premise this re-pin
/// rests on (GAP Phase 2's design; the kink session's to confirm).
///
/// Contradicted ceil equations (k-rust `317798eb2`, `72a908b0b`): the record-rules passage now
/// says the checks for ceil equations, like those for `total` and `preserves-definedness`,
/// observe and decide nothing, and that the work done only to find a record also runs over a
/// definition with an unconditional ceil equation. So a run's leaves, order, work and other
/// lists are those they were, and its `contradictedClaims` list may gain `ceil-equation`
/// records. A-1 excludes a run whose list is non-empty whatever the claim's kind, so the change
/// only refuses more runs and never admits one. `61a132b0` is re-pinned.
///
/// Builtin-refuted ceil equations (k-rust `4bd9b03e3`): two sentences of the same passage
/// changed. A definition that writes no claim attribute still does the same work either way,
/// except where a hook gives no value to an application a ceil equation may state defined (the
/// prelude's `#Ceil(I1 /Int I2)` among them): there the check evaluates that equation's instance
/// once, which changes `measure` counters only. The passage still says every run gives the same
/// leaves, states, order, `work` and other lists with the checks off, and kink reads no
/// `measure` counter. A proof's rewrite steps now run the check too, on the work of each
/// right-hand-side alternative; a proof adds records and changes no leaf either. A-1's
/// exclusions read the same: a run's list may gain `ceil-equation` records that a builtin
/// refutes, which only refuses more runs. `13efdf2a` is re-pinned.
///
/// The hooks' silent points (k-rust G9, `65cab67b7`, `416426ca1`): one sentence of the mark
/// passage changed. The matcher's refutation of a list-update pattern `_ [ I <- V ]` no longer
/// notes an `outside-domain` mark: it rests on the reading `no-value` of `list-off-range`, which
/// a default-mode run takes and records, and at which a strict run stops the step
/// (`open(list-off-range)`, compatibility.md's `list-off-range` line). Until KDEFRUN kink's runs
/// were strict, so a run that met that refutation, which carried the mark and which A-1 excluded,
/// stopped at that step with an open-point leaf and went on past no reading of it. Since KDEFRUN
/// kink's runs read in default mode (kink-native `execution::READING_MODE`), and `list-off-range`
/// is decided (default `no-value`), so such a run takes the reading, records it on its leaves and
/// goes on: no mark is noted, and a leaf that rests on the refutation lists the reading (kink
/// `trust.md`, "What every verdict holds under"). The guarantee sentence for a run whose list is
/// empty is unchanged and covers every leaf such a run decides. What A-1 now admits beyond what
/// it did is a run that took that decided reading, whose leaves record it.
///
/// Re-pin at k-rust `25941e911`: "Marks in executions" moved its examples off `keys_list`, whose
/// order an execution no longer marks (the open point `collection-member-order`), to `Base2String`'s
/// letter case, and says so; where a mark is noted, what it covers and the guarantee for an
/// empty list are unchanged.
///
/// AM-7 retired (k-rust `b4879e4fb`, krust-unregistered-silent-points; no passage here changed):
/// the GAP A1 note above says a run's list lost the mark of `replaceAtBytes` up to the end
/// because AM-7 determined it. That no longer holds at the end bound: `replaceAtBytes` from a
/// nonnegative index whose range ends at the length is the open point `replaceat-end-bound`
/// (`kk:t178-replaceat-end-bound`; compatibility.md, its registry bullet and `BYTES.replaceAt`'s
/// regions), at which a strict run stops, taking no reading, and a default-mode run, as kink's
/// are since KDEFRUN, takes the decided default `description` and records it. So still no mark
/// is noted there, and a leaf of a kink run that rests on that value lists the reading. Short of
/// the end the replaced `Bytes` is the value the description states (determined, no mark, as GAP
/// A1 said). A-1's exclusions read the same.
/// collection-member-order (`58cf0652cf`): `order` and `item` marks are no longer noted in an
/// execution either: a strict run stops at `collection-member-order`, and a default-mode run,
/// kink's since KDEFRUN, takes the decided default `value-order` and records it on the leaf. The
/// mark passage is byte-identical, and its example of a `keys_list` read under an enclosing
/// application that marks is now stale in an execution (it is that open point there); neither a
/// stop nor a recorded reading marks anything, so the list's guarantee, which A-1 reads, is
/// unaffected.
///
/// Open points are not unsupported hooks (k-rust krust-open-point-not-unsupported): the
/// run-level record passage now excludes from both run-level lists an application left
/// unevaluated at a registry open point with no reading taken; the leaf's `OpenPoint` cause is
/// its only record. So what A-1 admits does not change. `72de04fe` is re-pinned.
///
/// Re-pin for the decided hook readings (k-rust krust-decided-hook-readings; fa972748 ->
/// 654b9470): `Base2String`'s letter case is the decided open point `base2string-letter-case`,
/// no class, so "Marks in executions" moved its three examples of a marked value (the discarded
/// operand under `total` applications, the one under `/Int` that marks, and the state-set
/// diamond) from a letter case to a `Float2Int` tie (class `float-rounding`), and its
/// parenthetical names the letter case beside `collection-member-order` as marking nothing in
/// an execution. Where a mark is noted, which evaluations do not mark, what the run-level list
/// covers and the guarantee for an empty list are unchanged; the letter case a run reads is a
/// recorded reading on its leaves, as the KDEFRUN note above says of every decided point. So
/// A-1's exclusions read the same.
const A1_PASSAGES: [passage::Passage; 7] = [
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Backend scope",
        opening: "The run-level record keeps what the diagnostic channel",
        lines: 1,
        digest: "a12206a1e1254e3812330c67550d781a01b5a625c99ba3310bc2bdd38a1a01ad",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Resource bounds",
        opening: "The allowance is read once per process (`allowance.rs`",
        lines: 1,
        digest: "8398220da3f64af5a820407732a493f31703b3c5821d1323aa8101011a864c52",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## A contradicted `total` attribute is named, not repaired",
        opening: "A record is a path fact, as an",
        lines: 9,
        // 1aa9b561 -> 4cd11295 at k-rust 7cb1502dd1 (BUILDSPEED-1): only its link to
        // `contradicted_claims.rs` moves to the merged test binary (`tests/all/`); no claim
        // changes.
        digest: "4cd11295c9e709b8816b8ea5e89a061e648f85c67f4882e630e64e2e385856b5",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Marks in executions",
        opening: "A mark is noted where the evaluator takes",
        lines: 26,
        digest: "654b947085efc0240b379f30d6cf850334f79c20daf5bf09954e81056e8b94fc",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Execute",
        opening: "- a run compared with a run of",
        lines: 1,
        digest: "7447a2082d4fdcd5cdfac1143465021b97160d5520cd5c10c84272a371253bc4",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Work budget",
        opening: "Every leaf finished before the `work-bound` leaf is",
        lines: 4,
        digest: "cdafee84ebdbccd1180f763b8b672650f6c6fa1319981c9b47b38cfcc3bdbf66",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Search results",
        opening: "A leaf's halt can mean more than its",
        lines: 6,
        digest: "b7ea1c2b5ca5d494cd4245286fafe9a068b0ad4f9f6f18cef4a5a505cb73795e",
    },
];

/// A re-pin that moves one of these passages fails here, and A-1's exclusions are read again
/// against the new text.
#[test]
fn the_passages_a1_rests_on_are_pinned() {
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(root().join("../Cargo.toml")).unwrap()).unwrap();
    // kink is a part of k-rust's workspace (merge packet M-1): the manifest is k-rust's root one.
    let backend = root().join("..").join(
        manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
            .as_str()
            .expect("k-rust-backend is a path dependency"),
    );
    passage::assert_pinned(&backend.join("../.."), &A1_PASSAGES);
}

/// The k-rust passages CF-03's judgement of a run by its `shortCircuitReadings` list rests on
/// (kink-native `exclusion`, `Exclusion::ShortCircuitReading`): that the readings k-rust lists are
/// those that evaluate the deciding left operand, how an entry names the rule whose work used the
/// definedness (the per-rule clearance reads it), that a memo's reuse and a carried term are
/// attributed to the work they serve or that built them, and the guarantee of an empty list.
const CF03_PASSAGES: [passage::Passage; 4] = [
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Short-circuit readings",
        opening: "A reading that evaluates the right operand first",
        lines: 1,
        digest: "d6283bc6c04188189a1806c4c2d27217e7edd1fc0af3f151c3312d03993b2456",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Short-circuit readings",
        opening: "- `rewriteRuleId`, `rewriteRuleLabel`, `rewriteRuleOrigin`:",
        lines: 1,
        digest: "38b0d7aaf2d5490bbf25b9ceb926159311bd246a9c104c85b2cfb49d00f0bc75",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Short-circuit readings",
        opening: "An evaluation a memo serves lists its entries again",
        lines: 3,
        digest: "9e438a62173c6e27b36c358e8e86afe02a65732a5db292bc2101595293ee87d9",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "### Short-circuit readings",
        opening: "The guarantee: for a run that completes",
        lines: 1,
        digest: "8ea0b9d2fe7f0dbd7489ac0e0429b9b2794c919c9d7f9a6e76a5544833d794eb",
    },
];

/// A re-pin that moves one of these passages fails here, and CF-03's judgement is read again
/// against the new text.
#[test]
fn the_passages_the_short_circuit_judgement_rests_on_are_pinned() {
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(root().join("../Cargo.toml")).unwrap()).unwrap();
    let backend = root().join("..").join(
        manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
            .as_str()
            .expect("k-rust-backend is a path dependency"),
    );
    passage::assert_pinned(&backend.join("../.."), &CF03_PASSAGES);
}

/// k-rust's recording path, which every kink verdict since KDEFRUN rests on (kink `trust.md`, "The
/// readings of K's open points a verdict holds under"; kink-native `execution::READING_MODE`):
/// how a run in default mode answers a step at a parameter of KCore's registry, and what it
/// records. `answer` and `answer_readings` call `answer_decided`, which in a default-mode scope
/// takes the readings only where each is decided (`Choice::admits`: the registry row's default,
/// or one of a decided row's policy picks; `chosen_reading` computes them), extends the scope's `used` readings, and notes each on the path
/// (`path_facts::note(ParameterReading)`), which a leaf lists as its `readings`. A scope that
/// answers open (a run's, `ReadingScope::enter`) stops at a point it takes no reading of
/// (`stop`, the `open(<parameter>)` halt); with no scope open, or in a scope that withholds
/// (`ReadingScope::withholding`), `answer_decided` withholds: no reading is recorded, the point
/// stays undecided, and there is no successor and no refutation, which is no stop. A symbolic
/// decider asks `decides_symbolically`, and a rewrite step `takes_readings` (k-rust's test-only
/// Explore mode is gone since registry-cut stage 2). kink tells a decided reading by
/// `Choice::admits` (kink-native `reading_decided`), whose rows k-rust's build generates from
/// `kcore/open-points.toml` (`crates/k-rust-backend/build.rs`); kink does not restate the
/// registry.
///
/// What kink rests on, and so what is pinned (narrowed 2026-11-28, from 14 passages to 4): kink
/// checks every reading a leaf lists itself (`undecided_reading`, by `Choice::admits`), so it does
/// not rest on how k-rust computes a decided reading (`chosen_reading`), on the scopes' prose
/// (`enter`, `withholding`) or on the symbolic route, which kink's
/// default-mode runs do not take or which reach the funnel below. It rests on what it cannot check:
/// `admits`'s contract, which it calls; that every reading work takes goes through one funnel,
/// `answer_decided`, which in a run's scope answers by `answer_in`; that `answer_in` in default
/// mode takes a decided reading only by adding it to the scope's `used` readings, and otherwise
/// stops where the scope answers open or withholds (so a reading taken is a reading recorded); and
/// that `note` carries it to the run record a leaf lists. What a leaf then lists is pinned by
/// behaviour: kink-flow `tests/open_points.rs` and `tests/check.rs` (`a_start_with_no_value_*`).
/// The re-pin that narrowed it (k-rust `0bfcdccb71` and earlier): `answer_decided`'s mode match
/// moved into `answer_in`, which also answers a withholding scope inside a run in the run's mode
/// (`rests_on_load_reading`), so load-time work that rests on the default reading now marks the
/// rules a run's steps read; default mode still records a decided reading in `used`, and only
/// there, so a run records at least what it recorded before, and kink's leaf check is unchanged.
/// The re-pin for named readings (k-rust branch `krust-named-readings`): `answer_decided` passes
/// the scope's named readings to `answer_in`, whose first step, `named_stand`, takes a named
/// decided reading in either mode, adding it to `used` as the default arm does. A reading the run
/// names against stops the scope or withholds, and with no named readings, or none at the point,
/// the mode match runs as before. Every `Read` still extends `used` first, so a reading taken is a
/// reading recorded. kink's requests name no readings, so its runs take the unnamed path; the
/// passages grow to cover the whole of both functions (17 and 34 lines).
///
/// The re-pin for provisional work (2026-11-30; k-rust `202d52d9d0`, ruling a8, with
/// `878e4d5128`; `answer_decided` 483cee5b and `answer_in` 811d837b moved). `answer_in`'s
/// decision moved, unchanged, into `takes_in`, which it now calls: a contradicted named reading
/// is never taken, a named decided reading taking every one passed is taken in either mode, and
/// otherwise a default-mode scope takes a decided reading and a strict one none, which is the
/// two matches `answer_in` held, arm for arm. Where it takes, `answer_in` extends `used` and
/// reads; elsewhere it stops where the scope answers open and withholds otherwise, as before.
/// `answer_decided` gained a second kind of scope: work done provisionally
/// (`open_point::provisionally`, the one caller in k-rust's library being
/// `builtin::asked_once_settled`) runs in a scope apart, of default mode and answering no point
/// open, whose `used` is dropped with it, and there `answer_decided` notes each ask and no path
/// fact. Re-derived: what kink rests on is that a reading a run's result rests on is a reading
/// the run records, and that still holds, through a wider path. `asked_once_settled` gives the
/// provisional value only where the work met no point, where it gives no answer (`None`,
/// `false`, a hook not evaluated or refused: nothing the run takes rests on a reading), or
/// where `PendingReads::record` takes every ask in the enclosing scope (by `takes_in`), each
/// then put again through `answer_decided` there, so recorded in `used` and noted on the path
/// as had the work asked it there. Otherwise the work runs again in the enclosing scope, asking
/// each point as it meets it, as before. An undecided ask is never taken by `record`, so a run
/// still stops at it. The passages grow to the whole of `answer_decided` (33 lines) and
/// `answer_in` (23), and the path `takes_in`, `PendingReads::record`, `provisionally` and
/// `asked_once_settled` is pinned with them, since the reliance now passes through it.
/// `4c3857505a` (provisional work asks the mode through `reads_in_default_mode`, an
/// `Ask::DefaultMode` that `record` takes only in a default-mode scope) is in the pinned text of
/// `record` and `provisionally`; a class value withheld in strict mode is still withheld there.
///
/// The re-pin for the stop's row (k-rust `49eeebc6bb`, "a stop names the row whose reading the
/// run lacks"; `answer_in` 3f71229e moved). Where the scope answers open, `answer_in` now stops at
/// `halt_point(mode, point, readings, named)` instead of `point`: where the scope takes `point`'s
/// own reading, the first of the site's other readings it does not take alone, else `point`.
/// Re-derived: only the name of the point a stop carries moves. Whether `answer_in` reads, stops
/// or withholds is `takes_in` and `answers_open` as before, and where it reads it still extends
/// `used` first, so a reading taken is a reading recorded and kink's leaf check, which reads a
/// leaf's `readings` and not the row a stop names, is unchanged. A stop now names the row a run
/// would have to be granted to go on, which is what a grant read off the stop wants.
///
/// The re-pin for INTEG9 (main 3cd3079e18: STOPSET, T400-END; `answer_in` 5a10459e and
/// `PendingReads::record` f002bc14 moved). `answer_in` is unchanged but for STOPSET's type: a stop
/// names a set of points (`stop(record, OpenPoints)`), one point as before where it is one. A
/// second funnel joined `answer_decided`: `answer_either_decided`, which answers an ask whose
/// decided alternatives are readings of several parameters, any one of which is enough (the
/// end-count ask at a constructor declared `functional{}()`, t400 or t397). Re-derived: in a
/// default-mode scope it takes every decided alternative and extends `used` with their readings
/// before it reads, notes each on the path, stops where the scope answers open at the open
/// alternatives' set, and withholds otherwise; provisional work notes the ask, and
/// `PendingReads::record` takes it in the enclosing scope only where `either_in` takes it, then
/// puts it again through `answer_either_decided` there. So a reading taken is still a reading
/// recorded, now through either funnel, and kink's leaf check is unchanged. It is pinned beside
/// `answer_decided`, and `record` grows to its whole (52 lines).
///
/// The re-pin for POLLPERF and T396UNIFY (main a9235d61b1; `answer_decided` 9c7a2440, 33 -> 34
/// lines, `answer_in` 161a39f6, 23 -> 24, `answer_either_decided` 98047842, 37 -> 39, and
/// `builtin::asked_once_settled` aacd4e70, 21 -> 33, each still the whole function). The three
/// funnels each gained a call of `record_written()` at every write of a scope's record (a reading
/// added to `used`, a provisional ask noted), and `stop` calls it with `stop_recorded()`: thread
/// counters (POLLPERF part 2 and 3, k-rust `688a282f5f`, `66b6912cce`) that no answer reads.
/// What each funnel takes, stops at or withholds, what it adds to `used` and what it notes on the
/// path are unchanged, line for line. `asked_once_settled` (T396UNIFY-8, `5860390b9c`) splits its
/// one early return into three and calls `open_point::forget_default_silent_since` where the
/// provisional asks are dropped (no answer) or asked again (the enclosing scope would not take
/// them): a counter of answers of `constructors-unless-equated` where it states nothing, which a
/// hook reads to tell a value left open from one not computed. Its branches are as before: the
/// value where nothing was met, where it gives no answer, or where `PendingReads::record` took
/// every ask; otherwise `compute` again in the enclosing scope.
///
/// The counters' reader is a new route by which an attempt's trace reaches a record outside the
/// funnels: `simplify::scan`'s sibling memo serves a kept attempt by replaying it
/// (`SiblingTraceKept::replay`). By default (`KRUST_SIBLING_REPLAY` unset or `counters`) an
/// attempt is kept only where its answers wrote no record (`AnswerMark::counts_since`), so a
/// served attempt took no reading and stopped nowhere, and replaying its counters records
/// nothing a run's result rests on. Under the opt-in `exact` the memo also keeps attempts that
/// took readings, and serves them by inserting those readings into `used` again
/// (`RecordWrites::replay`) and noting the path facts they noted (`path_facts::replay`), so a
/// reading taken would still be a reading recorded; nothing in kink sets the variable. Re-derived:
/// a reading a run's result rests on is a reading the run records, and kink's leaf check is
/// unchanged. The memo is not pinned here (its default keeps no attempt that read), which is a
/// choice to revisit should `exact` become k-rust's default.
const RECORDING_PATH_PASSAGES: [passage::Passage; 9] = [
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "pub fn admits(",
        opening: "/// Whether a run in [`ReadingMode::Default`] may read `reading` under this choice.",
        lines: 8,
        digest: "4ae60b7f32d46329afff3b8f559c138bc82d3a673ff3f76cc2a5f7e887b98f20",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "fn answer_decided(",
        opening: "fn answer_decided(point: OpenPoint, decided: bool, readings: &[ParameterReading]) -> Answer {",
        lines: 34,
        digest: "9c7a24406f518a397c0a515bf5c5b6db31389f2af534cc4b7e41c5f926d7e89b",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "fn answer_in(",
        opening: "/// How work recorded in `record` answers `point` as a scope of `mode` that stops at a point",
        lines: 24,
        digest: "161a39f6fed4cdd8dcecae73bfd9af0c35eded447cd49daa22c4814502cb3f6b",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "fn answer_either_decided(",
        opening: "fn answer_either_decided(alternatives: &[Alternative]) -> Answer {",
        lines: 39,
        digest: "98047842d13493c38d601f2337782eb84693bb05c6eccd2d435a972b9880f11d",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "fn takes_in(",
        opening: "/// Whether a scope of `mode` answering by the named readings `named` takes `readings`, passed",
        lines: 19,
        digest: "92ff2370f949e335a64d8c072963ab0c2c4051e83efe8b67fe6cf8be6c68f495",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "pub(crate) fn record(",
        opening: "/// Ask every point the work met, in the order met, in the innermost scope, where it takes",
        lines: 52,
        digest: "792711feaf38b4a912bbdb778882b930e74cc9676d9f84fd56228420f740d496",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/open_point.rs",
        anchor: "pub(crate) fn provisionally<T>(",
        opening: "/// Run `action` provisionally, in a scope apart that reads as a default-mode scope does, and",
        lines: 53,
        digest: "0e569293828e9696a6b48556b6e45023636323e503a28c5a14808e508302f233",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/builtin.rs",
        anchor: "pub(crate) fn asked_once_settled<T>(",
        opening: "/// What `compute` gives, asking the readings it rests on only where it answers (`answers`).",
        lines: 33,
        digest: "aacd4e702a95db4ce571890b7793981846802738374d1effbf98888c30d4ac26",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/path_facts.rs",
        anchor: "pub(crate) fn note(",
        opening: "/// Note `fact`: it reaches the innermost open collection and the run record, unless notes are",
        lines: 9,
        digest: "6b42f1fa477e0d31be9dca1ace51f4f45988b49653fd773e3bb837985d839ebf",
    },
];

/// A re-pin that changes one of these items fails here, and the recording path, with what kink
/// reads of a leaf's `readings` (kink-native `AdaptedLeaf::of`, `reading_decided`), is read again
/// against the new text.
#[test]
fn the_recording_path_kink_reads_is_pinned() {
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(root().join("../Cargo.toml")).unwrap()).unwrap();
    let backend = root().join("..").join(
        manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
            .as_str()
            .expect("k-rust-backend is a path dependency"),
    );
    passage::assert_pinned(&backend.join("../.."), &RECORDING_PATH_PASSAGES);
}

/// CF-03: every adapted run carries k-rust's `shortCircuitReadings` list, as its backend recorded
/// it: a result run, a path-set run, a stepped run and the unobserved run of the stepped request
/// of `go(0)` on `r0c/scrhs.k` each list the `undefined` reading of `10 /Int 0 >Int 0` after
/// `false andBool` under `go`, and say the run started from a ground state; from a symbolic state
/// the run is not ground. A result adapted as recorded by a backend without the capability has no
/// list, whatever its field holds, and one with it has the field's.
#[test]
fn the_run_facts_carry_the_short_circuit_readings_as_recorded() {
    use k_rust::backend::{ReadingOutcomeOutput, ResultModalityOutput, ShortCircuitReadingOutput};
    use kink_native::execution::RecordedRun;
    on_a_big_stack(|| {
        let loaded = support::load_path(&support::dir().join("r0c/scrhs.k"), "SCRHS");
        let side = NativeValidator::bind(loaded, CompileOptions::default())
            .compile_baseline()
            .unwrap();
        let module = k_rust::kast::identifier::encode("SCRHS");
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let initial = state(call("go", 0));
        let mut go = backend(&side, &module);
        assert!(go.capabilities().short_circuit_readings);
        assert_eq!(
            RecordedRun::of(&go, &initial),
            RecordedRun {
                short_circuit_readings: true,
                ground: true,
            }
        );
        let state_set = adapter.execute(&mut go, &initial, budget()).unwrap();
        let path_set = adapter
            .execute_result(
                &mut backend(&side, &module),
                &initial,
                budget(),
                ResultRun {
                    guards: false,
                    bindings: false,
                    modality: ResultModality::PathSet,
                    max_work: None,
                    max_polls: None,
                },
            )
            .unwrap();
        let stepped = adapter
            .execute_steps(&mut backend(&side, &module), &initial, budget())
            .unwrap()
            .expect("the run is observable");
        let unobserved = adapter
            .execute_unobserved(&mut backend(&side, &module), &initial, budget())
            .unwrap();
        for (name, facts) in [
            ("state set", state_set.facts()),
            ("path set", path_set.facts()),
            ("stepped", stepped.adapted.facts()),
            ("unobserved", &unobserved.facts),
        ] {
            assert!(facts.ground, "{name}");
            let listed = facts.short_circuit_readings.as_ref().expect("a list");
            assert!(!listed.is_empty(), "{name}");
            for entry in listed {
                assert_eq!(
                    (
                        entry.operator.as_deref(),
                        entry.outcome,
                        entry.rewrite_rule_label.as_deref(),
                        entry.observed_in,
                    ),
                    (
                        Some("BOOL.and"),
                        ReadingOutcomeOutput::Undefined,
                        Some("SCRHS.go"),
                        ObservedInOutput::Run
                    ),
                    "{name}: {entry:?}"
                );
            }
        }
        let symbolic = adapter
            .execute(
                &mut backend(&side, &module),
                &state(support::app("Lblgo", vec![support::var("VarI", "SortInt")])),
                budget(),
            )
            .unwrap();
        assert!(!symbolic.facts().ground);
        let entry = ShortCircuitReadingOutput {
            operator: Some("BOOL.and".into()),
            outcome: ReadingOutcomeOutput::Undefined,
            head: None,
            operand: support::int(0),
            written: None,
            open_atom: None,
            rewrite_rule_id: None,
            rewrite_rule_label: None,
            rewrite_rule_origin: None,
            observed_in: ObservedInOutput::Run,
        };
        let result = || k_rust::backend::ExecutionResult {
            modality: ResultModalityOutput::StateSet,
            leaves: Vec::new(),
            effects: Vec::new(),
            discarded: Vec::new(),
            coverage: None,
            work: 0,
            expanded: 0,
            polls: 0,
            stack_stops: 0,
            smt_unknowns: 0,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: vec![entry.clone()],
            passed_stops: Vec::new(),
            state_matches: None,
            extra_state_matches: Vec::new(),
            marks: Vec::new(),
        };
        for (capability, expected) in [(true, Some(vec![entry.clone()])), (false, None)] {
            let adapted = ExecutionAdapter::adapt_result(
                result(),
                false,
                &budget(),
                Vec::new(),
                RecordedRun {
                    short_circuit_readings: capability,
                    ground: false,
                },
            )
            .unwrap();
            assert_eq!(adapted.facts().short_circuit_readings, expected);
            assert!(!adapted.facts().ground);
        }
    });
}

mod kink_tier {
    use super::*;

    /// ADOPTION.md section 2.2: a record on the run's list excludes the run (`contradicted-claim`)
    /// where no leaf shows it (before A-1 each of these runs was complete and compared):
    /// - `sib(0)`: a candidate a defined sibling covered (compat 1544);
    /// - `m(0)`: a state-set arrival absorbed during exploration, which rests on the record (`nfin`,
    ///   the `owise` rule `nother`'s undefined condition leaves applicable): the `fin` leaf comes from
    ///   the clean path through `p`.
    ///
    /// `r(0)` (the condition `td(0) >Int 0` read as false) is stuck with the record on its leaf, which
    /// before A-1 made the run incomplete. None of these is decision 2's leaf rule. The controls
    /// `sib(1)`, `sob(0)`, `rr(0)` and `m(1)` reach no contradiction and are not excluded.
    #[test]
    #[ignore = "kink"]
    fn a_contradicted_claim_on_the_run_list_excludes_the_run() {
        on_a_big_stack(|| {
            let (side, module) = fixture("a1claims");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            for (symbol, observing, leaf_record) in [
                ("sib", "sibtd", false),
                ("m", "nother", false),
                ("r", "r", true),
            ] {
                let execution = run(&side, &module, call(symbol, 0));
                assert_eq!(execution.modality(), ResultModality::StateSet, "{symbol}");
                assert_eq!(
                    records(&execution),
                    [td_record(
                        "A1CLAIMS",
                        Some(observing),
                        ObservedInOutput::Run
                    )],
                    "{symbol}"
                );
                let [leaf] = execution.leaves() else {
                    panic!("{symbol}: one leaf: {execution:?}")
                };
                assert_eq!(leaf.halt, HaltClass::Stuck, "{symbol}");
                assert!(leaf.contradicted_total.is_none(), "{symbol}");
                assert_eq!(
                    path_facts(leaf),
                    usize::from(leaf_record),
                    "{symbol}: {leaf:?}"
                );
                assert!(!exclusions.contradiction_on_a_leaf(&execution), "{symbol}");
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    Some(Exclusion::ContradictedClaim),
                    "{symbol}"
                );
            }
            for (symbol, argument) in [("sib", 1), ("sob", 0), ("rr", 0), ("m", 1)] {
                let execution = run(&side, &module, call(symbol, argument));
                assert!(execution.facts().contradicted_claims.is_empty(), "{symbol}");
                assert_eq!(exclusions.run_exclusion(&execution), None, "{symbol}");
            }
        });
    }

    /// Decision D-6: a contradicted claim the load observed (`observedIn: load`; the load-time
    /// critical-pair check of `g`'s `anywhere` equations simplifies `ga`'s condition through `td(0)`)
    /// is on every run's list and on no leaf, so it excludes every test of the definition.
    #[test]
    #[ignore = "kink"]
    fn a_load_record_is_on_every_run_list_and_excludes_it() {
        on_a_big_stack(|| {
            let (side, module) = fixture("loadrec");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            for argument in [1, 5] {
                let execution = run(&side, &module, call("go", argument));
                assert_eq!(
                    records(&execution),
                    [td_record("LOADREC", None, ObservedInOutput::Load)],
                    "{argument}"
                );
                assert_eq!(execution.facts().load_records().count(), 1);
                let [leaf] = execution.leaves() else {
                    panic!("one leaf: {execution:?}")
                };
                assert_eq!(path_facts(leaf), 0);
                assert!(!exclusions.contradiction_on_a_leaf(&execution));
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    Some(Exclusion::ContradictedClaim)
                );
            }
        });
    }

    /// A state set with an undefined step naming the contradicted `total` (`tv(0)`, a `Trivial`
    /// leaf) stays the state set (fz26 KINK-PATHSET-FALLBACK) and keeps its own facts: the record
    /// is on its list, and the leaf's contradiction is decision 2's leaf rule, the per-test case
    /// of admission.
    #[test]
    #[ignore = "kink"]
    fn a_state_set_with_an_undefined_step_keeps_its_facts() {
        on_a_big_stack(|| {
            let (side, module) = fixture("a1claims");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let execution = run(&side, &module, call("tv", 0));
            assert_eq!(execution.modality(), ResultModality::StateSet);
            assert_eq!(
                records(&execution),
                [td_record("A1CLAIMS", Some("tv"), ObservedInOutput::Run)]
            );
            let [leaf] = execution.leaves() else {
                panic!("one leaf: {execution:?}")
            };
            assert_eq!(leaf.halt, HaltClass::Trivial);
            assert!(leaf.contradicted_total.is_some());
            assert!(exclusions.contradiction_on_a_leaf(&execution));
            assert_eq!(
                exclusions.run_exclusion(&execution),
                Some(Exclusion::ContradictedClaim)
            );
        });
    }

    /// Re-pin adoption A-1b (review A-1-review-1 finding 6), re-read for fz26
    /// KINK-PATHSET-FALLBACK: under a work budget of 13 states (`testdata/k/a1/replace.k`, `s(0)`),
    /// the state set merges the diamond's second arrival at `c`, completes (the `Trivial` leaf
    /// `val(10 /Int 0)` and the stuck `done`) and lists `ytd`'s record, so the result run is
    /// excluded (`contradicted-claim`) by its own list, with no union of two runs' facts. The path
    /// set of the same request explores the chain under `c` twice and stops at its `work-bound`
    /// leaf before it reaches `y`: its own list is empty, and alone it is no excluded run. Before
    /// the ticket the result run was that path set, with the state set's facts united into it.
    #[test]
    #[ignore = "kink"]
    fn a_work_bound_state_set_is_excluded_by_its_own_list() {
        on_a_big_stack(|| {
            let (side, module) = fixture("replace");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
            let initial = state(call("s", 0));
            let bounded = |modality| ResultRun {
                guards: false,
                bindings: false,
                modality,
                max_work: Some(13),
                max_polls: None,
            };
            let expected = [td_record("REPLACE", Some("ytd"), ObservedInOutput::Run)];
            let execute = |modality| {
                adapter
                    .execute_result(
                        &mut backend(&side, &module),
                        &initial,
                        budget(),
                        bounded(modality),
                    )
                    .unwrap()
            };
            let halts = |execution: &AdaptedExecution| {
                execution
                    .leaves()
                    .iter()
                    .map(|leaf| leaf.halt)
                    .collect::<Vec<_>>()
            };

            let state_set = execute(ResultModality::StateSet);
            assert_eq!(state_set.modality(), ResultModality::StateSet);
            assert_eq!(records(&state_set), expected);
            assert_eq!(
                halts(&state_set),
                [HaltClass::Trivial, HaltClass::Stuck],
                "{state_set:?}"
            );
            assert_eq!(
                exclusions.run_exclusion(&state_set),
                Some(Exclusion::ContradictedClaim)
            );

            let path_set = execute(ResultModality::PathSet);
            assert_eq!(path_set.modality(), ResultModality::PathSet);
            assert!(records(&path_set).is_empty(), "{path_set:?}");
            assert_eq!(
                halts(&path_set),
                [HaltClass::Trivial, HaltClass::WorkBound],
                "{path_set:?}"
            );
            assert_eq!(exclusions.run_exclusion(&path_set), None);
        });
    }

    /// ADOPTION.md section 2.1: a value the definition leaves open is on the run's list where no leaf
    /// carries its mark: the absorbed state-set arrival of the diamond `a(1)` (only `cd` lists two
    /// keys; the `d` leaf comes from the path through `b`) and the vanished candidate `vk` of `v(1)`;
    /// and the initial state's normalization of `e(nk2(1))`, whose `nk2` equation lists two keys, is
    /// on it too (`nk1` lists one, a determined listing: no mark). The list excludes exactly these
    /// runs (`implementation-chosen-value`). Re-pin kink27 R3-CENSUS-RUNLEVEL: k-rust's classes left
    /// decision 1's census, so the definition (whose sentences list keys) is no longer flagged and
    /// the list is each run's exclusion; before, the census excluded every run
    /// (`implementation-chosen-hook`, ahead of the list), `one key` included, and this test emptied
    /// the census by hand to read the list.
    ///
    /// Re-pin for k-rust's collection-member-order (`58cf0652cf`): an execution no longer marks a
    /// listing of two keys (`MAP.keys_list`, class `order`; a strict run, as kink's are, stops at
    /// the open point `collection-member-order` instead, taking no reading of it, so no leaf goes
    /// past such a listing). `marks.k` keeps its shapes but reads `Base2String(I, 16)`, class `letter-case`, which
    /// an execution still marks wherever it takes a value with a letter digit (k-rust's own mark
    /// tests moved to the same site): `cd`, `vk` and the seed's `hl` read the case of `"ff"` at 255,
    /// and `e(hl(9))` reads `"9"`, a determined value (no mark), where `e(nk1(1))` listed one key.
    ///
    /// Re-pin for k-rust's base2string-letter-case: Base2String's letter case is that decided
    /// open point, a recorded reading and no mark, so `marks.k` keeps its shapes but reads the tie
    /// `Float2Int(25.5)` at 255 (`FLOAT.float2int`, class `float-rounding`, which an execution
    /// marks; k-rust's own mark tests moved to the same class) and the determined `Float2Int(0.9)`
    /// at 9.
    #[test]
    #[ignore = "kink"]
    fn an_open_value_on_the_run_list_excludes_the_run() {
        on_a_big_stack(|| {
            let (side, module) = fixture("marks");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            let nested = |argument: i64| {
                support::app(
                    "Lble",
                    vec![support::app("Lblhl", vec![support::int(argument)])],
                )
            };
            for (name, program, marked, leaf) in [
                ("diamond", call("a", 255), true, "Lbld"),
                ("vanished", call("v", 255), true, "Lbldone"),
                ("letter digit", nested(255), true, "Lblval"),
                ("digit", nested(9), false, "Lblval"),
            ] {
                let execution = run(&side, &module, program);
                let listed = execution
                    .facts()
                    .implementation_chosen_values
                    .iter()
                    .map(|mark| (mark.hook.as_str(), mark.class.as_str()))
                    .collect::<Vec<_>>();
                let expected: &[(&str, &str)] = if marked {
                    &[("FLOAT.float2int", "float-rounding")]
                } else {
                    &[]
                };
                assert_eq!(listed, expected, "{name}");
                let [only] = execution.leaves() else {
                    panic!("{name}: one leaf: {execution:?}")
                };
                assert!(holds(only, leaf), "{name}");
                if matches!(name, "diamond" | "vanished") {
                    assert_eq!(path_facts(only), 0, "{name}: {only:?}");
                }
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    marked.then_some(Exclusion::ImplementationChosenValue),
                    "{name}"
                );
            }
        });
    }

    /// ADOPTION.md section 2.3: a refusal and an unsupported hook in a passed-over equation leave no
    /// diagnostic but are on the run's lists (compat 92). `run(2^40)`: the allowance refuses the
    /// padding on every host (twice a TiB exceeds any allowance), `fpad` is passed over and `fpos`
    /// gives `val(2)`: `allowance-refusal`. `runh(1)`: `categoryChar("a")` applies `STRING.category`, which k-rust does
    /// not evaluate (a run-list hook: kink judges it by the run's list, no census hook), `hcount`
    /// is passed over and `hpos` gives `val(2)`:
    /// `unsupported-hook`. Neither hook is in decision 1's census. `run(1)` meets neither.
    #[test]
    #[ignore = "kink"]
    fn list_only_refusals_and_unsupported_hooks_exclude_the_run() {
        on_a_big_stack(|| {
            let (side, module) = fixture("refusals");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            for (program, list, exclusion) in [
                (
                    call("run", 1 << 40),
                    "BYTES.padRight",
                    Exclusion::AllowanceRefusal,
                ),
                (
                    call("runh", 1),
                    "STRING.category",
                    Exclusion::UnsupportedHook,
                ),
            ] {
                let execution = run(&side, &module, program);
                let facts = execution.facts();
                let listed = facts
                    .allowance_refusals
                    .iter()
                    .chain(&facts.unsupported_hooks)
                    .map(|entry| (entry.hook.as_str(), entry.observed_in))
                    .collect::<Vec<_>>();
                assert_eq!(listed, [(list, ObservedInOutput::Run)], "{list}");
                let [leaf] = execution.leaves() else {
                    panic!("{list}: one leaf: {execution:?}")
                };
                assert!(leaf.diagnostics.is_empty(), "{list}: {leaf:?}");
                assert!(holds_value(leaf, "2"), "{list}");
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    Some(exclusion),
                    "{list}"
                );
            }
            // A clean run lists nothing; its backend records the short-circuit readings (an empty
            // list, not no list), and the call starts from a ground state.
            let control = run(&side, &module, call("run", 1));
            assert_eq!(
                control.facts(),
                &RunFacts {
                    short_circuit_readings: Some(Vec::new()),
                    ground: true,
                    ..RunFacts::default()
                }
            );
            assert_eq!(exclusions.run_exclusion(&control), None);
        });
    }

    /// definition-exclusion v11: the `String2Bytes`/`Bytes2String` pair is off decision 1's
    /// census. KCore's registry decides the map between a byte and a character (row
    /// `bytes-string-char-map`, default `latin1`) and k-rust evaluates exactly that map, so a run
    /// that evaluates the pair reads a determined value, and the pair is judged by the run's own
    /// lists, as every hook with a run-level record is. `a1/latin1.k` applies it in two rules and
    /// is not excluded as a whole. `enc(232)` takes "é" to the byte 0xe9 (`done(233)`) and
    /// `dec(232)` the byte 0xe9 to "é" (`done(233)`): each lists nothing, records no reading on its
    /// leaf (k-rust evaluates the map as a fixed function, not as a reading it takes at a point),
    /// and is evidence. `enc(255)` reads `String2Bytes("Ā")`, a code point above 255, to which the
    /// map gives no byte sequence: k-rust leaves the application unevaluated, the end still holds
    /// it, and the run lists it on `unsupportedHooks` ("the definition does not determine its
    /// value"), so the run is `unsupported-hook` and no comparison reads it: no kill can rest on a
    /// value of it (`kink-campaign`'s `a_kill_through_the_latin1_map_stands` checks the campaign).
    /// From k-rust rel19 until KCore's rel51 the run stopped sooner: `chrChar(256)` took krust's
    /// own pick `code-points` at the rest row `string-code-point-above-255`, recorded by name, so
    /// the leaf was an open-point leaf (`Indeterminate`). Re-pin for rel51 (`bea277367d`), after
    /// which this test failed: rel51 drops that row, kk:t713's text settling that a String is a
    /// sequence of code points (`chrChar(256)` = "Ā", the value the pick gave). So `chrChar(256)`
    /// records nothing and the run reaches `String2Bytes("Ā")` again: a `Stuck` end that holds the
    /// unevaluated application, no reading, excluded as `unsupported-hook` as before rel19.
    /// A test's initial state that applies the pair is no longer flagged
    /// (`state_references_implementation_chosen`): its normalization is part of the run and
    /// evaluates the same map, and above 255 lists the application on `unsupportedHooks`, which
    /// excludes that run as in a right-hand side.
    ///
    /// Re-pin for k-rust's decided hook readings (`cb493117ab`): the map is no longer a fixed
    /// function but the decided open point `bytes-string-char-map`, read at every `Bytes2String`
    /// and at every `String2Bytes` of a string whose code points are each at most 255. So
    /// `enc(232)`, `dec(232)` and the seed `done(lengthBytes(String2Bytes("é")))` take `latin1`
    /// in kink's default mode and record it on their leaf (`kk:t461-bytes-string-char-map#latin1`);
    /// they still list nothing and are not excluded, their ends holding under that decided
    /// reading (kink `trust.md`, "What every verdict holds under"). `enc(255)` and the seed of
    /// "Ā" read no reading, as before: no reading names a byte sequence above 255.
    ///
    /// Re-pin for KCore's T461ROWS (k-rust krust-t461-rows): the map is settled by
    /// `kk:t461-bytes-string-char-map`'s text, latin1, and the registry row
    /// `bytes-string-char-map` is dropped. A settled point leaves no reading for a run to take, so
    /// `enc(232)`, `dec(232)` and the seed of "é" record no reading on their leaf; their values
    /// are the same (`done(233)`, `done(233)`, `done(1)`), they list nothing and are not excluded,
    /// their ends holding under the text. `enc(255)` and the seed of "Ā" are unchanged.
    #[test]
    #[ignore = "kink"]
    fn the_decided_bytes_string_map_is_judged_per_run() {
        const STRING2BYTES: &str =
            "LblString2Bytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'String";
        on_a_big_stack(|| {
            let (side, module) = fixture("latin1");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert_eq!(exclusions.definition_exclusion(), None);
            assert_eq!(exclusions.static_exclusion(), None);
            for program in [call("enc", 232), call("dec", 232)] {
                let execution = run(&side, &module, program.clone());
                eprintln!("LATIN1 {program:?}: {execution:?}");
                assert_eq!(
                    execution.facts(),
                    &RunFacts {
                        short_circuit_readings: Some(Vec::new()),
                        ground: true,
                        ..RunFacts::default()
                    },
                    "{program:?}"
                );
                let [leaf] = execution.leaves() else {
                    panic!("{program:?}: one leaf: {execution:?}")
                };
                assert!(holds_value(leaf, "233"), "{program:?}: {leaf:?}");
                assert!(!holds(leaf, STRING2BYTES), "{program:?}");
                // Re-pin INTEG9 (T400-END (C)): the stuck end is a rule-written selected
                // constructor, so it records the end-count pair and nothing else. Before: nothing.
                assert_eq!(leaf.readings, END_COUNT, "{program:?}: {leaf:?}");
                assert_eq!(exclusions.run_exclusion(&execution), None, "{program:?}");
            }
            let wide = run(&side, &module, call("enc", 255));
            let facts = wide.facts();
            assert_eq!(
                facts
                    .unsupported_hooks
                    .iter()
                    .map(|entry| (entry.hook.as_str(), entry.observed_in))
                    .collect::<Vec<_>>(),
                [("BYTES.string2bytes", ObservedInOutput::Run)],
                "{facts:?}"
            );
            assert!(facts.implementation_chosen_values.is_empty(), "{facts:?}");
            let [leaf] = wide.leaves() else {
                panic!("enc(255): one leaf: {wide:?}")
            };
            // kk:t713's text settles `chrChar(256)` = "Ā" (rel51 drops the row where krust's pick
            // `code-points` was recorded), so nothing is recorded, and `String2Bytes("Ā")` has no
            // value: the end holds the unevaluated application.
            assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
            assert!(holds(leaf, STRING2BYTES), "enc(255): {leaf:?}");
            // Re-pin INTEG9 (T400-END (C)): the stuck end is a rule-written selected
            // constructor, so it records the end-count pair and nothing else.
            assert_eq!(leaf.readings, END_COUNT, "enc(255): {leaf:?}");
            assert_eq!(
                exclusions.run_exclusion(&wide),
                Some(Exclusion::UnsupportedHook)
            );
            let program = |text: &str| {
                k_rust::kore::parser::parse_pattern(&format!(
                    r#"Lbldone{{}}(LbllengthBytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Int'Unds'Bytes{{}}({STRING2BYTES}{{}}(\dv{{SortString{{}}}}("{text}"))))"#
                ))
                .unwrap()
            };
            let applied = state(program("é"));
            let flagged = backend(&side, &module)
                .with_solver(None, |definition, _| {
                    Ok::<_, k_rust::backend::BackendError>(state_references_implementation_chosen(
                        definition, &applied,
                    ))
                })
                .unwrap();
            assert!(!flagged, "an initial state applying String2Bytes");
            // The state's own normalization is part of the run: "é" is the one byte 0xe9, so
            // `done(1)` with nothing listed, and "Ā" takes no value, so the run lists the
            // application and is excluded, as in a right-hand side.
            let seeded = run(&side, &module, program("é"));
            let [leaf] = seeded.leaves() else {
                panic!("done(lengthBytes(String2Bytes(\"é\"))): {seeded:?}")
            };
            assert!(holds_value(leaf, "1"), "{leaf:?}");
            assert!(leaf.readings.is_empty(), "{leaf:?}");
            assert!(seeded.facts().unsupported_hooks.is_empty(), "{seeded:?}");
            assert_eq!(exclusions.run_exclusion(&seeded), None);
            let seeded = run(&side, &module, program("Ā"));
            assert_eq!(
                seeded
                    .facts()
                    .unsupported_hooks
                    .iter()
                    .map(|entry| entry.hook.as_str())
                    .collect::<Vec<_>>(),
                ["BYTES.string2bytes"],
                "{seeded:?}"
            );
            assert_eq!(
                exclusions.run_exclusion(&seeded),
                Some(Exclusion::UnsupportedHook)
            );
        });
    }

    /// kink27 R3-CENSUS-RUNLEVEL: k-rust's classes are judged per run. k-rust takes a class value
    /// only where its evaluator classifies it and notes it on the run's `implementationChosenValues`
    /// list in an execution, wherever the run reads it (compat "Implementation-chosen hook values",
    /// pinned by `tests/all/exclusion.rs` `the_passages_the_census_leaves_to_the_run_list_are_pinned`),
    /// so the census reads none of them and `classes.k`, one rule per class, is not excluded as a
    /// whole. Each probe lists its class and is `implementation-chosen-value`: a rule's right-hand
    /// side (`keys`, `vals`, `s2l`, `choiceMap`, `choiceSet`, `mixed`, `mdiv`, `nan`, `mz`, `mx`,
    /// `b2s`), a literal the constant fold leaves unfolded (`lit`), a condition (`cond`), an
    /// equation (`eqn`), an equation's condition (`req`) and the initial state's normalization
    /// (`done(hex(255))`). Each control reads a determined value (one binding, one format, no NaN,
    /// no pair of signed zeros, no letter digit) and lists nothing; `req(9)` selects `isff`'s
    /// `owise` equation after a condition that read `"9"`. `rd(3)` applies `#read`, which a request
    /// without a console leaves unevaluated (`unsupported-hook`). A test's initial state that applies
    /// a class withheld outside an execution is not flagged as such
    /// (`state_references_implementation_chosen`): the seed's normalization runs inside the run.
    /// Fix round 1 (review should-fix 3 and 4), the positive controls of that check: a state
    /// applying `#read` (a census hook, which without a console takes no value and notes no mark;
    /// its count is no class since GAP A1) or `Float2String` (a run-list hook) is flagged, and the run from `done(#read(0, 3))`
    /// lists `IO.read` on `unsupportedHooks` and no class value. Since k-rust's Float conversions
    /// `Float2String` with no format is k-rust's class `float-spelling`, which the state's
    /// normalization marks (the run from `done(Float2String(Int2Float(1, 53, 11)))` lists
    /// `float-spelling`, nothing on `unsupportedHooks`, and is `implementation-chosen-value`), so a
    /// state written with it is no longer flagged (as `Base2String`'s);
    /// the run-list control is `Float2String` with a format (`STRING.floatFormat`, no evaluator).
    /// GAP K1: `nan`, `mz` and `mx` reach their zero as `1.0 -Float 1.0` from N = 1 (+0.0 by
    /// `fp.sub`; their controls are N = 2), where they converted `Int2Float(0, 53, 11)`, whose sign
    /// no text fixes, so k-rust marked that conversion too (`float-rounding`) and each probe listed
    /// two marks; each now lists its own class alone. K1's Float classes have probes: `i2f`
    /// converts 2^24 + 1 (no binary32 element holds it) and 0 (both zeros hold it) to binary32,
    /// `float-rounding`, against the control 2^24, which binary32 holds; `rt` takes the square root
    /// of 2 (not exact, `float-rounding`) and of -4 (no described value, `outside-domain`), against
    /// the exact root of 4. Its other classes have no probe here, since their hooks were on the
    /// census until rtb2 RTB2-1, which would have excluded `classes.k` as a whole; the crypto
    /// hooks' are probed by `every_crypto_open_value_is_judged_per_run` (`crypto.k`).
    /// GAP A2 (`docs/amendments.md` AM-4, AM-5): `Int2Float` is IEEE 754's conversion under
    /// roundTiesToEven, 2^24 + 1 a tie to the even 2^24 and 0 the positive zero, and the square
    /// root of 2 is correctly rounded, so `i2f(16777217)`, `i2f(0)` and `rt(2)` read determined
    /// values and list nothing, as their controls do; `rt(-4)` keeps its `outside-domain` mark.
    /// collection-member-order (k-rust `58cf0652cf`, `kk:t451-collection-member-order`): `order`
    /// and `item` are no longer classes an execution marks. The member `choice` gives of two or
    /// more items, and the order `keys_list`, `values` and `Set2List` list them in, are that open
    /// point, decided `value-order` (compatibility.md, its registry bullet: before the step at the
    /// partial `choice`, `keys_list` and `values`, and when it simplifies the step's result at the
    /// `total` `Set2List`). So `keys`, `vals`, `s2l`, `choiceMap` and `choiceSet` at 1 list no
    /// mark and are not excluded by the list; before, each listed its class and was
    /// `implementation-chosen-value`. In kink's default mode (KDEFRUN) each takes `value-order`
    /// and records it on every leaf, none of which is an open-point leaf, so its ends hold under
    /// that decided reading (kink `trust.md`, "What every verdict holds under"); a strict run, as
    /// kink's were (v10), ends in one open-point leaf naming `collection-member-order`, which no
    /// verdict reads as an end (one-sided v8), and lists no mark either. Their one-item controls
    /// are unchanged.
    /// T451RESID (k-rust `fcc789c0c0`, ruling a8): the text gives each of these applications one
    /// value, a member or a listing, and names none; which one differs between the models of
    /// every reading of the point, `value-order` included. So no value krust could compute holds
    /// in every model, and every evaluation leaves the application unevaluated, its own value in
    /// each. Neither mode takes a reading or stops: each of the five runs ends in one stuck leaf,
    /// not open, recording nothing, whose `done(...)` holds the application, the same in both
    /// modes, with no mark and no list exclusion. That end is no value (TV-01: the hooked
    /// function is neither a constructor nor a data head), so the run decides nothing, as the
    /// strict stop did; exclusion.rs's `a_listing_of_two_keys_ends_unevaluated_and_is_no_value`
    /// pins the end check.
    /// floatrows (2026-11-28; k-rust `d5ed006fc3`, merged by `7d80343976`): the zero difference of
    /// `-Float` (two equal finite operands of one format, binary64's `0.0 -Float 0.0` excepted,
    /// which `domains.md`:1553 states) is class `signed-zero`, the registry row
    /// `float-zero-result-sign` of `kk:t143-float-special-operands`, `rest`: the difference has
    /// the value 0, which both zeros have, and no sentence gives it a sign; and `/Float` at a zero
    /// divisor is class `outside-domain` (row `float-zero-divisor`). So K1's zero `1.0 -Float 1.0`
    /// is no longer read through no open value: `nan(1)`, `mz(1)` and `mx(1)` list `FLOAT.sub`
    /// `signed-zero` (once per run) before their own class, and `nan(1)` also the zero divisor its
    /// quotient divides by (`FLOAT.div` `outside-domain`), before `signFloat` of the NaN it
    /// computes. Each is excluded by its list as before, so no verdict moves; their controls at
    /// N = 2 subtract 2.0 from 4.0, divide by 2.0 and read no zero, and list nothing. `mz` and `mx`
    /// negate the zero difference, `+0.0` by k-rust's marked pick: binary64's `--Float 0.0`,
    /// whose value `-0.0` :1554 states, is no point `float-neg-zero`, so they record no reading
    /// (where the pick were `-0.0` the negation would be that point).
    /// Decided t143 rows (k-rust `f403d88f2c`, `ba3909cd60`): `float-zero-result-sign` and
    /// `float-zero-divisor` are decided registry readings read in every scope, so `1.0 -Float 1.0`
    /// and `nan(1)`'s zero divisor are recorded readings, not marks: `nan(1)`, `mz(1)` and `mx(1)`
    /// list only their own class (`FLOAT.sign` `nan-sign`, `FLOAT.min` and `FLOAT.max`
    /// `signed-zero`), still excluded by the list, so no verdict moves.
    /// Re-pin for k-rust's base2string-letter-case: the letter case of `Base2String` is no class
    /// but that decided open point, read where the result holds a digit from 10 up. So `b2s`,
    /// `lit`, `cond`, `eqn` and `req` at 255 (0 for `lit`) and the seed `done(hex(255))` list no
    /// mark and are not excluded by the list; before, each listed `letter-case` and was
    /// `implementation-chosen-value`. In kink's default mode each takes `lowercase` and records it
    /// on every leaf, and their controls at 9 record nothing; the routes are the same.
    /// FLOATBATCH (k-rust krust-floatbatch-2 `7a41bc7b13`): `+Float` and `/Float` over a binary32
    /// and a binary64 operand are no class any more but the decided point
    /// `float-arith-mixed-formats` (`kk:t145-float-arith-two-formats`, `some-value`: one value, of
    /// a format no text names). So `mixed(1)` and `mdiv(1)` list no mark and are not excluded by
    /// the list; before, each listed `float-destination` and was `implementation-chosen-value`.
    /// In default mode each takes `some-value`, records it on every leaf, none of which is an
    /// open-point leaf, and leaves the application unevaluated in its end; a strict run ends in one
    /// open-point leaf naming `float-arith-mixed-formats`.
    /// T523MINMAX-3 (`kk:t814-float-max-min-zero`, settled): `minFloat` and `maxFloat` of a
    /// format's two zeros are a zero whose sign the text does not state, one datum of the two and
    /// no open point (t814 (4)), so the class `signed-zero` is gone: `mz(1)` and `mx(1)`, whose
    /// operands are `+0.0` and `-0.0`, list no mark and are not excluded by the list; before,
    /// each listed `signed-zero` and was `implementation-chosen-value`. The application stays
    /// unevaluated in their end, defined, reading nothing, in every mode.
    /// BUILTINWV item 0 (k-rust `8d8aa795f6`) and T841 (`f9c85d2029`): `rootFloat` of `-4.0` is
    /// a silence of the text with no reading (t819 (4)). krust withholds it, records nothing, and
    /// holds the application as a final (`at_a_silence`). So `rt(-4)` lists no mark and is not
    /// excluded by the list. Before, it listed `FLOAT.root` `outside-domain` and was
    /// `implementation-chosen-value`. The list's exclusion is still exercised here, by
    /// `Float2String`'s `float-spelling` below.
    #[test]
    #[ignore = "kink"]
    fn every_k_rust_class_is_judged_per_run() {
        on_a_big_stack(|| {
            let (side, module) = fixture("classes");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert!(
                exclusions.implementation_chosen.is_empty(),
                "{:?}",
                exclusions.implementation_chosen
            );
            assert_eq!(exclusions.definition_exclusion(), None);
            // floatrows marked `1.0 -Float 1.0`, the zero `nan`, `mz` and `mx` build at N = 1
            // (`signed-zero`), and `nan`'s quotient at that zero divisor (`outside-domain`). The
            // decided t143 rows made both registry readings, recorded and no mark, so each probe
            // lists its own class alone again.
            let probes: [(_, _, &[(&str, &str)]); 26] = [
                // FLOATBATCH: two formats are the decided point float-arith-mixed-formats, a
                // recorded reading, no mark (checked below).
                ("mixed", 1, &[]),
                ("mdiv", 1, &[]),
                // rel22: `signFloat` of the NaN is the decided point nan-literal-identity, a
                // recorded reading, no mark (`nan-sign` is gone).
                ("nan", 1, &[]),
                // T523MINMAX-3: the two zeros, no mark (kk:t814-float-max-min-zero (4)).
                ("mz", 1, &[]),
                ("mx", 1, &[]),
                ("b2s", 255, &[]),
                ("lit", 0, &[]),
                ("cond", 255, &[]),
                ("eqn", 255, &[]),
                ("req", 255, &[]),
                // BUILTINWV item 0 and T841: the root off its domain is a silence, withheld.
                ("rt", -4, &[]),
                ("keysOne", 1, &[]),
                ("choiceOne", 1, &[]),
                ("same", 1, &[]),
                ("nan", 2, &[]),
                ("mz", 2, &[]),
                ("mx", 2, &[]),
                ("b2s", 9, &[]),
                ("cond", 9, &[]),
                ("eqn", 9, &[]),
                ("req", 9, &[]),
                ("i2f", 16_777_216, &[]),
                ("i2f", 16_777_217, &[]),
                ("i2f", 0, &[]),
                ("rt", 4, &[]),
                ("rt", 2, &[]),
            ];
            let mut failures = Vec::new();
            let mut judge = |name: String, execution: &AdaptedExecution, marks: &[(&str, &str)]| {
                let listed = execution
                    .facts()
                    .implementation_chosen_values
                    .iter()
                    .map(|mark| (mark.hook.clone(), mark.class.clone()))
                    .collect::<Vec<_>>();
                let expected = marks
                    .iter()
                    .map(|(hook, class)| ((*hook).to_owned(), (*class).to_owned()))
                    .collect::<Vec<_>>();
                let exclusion = exclusions.run_exclusion(execution);
                eprintln!("{name}: {listed:?} {exclusion:?}");
                if listed != expected
                    || exclusion
                        != (!marks.is_empty()).then_some(Exclusion::ImplementationChosenValue)
                {
                    failures.push(format!("{name}: {listed:?} {exclusion:?}"));
                }
            };
            for (symbol, argument, mark) in probes {
                let execution = run(&side, &module, call(symbol, argument));
                judge(format!("{symbol}({argument})"), &execution, mark);
            }
            // T451RESID: no mark and no list exclusion in either mode, and neither mode takes a
            // reading of collection-member-order or stops at it: each run ends in one stuck
            // leaf, not open, recording nothing, whose state holds the hook's application
            // unevaluated (`bridge::open_applications`), the same state in both modes.
            let mut stop_failures = Vec::new();
            let read = |execution: &AdaptedExecution, function: &str| {
                let functions = std::collections::BTreeSet::from([function.to_owned()]);
                execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        (
                            kink_native::bridge::open_point_leaf(leaf),
                            leaf.readings.clone(),
                            leaf.halt,
                            !kink_native::bridge::open_applications(leaf, &functions).is_empty(),
                            leaf.branch.state.clone(),
                        )
                    })
                    .collect::<Vec<_>>()
            };
            for (symbol, function) in [
                (
                    "keys",
                    "Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map",
                ),
                ("vals", "Lblvalues'LParUndsRParUnds'MAP'Unds'List'Unds'Map"),
                (
                    "s2l",
                    "LblSet2List'LParUndsRParUnds'COLLECTIONS'Unds'List'Unds'Set",
                ),
                ("choiceMap", "LblMap'Coln'choice"),
                ("choiceSet", "LblSet'Coln'choice"),
            ] {
                let execution = run(&side, &module, call(symbol, 1));
                judge(format!("{symbol}(1)"), &execution, &[]);
                // Re-pin INTEG9 (T400-END (C)): the stuck end `done(..)` is a rule-written
                // selected constructor, so the default-mode leaf records the end-count pair
                // (`END_COUNT`) and the strict run stops at that end, one open-point leaf at the
                // same state, recording nothing. Neither reads collection-member-order. Before:
                // both modes one stuck leaf recording nothing.
                let default = read(&execution, function);
                eprintln!("{symbol}(1) default: {default:?}");
                if default.len() != 1
                    || default
                        .iter()
                        .any(|(open, readings, halt, unevaluated, _)| {
                            *open
                                || *readings != END_COUNT
                                || *halt != HaltClass::Stuck
                                || !unevaluated
                        })
                {
                    stop_failures.push(format!("{symbol}(1) default: {default:?} {execution:?}"));
                }
                let execution = strict_run(&side, &module, call(symbol, 1));
                judge(format!("{symbol}(1) strict"), &execution, &[]);
                let stops = read(&execution, function);
                eprintln!("{symbol}(1): {stops:?}");
                let expected = default
                    .iter()
                    .map(|(_, _, _, unevaluated, state)| {
                        (
                            true,
                            Vec::new(),
                            HaltClass::Indeterminate,
                            *unevaluated,
                            state.clone(),
                        )
                    })
                    .collect::<Vec<_>>();
                if stops != expected {
                    stop_failures.push(format!("{symbol}(1): {stops:?} {execution:?}"));
                }
            }
            // FLOATBATCH: `+Float` and `/Float` over a binary32 and a binary64 operand list no mark
            // and are not excluded by the list; in default mode every leaf records
            // `some-value`, none is an open-point leaf, and its end holds the application
            // unevaluated; a strict run ends in one open-point leaf naming the point.
            for symbol in ["mixed", "mdiv"] {
                let execution = run(&side, &module, call(symbol, 1));
                let read = execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        (
                            kink_native::bridge::open_point_leaf(leaf),
                            leaf.readings.clone(),
                            format!("{:?}", leaf.halt),
                        )
                    })
                    .collect::<Vec<_>>();
                eprintln!("{symbol}(1) default: {read:?}");
                if read.is_empty()
                    || read.iter().any(|(open, readings, _)| {
                        *open
                            || !readings
                                .iter()
                                .any(|id| id == "kk:t145-float-arith-two-formats#some-value")
                    })
                {
                    stop_failures.push(format!("{symbol}(1) default: {read:?} {execution:?}"));
                }
                let execution = strict_run(&side, &module, call(symbol, 1));
                judge(format!("{symbol}(1) strict"), &execution, &[]);
                let stops = execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        (
                            kink_native::bridge::open_point_leaf(leaf),
                            match &leaf.cause {
                                Some(k_rust::backend::SearchFailureOutput::OpenPoint {
                                    parameter,
                                    parameters,
                                    ..
                                }) => Some(k_rust::backend::OpenPointNames::read(
                                    parameter.as_ref(),
                                    parameters.as_ref(),
                                )),
                                _ => None,
                            },
                        )
                    })
                    .collect::<Vec<_>>();
                eprintln!("{symbol}(1): {stops:?}");
                if stops != [(true, Some(vec!["float-arith-mixed-formats"]))] {
                    stop_failures.push(format!("{symbol}(1): {stops:?} {execution:?}"));
                }
            }
            // The initial state's normalization: the seed evaluates `hex(255)` inside the run.
            let seeded = k_rust::kore::parser::parse_pattern(
                r#"Lbldone{}(inj{SortString{}, SortKItem{}}(Lblhex{}(\dv{SortInt{}}("255"))))"#,
            )
            .unwrap();
            let execution = run(&side, &module, seeded.clone());
            judge("done(hex(255))".to_owned(), &execution, &[]);
            // base2string-letter-case: each run that writes a letter digit, the seed's included,
            // records the decided `lowercase` on its leaves, and one that writes digits only
            // records nothing.
            let letter_case = |execution: &AdaptedExecution| {
                execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        leaf.readings
                            .iter()
                            .filter(|id| id.contains("base2string-letter-case"))
                            .cloned()
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            };
            let mut runs = Vec::from(
                [
                    ("b2s", 255, true),
                    ("lit", 0, true),
                    ("cond", 255, true),
                    ("eqn", 255, true),
                    ("req", 255, true),
                    ("b2s", 9, false),
                    ("cond", 9, false),
                    ("eqn", 9, false),
                    ("req", 9, false),
                ]
                .map(|(symbol, argument, reads)| {
                    (
                        format!("{symbol}({argument})"),
                        run(&side, &module, call(symbol, argument)),
                        reads,
                    )
                }),
            );
            runs.push((
                "done(hex(255))".to_owned(),
                run(&side, &module, seeded),
                true,
            ));
            for (name, execution, reads) in &runs {
                let read = letter_case(execution);
                eprintln!("{name}: {read:?}");
                if read.is_empty()
                    || read.iter().any(|ids| {
                        if *reads {
                            ids != &[
                                "kk:t466-string-int-conversions-off-syntax/base2string-letter-case#lowercase",
                            ]
                        } else {
                            !ids.is_empty()
                        }
                    })
                {
                    failures.push(format!("{name}: {read:?} {execution:?}"));
                }
            }
            // `#read` without a console: unsupported, not a class value.
            let execution = run(&side, &module, call("rd", 3));
            let facts = execution.facts();
            let unsupported = facts
                .unsupported_hooks
                .iter()
                .map(|entry| entry.hook.as_str())
                .collect::<Vec<_>>();
            eprintln!(
                "rd(3): {facts:?} {:?}",
                exclusions.run_exclusion(&execution)
            );
            if !facts.implementation_chosen_values.is_empty()
                || unsupported != ["IO.read"]
                || exclusions.run_exclusion(&execution) != Some(Exclusion::UnsupportedHook)
            {
                failures.push(format!(
                    "rd(3): {facts:?} {:?}",
                    exclusions.run_exclusion(&execution)
                ));
            }
            // A state written with `Base2String` (on `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` until
            // PENDROWS, on no open list since: its letter case is a decided reading the run
            // records, and off its radix domain it has no value) or `Float2String`
            // (k-rust's class, which the state's normalization marks) is no initial-state
            // exclusion; one written with `#read` or `Float2String` with a format is (the check's
            // positive controls).
            let written = |name: &str, arguments: &str| {
                k_rust::kore::parser::parse_pattern(&format!(
                    r#"Lbldone{{}}(inj{{{SORT}, SortKItem{{}}}}({name}{{}}({arguments})))"#,
                    SORT = if name.contains("read") {
                        "SortIOString{}"
                    } else {
                        "SortString{}"
                    },
                ))
                .unwrap()
            };
            let (flags, read, spelled) = backend(&side, &module)
                .with_solver(None, |definition, _| {
                    let symbol_of = |hook: &str| {
                        definition
                            .symbols()
                            .values()
                            .find(|symbol| symbol.attributes.hook.as_deref() == Some(hook))
                            .unwrap_or_else(|| panic!("{hook} is declared"))
                            .name
                            .to_string()
                    };
                    let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
                    let float = format!(
                        "{}{{}}({}, {}, {})",
                        symbol_of("FLOAT.int2float"),
                        int("1"),
                        int("53"),
                        int("11")
                    );
                    let read = written(
                        &symbol_of("IO.read"),
                        &format!("{}, {}", int("0"), int("3")),
                    );
                    let spelled = written(&symbol_of("STRING.float2string"), &float);
                    let flags = [
                        (
                            "Base2String(255, 16)",
                            written(
                                &symbol_of("STRING.base2string"),
                                &format!("{}, {}", int("255"), int("16")),
                            ),
                            false,
                        ),
                        ("#read(0, 3)", read.clone(), true),
                        ("Float2String(Int2Float(1, 53, 11))", spelled.clone(), false),
                        (
                            r#"Float2String(Int2Float(1, 53, 11), "%g")"#,
                            written(
                                &symbol_of("STRING.floatFormat"),
                                &format!(r#"{float}, \dv{{SortString{{}}}}("%g")"#),
                            ),
                            true,
                        ),
                    ]
                    .map(|(name, written, expected)| {
                        (
                            name,
                            state_references_implementation_chosen(definition, &state(written)),
                            expected,
                        )
                    });
                    Ok::<_, k_rust::backend::BackendError>((flags, read, spelled))
                })
                .unwrap();
            for (name, flagged, expected) in flags {
                eprintln!("done({name}) flags the initial state: {flagged}");
                if flagged != expected {
                    failures.push(format!("done({name}) flags the initial state: {flagged}"));
                }
            }
            let execution = run(&side, &module, read);
            let facts = execution.facts();
            let unsupported = facts
                .unsupported_hooks
                .iter()
                .map(|entry| entry.hook.as_str())
                .collect::<Vec<_>>();
            eprintln!(
                "done(#read(0, 3)): {facts:?} {:?}",
                exclusions.run_exclusion(&execution)
            );
            if !facts.implementation_chosen_values.is_empty()
                || unsupported != ["IO.read"]
                || exclusions.run_exclusion(&execution) != Some(Exclusion::UnsupportedHook)
            {
                failures.push(format!(
                    "done(#read(0, 3)): {facts:?} {:?}",
                    exclusions.run_exclusion(&execution)
                ));
            }
            // The state written with `Float2String` is no initial-state exclusion because its
            // normalization, part of the run, takes krust's spelling and marks it: the run lists
            // `float-spelling` and nothing on `unsupportedHooks`, and is excluded by its list.
            let execution = run(&side, &module, spelled);
            let facts = execution.facts();
            let marks = facts
                .implementation_chosen_values
                .iter()
                .map(|mark| (mark.hook.as_str(), mark.class.as_str()))
                .collect::<Vec<_>>();
            let exclusion = exclusions.run_exclusion(&execution);
            eprintln!("done(Float2String(Int2Float(1, 53, 11))): {facts:?} {exclusion:?}");
            if marks != [("STRING.float2string", "float-spelling")]
                || !facts.unsupported_hooks.is_empty()
                || exclusion != Some(Exclusion::ImplementationChosenValue)
            {
                failures.push(format!(
                    "done(Float2String(Int2Float(1, 53, 11))): {facts:?} {exclusion:?}"
                ));
            }
            failures.extend(stop_failures);
            assert!(failures.is_empty(), "{failures:#?}");
        });
    }

    /// rtb2 RTB2-1: the crypto hooks k-rust evaluates (`K_RUST_CRYPTO_CONTRACT_HOOKS`) left the
    /// census and the initial-state check because every value k-rust's crypto contract leaves
    /// open is on the run's list. `crypto.k` applies each of the twenty in one rule; the census
    /// reads none of them, so the definition is not excluded as a whole (before RTB2-1 it was,
    /// `implementation-chosen-hook`). Each open value a run reads is listed with its hook, class
    /// `outside-domain`, and excludes that run (`implementation-chosen-value`): the ECDSA failure
    /// values (`pub(1)`, a one-byte secret; `rec(29)` and `srec(29)`, a `v` off 27 and 28) and the
    /// BN128 `\bottom` of a non-point (`add(3)`, `mul(3)`, `ate(3)`) or of pairing lists of
    /// different lengths (`ateLen(1)`). Each determined neighbour lists nothing and is judged:
    /// every digest, a valid secret's key (`pub(32)`), a recovered signer (`rec(27)`, `srec(27)`),
    /// the sum, product and pairing on points (`add(2)`, `mul(2)`, `ate(2)`, `ateLen(0)`) and
    /// `isValidPoint` of a point and of a non-point. At a symbol declared `total` the sum of a
    /// non-point (`addTotal(3)`) has a value no text gives: k-rust takes no `\bottom` and picks no
    /// value, so the run lists nothing, and its end holds the application unevaluated, which is no
    /// data to compare. A state that applies `Sha256raw` itself is no initial-state exclusion.
    #[test]
    #[ignore = "kink"]
    fn every_crypto_open_value_is_judged_per_run() {
        on_a_big_stack(|| {
            let (side, module) = fixture("crypto");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert!(
                exclusions.implementation_chosen.is_empty(),
                "{:?}",
                exclusions.implementation_chosen
            );
            assert_eq!(exclusions.definition_exclusion(), None);
            const HOOKED: [&str; 21] = [
                "LblSha256raw",
                "LblKeccak256raw",
                "LblSha512x256raw",
                "LblRipEmd160raw",
                "LblECDSARecover",
                "LblSecp256k1Recover",
                "LblSha256",
                "LblHashSha256",
                "LblKeccak256",
                "LblHashKeccak256",
                "LblSha3x256",
                "LblHashSha3x256",
                "LblRipEmd160",
                "LblHashRipEmd160",
                "LblECDSAPubKey",
                "LblBN128Add",
                "LblBN128Mul",
                "LblBN128AtePairing",
                "LblisValidG1",
                "LblisValidG2",
                "LblBN128AddTotal",
            ];
            let outside = |hook| Some((hook, "outside-domain"));
            let probes = [
                ("pub", 1, outside("KRYPTO.ecdsaPubKey")),
                ("rec", 29, outside("KRYPTO.ecdsaRecover")),
                ("srec", 29, outside("SECP256K1.ecdsaRecover")),
                ("add", 3, outside("KRYPTO.bn128add")),
                ("mul", 3, outside("KRYPTO.bn128mul")),
                ("ate", 3, outside("KRYPTO.bn128ate")),
                ("ateLen", 1, outside("KRYPTO.bn128ate")),
                ("sha", 97, None),
                ("shaHex", 97, None),
                ("hashSha", 97, None),
                ("kec", 97, None),
                ("kecRaw", 97, None),
                ("hashKec", 97, None),
                ("sha3", 97, None),
                ("hashSha3", 97, None),
                ("sha512", 97, None),
                ("rip", 97, None),
                ("ripRaw", 97, None),
                ("hashRip", 97, None),
                ("pub", 32, None),
                ("rec", 27, None),
                ("srec", 27, None),
                ("add", 2, None),
                ("mul", 2, None),
                ("ate", 2, None),
                ("ateLen", 0, None),
                ("valid", 2, None),
                ("valid", 3, None),
                ("valid2", 0, None),
                ("valid2", 1, None),
                ("addTotal", 2, None),
            ];
            let mut failures = Vec::new();
            for (symbol, argument, mark) in probes {
                let execution = run(&side, &module, call(symbol, argument));
                let listed = execution
                    .facts()
                    .implementation_chosen_values
                    .iter()
                    .map(|mark| (mark.hook.clone(), mark.class.clone()))
                    .collect::<Vec<_>>();
                let expected = mark
                    .iter()
                    .map(|(hook, class)| ((*hook).to_owned(), (*class).to_owned()))
                    .collect::<Vec<_>>();
                let exclusion = exclusions.run_exclusion(&execution);
                // A determined value is taken: the run ends at `done` of a value, with no crypto
                // application left.
                let ended = !execution.leaves().is_empty()
                    && execution.leaves().iter().all(|leaf| {
                        holds(leaf, "Lbldone") && HOOKED.iter().all(|name| !holds(leaf, name))
                    });
                eprintln!("{symbol}({argument}): {listed:?} {exclusion:?} ended {ended}");
                if listed != expected
                    || exclusion != mark.map(|_| Exclusion::ImplementationChosenValue)
                    || (mark.is_none() && !ended)
                {
                    failures.push(format!(
                        "{symbol}({argument}): {listed:?} {exclusion:?} ended {ended}"
                    ));
                }
            }
            // At a symbol declared `total` the sum of a non-point is a value no text gives: no
            // `\bottom` is taken and no value picked, so the run lists nothing and is not
            // excluded, and its end holds the application unevaluated, no data to compare.
            let execution = run(&side, &module, call("addTotal", 3));
            let listed = &execution.facts().implementation_chosen_values;
            let exclusion = exclusions.run_exclusion(&execution);
            let unevaluated = !execution.leaves().is_empty()
                && execution
                    .leaves()
                    .iter()
                    .all(|leaf| holds(leaf, "Lbldone") && holds(leaf, "LblBN128AddTotal"));
            eprintln!("addTotal(3): {listed:?} {exclusion:?} unevaluated {unevaluated}");
            if !listed.is_empty() || exclusion.is_some() || !unevaluated {
                failures.push(format!(
                    "addTotal(3): {listed:?} {exclusion:?} unevaluated {unevaluated}"
                ));
            }
            let flagged = backend(&side, &module)
                .with_solver(None, |definition, _| {
                    let seeded = k_rust::kore::parser::parse_pattern(
                        r#"Lbldone{}(inj{SortBytes{}, SortKItem{}}(LblSha256raw{}(\dv{SortBytes{}}("abc"))))"#,
                    )
                    .unwrap();
                    Ok::<_, k_rust::backend::BackendError>(state_references_implementation_chosen(
                        definition,
                        &state(seeded),
                    ))
                })
                .unwrap();
            if flagged {
                failures.push("done(Sha256raw(b\"abc\")) flags the initial state".to_owned());
            }
            assert!(failures.is_empty(), "{failures:#?}");
        });
    }

    /// krust's picks at the registry rows decided `rest` (k-rust `c440d33d52`): a default-mode run,
    /// kink's mode, takes krust's own value there and records it by its pick name, which the row's
    /// choice does not admit, so the leaf rests on a reading that is not decided
    /// (`execution::reading_decided`) and is an open-point leaf, never an end a verdict compares.
    /// `pick(0)` reads `choice([0, 2) r|-> 0)`, a map binding the keys 0 and 1: which key is row
    /// `rangemap-choice-which-key` (kk:t716), krust's pick `least-first` (0), recorded beside the
    /// decided `choice-key` (kk:t469). Two controls beside it record no pick and end `Stuck`:
    /// `find(-1)` reads `findString("abc", "c", -1)`, settled, 2 and no reading; `chr(55296)` reads
    /// `chrChar` of a surrogate on the rule `[chr]`, beside `[zero]`, which reads nothing: since
    /// KCore's CHRROWS that is row `string-surrogate-code-points`' case (kk:t712 reduces to
    /// kk:t802), whose decided default `scalar-values-only` gives no character that number, so
    /// `[chr]` has no successor and the leaf that stays (`[zero]`'s) records that decided
    /// reading, a decided end.
    ///
    /// Re-pin for KCore's rel51 (`bea277367d`), after which this test failed: both of its cases
    /// were krust picks at `rest` rows and neither is now. `find-negative-index` (kk:t184) is
    /// dropped, the entry's text settling `from-start`, so `find(-1)` gives the same 2 with no
    /// reading; `chrchar-surrogate-number` (kk:t712) is decided `no-value`, so `chr(55296)` records
    /// the same `no-value` as a decided reading. Both leaves are `Stuck` ends with the same values,
    /// where the test expected `Indeterminate`. The one krust pick left at a `rest` row is
    /// `rangemap-choice-which-key`'s `least-first`, so the fixture gained `pick` to keep the
    /// property the test exists for, and the two old cases stay as controls.
    ///
    /// Re-pin for KCore's CHRROWS (krust-chrrows): the row `chrchar-surrogate-number` is dropped;
    /// kk:t712's case is kk:t802's, row `string-surrogate-code-points`, decided by a registry row,
    /// so `chr(55296)` records `kk:t802-string-surrogate-characters#scalar-values-only` where it
    /// recorded `kk:t712-chrchar-surrogate#no-value`: the same no value, a decided reading, the
    /// same `Stuck` end.
    ///
    /// Re-pin for k-rust T716REST (`d1aba887bb`, merged `ade53e8064`; a8's ruling 2026-12-04):
    /// `least-first` is no pick any more. `rangemap-choice-which-key` is decided `rest`: in each
    /// model `choice(M)` is one key `M` binds, and no sentence says which, so the least key was a
    /// value the models choosing key 1 falsify. A default-mode run now takes the decided `rest`,
    /// computes no key and holds `choice([0, 2) r|-> 0)` as written, recording `rest` beside
    /// `choice-key`. Every reading on `pick(0)`'s leaf is decided, so it is a `Stuck` end that
    /// holds the unevaluated choice, where it was an `Indeterminate` open-point leaf holding `0`.
    /// The held application denotes, in each model, that model's key, so the end claims no value
    /// the text leaves open. With that, no case here reaches a krust pick at a `rest` row: k-rust's
    /// own `proving::krust_picks_at_rest_rows_are_not_decided` names the one left,
    /// `float-to-int-non-finite`'s `unspecified`. So the fixture gained `f2i`: `f2i(0)` applies
    /// `Float2Int` to `Infinity`, takes krust's `unspecified`, and is an `Indeterminate` leaf, the
    /// property's case; `f2i(3)` is its finite control, a `Stuck` end. `pick(0)` stays as a third
    /// control.
    #[test]
    #[ignore = "kink"]
    fn krusts_picks_at_rest_rows_are_not_decided() {
        on_a_big_stack(|| {
            let (side, module) = fixture("restpicks");
            // The case: `Float2Int(Infinity)` is at float-to-int-non-finite, decided `rest`, where
            // krust picks `unspecified`. The pick is no decision, so the leaf is not an end.
            let f2i = run(&side, &module, call("f2i", 0));
            let [leaf] = f2i.leaves() else {
                panic!("f2i(0): one leaf: {f2i:?}")
            };
            assert_eq!(leaf.halt, HaltClass::Indeterminate, "{leaf:?}");
            assert_eq!(
                leaf.readings,
                [
                    END_COUNT[0],
                    "kk:t143-float-special-operands/float2int-non-finite#unspecified",
                    END_COUNT[1],
                ],
                "{leaf:?}"
            );
            // Its control: a finite float's integer reads no row, a decided end.
            let finite = run(&side, &module, call("f2i", 3));
            let [leaf] = finite.leaves() else {
                panic!("f2i(3): one leaf: {finite:?}")
            };
            assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
            assert_eq!(leaf.readings, END_COUNT, "{leaf:?}");
            let pick = run(&side, &module, call("pick", 0));
            let [leaf] = pick.leaves() else {
                panic!("pick(0): one leaf: {pick:?}")
            };
            // T716REST: the decided `rest` is taken, no key computed; the choice is held, an end.
            assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
            assert_eq!(
                leaf.readings,
                [
                    END_COUNT[0],
                    END_COUNT[1],
                    "kk:t469-rangemap-element-choice-writings/choice-key-or-range#choice-key",
                    "kk:t716-rangemap-choice-which-key#rest",
                ],
                "{leaf:?}"
            );
            assert!(
                holds(leaf, "Lblgot") && holds(leaf, "LblRangeMap'Coln'choice"),
                "{leaf:?}"
            );
            // Settled: kk:t184's text gives from-start, 2, and nothing is recorded.
            let find = run(&side, &module, call("find", -1));
            let [leaf] = find.leaves() else {
                panic!("find(-1): one leaf: {find:?}")
            };
            assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
            // Re-pin INTEG9 (T400-END (C)): the end `done(2)` records only the end-count pair.
            assert_eq!(leaf.readings, END_COUNT, "{leaf:?}");
            assert!(holds(leaf, "Lbldone") && holds_value(leaf, "2"), "{leaf:?}");
            // Decided `scalar-values-only` gives no character, so `[chr]` has no successor; the
            // leaf that stays (`[zero]`'s) records the decided reading, an end.
            let chr = run(&side, &module, call("chr", 55296));
            let [leaf] = chr.leaves() else {
                panic!("chr(55296): one leaf: {chr:?}")
            };
            assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
            // Re-pin INTEG9 (T400-END (C)): the end also records the end-count pair, first.
            assert_eq!(
                leaf.readings,
                [
                    END_COUNT[0],
                    END_COUNT[1],
                    "kk:t802-string-surrogate-characters#scalar-values-only"
                ]
            );
            assert!(holds(leaf, "Lbldone") && holds_value(leaf, "0"), "{leaf:?}");
            // Control: a number that is no surrogate reads no surrogate row, and both rules end.
            // Re-pin INTEG9 (T400-END (C)): each end is a rule-written selected constructor, so
            // each records the end-count pair and nothing else. Before: nothing.
            let control = run(&side, &module, call("chr", 65));
            assert_eq!(control.leaves().len(), 2, "{control:?}");
            for leaf in control.leaves() {
                assert_eq!(leaf.halt, HaltClass::Stuck, "{leaf:?}");
                assert_eq!(leaf.readings, END_COUNT, "{leaf:?}");
            }
        });
    }
}

/// KDEFRUN: a guard at the open point `bytes-negative-start` (`testdata/k/a1/openguard.k`).
///
/// Strict mode: both guarded steps stop with one `Indeterminate` leaf whose cause is the typed
/// `OpenPoint` naming the parameter and the guarded axiom, and the adapter keeps that cause
/// (`AdaptedLeaf::of` reads it from the leaf): the point is not lost on the leaf. Nor do they
/// differ at the run's level: `eq(5)`, an equation guarded by the open application beside an
/// `owise` equation (`f`), and `rl(5)`, a rewrite rule guarded by it, each list nothing in
/// k-rust's `unsupportedHooks`, since an application left unevaluated at an open point with no
/// reading taken is not an unsupported hook on any route, and the leaf's `OpenPoint` cause is its
/// only record. So neither run is excluded, the leaf carries no readings and no diagnostics, and
/// kink reads each stop as an open-point leaf.
///
/// Default mode, kink's (`execution::READING_MODE`): since k-rust's DECIDE4 the parameter is
/// decided (default `no-value`, compatibility.md's `bytes-negative-start` line), so neither run
/// stops at the point. Each takes the reading and records it, and the guarded axiom has no
/// successor, its guard not being true: the run's one leaf is `Stuck`, listing exactly
/// `kk:t447-replaceat-memset-negative-start#no-value`, with no `OpenPoint` cause, no diagnostics,
/// no unsupported hook and no exclusion. `rl(5)`'s leaf is its initial configuration (`rl` has no
/// other rule); `eq(5)`'s is `val(2)`, `f(5)` given by the `owise` equation since `f-open` does
/// not apply. No registry point stops a default-mode run any more; the
/// open-point handling this test pins stays for strict runs and future undecided rows, and is
/// pinned here on the strict run.
///
/// At `I = 7` both guards hold and both runs end, unexcluded, in `val(1)`, in either mode.
#[test]
fn a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook() {
    on_a_big_stack(|| {
        let (side, module) = fixture("openguard");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let hook = |execution: &AdaptedExecution| {
            execution
                .facts()
                .unsupported_hooks
                .iter()
                .map(|record| record.hook.clone())
                .collect::<Vec<_>>()
        };
        for strict in [false, true] {
            let run = |program| {
                if strict {
                    strict_run(&side, &module, program)
                } else {
                    run(&side, &module, program)
                }
            };
            for symbol in ["eq", "rl"] {
                let mode = if strict { "strict" } else { "default" };
                let label = format!("{symbol}(5) {mode}");
                let execution = run(call(symbol, 5));
                let [leaf] = execution.leaves() else {
                    panic!("{label}: {:?}", execution.leaves())
                };
                if strict {
                    assert_eq!(leaf.halt, HaltClass::Indeterminate, "{label}");
                    assert!(
                        matches!(
                            &leaf.cause,
                            Some(k_rust::backend::SearchFailureOutput::OpenPoint {
                                parameter,
                                parameters,
                                rule: Some(_),
                                ..
                            }) if k_rust::backend::OpenPointNames::read(
                                parameter.as_ref(),
                                parameters.as_ref(),
                            ) == ["bytes-negative-start"]
                        ),
                        "{label}: {:?}",
                        leaf.cause
                    );
                    assert!(leaf.readings.is_empty(), "{label}: {:?}", leaf.readings);
                } else {
                    assert_eq!(leaf.halt, HaltClass::Stuck, "{label}");
                    assert_eq!(leaf.cause, None, "{label}");
                    // Re-pin INTEG9 (T400-END (C)): `eq(5)`'s end `val(2)` is a rule-written
                    // selected constructor, so it also records the end-count pair; `rl(5)` ends
                    // where it began, a state no rule wrote, which owes no count.
                    let mut readings = vec!["kk:t447-replaceat-memset-negative-start#no-value"];
                    if symbol == "eq" {
                        readings.extend(END_COUNT);
                    }
                    assert_eq!(leaf.readings, readings, "{label}");
                    // The guarded axiom has no successor: under `no-value` its guard is not
                    // true. `rl(5)` has no other rule, so the run ends where it began; `f(5)`'s
                    // other equation is `owise`, applied because `f-open` does not apply, so
                    // `eq(5)` ends in `val(2)`, never `f-open`'s `val(1)`.
                    let ended = if symbol == "eq" {
                        holds(leaf, "Lblval") && holds_value(leaf, "2") && !holds(leaf, "Lblf")
                    } else {
                        holds(leaf, "Lblrl") && !holds(leaf, "Lblval")
                    };
                    assert!(ended, "{label}: the guarded axiom has no successor");
                }
                assert!(
                    leaf.diagnostics.is_empty(),
                    "{label}: {:?}",
                    leaf.diagnostics
                );
                assert_eq!(hook(&execution), Vec::<String>::new(), "{label}");
                assert_eq!(exclusions.run_exclusion(&execution), None, "{label}");

                let control = run(call(symbol, 7));
                let [end] = control.leaves() else {
                    panic!("{symbol}(7) {mode}: {:?}", control.leaves())
                };
                // Re-pin INTEG9 (T400-END (C)): the control's end `val(1)` is a rule-written
                // selected constructor, so a strict run stops at it, one open-point leaf at the
                // same state, and a default-mode run records the end-count pair. Before: stuck in
                // both modes.
                if strict {
                    assert_eq!(end.halt, HaltClass::Indeterminate, "{symbol}(7) {mode}");
                    assert!(
                        kink_native::bridge::open_point_leaf(end),
                        "{symbol}(7) {mode}: {:?}",
                        end.cause
                    );
                } else {
                    assert_eq!(end.halt, HaltClass::Stuck, "{symbol}(7) {mode}");
                    assert_eq!(end.readings, END_COUNT, "{symbol}(7) {mode}");
                }
                assert!(
                    holds(end, "Lblval") && holds_value(end, "1"),
                    "{symbol}(7) {mode}"
                );
                assert_eq!(
                    exclusions.run_exclusion(&control),
                    None,
                    "{symbol}(7) {mode}"
                );
            }
        }
    });
}
