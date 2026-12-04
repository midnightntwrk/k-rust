//! Re-pin R0c-fix-3 (to k-rust 501f18b9; Sebastien's decision of 2026-10-17, "inconsistent
//! mutants"): kink-native's mutant consistency check (`consistency`), on k-rust's critical-pair
//! check, and the k-rust passages and source it rests on, pinned at 501f18b9. Re-pin R0c-fix-4:
//! the effect of an edit read from the compiled definitions, the source reading as a fail-closed
//! cross-check (`admit_mutant`), and the probe head shown on self and inner pairs.

use crate::passage;
use crate::support;

use std::collections::BTreeSet;
use std::path::PathBuf;

use k_rust::kast::{Label, Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust_backend::confluence::{CheckScope, UnjoinedReason, UnresolvedShape};
use kink_native::consistency::{
    CompiledEquations, Inconsistency, MutantFailure, UnjoinedEquations, admit_mutant, check_heads,
    differs, loaded_definition,
};
use kink_native::data::DataFacts;
use kink_native::{NativeValidator, ValidatedDefinition};
use kink_patch::{ClaimSupport, Edit, Patch, SentenceOrigin, SourceEffect, TermRef};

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

/// The full check of `side` on kink's route, no name assumed: what the gate reads of a side.
fn facts(side: &ValidatedDefinition) -> DataFacts {
    DataFacts::of(&loaded_definition(side).unwrap(), &[])
}

#[cfg(feature = "z3")]
#[test]
fn an_admitted_mutant_never_reuses_the_baselines_source_summary() {
    use k_rust::{
        backend::{Backend, BackendOptions},
        builtin,
        outer::ResolvedSource,
    };
    use k_rust_backend::{rule::Predicate, smt::Validity, substitution::Substitution};
    use kink_patch::Baseline;

    on_a_big_stack(|| {
        let source = r#"
            module SUMMARY-MUTANT-SYNTAX
              imports BOOL-SYNTAX
              syntax Prog ::= "go"
              syntax Int ::= bit(Bool) [function, total, symbol(bit)]
            endmodule
            module SUMMARY-MUTANT
              imports SUMMARY-MUTANT-SYNTAX
              imports INT
              imports BOOL
              configuration <k> $PGM:Prog </k>
              rule [off]: bit(false) => 0
              rule [on]: bit(true) => 1
            endmodule
        "#;
        let baseline = Baseline::load(
            ResolvedSource::new("summary-mutant.k", source),
            "SUMMARY-MUTANT",
            None,
            &mut |_: &str, required: &str| {
                builtin::embedded(required).ok_or_else(|| format!("not embedded: {required}"))
            },
            &support::options(),
        )
        .unwrap();
        let validator = NativeValidator::bind(baseline, CompileOptions::default());
        let compiled = validator.compile_baseline().unwrap();
        let baseline = validator.baseline();
        let at = TermRef::new(support::rule(baseline, "SUMMARY-MUTANT.off"), [0, 1]);
        let expected = baseline.term(&at).unwrap().clone();
        assert!(matches!(expected.unannotated(), Term::Token { token, .. } if token == "0"));
        let patch = Patch::new(vec![Edit::ReplaceTerm {
            at,
            expected,
            replacement: Term::Token {
                token: "2".into(),
                sort: Sort::new("Int"),
            },
        }])
        .unwrap();
        let support = ClaimSupport::new(baseline);
        let withdrawal = support.withdraw(baseline, &patch).unwrap();
        let mutant = validator
            .validate(withdrawal.patch().expect("withdraw edited total"))
            .unwrap();
        let effect = support.effect(baseline, &patch).unwrap();
        admit_mutant(
            &CompiledEquations::of(&compiled).unwrap(),
            &facts(&compiled),
            &mutant,
            &effect,
        )
        .unwrap();
        assert_ne!(compiled.kore_sha256(), mutant.kore_sha256());

        let query = |side: &ValidatedDefinition| {
            let mut backend = Backend::new(
                &side.artifacts().definition_kore,
                "SUMMARY-MUTANT",
                BackendOptions::default(),
            )
            .unwrap();
            backend
                .with_solver(None, |definition, solver| {
                    let internal = |text| {
                        definition
                            .admit_unverified(
                                &k_rust::kore::parser::parse_pattern(text).unwrap(),
                                &[],
                            )
                            .internalize_term()
                            .unwrap()
                    };
                    let application = internal("Lblbit{}(\\dv{SortBool{}}(\"false\"))");
                    let zero = internal("\\dv{SortInt{}}(\"0\")");
                    let answer = solver
                        .check_predicates(
                            &[],
                            &Substitution::new(),
                            &[Predicate::Equals(application.clone(), zero)],
                        )
                        .unwrap()
                        .unwrap();
                    let simplified = k_rust_backend::simplify::simplify(
                        definition,
                        &application,
                        k_rust_backend::simplify::SimplificationOptions::default(),
                    )
                    .unwrap()
                    .unwrap();
                    Ok::<_, k_rust::backend::BackendError>((answer, simplified.term))
                })
                .unwrap()
        };
        let (original, original_value) = query(&compiled);
        assert_eq!(original, Validity::Valid);
        let (changed, changed_value) = query(&mutant);
        assert_ne!(
            changed,
            Validity::Valid,
            "withdrawn total must reject source-summary admission"
        );
        assert_ne!(original_value, changed_value);
        // Query the baseline again after the mutant, exercising both ownership directions.
        assert_eq!(query(&compiled).0, Validity::Valid);
    });
}

fn nomatch() -> NativeValidator {
    r0c("nomatch")
}

/// The validator of `testdata/k/r0c/<name>.k`, its main module the upper-cased name.
fn r0c(name: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &root().join(format!("testdata/k/r0c/{name}.k")),
            &name.to_ascii_uppercase(),
        ),
        CompileOptions::default(),
    )
}

/// The claim-free mutant (and the symbols its edit can change) that replaces the only `Int`
/// token of `rule`'s condition by `to`.
fn guard_mutant(
    validator: &NativeValidator,
    rule: &str,
    to: &str,
) -> (ValidatedDefinition, Option<BTreeSet<String>>) {
    let baseline = validator.baseline();
    // `f(I) => _ requires I <op> 0`: the condition's second argument is the literal.
    let at = TermRef::new(support::rule(baseline, rule), [1, 1]);
    let expected = baseline.term(&at).expect("the guard literal").clone();
    assert!(
        matches!(expected.unannotated(), Term::Token { token, .. } if token == "0"),
        "{expected}"
    );
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        at,
        expected,
        replacement: Term::Token {
            token: to.into(),
            sort: Sort::new("Int"),
        },
    }])
    .unwrap();
    claim_free(validator, &patch)
}

/// The claim-free mutant of `patch` (its own result when it withdraws no claim) and the symbols
/// its edit can change.
fn claim_free(
    validator: &NativeValidator,
    patch: &Patch,
) -> (ValidatedDefinition, Option<BTreeSet<String>>) {
    let baseline = validator.baseline();
    let support = ClaimSupport::new(baseline);
    let withdrawal = support.withdraw(baseline, patch).unwrap();
    let side = validator
        .validate(withdrawal.patch().unwrap_or(patch))
        .unwrap();
    (side, support.affected(baseline, patch).unwrap())
}

/// k-rust's check pairs nothing in a definition that declares no equation head and no
/// withdrawable overloaded symbol (`compatibility.md`, "has no pair checked"), in either scope;
/// kink's checked copy adds one equation head, so the pair the edit breaks is classified.
#[test]
fn the_probe_head_makes_k_rust_check_every_pair() {
    on_a_big_stack(|| {
        let validator = nomatch();
        let (side, affected) = guard_mutant(&validator, "NOMATCH.fpos", "-5");
        assert_eq!(affected, Some(BTreeSet::from(["f".to_owned()])));
        let plain = kink_native::census::internalize(&side).unwrap();
        let claims = plain.value_claims_in_scope(CheckScope::All);
        // Re-pin probe P-1 (k-rust 58720d2e5; KINK-20/1, head d9e62128f, merge 879fce1cc, which
        // loads head-free definitions): `CheckScope::All` now
        // classifies every pair of a definition with nothing withdrawable, so without the probe
        // head it pairs 11 (0 at 501f18b9) and reports the pair the edit breaks itself; the probe
        // head stays and gives the same verdict below.
        assert_eq!(claims.counts().pairs, 11);
        assert_eq!(claims.counts().unjoined, 1);
        assert_eq!(claims.unjoined().len(), 1);
        // The pair is left open, not shown to differ. Its reducts, 1 and 2, are distinct integers
        // in every model, and `I >=Int -5` and `I <Int 0` both hold at -1, so the mutant has no
        // model; but the check shows neither: it reads the conjunction of the two `requires` only
        // to refute it or to show it holds on every instance, and it does neither, so it reports
        // `ConditionOpen`, not `DifferentResults`. kink records what the check shows
        // (`differs: false`), and the mutant is refused as `consistency-open`.
        assert_eq!(
            check_heads(&side, affected.as_ref()),
            Err(Inconsistency::Unjoined(vec![UnjoinedEquations {
                first: "NOMATCH.fpos".into(),
                second: "NOMATCH.fneg".into(),
                position: Vec::new(),
                reason: "the conditions are neither refuted nor enough to join".into(),
                differs: false,
            }]))
        );
        // Every head (`None`, an edit whose effect is not known symbol by symbol) sees it too.
        assert!(check_heads(&side, None).is_err());
    });
}

/// The k-rust text the check's soundness rests on (file relative to the k-rust tree, first and
/// last line, sha256 of the lines joined by newlines). At 501f18b9: that `M_NF` is a model when
/// evaluation terminates and the critical pairs join (947); what the check classifies and how a
/// pair is separated, refuted, joined or not joined, and the stack-stop exclusion (970-975);
/// that `value_claims_in_scope(CheckScope::All)` runs the check of every pair and that a
/// definition without an equation head has no pair checked (991-1003); and the API's own
/// documentation (`definition.rs` 2905-2920).
///
/// Re-pin P-2 (k-rust 8f8ad57c5; KINK-20/1-3, heads d9e62128f and 0749cd518, merge 879fce1cc,
/// on main since 58720d2e5, which loads head-free definitions, withdraws fewer claims and
/// refutes more at load; Sebastien's decision of 2026-10-20, "admit mutants whose guards
/// k-rust's KINK-20/3 refutes as disjoint", which accepts P-1's STOP 1 and names this pin as its
/// tripwire). The same passages, read again at 8f8ad57c5 (unchanged since 58720d2e5, only
/// moved by rounds 26-28's docs):
/// - 1061-1063: `M_NF` is a model, now read with the priority antecedent (an equation holds
///   only where no higher-priority group applies), which the emitted axioms leave implicit and
///   the evaluator, the join and the check all read.
/// - 1086-1092: a root pair is within one index and priority group; an overlap is separated
///   (no instance whose variables are normal forms), refuted by its conditions, now also by
///   the integer bounds of one-term comparisons with literals (`X >Int 5` beside `X <=Int 0`:
///   KINK-20/3, the cause of the cfgf admission), joined or not joined; and the evaluator's
///   instance order, passing to a lower group only when every instance is refuted.
/// - 1108-1121: the closure and relevance, `CheckScope::All` runs the check of every pair, the
///   new `ValueClaims::group_counts` paragraph, and that a head-free definition has no pair
///   checked under the load's scope while `CheckScope::All` checks its pairs all the same
///   (KINK-20/1).
/// - `definition.rs` 2901-2927: `value_claims_in_scope`, now stating that under
///   `CheckScope::All` every candidate pair is classified (`counts().skipped == 0`), which pairs
///   are formed, and that `separated`, `refuted` and `joined` are sound.
///
/// Re-pin P-1 (k-rust 0068938b1): the four passages are
/// byte-identical to 8f8ad57c5's and only moved, compatibility.md's down 8 lines (round D's text
/// above them) and `definition.rs`'s down 32 (MLP/10's 7fec17247, FU-27, the sweep and the ks3
/// engine work); only the line numbers are re-pinned.
///
/// fz26 phase-5 integration (INT7): FZ-DATAEND's data-term paragraph (6 lines, "Anywhere
/// rules") moved the second and third compatibility.md passages down 6, byte-identical; only
/// their lines are re-pinned, by digest.
///
/// k-rust FZ-CONFLUENCE: the passage 1100-1106 changes in its line 1103, which states what
/// "refuted" reads: also a literal under `\not` only where its term is shown defined, difference
/// constraints between integer atoms with range facts, equality classes with literal
/// substitution, the cases of at most three disjunctions, and an overlap whose list or function
/// equation the unifier does not decide refuted at every solution without it. Each only refutes
/// more overlaps (or, for `\not` literals, fewer, where the old reading was unsound), so a mutant
/// is admitted only where its guards hold on no instance. The other passages are unmoved.
///
/// fz26 phase-6 integration (INT8, FZ-EMPTYSORT with FZ-CONFLUENCE and FZ-POLISH): three passages
/// change, by digest of the final merged text. compatibility.md 1100-1107 (was 1100-1106): line
/// 1103 no longer lists "separated" among an overlap's outcomes, and a new line 1104 states that
/// no overlap is set aside because a variable of it ranges over a sort with no normal form: every
/// model has an element of that sort, so such an overlap is refuted, joined or not joined like
/// any other, and a pair whose non-joined overlaps are all over such sorts is listed (naming the
/// sort) but withdraws no claim. compatibility.md 1123-1136 (was 1122-1135) moved down one line
/// and its `group_counts` sentence counts overlaps over sorts with no normal form where it
/// counted separated ones. `definition.rs` 2926-2953 (was 2926-2952) says that `refuted` and
/// `joined` are sound, no overlap being set aside for an empty sort, where it said `separated`,
/// `refuted` and `joined`. The check only gets stricter for kink: a mutant with such a pair, which
/// the check used to separate, is now refused (`inconsistent-mutant` or `consistency-open`); no
/// mutant is newly admitted. INT8 follow-up: line 1104's account of why such a pair withdraws no
/// claim now argues from the readers of the simplifier's mark (an overloaded partial function's marked
/// application is never read as a value, and what is decided from a parent over it holds under
/// its definedness) where it stated that case as a limit: 1100-1107 `a83fde62` -> `3af0cfea`.
/// No verdict of the check changes.
///
/// fz26 phase-8 FZ-EMPTYJOIN-WITNESS: all four passages change, by digest; their line ranges stay
/// but `definition.rs`'s, which grows three lines (2926-2956). "Joined" now means joined by
/// steps of the executable equations and the witness equations the full check adopts, in the
/// model `M+` that adds a fresh constant to every sort not surely inhabited (1100-1107: line 1103
/// says so, line 1104 states how witnesses are proposed, validated by a second pass on `R ∪ W`
/// and adopted). The premise (1069-1071) is now that `M+` is a model when `R ∪ W` terminates
/// innermost over the added constants (A1+, a new premise k-rust does not check, which implies
/// A1 but is not implied by it) and the pairs of `R ∪ W` join; kink's quotation of the premise
/// (`consistency.rs`, module documentation, and the README) reads `M+` and A1+ since fz26
/// KINK-WITNESS, which moves no passage. 1125 (in 1123-1136) reads
/// the claims' model with the untainted equations of `R ∪ W`, and `definition.rs` restates
/// "joined" and A1+. For kink: a pair over a sort with no normal form that joins only through an
/// adopted witness is no longer listed, so such a mutant can be admitted (admission widens), and
/// an adoption can flip between baseline and mutant, which KINK-WITNESS diffs.
///
/// fz26 phase-8 FZ-CONFLUENCE-F: 1100-1107 changes, by digest (3483b03d -> 5b52aef7). Line 1103
/// adds two ways the join closes a case it split off, each because the case has no instance at
/// which both conditions hold: a case whose two `requires`, read again under the substitution
/// that made it, are refuted (F1), and the complement of a split whose cases bind one variable to
/// each constructor of a sort whose every element in `M+` is such an application (F2: surely
/// inhabited, no proper subsort, neither hooked nor a collection, no domain values, and no symbol
/// of the sort but its constructors and unhooked partial functions; `KEQUAL.ite` counts as
/// another symbol, so a definition declaring K's `ite{S}` drops no complement); such a pair is
/// joined. "Joined" keeps its meaning (steps of `R ∪ W` valid on the instances the lifting lemma
/// ranges over, in `M+`); the check shows more pairs joined, so kink can admit more mutants: on
/// KEVM the six `#hashTxData` pairs (`serialization.md:193-196`) now join by F1. Line 1104's WASM
/// count stays four.
///
/// fz26 phase-8 FZ-EMPTYJOIN-CLAIMS: 1100-1107 and 1123-1136 change, by digest; no line moves.
/// Line 1104: a pair over a sort with no normal form withdraws claims and is named at load like
/// any other pair (it withdrew nothing and was not named, the claims being read in `M_NF`); the
/// reason naming the sort is a label. Line 1130: the warnings both scopes give alike include
/// those of such pairs. Line 1120 (outside these passages) reads the claims' models with
/// nonempty carriers. For kink: the full check lists exactly the pairs it listed, so no verdict
/// moves through the listing; an adoption of witnesses can now flip, since adoption condition 4
/// reads a closure that such pairs now seed (`CONFLUENCE_RS`).
///
/// fz26 phase-8 FZ-MAPKEY: line 1102 (how a pair is unified) gains, on the same line, that two
/// maps are unified at every key written alike on both sides, value with value and rest with
/// rest, and clash when one has no rest and fewer entries than the other: a map binds a key
/// once, and `n` explicit entries are `n` distinct keys, exactly `n` without a rest. The unifier
/// only decides more map equations, so more overlaps are separated or refuted and a mutant whose
/// map-keyed equations that separates is admitted (`MUTANT_CONSISTENCY_VERSION` is bumped at
/// integration). No line moves: 1100-1107 `3af0cfea` -> `7deefbc9`.
///
/// k-rust FZ-MEMBERSHIP: line 1103 of 1100-1107 adds membership literals to what "refuted"
/// reads (`3af0cfea` -> `933b39db`): an item required in sorts with no common lower bound, or
/// outside a sort above each of their maximal common lower bounds, by the predicates whose two
/// equations make them a sort's membership predicates, in the models that also satisfy
/// injection composition and no confusion between injections from incomparable sorts. The
/// normal-form model kink's premise builds satisfies both (`Term::injection` composes chains, and
/// injections from incomparable sorts are distinct normal forms), so a mutant newly admitted has
/// guards that hold on no normal-form instance. Only more overlaps are refuted; the other
/// passages are unmoved.
///
/// k-rust S2B-T2 (collection membership): line 1103 of 1100-1107 adds collection memberships to
/// what "refuted" reads (`933b39db` -> `3e1072d3`): a membership required true or false in a
/// list without middle, a set or map without rest, or the values or keys of a map without rest
/// is read as the equalities between the element and the members (their disjunction when
/// required true, each negated when required false), each implied wherever the membership is
/// defined, and a conjunction is refuted when it is refuted with or without them. Only more
/// overlaps are refuted; the other passages are unmoved.
///
/// fz26 int9 (FZ-MAPKEY, FZ-MEMBERSHIP, S2B-T2, FZ-EMPTYJOIN-WITNESS, FZ-EMPTYJOIN-CLAIMS and
/// FZ-CONFLUENCE-F merged): line 1102 carries FZ-MAPKEY's map sentence; line 1103 FZ-MEMBERSHIP's
/// and S2B-T2's clauses, FZ-CONFLUENCE-F's two ways a split case is closed and, at its end,
/// FZ-EMPTYJOIN-WITNESS's sentence reading "joined" in `M+`; line 1104 the witness proposal with
/// FZ-EMPTYJOIN-CLAIMS's withdrawal; 1130 FZ-EMPTYJOIN-CLAIMS's warnings; each as its branch wrote
/// it, no line moved, except that 1103's KEVM example now says the six `#hashTxData` pairs are
/// refuted by the membership literals before any join (the conditions are read before the join, so
/// on the merged check F1 no longer removes them; it would close each split case alone). Re-pinned
/// by digest of the merged texts: 1100-1107 -> `d519755a`; 1069-1071 (`a350602f`), 1123-1136
/// (`64b22da3`) and `definition.rs` 2926-2956 (`3b520509`) are as the branches pinned them.
///
/// fz26 INT9-FIX-DOCS (review CHKB-3): line 1104 now also says that the load checks again that
/// the closure of its own second pass withdraws no witness head, and otherwise keeps its own first
/// pass, with no witness (`confluence.rs`, `witness::heads_untainted`), which `CONFLUENCE_RS`
/// already pinned in the code. kink reads the full check (`CheckScope::All`), not the load, so no
/// reading of kink's moves. Re-pinned by digest: 1100-1107 -> `16798fc0`; no line moved.
///
/// fz26 KRUST-ANYWHERE-HEAD: `definition.rs` gains `is_value_production` (the data heads' H2 reads
/// it) above the passage, which moves down 6 to 2932-2962, byte-identical (`3b520509`): only its
/// lines are re-pinned.
///
/// Definition-condition equality repair: the internal definedness-error conversion above
/// the source passage moves its lines. The passage is now 2935-2965 byte-identically;
/// its digest and kink's conservative condition-equality exclusion stay unchanged.
///
/// Native observation contracts: selector documentation moves the compatibility passages
/// down four lines, and definition-local observation catalogs move the source passage down
/// twelve. All four passages are byte-identical; only their line positions are re-pinned.
///
/// fz26 FZ-FRESH: the fresh-constants section, above all three compatibility passages, grows by 8
/// lines, which move the three ranges down 8 with the lines they name; no pinned line changes and
/// no digest is touched. At the branch base `16014aab4` the ranges already did not hold their
/// pinned text, the test being red there (MAIN-KINK-GATE-RED), so this moves no verdict.
///
/// Typed SMT cache documentation moves the three compatibility passages down one line.
/// All pinned passages and both source digests remain byte-identical.
///
/// kink's check (probe head, `CheckScope::All`, the coverage guard) still rests only on these:
/// every verdict it reads is one of the four the text defines, and the widened refutation can
/// only admit a mutant whose guards share no integer.
///
/// kink27 INT1: the passages are byte-identical (same digests) and only moved, compatibility.md down 15 lines between 552 and 2367 (R1-PINS 1 line after 418, R1-BRACKET 14 lines of bracket exemption at 547-565), 17 from 2368 (R1-PINS 2 lines after 2367) and 18 after 2977 (R1-SOUND 1 line); re-pinned at their new lines.
///
/// Re-pin kink27 R2-PIN-BY-ANCHOR: each passage is located by its anchor and opening (`testdata/k/passage.rs`), not by line; every digest is unchanged, each passage found at 3ebd1f8f6 at the lines it was pinned at. Line numbers in the history above are those of the revisions it names.
///
/// Re-pin kink27 R6-PINS (NT-13-15, k-rust 1df1aaee9): the passage beginning "When a definition
/// is loaded the backend checks" gains one sentence: a function's equations may each be
/// restricted by `concrete` or `symbolic`, bare or on some of its variables, beside unrestricted
/// ones, and the definition checks refuse only a variable both attributes name. The evaluator's
/// reading is unchanged (a set-aside instance whose `requires` holds or is undecided keeps the
/// application, and every lower-priority premise excludes it), so the verdicts kink's check
/// reads are the same; kink judges a restriction per equation (kink-patch `concrete-equation`,
/// kink-native `data::symbolic`, which reads a restriction on some variables already).
///
/// Re-pin t491 (k-rust d019438d04, `kk:t493-injective-attribute-alone`): the passage's first
/// line no longer withdraws at a total `injective` symbol into a hooked sort, but at a total
/// symbol with an algebraic axiom or a total residual one. Under `unique-output` a declared
/// `injective` states only one value per application, which totality already gives, so the model
/// above reads such a symbol as any total function with no algebraic axiom (one fixed value on new
/// values), and there is nothing at it to withdraw. The other thirteen lines are byte-identical: one
/// model still makes every claim on an untainted term true at once. Fewer withdrawals mean more
/// claims, each made in that model, so the verdicts kink's check reads are the same four with the
/// same meaning.
///
/// krust-t493-injective (k-rust f4948ce52a, ruling a8 2026-11-29): the passage is byte-identical,
/// but the sentence before it now has the row (`PinnedByInjectiveTotal`) also report a total
/// symbol whose `injective{}()` states its injectivity under the default of the row that reaches
/// it (no equation heading it) into a hooked sort, an undecided collapse. kink reads every report
/// of the row as a finding (kink-native `data::DataFacts`, `checked_symbol`), which can take data
/// away and never add any; [`an_injective_attribute_gains_no_data_through_the_check`] probes it
/// (its `SortInt{}` arm: no end is data). No digest moves, so nothing is re-pinned.
///
/// Re-pin krust-confluence-conj (k-rust de040c83db; 59dd880a -> 9ff75130): the passage beginning
/// "When a definition is loaded the backend checks" gains one clause among the refutations: a
/// conjunct requiring `a andBool b` or `a andThenBool b` true, or `a orBool b` or `a orElseBool b`
/// false, also states each operand with that value, at every depth of nesting, both after
/// simplification and in the `requires` as written. Each is a consequence of the conjunct in
/// every model: a `requires` that holds is a defined `true`, so each operand of a true
/// conjunction is a defined `true` and each operand of a false disjunction a defined `false`, and
/// a short-circuit form is read only where its value is the one both operands share. So a pair the
/// clause refutes has no instance satisfying both conditions, an open pair can only become
/// refuted, and no refuted or joined pair moves: kink can only admit more mutants, never one with no
/// model. The same land's linear bounds (a sum of atoms bounded by its atoms' closed bounds, in
/// BigInt) live in `conditions.rs`, which no pin names; they too only refute overlaps with no
/// integer solution. The other seven lines are byte-identical.
const PREMISE_PASSAGES: [passage::Passage; 4] = [
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Anywhere rules",
        opening: "Read with the priority antecedent above (an equation",
        lines: 3,
        digest: "a350602f04b9a4d28ae88fa10bfe57340bcfe3f0f19a9260c9e926ac80f00e25",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Anywhere rules",
        opening: "When a definition is loaded the backend checks",
        lines: 8,
        // 9ff75130 -> 6d761fc7 at k-rust 7cb1502dd1 (BUILDSPEED-1): only the last line's link to
        // `definition_checks.rs` moves to the merged test binary (`tests/all/`); no claim changes.
        digest: "6d761fc7a99aa8211515a116de082026be5a4637a3042562593404ca5cc22088",
    },
    passage::Passage {
        file: "docs/compatibility.md",
        anchor: "## Anywhere rules",
        opening: "A total symbol with an algebraic axiom, or a total residual one,",
        lines: 14,
        digest: "ceb51c85425535a39b9ec8feeebbc2726e22661b310ec7219cdece30a00775b6",
    },
    passage::Passage {
        file: "crates/k-rust-backend/src/definition.rs",
        anchor: "pub fn discharge_counts(",
        opening: "pub fn discharge_counts(&self) -> DischargeCounts {",
        lines: 31,
        digest: "3b5205091a3683ba0d694b1a136cef303abb250984fce1be15d3710769e4ffbe",
    },
];

/// The check's driver (`confluence.rs`: the stages, `executable_equations`, the early return of
/// a definition with nothing withdrawable, the counts kink reads), by digest.
///
/// Re-pin P-2 (KINK-20/1-3, merge 879fce1cc; the 2026-10-20 decision above): 783482c9 at
/// 501f18b9 -> e84044b7 since 58720d2e5 (CheckScope::All pairs head-free definitions,
/// `GroupCounts`/`group_counts`, the integer-bound refutation); unchanged by rounds 26-28.
///
/// Re-pin P-1 (k-rust 0068938b1): e84044b7 -> b68ae7c7. One
/// change, in `classify_inner`'s injected inner position: a subsort question that depends on a
/// sort variable (`check_subsort` answers `Err`) was read as "no overlap" (`Classified::Fine`)
/// and is now a pair not joined, `Unresolved(SortVariable)`; a decided `Ok(false)` is still fine
/// and the `drop_injected_inner` switch still drops the pair. Cause: the correctness sweep's
/// e988794ee, "Report an undecided match apart from a refutation" (CS-09-1; main fd3f80fe5,
/// merged into k-rust's round 33 at c51305fd4). It only turns a pair the check passed into one it
/// reports not joined, which kink reads as `inconsistent-mutant` or `consistency-open`: it can
/// refuse a mutant, never admit one, and closed sorts, the only ones kink's definitions have, never
/// give the `Err` (the commit message). No test's verdict moved.
///
/// Re-pin KS-08c (backend sorts become interned `Copy` handles): b68ae7c7 -> 7fb0ca97. Syntax only:
/// `Sort` patterns read `sort.node()` as `SortNode`, and sort clones become copies; no stage,
/// count or early return changes.
///
/// Re-pin FZ-CONFLUENCE (k-rust fz26/confluence): 7fb0ca97 -> b00877b8. The hook stage: each
/// executable equation at an evaluated hook is paired with the hook's written meaning, counted in
/// `CheckCounts::hook` apart from `pairs` (so the `counts().pairs` guard and pins hold), marked
/// `UnjoinedPair::hook` (which `check` reads for its first equation only) and seeding only that
/// equation into the closure; `UnmodelledHook` per-equation reports; the condition reader's
/// literal substitution and the unifier's deferral in `classify`. The stages, the early return and
/// the equation and skipped counts kink reads are unchanged.
///
/// Re-pin FZ-CONFLUENCE review fixes: b00877b8 -> 502e6d91. A hook pair is reported at load only
/// when it withdraws a claim (as the load classifies only relevant equations' hook pairs), and the
/// literal substitution moved into `conditions.rs` (`refuted_by_literals`). No stage, count or
/// early return kink reads changes.
///
/// Re-pin FZ-CONFLUENCE review A round 2: 502e6d91 -> 7bddeac5. The hook stage passes the
/// equation's right-hand side to `hooks::meaning` (which of several equal `replace` symbols the
/// `replaceAll` lemma names), and `reported()`'s documentation cites the gate decision.
///
/// Re-pin fz26 phase-6 integration (INT8: FZ-CONFLUENCE merged with FZ-EMPTYSORT and
/// FZ-POLISH), by digest of the merged file: 7bddeac5 -> 286e86d7. FZ-EMPTYSORT: no overlap is
/// separated by an uninhabited sort (`vacuous` is gone, `CheckCounts::separated` is
/// `CheckCounts::uninhabited`, also counted for hook pairs in `HookCounts::uninhabited`); every
/// overlap of a pair is classified, and a pair whose non-joined overlaps are all over sorts with
/// no normal form is listed as `UnjoinedReason::UninhabitedSort` and seeds nothing into the
/// closure. FZ-POLISH: `Conditions::Holds` keeps `DifferentResults` where a pair's conditions
/// simplify to true, and `UnjoinedPair::conditions` records the simplified conjunction. The
/// stages, the early return, the hook stage and the equation, pair and skipped counts kink reads
/// are unchanged; a not-joined pair stays not joined (only reasons move), and a pair over an
/// empty sort that was separated is now listed, so kink can only refuse more mutants.
///
/// INT8 follow-up: 286e86d7 -> c9fa00d8. Documentation only: `Context::uninhabited_sort`'s
/// account of the simplifier's mark argues from its readers where it stated the overloaded
/// partial function as a limit.
///
/// Re-pin FZ-MEMBERSHIP (k-rust fz26/membership): c9fa00d8 -> b19c2538. The contract's list of
/// axioms read as true adds injection composition and no confusion between injections, and
/// `refuted` is stated over the models of that list; `Context` reads the definition's membership
/// predicates once (`conditions::memberships`) and passes them to the condition reader. The
/// stages, the early return and the counts kink reads are unchanged; `refuted` can only grow.
///
/// fz26 phase-8 FZ-JUNK-ORACLE: c9fa00d8 -> c74b0eb3. The classification of an overlap over a
/// sort with no normal form reads the test-only switch `separate_uninhabited`, which outside
/// test builds is the constant `false` (`switches::active`): no verdict kink reads changes.
///
/// fz26 phase-8 FZ-EMPTYJOIN-WITNESS: c74b0eb3 -> 4d58d09a. The check runs in passes
/// (`check_detached` over `check_pass`): a first pass proposes witness equations from the
/// non-joined overlaps over sorts with no normal form of the pairs the load's scope classifies;
/// when it proposes, the full check's second pass on `R ∪ W` is adopted under the conditions of
/// `witness.rs` (every proposing and witness pair joins, no pair is lost, fewer stay unjoined, no
/// witness head tainted), and the load takes that decision and runs its own second pass. The
/// stages, the early return and the guards kink reads keep their meaning: `counts().equations`
/// counts the definition's executable equations only (witnesses are `counts().witnesses`),
/// `pairs` counts witness pairs too (so `pairs >= root pairs` still holds), and `skipped` stays
/// 0 under `CheckScope::All`. A verdict kink reads can now be the adopted pass, in which a pair
/// that joins through a witness is not listed: see `PREMISE_PASSAGES`.
///
/// FZ-EMPTYJOIN-WITNESS review fixes: 4d58d09a -> 895e7fe4. The load's scope checks again, on its own
/// second pass, that no witness head is tainted, and keeps its first pass otherwise; the reader of
/// the test-only switch `gate_taints_witnesses` (constant `false` outside tests). kink reads
/// `CheckScope::All`, whose verdict changes only where settling dropped two proposals of
/// different roots as undecided: the conflict rule now compares proposals of one root alone, so
/// more witnesses can be adopted (precision; each adoption still passes the second pass).
///
/// fz26 phase-8 FZ-EMPTYJOIN-ORACLE: 4d58d09a -> 414e35af. `check_detached`, the proposal and
/// `Context::holds_empty_variable` read the test-only witness switches
/// (`adopt_unvalidated_witnesses`, `witnesses_only_at_their_pair`,
/// `witness_without_empty_variable`), which outside test builds are the constant `false`
/// (`switches::active`): no verdict kink reads changes.
///
/// fz26 phase-8 FZ-EMPTYJOIN-CLAIMS: 895e7fe4 -> ddb29c1a. A pair over a sort with no normal form
/// (`UnjoinedReason::UninhabitedSort`) seeds the closure and is reported like any other pair, in
/// both scopes and in argument position; the documentation reads the claims with nonempty
/// carriers. The stages, the early return and the counts kink reads are unchanged, and the full
/// check lists the same pairs. Its witness adoption can change: condition 4 (no witness head
/// tainted in the second pass's closure) now sees the seeds of such pairs, so a pair over an empty
/// sort that stays unjoined and reaches a witness head keeps the first pass (fewer witnesses, so
/// more pairs listed: kink can only refuse more). WASM keeps its witness.
///
/// fz26 phase-8 FZ-CONFLUENCE-F: 4d58d09a -> c94f501b. `classify` passes the join the pair's two
/// equations and the overlap's unifier (`join::PairConditions`), so that the join re-reads the
/// conditions in each case it splits off (F1, `confluence/join.rs`); the proposal pass passes the
/// same. The stages, the early return and the counts kink reads are unchanged; the join closes
/// more cases, so a verdict kink reads can list fewer pairs (see `PREMISE_PASSAGES`).
///
/// fz26 int9 (FZ-MEMBERSHIP merged with FZ-JUNK-ORACLE, FZ-EMPTYJOIN-WITNESS with its review fixes,
/// FZ-EMPTYJOIN-ORACLE, FZ-EMPTYJOIN-CLAIMS and FZ-CONFLUENCE-F): the membership table, the
/// `separate_uninhabited` reader, the witness passes, the oracle's witness switch readers, the
/// seeding of pairs over sorts with no normal form and the pair's conditions passed to the join and
/// to the witness proposal side by side (the load's own condition 4 check is kept beside
/// `witnesses_only_at_their_pair`, and `adopt_with_tainted_witness_head` drops both readings of
/// condition 4), and the contract's `refuted` and `joined` points stated together (models of the
/// axioms read as true; steps of `R ∪ W` in `M+`); re-pinned by digest of the merged file: ->
/// `60e618a0`.
/// Algorithm-card refresh 8ff88a783 adds only the `produces` metadata line naming
/// `ValueClaims`; removing that line recovers the previous pinned bytes exactly.
/// GAP K3 (kink27's gap round, ticket K3): 7fb6bdb4 -> d8b337c0. An equation holding a literal
/// whose element the definition leaves open is reported on its own (`UnjoinedReason::OpenLiteral`,
/// a per-equation report like `UnboundResultVariables`) and seeded into the taint closure, and
/// every evaluation of the check withholds it, so the check joins or refutes no overlap on that
/// element and withdraws at least the claims it withdrew; the probe head, the pairing and the
/// premise are unchanged.
/// GAP K3 fix round 1: d8b337c0 -> 5f92763a. (1) Where an equation holding an open literal
/// mentions an overloaded symbol on its left-hand side, every equation rooted at an overloaded
/// symbol is seeded beside it: more seeds, so the closure taints at least what it tainted and
/// the check withdraws at least as much. (2) The comment at the `OpenLiteral` report states why
/// seeding the equation alone otherwise covers its partners (T-sym, then T1). (3)
/// `UnjoinedPair::reported` no longer reports such an equation that withdraws no claim (an
/// execution applies it), which changes the warnings printed, not the verdict, the seeds or the
/// counts kink reads; its documentation was rewrapped. The stages, the early return, the probe
/// head and the premise are unchanged.
/// GAP K3 fix round 2: 5f92763a -> de1ac0de. An equation the evaluator never applies as written
/// (an application below its root, an unbound right-hand side variable) gets that reason even
/// where it also holds an open literal, as before K3; `OpenLiteral` is left to the equations an
/// execution applies. Each such equation is still one per-equation pair, seeded alike whatever
/// its reason, so the seeds, the closure and the counts kink reads are unchanged, and the warning
/// it prints and the documentation of `OpenLiteral` move. One data-heads reading moves back to
/// its pre-K3 value: such an equation with an unbound right-hand side variable is a decided
/// finding again (`data_term::Finding::is_decided`), since read as written it equates its
/// left-hand side with every value of that variable's sort whatever the literal's element is.
/// GAP A2: de1ac0de -> fb873f52, one comment: the example of a unifier that fails only on
/// k-rust's element of an open literal is `f(h(256p8))` against `h(255p8)`, where it was
/// `f(h(1.0e400))` against `h(MAX)` (every Float literal names one element, `docs/amendments.md`
/// AM-8). No code changed, so the seeds, the closure and the counts kink reads are unchanged.
/// GAP K18 (kink27's gap round, K18 C1 a6657972e): fb873f52 -> 6c867ace, documentation only:
/// `CONDITION_POLLS` states that the path condition's walks of a simplification inside the
/// check are charged to its poll budget (`stop::charge`, in `stop.rs` and `simplify.rs`), and
/// that the 29-poll measurement predates the charge. No code of this file changed: the stages,
/// the early return, the probe head and the counts kink reads are unchanged. The charge makes a
/// simplification whose rounds walk a growing term reach the budget sooner, and one that
/// reaches it decides nothing, so an overlap can only stay not joined where it was joined: the
/// check lists at least the pairs it listed, and kink can only refuse more.
/// hook-modules HM-11d: 6c867ace -> 2172757e: the hook census reads the hook table the definition
/// is loaded with (`definition.evaluates_hook`) where it read the default table
/// (`builtin::evaluates`). Under the default table, the only one kink loads, the two answers are
/// equal on every hook, so the census, the pairs the check runs and the counts kink reads are
/// unchanged; a definition loaded with a table of its own is now judged by that table, so an
/// equation at a hook one of its entries serves is paired with the hook's written meaning rather
/// than counted unevaluated.
/// k-rust step 2 (t02/t410/t424 priority numbers): 2172757e -> faefd2db: GroupKey.priority and
/// Groups' rank key u8 -> u64, no logic change in this file. Beside it, witness.rs's
/// WITNESS_PRIORITY moves from u8::MAX, which was also the owise rank, to u64::MAX above every
/// writable rank, and owise ranks 200. The guard that kept witnesses off every index with an
/// owise group fired only through that collision, so witnesses are now proposed there too,
/// adopted under the same no-pair-lost test. A pair can only join where it did not, so kink can
/// only admit more.
/// G4 (equation-premise, kk:t214-eq-nonexec-owise): faefd2db -> 05c6145f: the inner-pair gate of
/// the test-only switch `separate_inner_by_priority` compares `RewriteRule::rank` where it
/// compared the priority number, so an `owise` equation ranked after its siblings
/// (`AFTER_SIBLINGS_RANK`) is in its own group there as it is at the root. Outside k-rust's own
/// tests every switch is off (`switches::active` is `Switches::default()` under `cfg(not(test))`),
/// so the pairs the check runs, its verdicts and the counts kink reads are unchanged.
/// krust-confluence-complement: 05c6145f -> bf4e15ac: `conditions` also reads the conditions
/// as written (instantiated by the pair's unifier) where the simplified conjunction would leave
/// the pair open, and refutes it when two of them require one term `true` and `false`
/// (`conditions.rs`, "guards as written"). No instance satisfies both, whatever the term unfolds
/// to, so the refutation holds in every model. An open pair can only become refuted, and no
/// refuted or joined pair moves: kink can only admit more, never a mutant with no model.
/// t491 (kk:t493 unique-output): bf4e15ac -> 725e9a9a: only `PinnedByInjectiveTotal`'s message
/// and doc comment change, to say a total symbol into a hooked sort that the model cannot
/// collapse (an algebraic or residual one) pins, and a declared `injective` no longer does; the
/// pinning itself is decided in `symbols.rs`, as the premise passage above now states. No pair,
/// verdict or count kink reads changes in this file.
/// kk:t493 scope (k-rust 06c6cc63b5): 725e9a9a -> 73df16fb, `PinnedByInjectiveTotal`'s doc comment
/// only: krust reads no injectivity from `injective` anywhere (the row reaches no function written
/// without `anywhere`). No code changes, so no pair, verdict or count kink reads changes.
///
/// Converted (pins are no evidence, owner, 2026-11-28: a digest of k-rust text is a change
/// trigger, never evidence, and is never bumped; when a pin moves, its meaning is re-derived and
/// the digest is replaced by a probe through krust of the behaviour kink relies on). The digest
/// moved (73df16fb -> 50b6d3b4) at kk:t493's and kk:t801's default `injectivity-unless-equated`
/// and kk:t396's `constructors-unless-equated` (branch `krust-t493-injective`). In this file the
/// precondition check now also reports an executable equation headed by a constructor that some
/// equation heads (no free constructor under that default) as `ConstructorHeaded`, as it
/// reported one headed by a free constructor; the rest is comments. Beside it the symbol table
/// (`symbols.rs`) stops collapsing a total symbol whose `injective{}()` states its injectivity,
/// one no equation heads. Re-derived: what kink relies on of the check is that kink may count
/// kills through its verdict. `data_ends` admits ends only where the check leaves no finding,
/// and then distinct admitted ends differ in a model of the definition. kink's data judgement
/// records no reading of kk:t493, so that model must be one in every reading of the attribute
/// (a8, 2026-11-29: the load and confluence hold in every reading of kk:t493). A collapse of an
/// injective symbol no equation heads is a model under `attribute-only` and `unique-output` and
/// none under the injectivity readings, so the check may conclude nothing through one: where
/// nothing else can interpret the symbol on new arguments (its result sort a builtin carrier,
/// whose elements are fixed) a finding is left and no end is data, and elsewhere the attribute
/// may take data away but never adds any. Where an equation heads the symbol the attribute
/// states nothing beyond the equations, and the verdict is the one without it. These are probed
/// by [`an_injective_attribute_gains_no_data_through_the_check`], at a symbol of kk:t801's row
/// (a function written without `anywhere`) and of kk:t493's (written without `function`), and
/// the entry is dropped. The probe computes the facts as kink does, outside any reading scope,
/// where krust withholds every step that reads the default (the unifier's decomposition at an
/// injective symbol of kk:t493's row among them), so no overlap is joined or refuted through it.
/// The `ConstructorHeaded` widening only adds a decided finding, so it can take data away and
/// never add any; it is not probed here (the load refuses a hand-written executable equation at
/// a constructor, and an overload axiom at a constructor is the route that reaches it).
///
/// The probe's KORE is hand-written because kompile decides `injective{}()` itself.
#[test]
fn an_injective_attribute_gains_no_data_through_the_check() {
    use k_rust_backend::definition::BackendDefinition;
    use kink_native::data::{DataEnds, data_ends};
    // A definition where `g` is a data head (`anywhere`, `function`, `value-production`, one
    // executable equation `g(c) = d`), so an `E` can hold an application of it, and
    // `f : E -> result` is a total symbol declared `declared`, with `injective{}()` or not, beside
    // the sentences `axioms`.
    fn load(declared: &str, result: &str, injective: bool, axioms: &[String]) -> BackendDefinition {
        let attributes = if injective {
            format!("{declared}, injective{{}}()")
        } else {
            declared.to_owned()
        };
        let text = format!(
            r#"[]
            module MAIN
              hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
              sort SortE{{}} []
              symbol c{{}}() : SortE{{}} [constructor{{}}(), functional{{}}()]
              symbol d{{}}() : SortE{{}} [constructor{{}}(), functional{{}}()]
              symbol g{{}}(SortE{{}}) : SortE{{}} [anywhere{{}}(), function{{}}(), value-production{{}}()]
              symbol f{{}}(SortE{{}}) : {result} [{attributes}]
              {g}
              {axioms}
            endmodule []"#,
            g = equation("g", "SortE{}", "c{}()", "d{}()", "gc", true),
            axioms = axioms.join("\n"),
        );
        BackendDefinition::internalize(
            &k_rust::kore::parser::parse_definition(&text).unwrap(),
            "MAIN",
        )
        .unwrap()
    }
    // The data heads kink admits ends at in [`load`]'s definition, computed as kink computes
    // them (outside any reading scope); `None`: no end is data.
    fn data(
        declared: &str,
        result: &str,
        injective: bool,
        axioms: &[String],
    ) -> Option<Vec<String>> {
        let facts = DataFacts::of(&load(declared, result, injective, axioms), &[]);
        match data_ends(&facts) {
            DataEnds::Admitted(heads) => Some(heads.names().map(ToString::to_string).collect()),
            DataEnds::None => None,
        }
    }
    // `head(X0) = right` where `X0` is `pattern` of sort `E`, labelled `id`: an `anywhere` rule's
    // equation or a function's.
    fn equation(
        head: &str,
        result: &str,
        pattern: &str,
        right: &str,
        id: &str,
        anywhere: bool,
    ) -> String {
        let anywhere = if anywhere { ", anywhere{}()" } else { "" };
        format!(
            r#"axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortE{{}}, R}}(X0:SortE{{}}, {pattern}), \top{{R}}())),
                \equals{{{result}, R}}({head}{{}}(X0:SortE{{}}), \and{{{result}}}({right}, \top{{{result}}}())))
                [label{{}}("{id}"){anywhere}]"#
        )
    }
    on_a_big_stack(|| {
        let g = Some(vec!["g".to_owned()]);
        // `f`'s one value written as a sentence (F1), so that a symbol written without
        // `function{}()` has exactly one value; it heads no equation (`f` is on its right side).
        let one_value = |result: &str| {
            vec![format!(
                r"axiom{{R}} \exists{{R}}(V:{result}, \equals{{{result}, R}}(V:{result},
                    f{{}}(X:SortE{{}}))) []"
            )]
        };
        // `f` total in kk:t801's row (a function written without `anywhere`) and in kk:t493's (a
        // symbol written without `function`, its one value written), each row's default
        // `injectivity-unless-equated`.
        for (declared, axioms) in [
            (
                "function{}(), total{}()",
                Box::new(|_: &str| Vec::new()) as Box<dyn Fn(&str) -> _>,
            ),
            ("total{}()", Box::new(one_value)),
        ] {
            // An injective `f` into the builtin `Int` that no equation heads: in the injectivity
            // readings an `E` holding a new `g` application needs a value of `f` no other
            // argument has, and the check builds no such model (nor may it collapse `f` onto one
            // integer), so a finding is left and no end is data. Without the attribute `f` may
            // collapse and `g` is a data head: the control that keeps the first answer from
            // being vacuous.
            let int = axioms("SortInt{}");
            assert_eq!(
                data(declared, "SortInt{}", false, &int),
                g,
                "{declared}: control"
            );
            assert_eq!(
                data(declared, "SortInt{}", true, &int),
                None,
                "{declared}: an unequated injective total symbol into a builtin carrier leaves no \
                 end data"
            );
            // Into a sort the model can extend (`E` itself) the attribute may take data away,
            // never add any.
            let e = axioms("SortE{}");
            assert_eq!(
                data(declared, "SortE{}", false, &e),
                g,
                "{declared}: control"
            );
            let injective = data(declared, "SortE{}", true, &e);
            assert!(
                injective.as_ref().is_none_or(|heads| heads
                    .iter()
                    .all(|head| g.as_ref().unwrap().contains(head))),
                "{declared}: {injective:?}"
            );
        }
        // `total{}()` alone, with no written one value, states none (kk:t397's row is about
        // `functional`; `total` alone is no sentence), so `f` may have no value on new arguments,
        // which every reading of the attribute allows (an empty application confuses nothing):
        // nothing needs a collapse, and the attribute adds no data.
        for result in ["SortInt{}", "SortE{}"] {
            assert_eq!(
                data("total{}()", result, false, &[]),
                g,
                "control into {result}"
            );
            let injective = data("total{}()", result, true, &[]);
            assert!(
                injective.as_ref().is_none_or(|heads| heads
                    .iter()
                    .all(|head| g.as_ref().unwrap().contains(head))),
                "partial into {result}: {injective:?}"
            );
        }
        // Equated: `f(c)` and `f(d)` are one element, kk:t493's own case. The attribute states
        // nothing beyond `f`'s equations, so the verdict is the one without it, which has data.
        for (result, value) in [
            ("SortInt{}", r#"\dv{SortInt{}}("0")"#),
            ("SortE{}", "c{}()"),
        ] {
            let declared = "function{}(), total{}()";
            let axioms = [
                equation("f", result, "c{}()", value, "fc", false),
                equation("f", result, "d{}()", value, "fd", false),
            ];
            assert_eq!(
                data(declared, result, false, &axioms),
                g,
                "control into {result}"
            );
            assert_eq!(
                data(declared, result, true, &axioms),
                g,
                "an equated `f` into {result}"
            );
        }
    });
}

/// The taint closure (`confluence/closure.rs`): `taintable`, which with `certified_root` decides
/// the early return the probe head turns off (an equation head is taintable), by digest (re-pin
/// R0c-fix-4, R0c-fix-3 review minor 4). Re-pin KS-08c: d6fa4b4c -> 37bed07e, the same syntax-only
/// change of its sort patterns as `CONFLUENCE_RS`. fz26 phase-8 FZ-EMPTYJOIN-WITNESS: 37bed07e ->
/// 13672570: the closure's equations include the witness equations of a pass that has them, which add
/// `SortReach` edges, and the documentation reads the claims' model with `R ∪ W`; `taintable` is
/// unchanged. fz26 phase-8 FZ-EMPTYJOIN-CLAIMS: 13672570 -> f436f6fa, documentation only: the
/// claims' model starts from a model with nonempty carriers, so a pair over a sort with no normal
/// form seeds like any other. KPLAIN (plain symbols): f436f6fa -> ef570c1c: `taintable` gains a
/// `HeadRole::Plain` arm that answers as `Uninterpreted` does, taintable when the symbol has no
/// hook; a plain symbol with a hook is refused at load unless it is `anywhere`, which makes it an
/// equation head, so every Plain head has no hook and is taintable. The symbols that are Plain
/// now (`total` alone, before Total) had the roles `Function { declared: false, .. }` or
/// `Uninterpreted`, which answered the same, so taint is the same or greater and kink can only
/// refuse more. The test-only revision-two reader (`revision_two_reading`, under the switch
/// `collapse_every_total`) reads `is_total_function()`, reached only under `HeadRole::Function`,
/// where it equals the old comparison, so its answer is unchanged. Beside them an import.
/// t491 (kk:t493 unique-output): ef570c1c -> bdf8589e: `SortReach`'s doc names a total
/// algebraic or residual symbol into a hooked sort as pinned, no longer a total injective one,
/// and the test-only `revision_two_reading` (switch `collapse_every_total`) drops its injective
/// total case and its `definition` argument. Outside k-rust's own tests every switch is off
/// (`switches::active` is `Switches::default()` under `cfg(not(test))`), so the edges kink's
/// check reads come from `on_new_arguments` as before, and its verdicts are unchanged here.
/// kk:t493 scope (k-rust 06c6cc63b5): bdf8589e -> 02cf3307, the test-only `revision_two_reading`'s
/// doc comment only, saying krust reads `injective` as injectivity nowhere. No code changes.
///
/// Converted (pins are no evidence, the standing decision above): the closure's digest moved
/// (02cf3307 -> b570e264) on the same branch, the test-only `revision_two_reading`'s doc comment
/// only; `taintable` and the sort reach are unchanged. Re-derived: what kink relies on of the
/// closure is that an equation head is taintable, so that kink's probe head turns the early
/// return off and the check classifies every pair, which
/// [`the_probe_head_makes_k_rust_check_every_pair`] and
/// [`the_probe_head_makes_k_rust_classify_self_pairs`] probe, and that a symbol the model can
/// neither collapse nor extend leaves a finding, which
/// [`an_injective_attribute_gains_no_data_through_the_check`] probes. The entry is dropped.
///
/// A re-pin that changes the premise text or the check's driver needs the consistency check
/// (and its probe head) read again against it.
#[test]
fn the_premise_k_rust_documents_is_pinned() {
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(root().join("../Cargo.toml")).unwrap()).unwrap();
    // kink is a part of k-rust's workspace (merge packet M-1): the manifest is k-rust's root one.
    let backend = root().join("..").join(
        manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
            .as_str()
            .expect("k-rust-backend is a path dependency"),
    );
    let k_rust = backend.join("../..");
    passage::assert_pinned(&k_rust, &PREMISE_PASSAGES);
}

/// Re-pin R0c-fix-4 (R0c-fix-3 review minor 4): the probe head makes k-rust classify a
/// definition's self pairs. `r0c/mapfun.k`'s `f((_K |-> V) _R) => V *Int 0` matches one map in
/// several ways and its result reads `V`; the definition declares no equation head, so without
/// the probe k-rust classifies no pair (no self pair counted, none reported), and with it the
/// self pair is reported. Inner pairs need no such test: an inner pair of two declared functions
/// needs a function symbol below the root of a left-hand side, which k-rust refuses to compile
/// (`r0c/inner.k`), and every other inner pair in a definition without an equation head or a
/// withdrawable overloaded symbol has an equation indexed at a constructor, an injection, a
/// collection or a variable, a precondition row k-rust reports before its early return. kink
/// reads such a row as refusing (`check`) when its equation is checked or the row names no
/// equation, and an `IndexedAt` row always; a constructor-headed or injection-headed row of an
/// unchecked equation does not refuse. k-rust classifies no overlap of such an equation
/// (`confluence.rs` `check_detached`), so one below the root of a checked equation's left-hand
/// side would be neither classified nor refused: a residual k-rust reading, like the unverified
/// DomainValue/And index (R0c-fix-4 deviations 2), which no K source is known to give (re-pin
/// R0-tail, R0c-fix-4 review minor 3).
#[test]
fn the_probe_head_makes_k_rust_classify_self_pairs() {
    on_a_big_stack(|| {
        let compiled = r0c("mapfun").compile_baseline().unwrap();
        let plain = kink_native::census::internalize(&compiled)
            .unwrap()
            .value_claims_in_scope(CheckScope::All);
        // Re-pin probe P-1 (k-rust 58720d2e5; KINK-20/1, head d9e62128f, merge 879fce1cc, which
        // loads head-free definitions): without the probe head
        // `CheckScope::All` now pairs 10 (0 at 501f18b9), counts the self pair's several matches
        // and reports it; the probe head stays and gives the same verdict below.
        assert_eq!(plain.counts().pairs, 10);
        assert_eq!(plain.counts().several_matches, 1);
        assert_eq!(plain.unjoined().len(), 1, "{:?}", plain.unjoined());
        let Err(Inconsistency::Unjoined(pairs)) = check_heads(&compiled, None) else {
            panic!("the probe head classifies the self pair")
        };
        // The self pair is left open (`Unresolved(SeveralMatches)`): the check notes that the
        // result reads a variable whose value the matching chooses, and shows no two matchings
        // of one subject that give different results, so it is not shown to differ.
        assert!(
            pairs.iter().any(|pair| pair.first == "MAPFUN.f"
                && pair.second == "MAPFUN.f"
                && pair.reason.contains("several ways")
                && !pair.differs),
            "{pairs:?}"
        );
        assert!(!Inconsistency::Unjoined(pairs).differs());
        let refused = r0c("inner")
            .compile_baseline()
            .expect_err("a function symbol below the root");
        assert!(
            format!("{refused:?}").contains("below the root"),
            "{refused:?}"
        );
    });
}

/// A pair is shown to differ only for the reasons that state two different values where both
/// equations apply: the join reached two different terms, or the `ensures` differ, also over a
/// sort with no normal form (every model has an element of it, at which both equations hold).
/// Every other reason is an answer short of a decision or a report on one equation.
#[test]
fn a_pair_differs_only_for_the_reasons_that_show_two_values() {
    let name = |text: &str| -> k_rust_backend::term::Name { text.into() };
    let over = |reason: UnjoinedReason| UnjoinedReason::UninhabitedSort {
        sort: name("SortS"),
        reason: Box::new(reason),
    };
    let shown = [
        UnjoinedReason::DifferentResults,
        UnjoinedReason::EnsuresDiffer,
    ];
    let open = [
        UnjoinedReason::JoinBudget,
        UnjoinedReason::JoinRefused,
        UnjoinedReason::ConditionOpen,
        UnjoinedReason::Unresolved(UnresolvedShape::SeveralMatches),
        UnjoinedReason::UnboundResultVariables,
        UnjoinedReason::ComputedBelowRoot(name("Lblf")),
        UnjoinedReason::UnsupportedRightHandSide,
        UnjoinedReason::UnmodelledHook(name("INT.add")),
        UnjoinedReason::OpenLiteral("1".into()),
    ];
    for reason in shown {
        assert!(differs(&reason), "{reason:?}");
        assert!(differs(&over(reason.clone())), "{reason:?}");
    }
    for reason in open {
        assert!(!differs(&reason), "{reason:?}");
        assert!(!differs(&over(reason.clone())), "{reason:?}");
    }
}

/// A mutant is refused as `inconsistent-mutant` when some pair differs and as
/// `consistency-open` otherwise ([`Inconsistency::differs`]); an unchecked mutant shows no pair
/// to differ, and its one recorded entry says so. A pair's record carries `differs`.
#[test]
fn an_inconsistency_differs_when_some_pair_differs() {
    let pair = |reason: &str, differs: bool| UnjoinedEquations {
        first: "M.a".into(),
        second: "M.b".into(),
        position: Vec::new(),
        reason: reason.into(),
        differs,
    };
    let open = pair(
        "the conditions are neither refuted nor enough to join",
        false,
    );
    let shown = pair("the two reducts reach different terms", true);
    assert!(!Inconsistency::Unjoined(vec![open.clone()]).differs());
    assert!(Inconsistency::Unjoined(vec![open.clone(), shown.clone()]).differs());
    let unchecked = Inconsistency::Unchecked("no load".into());
    assert!(!unchecked.differs());
    assert!(unchecked.pairs().iter().all(|pair| !pair.differs));
    assert_eq!(open.value()["differs"], false);
    assert_eq!(shown.value()["differs"], true);
}

/// `r0c/owise.k`'s `drop-owise` on `fother`: `f(_) => 2` joins `f(0) => 1`'s priority group.
/// Neither has a `requires`, so the conjunction at the overlap `f(0)` is `\top` and the join
/// ends in the integers 1 and 2, distinct in every model: the check shows the pair to differ
/// (`DifferentResults`), and the mutant stays `inconsistent-mutant`.
#[test]
fn a_dropped_owise_beside_another_value_is_shown_to_differ() {
    on_a_big_stack(|| {
        let validator = r0c("owise");
        let baseline = validator.baseline();
        let at = support::rule(baseline, "OWISE.fother");
        let expected = baseline
            .sentence(&at)
            .and_then(|sentence| {
                sentence
                    .attributes()
                    .value(k_rust::definition::AttributeKey::Owise)
            })
            .expect("an owise rule")
            .clone();
        let patch = Patch::new(vec![Edit::RemoveAttribute {
            at,
            key: "owise".into(),
            expected,
        }])
        .unwrap();
        let (side, affected) = claim_free(&validator, &patch);
        let Err(inconsistency) = check_heads(&side, affected.as_ref()) else {
            panic!("the pair fzero/fother does not join")
        };
        let pairs = inconsistency.pairs();
        assert!(
            pairs.iter().any(|pair| {
                let mut names = [pair.first.as_str(), pair.second.as_str()];
                names.sort_unstable();
                names == ["OWISE.fother", "OWISE.fzero"] && pair.differs
            }),
            "{pairs:?}"
        );
        assert!(inconsistency.differs());
    });
}

/// `testdata/flow/overlap`'s `pos-widened`: `pos` widened to `I >=Int -5` beside
/// `neg`'s `I <Int 0`. As on `r0c/nomatch.k`, the reducts 1 and -1 are distinct integers and
/// both guards hold at -1, so the mutant has no model; but the check neither refutes the
/// conjunction of the two `requires` nor shows it to hold on every instance, so it reports
/// `ConditionOpen` and shows no pair to differ: the mutant is `consistency-open`.
#[test]
fn a_widened_guard_whose_overlap_the_check_leaves_open_is_not_shown_to_differ() {
    on_a_big_stack(|| {
        let validator = NativeValidator::bind(
            support::load_path(&root().join("testdata/flow/overlap/overlap.k"), "OVERLAP"),
            CompileOptions::default(),
        );
        let (side, affected) = guard_mutant(&validator, "OVERLAP.pos", "-5");
        let Err(inconsistency) = check_heads(&side, affected.as_ref()) else {
            panic!("the pair pos/neg does not join")
        };
        let pairs = inconsistency.pairs();
        assert!(
            pairs.iter().any(|pair| {
                let mut names = [pair.first.as_str(), pair.second.as_str()];
                names.sort_unstable();
                names == ["OVERLAP.neg", "OVERLAP.pos"]
            }),
            "{pairs:?}"
        );
        assert!(pairs.iter().all(|pair| !pair.differs), "{pairs:?}");
        assert!(!inconsistency.differs());
    });
}

mod kink_tier {
    use super::*;

    /// Re-pin R0c-fix-4: the source reading is a fail-closed cross-check of the compiled
    /// definitions. On `r0c/cfgf.k`, `fpos` (`[[ f(I) => 1 ]] <k> _ </k>`) compiles to an equation of
    /// `f`; a source reading that redefines nothing (as kink-patch read such a rule at 25e229e) is
    /// contradicted by the compiled equation of the touched sentence, so the effect is unread. With
    /// kink-patch's reading (`f` redefined) the mutant is read and refused as inconsistent, and the
    /// compiled diff alone (an empty source reading that touches no sentence) still checks `f`.
    #[test]
    #[ignore = "kink"]
    fn a_compiled_equation_of_a_touched_sentence_must_be_redefined() {
        on_a_big_stack(|| {
            let validator = r0c("cfgf");
            let baseline = validator.baseline();
            let compiled = validator.compile_baseline().unwrap();
            let equations = CompiledEquations::of(&compiled).unwrap();
            let baseline_facts = facts(&compiled);
            let rule = support::rule(baseline, "CFGF.fpos");
            let at = TermRef::new(rule.clone(), [1, 1]);
            let expected = baseline.term(&at).expect("the guard literal").clone();
            let patch = Patch::new(vec![Edit::ReplaceTerm {
                at,
                expected,
                replacement: Term::Token {
                    token: "-5".into(),
                    sort: Sort::new("Int"),
                },
            }])
            .unwrap();
            let support = ClaimSupport::new(baseline);
            let effect = support.effect(baseline, &patch).unwrap();
            assert_eq!(effect.redefined, Some(BTreeSet::from(["f".to_owned()])));
            let side = validator
                .validate(support.withdraw(baseline, &patch).unwrap().patch().unwrap())
                .unwrap();
            let misread = SourceEffect {
                redefined: Some(BTreeSet::new()),
                affected: Some(BTreeSet::new()),
                touched: effect.touched.clone(),
                unimported: BTreeSet::new(),
            };
            let Err(MutantFailure::UnreadEquations(unread)) =
                admit_mutant(&equations, &baseline_facts, &side, &misread)
            else {
                panic!("the compiled equation of fpos is unread")
            };
            assert!(
                unread.iter().any(|equation| equation.head == "Lblf"
                    && equation.equation == "CFGF.fpos"
                    && equation.origin == Some(SentenceOrigin::Baseline(rule.clone()))),
                "{unread:?}"
            );
            assert!(matches!(
                admit_mutant(&equations, &baseline_facts, &side, &effect),
                Err(MutantFailure::Inconsistent(Inconsistency::Unjoined(_)))
            ));
            let compiled_only = SourceEffect {
                redefined: Some(BTreeSet::new()),
                affected: Some(BTreeSet::new()),
                touched: BTreeSet::new(),
                unimported: BTreeSet::new(),
            };
            assert!(matches!(
                admit_mutant(&equations, &baseline_facts, &side, &compiled_only),
                Err(MutantFailure::Inconsistent(Inconsistency::Unjoined(_)))
            ));
            // The baseline against itself changes nothing and is admitted with nothing checked.
            let none =
                admit_mutant(&equations, &baseline_facts, &compiled, &compiled_only).unwrap();
            assert!(none.changed.is_empty(), "{none:?}");
            assert_eq!(none.checked, Some(BTreeSet::new()));
        });
    }

    /// Only the pairs of the symbols the edit can change are read: the baseline's own equations stay
    /// a trusted premise. The baseline's guards are complementary, so its pair is refuted.
    #[test]
    #[ignore = "kink"]
    fn the_check_reads_the_heads_the_edit_can_change() {
        on_a_big_stack(|| {
            let validator = nomatch();
            let compiled = validator.compile_baseline().unwrap();
            assert_eq!(check_heads(&compiled, None), Ok(()));
            let (side, _) = guard_mutant(&validator, "NOMATCH.fneg", "5");
            assert_eq!(check_heads(&side, Some(&BTreeSet::new())), Ok(()));
            assert_eq!(
                check_heads(&side, Some(&BTreeSet::from(["go".to_owned()]))),
                Ok(())
            );
            assert!(check_heads(&side, Some(&BTreeSet::from(["f".to_owned()]))).is_err());
        });
    }

    /// The claim-free mutant of `patch` on `validator`'s baseline, with kink-patch's source
    /// reading of its effect.
    fn claim_free(
        validator: &NativeValidator,
        patch: &Patch,
    ) -> (ValidatedDefinition, SourceEffect) {
        let baseline = validator.baseline();
        let support = ClaimSupport::new(baseline);
        let withdrawal = support.withdraw(baseline, patch).unwrap();
        let side = validator
            .validate(withdrawal.patch().unwrap_or(patch))
            .unwrap();
        (side, support.effect(baseline, patch).unwrap())
    }

    /// The canonical text of each witness of `facts` (its unique id).
    fn witnesses(facts: &DataFacts) -> Vec<String> {
        facts
            .witnesses()
            .iter()
            .map(|rule| rule.attributes.unique_id.clone())
            .collect()
    }

    const IB_WITNESS: &str = "witness Lblib{}(inj{SortE{}, SortB{}}(VarWitness0:SortE{})) => \
                              inj{SortE{}, SortB{}}(VarWitness0:SortE{})";
    const IC_WITNESS: &str = "witness Lblic{}(inj{SortE{}, SortC{}}(VarWitness0:SortE{})) => \
                              inj{SortE{}, SortC{}}(VarWitness0:SortE{})";

    /// fz26 KINK-WITNESS: a head whose witnesses differ from the baseline's is changed. On
    /// `r0c/witness.k` the full check joins `s`'s and `t`'s pairs through `ib`'s witness, which
    /// `s`'s pair proposes from `da`'s `owise`, and `s2`'s through `ic`'s. Deleting `daowise` takes
    /// `ib`'s witness away; `ic`'s keeps the pass adopted, so the adopted pass does not flip.
    /// Neither the compiled diff (`da`) nor the source reading reaches `t`, whose pair is now not
    /// joined: only the witness diff (`ib`, which `t`'s equation applies) checks it, and the
    /// mutant is refused naming it. Before the diff, the mutant was admitted (fail at base).
    #[test]
    #[ignore = "kink"]
    fn a_head_whose_witnesses_differ_is_checked_where_it_is_reached() {
        on_a_big_stack(|| {
            let validator = r0c("witness");
            let baseline = validator.baseline();
            let compiled = validator.compile_baseline().unwrap();
            let equations = CompiledEquations::of(&compiled).unwrap();
            let baseline_facts = facts(&compiled);
            assert!(baseline_facts.witness_pass_adopted());
            assert_eq!(witnesses(&baseline_facts), [IB_WITNESS, IC_WITNESS]);
            assert!(baseline_facts.has_data(), "{:?}", baseline_facts.findings());

            let patch = Patch::new(vec![Edit::DeleteSentence {
                at: support::rule(baseline, "WITNESS.daowise"),
            }])
            .unwrap();
            let (side, effect) = claim_free(&validator, &patch);
            let source = effect.affected.clone().expect("a known source reading");
            assert!(
                !source.contains("t") && !source.contains("ib"),
                "{source:?}"
            );
            let mutant_facts = facts(&side);
            assert!(mutant_facts.witness_pass_adopted());
            assert_eq!(witnesses(&mutant_facts), [IC_WITNESS]);

            let Err(MutantFailure::Inconsistent(Inconsistency::Unjoined(pairs))) =
                admit_mutant(&equations, &baseline_facts, &side, &effect)
            else {
                panic!("t's pair is checked through ib's witness and refused")
            };
            assert_eq!(
                pairs
                    .iter()
                    .map(|pair| (pair.first.as_str(), pair.second.as_str()))
                    .collect::<Vec<_>>(),
                [("WITNESS.tb", "WITNESS.te")],
                "{pairs:?}"
            );
        });
    }

    /// fz26 KINK-WITNESS (design P7-EMPTYJOIN review B2 and R2-S3): a flip of the pass the full
    /// check adopts checks every head, and the mutant is refused as inconsistent at admission,
    /// before the mutant-findings comparison. On `r0c/witflip.k` the second pass is adopted (`s`'s
    /// and `m`'s pairs join through `ib`'s witness). Editing `mid`'s right-hand side to `g(X)` (a
    /// declared partial function with no equation) makes `m`'s pair join in the first pass only,
    /// so the mutant's check keeps its first pass, where `s`'s pair is not joined: the mutant is
    /// refused naming `s`'s pair. Read back the other way (the mutant as the baseline, the
    /// baseline as its mutant), the flip checks every head (`checked` is `None`) although the
    /// source reading names only `m`, and with nothing unjoined the side is admitted.
    #[test]
    #[ignore = "kink"]
    fn a_flip_of_the_adopted_pass_checks_every_head() {
        on_a_big_stack(|| {
            let validator = r0c("witflip");
            let baseline = validator.baseline();
            let compiled = validator.compile_baseline().unwrap();
            let equations = CompiledEquations::of(&compiled).unwrap();
            let baseline_facts = facts(&compiled);
            assert!(baseline_facts.witness_pass_adopted());
            assert_eq!(witnesses(&baseline_facts), [IB_WITNESS]);
            assert!(baseline_facts.has_data(), "{:?}", baseline_facts.findings());

            // `mib`'s right-hand side is `ib(X)`: the same argument under `g`.
            let ib = baseline
                .term(&TermRef::new(
                    support::rule(baseline, "WITFLIP.mib"),
                    [0, 1],
                ))
                .unwrap()
                .clone();
            let Term::Apply { arguments, .. } = ib.unannotated() else {
                panic!("{ib}")
            };
            let at = TermRef::new(support::rule(baseline, "WITFLIP.mid"), [0, 1]);
            let expected = baseline.term(&at).unwrap().clone();
            let patch = Patch::new(vec![Edit::ReplaceTerm {
                at,
                expected,
                replacement: Term::Apply {
                    label: Label::new("g"),
                    arguments: arguments.clone(),
                },
            }])
            .unwrap();
            let (side, effect) = claim_free(&validator, &patch);
            let mutant_facts = facts(&side);
            assert!(!mutant_facts.witness_pass_adopted());
            assert!(witnesses(&mutant_facts).is_empty());

            let Err(MutantFailure::Inconsistent(Inconsistency::Unjoined(pairs))) =
                admit_mutant(&equations, &baseline_facts, &side, &effect)
            else {
                panic!("the flip is refused as inconsistent")
            };
            assert_eq!(
                pairs
                    .iter()
                    .map(|pair| (pair.first.as_str(), pair.second.as_str()))
                    .collect::<Vec<_>>(),
                [("WITFLIP.sa", "WITFLIP.sb")],
                "{pairs:?}"
            );

            let back = SourceEffect {
                redefined: None,
                affected: Some(BTreeSet::from(["m".to_owned()])),
                touched: BTreeSet::new(),
                unimported: BTreeSet::new(),
            };
            let admitted = admit_mutant(
                &CompiledEquations::of(&side).unwrap(),
                &mutant_facts,
                &compiled,
                &back,
            )
            .unwrap();
            assert_eq!(admitted.checked, None, "{admitted:?}");
            assert_eq!(
                admitted.changed,
                BTreeSet::from(["Lblib".to_owned(), "Lblm".to_owned()])
            );
        });
    }
}

/// PJ-34 U34f: a fresh constructor inserted over a definition that imports the prelude has a
/// source reading known symbol by symbol (`SourceEffect::affected` is `Some`, where it was `None`,
/// every symbol), so the admission reads it: every affected symbol is one of the compiled
/// mutant's, the inserted production gives no compiled equation it does not explain, and the
/// claim-free mutant is admitted.
#[test]
fn an_inserted_constructor_is_admitted_on_its_source_reading() {
    use k_rust::definition::{Attributes, ProductionItem, Sentence};
    use kink_patch::InsertPosition;

    on_a_big_stack(|| {
        let baseline =
            support::load_path(&support::dir().join("insertion/insertion.k"), "INSERTION");
        let validator = NativeValidator::bind(baseline, CompileOptions::default());
        let compiled = validator.compile_baseline().unwrap();
        let baseline = validator.baseline();
        let patch = Patch::new(vec![Edit::InsertSentence {
            position: InsertPosition::ModuleEnd("INSERTION-SYNTAX".to_owned()),
            ordinal: 0,
            sentence: Sentence::Production {
                label: Some(Label::new("w")),
                parameters: Vec::new(),
                sort: Sort::new("Val"),
                items: vec![
                    ProductionItem::Terminal("w".to_owned()),
                    ProductionItem::Terminal("(".to_owned()),
                    ProductionItem::NonTerminal {
                        sort: Sort::new("Val"),
                        name: None,
                    },
                    ProductionItem::Terminal(")".to_owned()),
                ],
                attributes: Attributes::default(),
            },
        }])
        .unwrap();
        let support = ClaimSupport::new(baseline);
        let withdrawal = support.withdraw(baseline, &patch).unwrap();
        assert!(withdrawal.trusted(), "{:?}", withdrawal.unsupported);
        let effect = support.effect(baseline, &patch).unwrap();
        let affected = effect.affected.as_ref().expect("known symbol by symbol");
        assert!(affected.contains("depth") && !affected.contains("twice"));
        let mutant = validator
            .validate(withdrawal.patch().expect("claims are withdrawn"))
            .unwrap();
        let admitted = admit_mutant(
            &CompiledEquations::of(&compiled).unwrap(),
            &facts(&compiled),
            &mutant,
            &effect,
        )
        .unwrap();
        let checked = admitted
            .checked
            .expect("the heads read by the source reading");
        assert!(checked.contains(&k_rust::kast::identifier::encode_label("depth")));
        // FX2 (U34h Q1): an affected label the compiled definition has no symbol for is left out
        // of the checked heads only where the source reading states it is declared only outside
        // the main module's import closure (`unimported`); any other refuses, and a compiled
        // label stated `unimported` is still checked.
        let with = |unimported: &[&str]| SourceEffect {
            affected: Some(
                affected
                    .iter()
                    .cloned()
                    .chain(["initNowhereCell".to_owned()])
                    .collect(),
            ),
            unimported: unimported.iter().map(|label| (*label).to_owned()).collect(),
            ..effect.clone()
        };
        let admit = |source: &SourceEffect| {
            admit_mutant(
                &CompiledEquations::of(&compiled).unwrap(),
                &facts(&compiled),
                &mutant,
                source,
            )
        };
        let Err(MutantFailure::Inconsistent(Inconsistency::Unchecked(why))) = admit(&with(&[]))
        else {
            panic!("a head the compiled definition lacks refuses");
        };
        assert!(
            why.contains("not symbols of the compiled definition"),
            "{why}"
        );
        let dropped = admit(&with(&["initNowhereCell", "depth"]))
            .unwrap()
            .checked
            .expect("the heads read by the source reading");
        assert_eq!(dropped, checked);
    });
}

/// The compiled definition of the K text `source`, main module `module`.
fn compiled_text(name: &str, source: &str, module: &str) -> ValidatedDefinition {
    use k_rust::{builtin, outer::ResolvedSource};
    let baseline = kink_patch::Baseline::load(
        ResolvedSource::new(name, source),
        module,
        None,
        &mut |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| format!("not embedded: {required}"))
        },
        &support::options(),
    )
    .unwrap();
    NativeValidator::bind(baseline, CompileOptions::default())
        .compile_baseline()
        .unwrap()
}

/// The plain-symbol withhold (`kink_native::plain`) refuses a mutant whose loaded definition
/// declares a plain symbol no written sentence states to have one value, before anything else is
/// read: a KORE mutant that drops `function{}()` and keeps `total{}()` makes `Lblf` such a
/// symbol, and it is `PlainOneValue`, naming `Lblf` alone. With `function{}()` kept, or with a
/// written one-value sentence (form F1) of `Lblf`, the withhold refuses nothing. (kompile gives
/// every equation head `function{}()`, so the class comes from hand-written KORE; the check reads
/// only the loaded definition, here internalized from such a text.)
#[test]
fn a_mutant_with_a_plain_symbol_without_a_one_value_sentence_is_refused() {
    use k_rust_backend::definition::BackendDefinition;
    on_a_big_stack(|| {
        let free = compiled_text(
            "free.k",
            r"
            module FREE
              imports INT
              syntax S ::= mk(Int) [symbol(mk)]
            endmodule
            ",
            "FREE",
        );
        let equations = CompiledEquations::of(&free).unwrap();
        let baseline_facts = facts(&free);
        let admit = |declaration: &str, axioms: &str| {
            let text = format!(
                "[]\nmodule MAIN\n  sort SortNat{{}} []\n  \
                 symbol Lblz{{}}() : SortNat{{}} [constructor{{}}()]\n  \
                 symbol Lblf{{}}(SortNat{{}}) : SortNat{{}} [{declaration}]\n  \
                 {axioms}\nendmodule []\n"
            );
            let definition = BackendDefinition::internalize(
                &k_rust::kore::parser::parse_definition(&text).unwrap(),
                "MAIN",
            )
            .unwrap();
            let facts = DataFacts::of(&definition, &[]);
            kink_native::consistency::admit_mutant_with(
                &equations,
                &baseline_facts,
                &free,
                &SourceEffect::default(),
                &definition,
                &facts,
            )
        };
        assert_eq!(
            admit("total{}()", ""),
            Err(MutantFailure::PlainOneValue(vec!["Lblf".to_owned()]))
        );
        let one_value = r"axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(V:SortNat{},
            Lblf{}(X:SortNat{}))) []";
        for (declaration, axioms) in [("function{}(), total{}()", ""), ("total{}()", one_value)] {
            assert!(
                !matches!(
                    admit(declaration, axioms),
                    Err(MutantFailure::PlainOneValue(_))
                ),
                "{declaration} {axioms}"
            );
        }
    });
}
