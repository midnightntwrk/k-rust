//! A proof reports the provided hooks it evaluated (`ProofResult::provided_hooks`): the hooks
//! the default table serves through `KRYPTO`'s provider whose values the verdict read, each by its
//! entry's name, and none whose application the proof left unevaluated.

use k_rust_backend::{
    definition::BackendDefinition,
    evaluation::{EvaluationMode, with_evaluation},
    proof::{ProofOptions, ProofResult, ProofStatus, prove_claim},
    provided_hooks::ProvidedHooks,
    smt::NoSolver,
};
use k_rust_kore::kore::parser::parse_definition;

/// Each provided application is written in a rule's right side over the rule's variable, so it
/// is ground only in a state of the proof: the definition's load evaluates none of them.
const FIXTURE: &str = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  sort SortS{} []
  hooked-symbol keccak{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.keccak256")]
  hooked-symbol hashKeccak{}(SortBytes{}) : SortString{}
    [function{}(), hook{}("HASH.keccak256")]
  hooked-symbol rec{}(SortBytes{}, SortInt{}, SortBytes{}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("KRYPTO.ecdsaRecover")]
  symbol hashing{}(SortBytes{}) : SortS{} [constructor{}()]
  symbol aliasHashing{}(SortBytes{}) : SortS{} [constructor{}()]
  symbol digest{}(SortString{}) : SortS{} [constructor{}()]
  symbol recovering{}(SortBytes{}) : SortS{} [constructor{}()]
  symbol recovered{}(SortBytes{}) : SortS{} [constructor{}()]
  symbol start{}() : SortS{} [constructor{}()]
  symbol done{}() : SortS{} [constructor{}()]
  alias weakAlwaysFinally{S}(S) : S where weakAlwaysFinally{S}(@X:S) := @X:S []
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(hashing{}(B:SortBytes{}), \top{SortS{}}()),
    digest{}(keccak{}(B:SortBytes{}))
  ) [label{}("hash")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(aliasHashing{}(B:SortBytes{}), \top{SortS{}}()),
    digest{}(hashKeccak{}(B:SortBytes{}))
  ) [label{}("alias-hash")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(recovering{}(B:SortBytes{}), \top{SortS{}}()),
    recovered{}(rec{}(B:SortBytes{}, \dv{SortInt{}}("29"), B:SortBytes{}, B:SortBytes{}))
  ) [label{}("recover")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(start{}(), \top{SortS{}}()),
    done{}()
  ) [label{}("plain")]
  claim{} \implies{SortS{}}(
    \and{SortS{}}(hashing{}(\dv{SortBytes{}}("")), \top{SortS{}}()),
    weakAlwaysFinally{SortS{}}(digest{}(
      \dv{SortString{}}("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
    ))
  ) [label{}("keccak-claim")]
  claim{} \implies{SortS{}}(
    \and{SortS{}}(aliasHashing{}(\dv{SortBytes{}}("")), \top{SortS{}}()),
    weakAlwaysFinally{SortS{}}(digest{}(
      \dv{SortString{}}("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
    ))
  ) [label{}("alias-keccak-claim")]
  claim{} \implies{SortS{}}(
    \and{SortS{}}(recovering{}(\dv{SortBytes{}}("")), \top{SortS{}}()),
    weakAlwaysFinally{SortS{}}(recovered{}(\dv{SortBytes{}}("")))
  ) [label{}("recover-claim")]
  claim{} \implies{SortS{}}(
    \and{SortS{}}(start{}(), \top{SortS{}}()),
    weakAlwaysFinally{SortS{}}(done{}())
  ) [label{}("plain-claim")]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("the fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture internalizes")
}

fn prove(definition: &BackendDefinition, label: &str) -> ProofResult {
    let claim = definition
        .reachability_claims()
        .iter()
        .find(|claim| claim.attributes.label.as_deref() == Some(label))
        .expect("the claim exists");
    prove_claim(definition, claim, &[], ProofOptions::default(), &NoSolver)
        .expect("the claim is proved")
}

fn names(names: &[&str]) -> ProvidedHooks {
    names.iter().map(|name| (*name).to_owned()).collect()
}

/// A proof that evaluates `keccak256` reports it, and an application of its alias reports the
/// entry's name.
#[test]
fn a_proof_evaluating_keccak_reports_it() {
    let definition = definition();
    for label in ["keccak-claim", "alias-keccak-claim"] {
        let result = prove(&definition, label);
        assert_eq!(result.status, ProofStatus::Proven, "{label}: {result:#?}");
        assert_eq!(
            result.provided_hooks,
            names(&["KRYPTO.keccak256"]),
            "{label}"
        );
    }
}

/// The record is the proof's: one claim proven twice on one definition, on one thread, reports
/// the same set each time, and a proof after it that evaluates no provided hook reports none.
#[test]
fn a_claim_proven_twice_reports_the_same_hooks_and_nothing_passes_to_the_next_proof() {
    let definition = definition();
    let first = prove(&definition, "keccak-claim");
    let second = prove(&definition, "keccak-claim");
    assert_eq!(first.provided_hooks, names(&["KRYPTO.keccak256"]));
    assert_eq!(first.provided_hooks, second.provided_hooks);
    let plain = prove(&definition, "plain-claim");
    assert_eq!(plain.provided_hooks, ProvidedHooks::new());
}

/// A failed ECDSA recovery's value (k-rust's pick, the empty `Bytes`) is one the definition leaves
/// open at a partial symbol: a proof withholds it, leaving the application unevaluated and of
/// unknown definedness, which every provider admits, so the proof reports no hook. An execution
/// takes the pick, and the same claim proven there reports the hook: the proof reaches the
/// application, and it is the withholding that is not recorded.
#[test]
fn a_withheld_ecdsa_failure_value_is_not_reported() {
    let definition = definition();
    let withheld = prove(&definition, "recover-claim");
    assert_eq!(
        withheld.provided_hooks,
        ProvidedHooks::new(),
        "{withheld:#?}"
    );
    let taken = with_evaluation(EvaluationMode::Execution, || {
        prove(&definition, "recover-claim")
    });
    assert_eq!(
        taken.provided_hooks,
        names(&["KRYPTO.ecdsaRecover"]),
        "{taken:#?}"
    );
}
