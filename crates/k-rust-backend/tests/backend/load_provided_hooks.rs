//! A definition's load reports the provided hooks its analyses evaluated
//! (`BackendDefinition::load_provided_hooks`), and every proof on the definition reports them with
//! its own (`ProofResult::provided_hooks`): the load's verdicts, which the proof reads without
//! evaluating them again, hold of the providers that gave those values.

use k_rust_backend::{
    definition::BackendDefinition,
    proof::{ProofOptions, ProofResult, ProofStatus, prove_claim},
    provided_hooks::ProvidedHooks,
    smt::NoSolver,
};
use k_rust_kore::kore::parser::parse_definition;

/// The rule `choose` holds `keccak256` of a literal in an operand of `#if` that its deciding
/// operand, a variable, may skip. `keccak` is declared partial, so the load's discharge of the
/// rule's definedness walks its right-hand side, and states the definedness of that operand by
/// folding it with the builtin hooks (`deferred::fold_hooks_or_keep`), which evaluates the
/// application on its literal: the load evaluates `KRYPTO.keccak256`. The claim `plain-claim`
/// rewrites `start` to `done`, whose terms hold no hooked application, so its proof evaluates
/// none.
fn fixture(with_choose: bool) -> String {
    let choose = if with_choose {
        r#"
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(choosing{}(C:SortBool{}), \top{SortS{}}()),
    digest{}(ite{}(C:SortBool{}, \dv{SortString{}}(""), keccak{}(\dv{SortBytes{}}(""))))
  ) [label{}("choose")]"#
    } else {
        ""
    };
    format!(
        r#"[]
module MAIN
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
  hooked-sort SortBytes{{}} [hook{{}}("BYTES.Bytes"), hasDomainValues{{}}()]
  sort SortS{{}} []
  hooked-symbol keccak{{}}(SortBytes{{}}) : SortString{{}} [function{{}}(), hook{{}}("KRYPTO.keccak256")]
  hooked-symbol ite{{}}(SortBool{{}}, SortString{{}}, SortString{{}}) : SortString{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
  symbol choosing{{}}(SortBool{{}}) : SortS{{}} [constructor{{}}()]
  symbol digest{{}}(SortString{{}}) : SortS{{}} [constructor{{}}()]
  symbol start{{}}() : SortS{{}} [constructor{{}}()]
  symbol done{{}}() : SortS{{}} [constructor{{}}()]
  alias weakAlwaysFinally{{S}}(S) : S where weakAlwaysFinally{{S}}(@X:S) := @X:S []{choose}
  axiom{{}} \rewrites{{SortS{{}}}}(
    \and{{SortS{{}}}}(start{{}}(), \top{{SortS{{}}}}()),
    done{{}}()
  ) [label{{}}("plain")]
  claim{{}} \implies{{SortS{{}}}}(
    \and{{SortS{{}}}}(start{{}}(), \top{{SortS{{}}}}()),
    weakAlwaysFinally{{SortS{{}}}}(done{{}}())
  ) [label{{}}("plain-claim")]
endmodule []"#
    )
}

fn definition(with_choose: bool) -> BackendDefinition {
    let syntax = parse_definition(&fixture(with_choose)).expect("the fixture parses");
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

/// The load whose discharge evaluates `keccak256` on a literal records it.
#[test]
fn a_load_whose_discharge_evaluates_keccak_records_it() {
    let definition = definition(true);
    assert_eq!(
        definition.load_provided_hooks(),
        &names(&["KRYPTO.keccak256"])
    );
}

/// A proof that evaluates no provided hook itself reports the hook its definition's load
/// evaluated, each time it is proven; on the definition without the rule, whose load evaluates
/// none, the same proof reports none, so the name is the load's.
#[test]
fn a_proof_reports_what_its_definitions_load_evaluated() {
    let loaded = definition(true);
    for _ in 0..2 {
        let result = prove(&loaded, "plain-claim");
        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert_eq!(result.provided_hooks, names(&["KRYPTO.keccak256"]));
    }
    let plain = definition(false);
    assert_eq!(plain.load_provided_hooks(), &ProvidedHooks::new());
    let result = prove(&plain, "plain-claim");
    assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
    assert_eq!(result.provided_hooks, ProvidedHooks::new());
}
