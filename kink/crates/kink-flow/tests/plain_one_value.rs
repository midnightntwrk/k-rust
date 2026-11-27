//! The plain-symbol withhold (kink-native `plain`): a specification that declares a plain symbol
//! no written sentence states to have one value is refused at stage `inputs`, reason
//! `plain-one-value`, naming the symbol; and a mutant that declares one is `not-admitted`, outside
//! the score.

use kink_flow::FlowManifest;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// `wrap` heads an `anywhere` rule whose right-hand side may be undefined (`/Int 0`), so its
/// declaration carries no `functional` and it is a plain symbol with no one-value sentence.
const PLAIN_K: &str = r"
module PLAIN
  imports INT
  syntax S ::= mk(Int) [symbol(mk)]
             | wrap(Int) [symbol(wrap)]
  rule wrap(X) => mk(X /Int 0) [anywhere]
endmodule
";

/// The same syntax without the `anywhere` rule: `wrap` is a constructor.
const FREE_K: &str = r"
module PLAIN
  imports INT
  syntax S ::= mk(Int) [symbol(mk)]
             | wrap(Int) [symbol(wrap)]
endmodule
";

/// A flow of `source` in a fresh directory under the target's temporary directory.
fn flow(name: &str, source: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-plain-one-value-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("plain.k"), source).unwrap();
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nentry = \"plain.k\"\nmain_module = \"PLAIN\"\n\n\
         [[program]]\nid = \"p\"\ntext = \"mk(1)\"\n",
    )
    .unwrap();
    dir.join("FLOW.toml")
}

/// The specification with a plain symbol and no one-value sentence is refused at `inputs`, its
/// detail naming the symbol, the k-rust ticket and the expiry; without the `anywhere` rule the
/// same syntax is not refused for it.
#[test]
fn a_plain_symbol_without_a_one_value_sentence_refuses_the_specification() {
    let manifest = FlowManifest::read(&flow("plain", PLAIN_K)).unwrap();
    let (record, admitted) = kink_flow::admit_spec(&manifest);
    assert!(admitted.is_none());
    let refusal = record.refusal.expect("the specification is refused");
    assert_eq!(
        (refusal.stage.as_str(), refusal.reason.as_str()),
        ("inputs", "plain-one-value"),
        "{}",
        refusal.detail
    );
    assert!(refusal.detail.contains("Lblwrap"), "{}", refusal.detail);
    assert!(!refusal.detail.contains("Lblmk"), "{}", refusal.detail);
    assert!(
        refusal.detail.contains("krust-plain-one-value-assumptions"),
        "{}",
        refusal.detail
    );

    let manifest = FlowManifest::read(&flow("free", FREE_K)).unwrap();
    let (record, _) = kink_flow::admit_spec(&manifest);
    assert_ne!(
        record
            .refusal
            .as_ref()
            .map(|refusal| refusal.reason.as_str()),
        Some("plain-one-value"),
        "{:?}",
        record.refusal
    );
}

/// A mutant refused by the withhold is `not-admitted` (outside the score, never killed or
/// survived), and its reason, the kebab case of the failure's name, has an action to take.
#[test]
fn a_plain_one_value_mutant_is_not_admitted() {
    let failure = kink_campaign::MutantScopeFailure::PlainOneValue;
    assert_eq!(failure.status(), kink_campaign::MutantStatus::NotAdmitted);
    assert_eq!(format!("{failure:?}"), "PlainOneValue");
    let action = kink_flow::report::action(
        "not-admitted",
        Some(kink_native::plain::PLAIN_ONE_VALUE_REASON),
    )
    .unwrap();
    assert!(
        action.contains("krust-plain-one-value-assumptions"),
        "{action}"
    );
}
