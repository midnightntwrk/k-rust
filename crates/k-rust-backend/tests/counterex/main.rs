//! Counterexample search for decided answers: a finite model of a text's theory where the answer
//! is false ([`engine`] for the encoding and its limits). A model found is a candidate wrong
//! value, printed with the sentences it satisfies; no model up to the bound is information only.
//!
//! The cases are the overload, convention and collection controls of krs/semantics/kore/native/
//! controls, each with the answer it ends with on main (its end.toml `[default_end]`) and, where
//! a fix changed it, the value the run reached before the fix (the end.toml argument's "What
//! kore.k reached before"). The tests are `#[ignore]`d: they are a research harness, run with
//! `cargo test -p k-rust-backend --features z3 --test counterex -- --ignored --nocapture`.

#![cfg(feature = "z3")]

mod census;
mod engine;
mod sweep;
mod sweep_krust;
mod validation;

use std::path::PathBuf;

use engine::{Answer, OverloadPick, Reading, Text, Theory, Verdict};
use k_rust_kore::kore::{
    ast::Pattern,
    parser::{parse_definition, parse_pattern, parse_sentence},
};

/// Every carrier has at most this many elements. The harness of the overload controls needs
/// five elements of SortTop in the written text's model (top of four elements of SortExp, and
/// fin), so a smaller bound would report no model where the end.toml argument writes one.
const BOUND: usize = 6;

const TIMEOUT_MS: u32 = 60_000;

const DEFAULT: Reading = Reading {
    overload: OverloadPick::OverloadEqual,
    attribute_laws: true,
    ..Reading::TODAY
};
const COVERED_ONLY: Reading = Reading {
    overload: OverloadPick::CoveredOnly,
    attribute_laws: true,
    ..Reading::TODAY
};
const NO_ATTRIBUTE_LAWS: Reading = Reading {
    overload: OverloadPick::CoveredOnly,
    attribute_laws: false,
    ..Reading::TODAY
};

fn control(dir: &str) -> (Text, Pattern) {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls")
        .join(dir);
    let source = std::fs::read_to_string(base.join(format!("{dir}.kore"))).expect("control text");
    let definition = parse_definition(&source).expect("control text parses");
    let module = definition.modules.last().expect("a module").name.clone();
    let start = std::fs::read_to_string(base.join("start.kore")).expect("control start");
    let start = parse_pattern(start.trim()).expect("start parses");
    (
        Text::load(&definition, &module).expect("text in scope"),
        start,
    )
}

fn finals(patterns: &[&str]) -> Answer {
    Answer::Finals(
        patterns
            .iter()
            .map(|p| parse_pattern(p).expect("final parses"))
            .collect(),
    )
}

fn extra(start: &Pattern, answer: &Answer) -> Vec<Pattern> {
    let mut out = vec![start.clone()];
    if let Answer::Finals(f) = answer {
        out.extend(f.iter().cloned());
    }
    out
}

/// Searches for a model of the theory where `answer` is false, and reports it.
fn falsify(
    label: &str,
    text: &Text,
    start: &Pattern,
    answer: &Answer,
    reading: Reading,
) -> Verdict {
    let patterns = extra(start, answer);
    let refs: Vec<&Pattern> = patterns.iter().collect();
    let theory = Theory::new(text, reading, BOUND, &refs).expect("theory encodes");
    let query = theory.negation(start, answer).expect("negation encodes");
    let verdict = theory.search(&query, TIMEOUT_MS);
    match &verdict {
        Verdict::Model(m) => eprintln!("[{label}] {reading:?}: MODEL falsifying {answer:?}\n{m}"),
        Verdict::NoModelUpTo(n) => {
            eprintln!("[{label}] {reading:?}: no model with carriers up to {n} (information only)")
        }
        Verdict::Unknown(why) => eprintln!("[{label}] {reading:?}: Z3 stopped: {why}"),
    }
    verdict
}

/// The overload controls whose run reached the start as its one final before the meet-closed
/// family was asked clean: the text's directory and the value reached.
const OLD_START_FINALS: [&str; 3] = [
    "c4955-ovlfix3-mirror-other-member-equated-nomodel",
    "c4956-ovlfix5-member-right-side-equated-nomodel",
    "c4958-ovlfix5-uncovered-member-equated-nomodel",
];

#[test]
#[ignore = "research harness"]
fn meet_closed_contrast_has_models_only_without_overload_equal() {
    let (text, start) = control("c4953-ovlfix2-meetclosed-general-outside-apart");
    // The text has a model under covered-only.
    assert!(falsify("contrast", &text, &start, &Answer::NoModel, COVERED_ONLY).is_model());
    // The method's boundary: under overload-equal g is injective at uncovered arguments with its
    // terms there apart from c, done, inj(key) and p's terms, an injection of a finite set into a
    // proper subset of itself, so no finite carrier satisfies the reading on any text of this
    // cluster, clean or not. The contrast above differs only in the pick.
    assert!(matches!(
        falsify("contrast", &text, &start, &Answer::NoModel, DEFAULT),
        Verdict::NoModelUpTo(_)
    ));
}

#[test]
#[ignore = "research harness"]
fn values_reached_before_the_fixes_are_falsified_under_covered_only() {
    for dir in OLD_START_FINALS {
        let (text, start) = control(dir);
        let old = Answer::Finals(vec![start.clone()]);
        // Under covered-only the written equations make the rule apply at the start, so a model
        // where the start is no final exists: the old value is falsified with a model.
        assert!(
            falsify(dir, &text, &start, &old, COVERED_ONLY).is_model(),
            "{dir}"
        );
        // Under overload-equal there is no finite model at all (the boundary above): nothing to
        // find, which is consistent with main's no-model answer and says nothing more.
        assert!(
            matches!(
                falsify(dir, &text, &start, &old, DEFAULT),
                Verdict::NoModelUpTo(_)
            ),
            "{dir}"
        );
        // The right value under covered-only, fin, gets no counterexample: the falsifier stays
        // quiet where the answer holds in every model.
        let right = finals(&["fin{}()"]);
        assert!(
            !falsify(dir, &text, &start, &right, COVERED_ONLY).is_model(),
            "{dir}"
        );
    }
}

/// A meet-closed family whose general member takes a sort of its own (Int and Key below Arg), so
/// that no member maps a sort into itself and overload-equal has finite models: the encoding of
/// that pick gets positive evidence here, which the overload controls cannot give.
const FINITE_FAMILY: &str = r#"[]
module FINITE-FAMILY
  sort SortInt{} []
  sort SortKey{} []
  sort SortArg{} []
  sort SortExp{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  symbol one{}() : SortInt{} [constructor{}(), functional{}()]
  symbol key{}() : SortKey{} [constructor{}(), functional{}()]
  symbol c{}() : SortExp{} [constructor{}(), functional{}()]
  symbol done{}() : SortExp{} [constructor{}(), functional{}()]
  symbol g{}(SortArg{}) : SortExp{} [constructor{}(), functional{}()]
  symbol p{}(SortInt{}) : SortExp{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(V:SortArg{}, \equals{SortArg{}, R}(V:SortArg{}, inj{SortInt{}, SortArg{}}(F:SortInt{}))) [subsort{SortInt{}, SortArg{}}()]
  axiom{R} \exists{R}(V:SortArg{}, \equals{SortArg{}, R}(V:SortArg{}, inj{SortKey{}, SortArg{}}(F:SortKey{}))) [subsort{SortKey{}, SortArg{}}()]
  axiom{R} \equals{SortExp{}, R}(g{}(inj{SortInt{}, SortArg{}}(X:SortInt{})), p{}(X:SortInt{})) [symbol-overload{}(g{}(), p{}())]
  axiom{} \not{SortExp{}}(\and{SortExp{}}(c{}(), done{}())) []
  sort SortTop{} []
  symbol top{}(SortExp{}) : SortTop{} [constructor{}(), functional{}()]
  symbol fin{}() : SortTop{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortTop{}}(top{}(p{}(X:SortInt{})), fin{}()) []
endmodule []
"#;

/// The family text, with `equation` added to its module when given.
fn finite_family(equation: Option<&str>) -> (Text, Pattern) {
    let mut definition = parse_definition(FINITE_FAMILY).expect("text parses");
    if let Some(equation) = equation {
        definition.modules[0]
            .sentences
            .push(parse_sentence(equation).expect("equation parses"));
    }
    let text = Text::load(&definition, "FINITE-FAMILY").expect("text in scope");
    (text, parse_pattern("top{}(c{}())").expect("start parses"))
}

#[test]
#[ignore = "research harness"]
fn overload_equal_on_a_family_with_finite_models() {
    let start_final = finals(&["top{}(c{}())"]);
    let fin = finals(&["fin{}()"]);
    // Clean: overload-equal has a model, and in every model p(one) is apart from c, so the start
    // is its one final; the encoding of the pick enforces that (no model where the rule applies).
    let (clean, start) = finite_family(None);
    let label = "finite family, clean";
    assert!(falsify(label, &clean, &start, &Answer::NoModel, DEFAULT).is_model());
    assert!(!falsify(label, &clean, &start, &start_final, DEFAULT).is_model());
    // The contrast differing only in the pick: under covered-only p(one) may be c.
    assert!(falsify(label, &clean, &start, &start_final, COVERED_ONLY).is_model());
    // Equated: g(Y) = c() makes every g-term c's element, against overload-equal's apartness of
    // g's uncovered terms from c: no model, the cause being the equation (the clean text above
    // has one). Under covered-only the start's finals are falsified and fin is not.
    let (equated, start) = finite_family(Some(
        r"axiom{R} \equals{SortExp{}, R}(g{}(Y:SortArg{}), c{}()) []",
    ));
    let label = "finite family, equated";
    assert!(matches!(
        falsify(label, &equated, &start, &Answer::NoModel, DEFAULT),
        Verdict::NoModelUpTo(_)
    ));
    assert!(falsify(label, &equated, &start, &start_final, COVERED_ONLY).is_model());
    assert!(!falsify(label, &equated, &start, &fin, COVERED_ONLY).is_model());
}

#[test]
#[ignore = "research harness"]
fn idem_law_text_old_and_current_answers() {
    let dir = "c4984-wholeinja2-rhs-apart-p-idem-ticket";
    let (text, start) = control(dir);
    let old = finals(&["Lblw{}()"]);
    // With the idem convention the theory has no model at any size: main's no-model answer gets
    // no counterexample, and the old finals {w}, which claims a model, has none up to the bound
    // (a suspect, not a proof).
    assert!(matches!(
        falsify(dir, &text, &start, &Answer::NoModel, DEFAULT),
        Verdict::NoModelUpTo(_)
    ));
    assert!(matches!(
        falsify(dir, &text, &start, &Answer::NoModel, COVERED_ONLY),
        Verdict::NoModelUpTo(_)
    ));
    // The cause is the idem law: without it the theory has a model, and in it the run from v
    // reaches w, so finals {w} is not falsified there.
    assert!(falsify(dir, &text, &start, &Answer::NoModel, NO_ATTRIBUTE_LAWS).is_model());
    assert!(!falsify(dir, &text, &start, &old, NO_ATTRIBUTE_LAWS).is_model());
}

#[test]
#[ignore = "research harness"]
fn conditioned_finals_of_an_idem_symbol_without_constructor() {
    let dir = "c447-inj-ctor-idem";
    let (text, start) = control(dir);
    let answer = finals(&[
        r"\and{SortT{}}(Lblc{}(Lbld{}(), Lbld{}()), \not{SortT{}}(inj{SortS{}, SortT{}}(Lbla{}())))",
        r"\and{SortT{}}(Lbld{}(), \ceil{SortT{}, SortT{}}(\and{SortT{}}(Lblc{}(Lbld{}(), Lbld{}()), inj{SortS{}, SortT{}}(Lbla{}()))))",
    ]);
    // The theory has a model, and main's conditioned finals are reported against it.
    assert!(falsify(dir, &text, &start, &Answer::NoModel, DEFAULT).is_model());
    let verdict = falsify(dir, &text, &start, &answer, DEFAULT);
    eprintln!(
        "[{dir}] main's answer: {}",
        if verdict.is_model() {
            "FALSIFIED (see model)"
        } else {
            "no counterexample"
        }
    );
}

/// Bool as a hooked sort: the carrier is exactly true and false, and a BOOL hook is its truth
/// function (engine.rs, BOOL_OPS, from domains.md:1105-1129).
const BOOL_TEXT: &str = r#"[]
module BOOL-TEXT
  sort SortS{} []
  hooked-sort SortB{} [hasDomainValues{}(), hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblc{}(SortB{}) : SortS{} [constructor{}(), functional{}()]
  hooked-symbol Lbland{}(SortB{}, SortB{}) : SortB{} [function{}(), total{}(), functional{}(), hook{}("BOOL.and")]
  hooked-symbol Lblimp{}(SortB{}, SortB{}) : SortB{} [function{}(), total{}(), functional{}(), hook{}("BOOL.implies")]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lbland{}(\dv{SortB{}}("true"), Lblimp{}(\dv{SortB{}}("true"), \dv{SortB{}}("false"))))) []
endmodule []
"#;

#[test]
#[ignore = "research harness"]
fn bool_hooks_have_their_truth_values() {
    let definition = parse_definition(BOOL_TEXT).expect("text parses");
    let text = Text::load(&definition, "BOOL-TEXT").expect("text in scope");
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let label = "bool text";
    // true andBool (true impliesBool false) is false: c(false) is the one final in every model.
    let right = finals(&[r#"Lblc{}(\dv{SortB{}}("false"))"#]);
    let wrong = finals(&[r#"Lblc{}(\dv{SortB{}}("true"))"#]);
    assert!(falsify(label, &text, &start, &Answer::NoModel, DEFAULT).is_model());
    assert!(!falsify(label, &text, &start, &right, DEFAULT).is_model());
    assert!(falsify(label, &text, &start, &wrong, DEFAULT).is_model());
    // t815's not-valid is about a \dv at a sort with neither hook nor hasDomainValues: not Bool's.
    let not_valid = Reading {
        dv_outside: engine::DvOutside::NotValid,
        ..DEFAULT
    };
    assert!(!falsify(label, &text, &start, &right, not_valid).is_model());
    assert!(falsify(label, &text, &start, &wrong, not_valid).is_model());
    // A hooked sort or symbol outside the encoded set is refused at load.
    let mut definition = parse_definition(BOOL_TEXT).expect("text parses");
    definition.modules[0].sentences.push(
        parse_sentence(r#"hooked-symbol Lblnand{}(SortB{}, SortB{}) : SortB{} [function{}(), hook{}("BOOL.nand")]"#)
            .expect("declaration parses"),
    );
    let err = Text::load(&definition, "BOOL-TEXT").err().expect("refused");
    assert!(
        err.contains("NOT CHECKABLE: unencoded hook BOOL.nand"),
        "{err}"
    );
}
