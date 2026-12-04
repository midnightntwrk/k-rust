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

mod engine;

use std::path::PathBuf;

use engine::{Answer, OverloadPick, Reading, Text, Theory, Verdict};
use k_rust_kore::kore::{
    ast::Pattern,
    parser::{parse_definition, parse_pattern},
};

/// Every carrier has at most this many elements. The harness of the overload controls needs
/// five elements of SortTop in the written text's model (top of four elements of SortExp, and
/// fin), so a smaller bound would report no model where the end.toml argument writes one.
const BOUND: usize = 6;

const TIMEOUT_MS: u32 = 60_000;

const DEFAULT: Reading = Reading {
    overload: OverloadPick::OverloadEqual,
    attribute_laws: true,
};
const COVERED_ONLY: Reading = Reading {
    overload: OverloadPick::CoveredOnly,
    attribute_laws: true,
};
const NO_ATTRIBUTE_LAWS: Reading = Reading {
    overload: OverloadPick::CoveredOnly,
    attribute_laws: false,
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
    }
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
