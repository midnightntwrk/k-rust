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

mod bytes;
mod census;
mod engine;
mod sweep;
mod sweep_krust;
mod validation;

use std::path::PathBuf;

use engine::{Answer, Budget, OverloadPick, Reading, Text, Theory, Verdict};
use k_rust_kore::kore::{
    ast::{Pattern, Sentence},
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
    let verdict = theory.search(&query, Budget::wall(TIMEOUT_MS));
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

/// Int hooks at negative operands and a zero divisor (engine.rs, THEORY_OPS): go steps to
/// c(op(a, b) ==Int v), and c(true) is its one final exactly where op(a, b) is v.
#[test]
#[ignore = "research harness"]
fn int_division_hooks_have_their_values() {
    let text = |op: &str, a: &str, b: &str, v: &str| {
        format!(
            r#"[]
module INT-TEXT
  sort SortS{{}} []
  hooked-sort SortB{{}} [hasDomainValues{{}}(), hook{{}}("BOOL.Bool")]
  hooked-sort SortI{{}} [hasDomainValues{{}}(), hook{{}}("INT.Int")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortB{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol Lblop{{}}(SortI{{}}, SortI{{}}) : SortI{{}} [function{{}}(), hook{{}}("INT.{op}")]
  hooked-symbol Lbleq{{}}(SortI{{}}, SortI{{}}) : SortB{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("INT.eq")]
  axiom{{}} \rewrites{{SortS{{}}}}(Lblgo{{}}(), Lblc{{}}(Lbleq{{}}(Lblop{{}}(\dv{{SortI{{}}}}("{a}"), \dv{{SortI{{}}}}("{b}")), \dv{{SortI{{}}}}("{v}")))) []
endmodule []
"#
        )
    };
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let yes = finals(&[r#"Lblc{}(\dv{SortB{}}("true"))"#]);
    let no = finals(&[r#"Lblc{}(\dv{SortB{}}("false"))"#]);
    // t-division rounds towards zero, its remainder takes the dividend's sign; Euclidean
    // division's remainder is non-negative (domains.md:1232-1236).
    for (op, a, b, v) in [
        ("tdiv", "-7", "2", "-3"),
        ("tmod", "-7", "2", "-1"),
        ("ediv", "-7", "2", "-4"),
        ("emod", "-7", "2", "1"),
        ("tdiv", "7", "-2", "-3"),
        ("tmod", "7", "-2", "1"),
        ("ediv", "7", "-2", "-3"),
        ("emod", "7", "-2", "1"),
        ("tdiv", "-7", "-2", "3"),
        ("tmod", "-7", "-2", "-1"),
        ("ediv", "-7", "-2", "4"),
        ("emod", "-7", "-2", "1"),
        ("tdiv", "6", "3", "2"),
        ("add", "-7", "2", "-5"),
        ("sub", "-7", "2", "-9"),
        ("mul", "-7", "2", "-14"),
    ] {
        let source = text(op, a, b, v);
        let definition = parse_definition(&source).expect("text parses");
        let t = Text::load(&definition, "INT-TEXT").expect("text in scope");
        let ok = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        let bad = sweep::check(&t, &start, &no, Reading::DECIDED, None);
        assert_eq!((ok.0, bad.0), ("QUIET", "FALSIFIED"), "{op}({a}, {b}) = {v}: {} / {}", ok.1, bad.1);
    }
    // At a zero divisor the four divisions have no value (kk:t31): c's argument is empty, go's
    // rule gives no successor and go is no final (applied-blocks): no finals.
    for op in ["tdiv", "tmod", "ediv", "emod"] {
        let source = text(op, "1", "0", "0");
        let definition = parse_definition(&source).expect("text parses");
        let t = Text::load(&definition, "INT-TEXT").expect("text in scope");
        let none = sweep::check(&t, &start, &Answer::Finals(vec![]), Reading::DECIDED, None);
        let some = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        assert_eq!((none.0, some.0), ("QUIET", "FALSIFIED"), "{op}(1, 0): {} / {}", none.1, some.1);
    }
}

/// FLOAT hooks at one format (engine.rs, THEORY_OPS, `Theory::float_op`): go steps to c(op(args))
/// or b(op(args)), and the final holding the value by meaning is QUIET, another one FALSIFIED.
/// rootFloat by kk:t522-float-root (3) where the root is a datum, by row
/// float-root-inexact-rounding (kk:t843) where it is none, under both readings; the comparisons
/// by IEEE 754 (domains.md:1631-1638); literals rounded to nearest, ties to even (kk:t90 (3)).
/// Where the encoder leaves a hook uninterpreted (a negative root operand) a falsifier is NOT
/// CHECKABLE; literals the encoding leaves out make the text NOT CHECKABLE.
#[test]
#[ignore = "research harness"]
fn float_hooks_have_their_values() {
    use engine::FloatRootInexact::{self, *};
    // op's arguments (sort kind, literal), its result's kind.
    // A Float result is compared with v by ==Float (go => b(op(args) ==Float v)): a final
    // holding a Float makes c's injectivity at the Float carrier outgrow the bound (infinite
    // image, NOT CHECKABLE).
    let text = |op: &str, args: &[(&str, &str)], res: &str, v: &str| {
        let sort = |k: &str| if k == "F" { "SortF{}" } else { "SortN{}" };
        let arg_sorts: Vec<&str> = args.iter().map(|(k, _)| sort(k)).collect();
        let arg_dvs: Vec<String> = args.iter().map(|(k, a)| format!("\\dv{{{}}}(\"{a}\")", sort(k))).collect();
        let r = if res == "F" { "SortF{}" } else { "SortB{}" };
        let applied = format!("Lblop{{}}({})", arg_dvs.join(", "));
        let body = if res == "F" { format!("Lbleq{{}}({applied}, \\dv{{SortF{{}}}}(\"{v}\"))") } else { applied };
        format!(
            r#"[]
module FLOAT-TEXT
  sort SortS{{}} []
  hooked-sort SortB{{}} [hasDomainValues{{}}(), hook{{}}("BOOL.Bool")]
  hooked-sort SortN{{}} [hasDomainValues{{}}(), hook{{}}("INT.Int")]
  hooked-sort SortF{{}} [hasDomainValues{{}}(), hook{{}}("FLOAT.Float")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}(SortB{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol Lblop{{}}({}) : {r} [function{{}}(), hook{{}}("FLOAT.{op}")]
  hooked-symbol Lbleq{{}}(SortF{{}}, SortF{{}}) : SortB{{}} [function{{}}(), hook{{}}("FLOAT.eq")]
  axiom{{}} \rewrites{{SortS{{}}}}(Lblgo{{}}(), Lblb{{}}({body})) []
endmodule []
"#,
            arg_sorts.join(", "),
        )
    };
    let load = |source: &str| {
        let definition = parse_definition(source).expect("text parses");
        Text::load(&definition, "FLOAT-TEXT")
    };
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let fin = |res: &str, v: &str| {
        if res == "F" {
            finals(&[&format!("Lblc{{}}(\\dv{{SortF{{}}}}(\"{v}\"))")])
        } else {
            finals(&[&format!("Lblb{{}}(\\dv{{SortB{{}}}}(\"{v}\"))")])
        }
    };
    let f = |a: &'static str| ("F", a);
    let n = |a: &'static str| ("N", a);
    let at = |reading: FloatRootInexact| Reading { float_root_inexact: reading, ..Reading::DECIDED };
    // (hook, arguments, result kind, the value by meaning, another value, reading, expected
    // verdicts at the value and at the other one).
    type Case = (&'static str, Vec<(&'static str, &'static str)>, &'static str, &'static str, &'static str, FloatRootInexact, (&'static str, &'static str));
    let qf = ("QUIET", "FALSIFIED");
    let sqrt2 = "1.4142135623730951454746218587388284504413604736328125";
    let big = "1180591620717411303424"; // 2^70
    let cases: Vec<Case> = vec![
        // t522 (3): the root a datum, under both readings.
        ("root", vec![f("4.0"), n("2")], "F", "2.0", "2.5", NearestEven, qf),
        ("root", vec![f("4.0"), n("2")], "F", "2.0", "2.5", UnnamedOrNone, qf),
        ("root", vec![f("2.25"), n("2")], "F", "1.5", "1.0", NearestEven, qf),
        ("root", vec![f("8.0"), n("3")], "F", "2.0", "2.5", NearestEven, qf),
        ("root", vec![f("0.125f"), n("3")], "F", "0.5f", "0.25f", NearestEven, qf),
        ("root", vec![f("0.125p24x8"), n("3")], "F", "0.5f", "0.25f", UnnamedOrNone, qf),
        ("root", vec![f("5.0"), n("1")], "F", "5.0", "2.0", NearestEven, qf),
        ("root", vec![f("18446744073709551616.0"), n("64")], "F", "2.0", "1.0", NearestEven, qf),
        ("root", vec![f("1.0"), n(big)], "F", "1.0", "2.0", UnnamedOrNone, qf),
        // t843: the root no datum. nearest-even: the nearest datum; unnamed-or-none: none or a
        // Float no sentence names, so the nearest datum's final is falsified too.
        ("root", vec![f("2.0"), n("2")], "F", sqrt2, "1.4142135623730951", NearestEven, ("QUIET", "QUIET")),
        ("root", vec![f("2.0"), n("2")], "F", sqrt2, "1.5", NearestEven, qf),
        // (Under unnamed-or-none the root's free value reaches ==Float, uninterpreted at an
        // infinity: NOT CHECKABLE here; c741 tells the reading's FALSIFIED.)
        ("root", vec![f("2.0"), n("2")], "F", sqrt2, "1.5", UnnamedOrNone, ("NOT CHECKABLE", "NOT CHECKABLE")),
        ("root", vec![f("3.0"), n("2")], "F", "1.7320508075688772", "1.7320508075688774", NearestEven, qf),
        ("root", vec![f("2.0f"), n("2")], "F", "1.41421353816986083984375f", "1.4142136f", NearestEven, ("QUIET", "FALSIFIED")),
        ("root", vec![f("2.0"), n(big)], "F", "1.0", "1.0000000000000002", NearestEven, qf),
        ("root", vec![f("0.5"), n(big)], "F", "1.0", "0.9999999999999999", NearestEven, qf),
        ("root", vec![f("2.0"), n(big)], "F", "1.0", "1.5", UnnamedOrNone, ("NOT CHECKABLE", "NOT CHECKABLE")),
        // Uninterpreted by the encoder (kk:t819): a falsifier is NOT CHECKABLE.
        ("root", vec![f("-4.0"), n("2")], "F", "2.0", "-2.0", NearestEven, ("NOT CHECKABLE", "NOT CHECKABLE")),
        ("root", vec![f("4.0"), n("0")], "F", "2.0", "1.0", NearestEven, ("NOT CHECKABLE", "NOT CHECKABLE")),
        // The comparisons; literals rounded to nearest, ties to even (t90 (2), (3)).
        ("lt", vec![f("1.0"), f("2.0")], "B", "true", "false", NearestEven, qf),
        ("lt", vec![f("2.0"), f("1.0")], "B", "false", "true", NearestEven, qf),
        ("le", vec![f("1.0"), f("1.0")], "B", "true", "false", NearestEven, qf),
        ("ge", vec![f(".5"), f("1.0")], "B", "false", "true", NearestEven, qf),
        ("gt", vec![f("3.0"), f("2.5")], "B", "true", "false", NearestEven, qf),
        ("gt", vec![f("-3.0"), f("2.5")], "B", "false", "true", NearestEven, qf),
        ("eq", vec![f("1.0"), f("2.0")], "B", "false", "true", NearestEven, qf),
        ("eq", vec![f("0.1"), f("0.1000000000000000055511151231257827")], "B", "true", "false", NearestEven, qf),
        ("eq", vec![f("1.5e3"), f("1500.0")], "B", "true", "false", NearestEven, qf),
        ("eq", vec![f("9007199254740993.0"), f("9007199254740992.0")], "B", "true", "false", NearestEven, qf),
        ("eq", vec![f("9007199254740995.0"), f("9007199254740996.0")], "B", "true", "false", NearestEven, qf),
        ("eq", vec![f("1.7976931348623158e308"), f("1.7976931348623157e308")], "B", "true", "false", NearestEven, qf),
        ("lt", vec![f("1.0p10x5"), f("1.0009p10x5")], "B", "false", "true", NearestEven, qf),
        ("lt", vec![f("1.0p10x5"), f("1.002p10x5")], "B", "true", "false", NearestEven, qf),
    ];
    for (op, args, res, v, w, reading, expected) in &cases {
        let (ok, bad) = if *res == "F" {
            let yes = fin("B", "true");
            let tv = load(&text(op, args, res, v)).expect("text in scope");
            let tw = load(&text(op, args, res, w)).expect("text in scope");
            (sweep::check(&tv, &start, &yes, at(*reading), None), sweep::check(&tw, &start, &yes, at(*reading), None))
        } else {
            let t = load(&text(op, args, res, "")).expect("text in scope");
            (sweep::check(&t, &start, &fin(res, v), at(*reading), None), sweep::check(&t, &start, &fin(res, w), at(*reading), None))
        };
        assert_eq!((ok.0, bad.0), *expected, "{op}{args:?} = {v} / {w} under {reading:?}: {} / {}", ok.1, bad.1);
    }
    // Spellings and formats the encoding leaves out: NOT CHECKABLE at load or at the theory.
    for (args, why) in [
        (vec![f("1.0"), f("1.0f")], "two formats"),
        (vec![f("NaN"), f("1.0")], "NaN"),
        (vec![f("Infinity"), f("1.0")], "Infinity"),
        (vec![f("1e3"), f("1.0")], "no point"),
        (vec![f("1.0e-400"), f("1.0")], "rounds to zero"),
        (vec![f("1.0e309"), f("1.0")], "above the threshold"),
        (vec![f("1.0p1x8"), f("1.0p1x8")], "thin format"),
    ] {
        let got = match load(&text("lt", &args, "B", "")) {
            Err(e) => ("NOT CHECKABLE", e),
            Ok(t) => {
                let c = sweep::check(&t, &start, &fin("B", "true"), Reading::DECIDED, None);
                (c.0, c.1)
            }
        };
        assert!(got.0 == "NOT CHECKABLE" && got.1.contains("NOT CHECKABLE"), "{why}: {got:?}");
    }
}

/// +Float, -Float, *Float and /Float at one format (engine.rs, `Theory::float_arith`): go steps to
/// b(op(a, b) ==Float v), and b(true) is its one final exactly where op(a, b) is v. An exact
/// result is the datum under both readings of row float-inexact-arithmetic-rounding (kk:t804);
/// an inexact one is the RNE datum under nearest-even (0.1 +Float 0.2, the even of the two data
/// its exact sum lies midway between, kk:t804's answer), and an overflow, which nearest-even takes
/// to an infinity, is left uninterpreted (NOT CHECKABLE). Under rest the inexact sum is some
/// Float or none: with add's written one-value sentence, go => c(add(0.1, 0.2)) and the rule
/// c(nearest-even's datum) => d, the final {d} is QUIET under nearest-even and FALSIFIED under
/// rest, whose model gives the sum a second value.
#[test]
#[ignore = "research harness"]
fn float_arith_has_its_values() {
    use engine::FloatInexactArith::{self, *};
    let text = |op: &str, a: &str, b: &str, v: &str| {
        format!(
            r#"[]
module FLOAT-TEXT
  sort SortS{{}} []
  hooked-sort SortB{{}} [hasDomainValues{{}}(), hook{{}}("BOOL.Bool")]
  hooked-sort SortF{{}} [hasDomainValues{{}}(), hook{{}}("FLOAT.Float")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}(SortB{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol Lblop{{}}(SortF{{}}, SortF{{}}) : SortF{{}} [function{{}}(), hook{{}}("FLOAT.{op}")]
  hooked-symbol Lbleq{{}}(SortF{{}}, SortF{{}}) : SortB{{}} [function{{}}(), hook{{}}("FLOAT.eq")]
  axiom{{}} \rewrites{{SortS{{}}}}(Lblgo{{}}(), Lblb{{}}(Lbleq{{}}(Lblop{{}}(\dv{{SortF{{}}}}("{a}"), \dv{{SortF{{}}}}("{b}")), \dv{{SortF{{}}}}("{v}")))) []
endmodule []
"#
        )
    };
    let load = |source: &str| {
        let definition = parse_definition(source).expect("text parses");
        Text::load(&definition, "FLOAT-TEXT").expect("text in scope")
    };
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let yes = finals(&["Lblb{}(\\dv{SortB{}}(\"true\"))"]);
    let at = |reading: FloatInexactArith| Reading { float_inexact_arith: reading, ..Reading::DECIDED };
    let qf = ("QUIET", "FALSIFIED");
    let nc = ("NOT CHECKABLE", "NOT CHECKABLE");
    // The binary64 sum of 0.1 and 0.2 under nearest-even: 5404319552844596 * 2^-54, the even of the
    // two data its exact sum 10808639105689191 * 2^-55 lies midway between; 0.3's datum is the
    // other one, 5404319552844595 * 2^-54 (kk:t804, reading nearest-even's answer).
    let sum = "0.3000000000000000444089209850062616169452667236328125";
    // (hook, a, b, the value by meaning, another value, reading, verdicts at the two).
    let cases: Vec<(&str, &str, &str, &str, &str, FloatInexactArith, (&str, &str))> = vec![
        // Exact results: the datum, under both readings.
        ("add", "1.5", "2.25", "3.75", "3.5", NearestEven, qf),
        ("add", "1.5", "2.25", "3.75", "3.5", Rest, qf),
        ("sub", "5.0", "0.5", "4.5", "5.5", Rest, qf),
        ("mul", "1.5", "-2.0", "-3.0", "3.0", Rest, qf),
        ("div", "1.0", "4.0", "0.25", "0.5", Rest, qf),
        ("add", "0.5f", "0.25f", "0.75f", "0.5f", Rest, qf),
        // Inexact under nearest-even: the RNE datum, the even one at a tie.
        ("add", "0.1", "0.2", sum, "0.3", NearestEven, qf),
        ("add", "0.1", "0.2", "0.30000000000000004", "0.29999999999999998", NearestEven, qf),
        ("add", "9007199254740992.0", "1.0", "9007199254740992.0", "9007199254740994.0", NearestEven, qf),
        ("add", "9007199254740992.0", "3.0", "9007199254740996.0", "9007199254740994.0", NearestEven, qf),
        ("div", "1.0", "3.0", "0.333333333333333314829616256247390992939472198486328125", "0.33333333333333337", NearestEven, qf),
        ("add", "0.1f", "0.2f", "0.300000011920928955078125f", "0.29999998f", NearestEven, qf),
        // An overflow (nearest-even's infinity) and a zero divisor: uninterpreted.
        ("mul", "1.7976931348623157e308", "2.0", "1.0", "2.0", NearestEven, nc),
        // Under rest the inexact sum's free value reaches ==Float, uninterpreted at an infinity.
        ("add", "0.1", "0.2", sum, "0.3", Rest, nc),
    ];
    for (op, a, b, v, w, reading, expected) in &cases {
        let ok = sweep::check(&load(&text(op, a, b, v)), &start, &yes, at(*reading), None);
        let bad = sweep::check(&load(&text(op, a, b, w)), &start, &yes, at(*reading), None);
        assert_eq!((ok.0, bad.0), *expected, "{op}({a}, {b}) = {v} / {w} under {reading:?}: {} / {}", ok.1, bad.1);
    }
    // go => c(op(a, b)) and c(v) => d, with op's written one-value sentence: the final is {d}
    // exactly where op(a, b) is the datum v (c is free to tell any two data apart).
    let stepped = |op: &str, a: &str, b: &str, v: &str| {
        let lhs = if v.is_empty() { "X:SortF{}".to_string() } else { format!("\\dv{{SortF{{}}}}(\"{v}\")") };
        format!(
        r#"[]
module FLOAT-TEXT
  sort SortS{{}} []
  hooked-sort SortF{{}} [hook{{}}("FLOAT.Float")]
  symbol Lblgo{{}}() : SortS{{}} []
  symbol Lblc{{}}(SortF{{}}) : SortS{{}} []
  symbol Lbld{{}}() : SortS{{}} []
  hooked-symbol Lbladd{{}}(SortF{{}}, SortF{{}}) : SortF{{}} [function{{}}(), hook{{}}("FLOAT.{op}")]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblc{{}}(K0:SortF{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortF{{}}, \equals{{SortF{{}}, R}} (Val:SortF{{}}, Lbladd{{}}(K0:SortF{{}}, K1:SortF{{}}))) []
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(X0:SortF{{}}))) []
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblgo{{}}(), Lbld{{}}())) []
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblc{{}}(X0:SortF{{}}), Lbld{{}}())) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(Lbladd{{}}(\dv{{SortF{{}}}}("{a}"), \dv{{SortF{{}}}}("{b}")))) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lblc{{}}({lhs}), Lbld{{}}()) []
endmodule []
"#
        )
    };
    let d = finals(&["Lbld{}()"]);
    // Zeros (row float-zero-literal-sign, written-sign: 0.0 the positive zero, -0.0 the negative
    // one), told apart by c where ==Float would not: an exact zero by rows float-zero-result-sign
    // and float-zero-product-sign (kk:t143) under both readings; an underflow by kk:t804's
    // nearest-even (the zero of the exact result's sign), and some Float or none under rest.
    let zero_cases: Vec<(&str, &str, &str, &str, &str, FloatInexactArith, (&str, &str))> = vec![
        ("sub", "1.0", "1.0", "0.0", "-0.0", NearestEven, qf),
        ("sub", "1.0", "1.0", "0.0", "-0.0", Rest, qf),
        ("add", "-1.5", "1.5", "0.0", "-0.0", Rest, qf),
        ("add", "-0.0", "-0.0", "-0.0", "0.0", Rest, qf),
        ("sub", "-0.0", "0.0", "-0.0", "0.0", Rest, qf),
        ("add", "-0.0", "0.0", "0.0", "-0.0", Rest, qf),
        ("mul", "-2.0", "0.0", "-0.0", "0.0", Rest, qf),
        ("div", "-0.0", "-2.0", "0.0", "-0.0", Rest, qf),
        ("mul", "1.0e-200", "-1.0e-200", "-0.0", "0.0", NearestEven, qf),
        ("mul", "1.0e-200", "-1.0e-200", "-0.0", "0.0", Rest, ("FALSIFIED", "FALSIFIED")),
        // A zero divisor gives an infinity (row float-zero-divisor), not encoded.
        ("div", "1.0", "0.0", "1.0", "2.0", NearestEven, nc),
    ];
    for (op, a, b, v, w, reading, expected) in &zero_cases {
        let ok = sweep::check(&load(&stepped(op, a, b, v)), &start, &d, at(*reading), None);
        let bad = sweep::check(&load(&stepped(op, a, b, w)), &start, &d, at(*reading), None);
        assert_eq!((ok.0, bad.0), *expected, "{op}({a}, {b}) = {v} / {w} under {reading:?}: {} / {}", ok.1, bad.1);
    }
    // rest admits a second value: the sum has a value (the one-value sentence: with every c-term
    // stepping to d, {d} is QUIET), and c of it is final unless it is nearest-even's datum.
    let any = sweep::check(&load(&stepped("add", "0.1", "0.2", "")), &start, &d, at(Rest), None);
    assert_eq!(any.0, "QUIET", "the sum has a value under rest: {}", any.1);
    let t = load(&stepped("add", "0.1", "0.2", sum));
    let ne = sweep::check(&t, &start, &d, at(NearestEven), None);
    let rest = sweep::check(&t, &start, &d, at(Rest), None);
    assert_eq!((ne.0, rest.0), qf, "second value: {} / {}", ne.1, rest.1);
}

/// MINT hooks at widths 4 and 8 (engine.rs, THEORY_OPS, `Theory::mint_op`): go steps to
/// c(op(args) == v), and c(true) is its one final exactly where op(args) is v. The width is the
/// result sort's name's (Sort4, Sort8; row mint-kore-width, by-name). At a zero divisor each
/// reading of row mint-division-by-zero (kk:t441) is checked against the finals and against the
/// emptiness of go where the division has no value. /sMInt and %sMInt are uninterpreted at a
/// negative operand, so a falsifier of a text that applies them is NOT CHECKABLE.
#[test]
#[ignore = "research harness"]
fn mint_hooks_have_their_values() {
    use engine::MintDivZero;
    let sort = |k: &str, w: u32| match k {
        "M" => format!("SortM{{Sort{w}{{}}}}"),
        "I" => "SortI{}".to_string(),
        _ => "SortB{}".to_string(),
    };
    // op's arguments (sort kind, literal), its result's kind, the value compared with.
    let text = |w: u32, op: &str, args: &[(&str, &str)], res: &str, v: &str| {
        let arg_sorts: Vec<String> = args.iter().map(|(k, _)| sort(k, w)).collect();
        let arg_dvs: Vec<String> = args
            .iter()
            .map(|(k, a)| format!("\\dv{{{}}}(\"{a}\")", sort(k, w)))
            .collect();
        let r = sort(res, w);
        let eq = match res {
            "M" => "MINT.eq",
            "I" => "INT.eq",
            _ => "BOOL.eq",
        };
        format!(
            r#"[]
module MINT-TEXT
  sort SortS{{}} []
  hooked-sort SortB{{}} [hasDomainValues{{}}(), hook{{}}("BOOL.Bool")]
  hooked-sort SortI{{}} [hasDomainValues{{}}(), hook{{}}("INT.Int")]
  hooked-sort SortM{{W}} [hasDomainValues{{}}(), hook{{}}("MINT.MInt")]
  sort Sort{w}{{}} []
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortB{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol Lblop{{}}({}) : {r} [function{{}}(), hook{{}}("MINT.{op}")]
  hooked-symbol Lbleq{{}}({r}, {r}) : SortB{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("{eq}")]
  axiom{{}} \rewrites{{SortS{{}}}}(Lblgo{{}}(), Lblc{{}}(Lbleq{{}}(Lblop{{}}({}), \dv{{{r}}}("{v}")))) []
endmodule []
"#,
            arg_sorts.join(", "),
            arg_dvs.join(", "),
        )
    };
    let load = |source: &str| {
        let definition = parse_definition(source).expect("text parses");
        Text::load(&definition, "MINT-TEXT").expect("text in scope")
    };
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let yes = finals(&[r#"Lblc{}(\dv{SortB{}}("true"))"#]);
    let no = finals(&[r#"Lblc{}(\dv{SortB{}}("false"))"#]);
    let none = Answer::Finals(vec![]);
    let m = |a: &'static str| ("M", a);
    // (width, hook, arguments, result kind, value): the values by meaning, domains.md 2906-3054.
    let cases: Vec<(u32, &str, Vec<(&str, &str)>, &str, &str)> = vec![
        (8, "add", vec![m("200p8"), m("100p8")], "M", "44p8"),
        (8, "sub", vec![m("3p8"), m("5p8")], "M", "254p8"),
        (8, "sub", vec![m("3p8"), m("5p8")], "M", "-2p8"),
        (8, "mul", vec![m("16p8"), m("17p8")], "M", "16p8"),
        (8, "neg", vec![m("1p8")], "M", "255p8"),
        (8, "not", vec![m("5p8")], "M", "250p8"),
        (8, "and", vec![m("12p8"), m("10p8")], "M", "8p8"),
        (8, "or", vec![m("12p8"), m("10p8")], "M", "14p8"),
        (8, "xor", vec![m("12p8"), m("10p8")], "M", "6p8"),
        (8, "shl", vec![m("3p8"), m("2p8")], "M", "12p8"),
        (8, "shl", vec![m("1p8"), m("9p8")], "M", "0p8"),
        (8, "ashr", vec![m("-6p8"), m("1p8")], "M", "-3p8"),
        (8, "ashr", vec![m("-1p8"), m("8p8")], "M", "-1p8"),
        (8, "lshr", vec![m("250p8"), m("1p8")], "M", "125p8"),
        (8, "lshr", vec![m("5p8"), m("255p8")], "M", "0p8"),
        (8, "udiv", vec![m("200p8"), m("7p8")], "M", "28p8"),
        (8, "urem", vec![m("200p8"), m("7p8")], "M", "4p8"),
        (8, "smax", vec![m("-1p8"), m("1p8")], "M", "1p8"),
        (8, "smin", vec![m("-1p8"), m("1p8")], "M", "255p8"),
        (8, "umax", vec![m("-1p8"), m("1p8")], "M", "255p8"),
        (8, "umin", vec![m("-1p8"), m("1p8")], "M", "1p8"),
        (8, "slt", vec![m("255p8"), m("1p8")], "B", "true"),
        (8, "ult", vec![m("255p8"), m("1p8")], "B", "false"),
        (8, "sge", vec![m("1p8"), m("1p8")], "B", "true"),
        (8, "ugt", vec![m("128p8"), m("127p8")], "B", "true"),
        (8, "sgt", vec![m("128p8"), m("127p8")], "B", "false"),
        (8, "ne", vec![m("255p8"), m("-1p8")], "B", "false"),
        (8, "svalue", vec![m("255p8")], "I", "-1"),
        (8, "uvalue", vec![m("-1p8")], "I", "255"),
        (8, "integer", vec![("I", "-129")], "M", "127p8"),
        (8, "integer", vec![("I", "1000")], "M", "232p8"),
        (8, "bitwidth", vec![m("0p8")], "I", "8"),
        (4, "add", vec![m("15p4"), m("1p4")], "M", "0p4"),
        (4, "mul", vec![m("3p4"), m("6p4")], "M", "2p4"),
        (4, "udiv", vec![m("15p4"), m("4p4")], "M", "3p4"),
        (4, "ashr", vec![m("8p4"), m("1p4")], "M", "12p4"),
        (4, "bitwidth", vec![m("0p4")], "I", "4"),
    ];
    for (w, op, args, res, v) in &cases {
        let t = load(&text(*w, op, args, res, v));
        let ok = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        let bad = sweep::check(&t, &start, &no, Reading::DECIDED, None);
        assert_eq!((ok.0, bad.0), ("QUIET", "FALSIFIED"), "{op}{args:?} = {v}: {} / {}", ok.1, bad.1);
    }
    // /sMInt and %sMInt at non-negative operands: the unsigned quotient and remainder; a
    // falsifier is NOT CHECKABLE (the negative operands are uninterpreted), so only QUIET tells.
    for (op, v) in [("sdiv", "14p8"), ("srem", "2p8")] {
        let t = load(&text(8, op, &[m("100p8"), m("7p8")], "M", v));
        let ok = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        let bad = sweep::check(&t, &start, &no, Reading::DECIDED, None);
        assert_eq!((ok.0, bad.0), ("QUIET", "NOT CHECKABLE"), "{op}(100, 7) = {v}: {} / {}", ok.1, bad.1);
    }
    let t = load(&text(8, "sdiv", &[m("-7p8"), m("2p8")], "M", "-3p8"));
    let ok = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
    assert_eq!(ok.0, "NOT CHECKABLE", "sdiv(-7, 2): {}", ok.1);
    // A zero divisor under each reading of row mint-division-by-zero: go's finals, and whether
    // go can be where op(7, 0) has no value (Empty of \and(go, \not(\ceil(op(7, 0))))).
    let undefined = |w: u32| {
        let s = sort("M", w);
        Answer::Empty(
            parse_pattern(&format!(
                "\\and{{SortS{{}}}}(Lblgo{{}}(), \\not{{SortS{{}}}}(\\ceil{{{s}, SortS{{}}}}(Lblop{{}}(\\dv{{{s}}}(\"7p{w}\"), \\dv{{{s}}}(\"0p{w}\")))))"
            ))
            .expect("pattern parses"),
        )
    };
    use MintDivZero::*;
    // (reading, op, finals {}, finals {c(true)}, never undefined): QUIET where the reading
    // decides the answer, FALSIFIED where a model departs from it.
    let zero: Vec<(MintDivZero, &str, &str, &str, &str)> = vec![
        (NoValue, "urem", "QUIET", "FALSIFIED", "FALSIFIED"),
        (NoValue, "udiv", "QUIET", "FALSIFIED", "FALSIFIED"),
        (Rest, "urem", "FALSIFIED", "FALSIFIED", "FALSIFIED"),
        (Rest, "udiv", "FALSIFIED", "FALSIFIED", "FALSIFIED"),
        (SomeValue, "urem", "FALSIFIED", "FALSIFIED", "QUIET"),
        (SomeValue, "udiv", "FALSIFIED", "FALSIFIED", "QUIET"),
        (ModulusDividend, "urem", "FALSIFIED", "QUIET", "QUIET"),
        (ModulusDividend, "udiv", "FALSIFIED", "FALSIFIED", "FALSIFIED"),
        // The signed ones: a falsifier is NOT CHECKABLE, a QUIET answer still tells.
        (NoValue, "srem", "QUIET", "NOT CHECKABLE", "NOT CHECKABLE"),
        (SomeValue, "sdiv", "NOT CHECKABLE", "NOT CHECKABLE", "QUIET"),
        (ModulusDividend, "srem", "NOT CHECKABLE", "QUIET", "QUIET"),
    ];
    for w in [4, 8] {
        for (reading, op, e_none, e_yes, e_def) in &zero {
            let r = Reading {
                mint_div_zero: *reading,
                ..Reading::DECIDED
            };
            let t = load(&text(w, op, &[m(if w == 4 { "7p4" } else { "7p8" }), m(if w == 4 { "0p4" } else { "0p8" })], "M", if w == 4 { "7p4" } else { "7p8" }));
            let got = (
                sweep::check(&t, &start, &none, r, None),
                sweep::check(&t, &start, &yes, r, None),
                sweep::check(&t, &start, &undefined(w), r, None),
            );
            assert_eq!(
                (got.0.0, got.1.0, got.2.0),
                (*e_none, *e_yes, *e_def),
                "{reading:?} {op}(7p{w}, 0p{w}): {} / {} / {}",
                got.0.1,
                got.1.1,
                got.2.1
            );
        }
    }
}

/// KCore's validation (a) and (b) for VALUE-ON-NO-MODEL on c4111 (KCore's R3, ENDCHECK A3):
/// (a) the text as written, whose :16 gives chr one value at every Int, against its value end
/// {c(chr(55296))}, under both readings of string-surrogate-code-points; (b) the same text with
/// :16's sentence dropped (through the AST). Printed, not tuned; (a) asserted.
#[test]
#[ignore = "research harness"]
fn c4111_value_on_no_model() {
    use engine::Surrogates;
    let dir = "c4111-chrrec-t802-chr-surrogate-written-one-value";
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls")
        .join(dir);
    let source = std::fs::read_to_string(base.join(format!("{dir}.kore"))).expect("control text");
    let start = std::fs::read_to_string(base.join("start.kore")).expect("control start");
    let start = parse_pattern(start.trim()).expect("start parses");
    let end = finals(&[r#"Lblc{}(Lblchr{}(\dv{SortN{}}("55296")))"#]);
    let readings = [
        Reading::DECIDED,
        Reading {
            surrogates: Surrogates::SurrogatesAreCharacters,
            ..Reading::DECIDED
        },
    ];
    let mut definition = parse_definition(&source).expect("text parses");
    let module = definition.modules.last().expect("a module").name.clone();
    let written = Text::load(&definition, &module).expect("text in scope");
    for r in readings {
        let v = sweep::check(&written, &start, &end, r, None);
        eprintln!("(a) {}: {} | {}", r.label(), v.0, v.1);
        assert_eq!(v.0, "VALUE-ON-NO-MODEL", "{}", v.1);
        assert!(v.1.contains("-1"), "a cause at a non-code-point argument: {}", v.1);
    }
    // (b): drop \exists Val. Val = chr(K0), the one-value sentence of chr.
    let m = definition.modules.last_mut().expect("a module");
    let before = m.sentences.len();
    m.sentences.retain(|s| {
        !matches!(s, Sentence::Axiom { pattern, .. } if matches!(pattern.as_ref(),
            Pattern::Exists { body, .. } if matches!(body.as_ref(),
                Pattern::Equals { right, .. } if matches!(right.as_ref(),
                    Pattern::Application { symbol, .. } if symbol.name == "Lblchr"))))
    });
    assert_eq!(m.sentences.len(), before - 1, "one sentence dropped");
    // chr's declaration (:11) also states the one value twice: total{}() beside function{}()
    // (kk:t465-total-with-function, reading-free) and functional{}() (kk:t397's functional-axiom).
    // With :16 alone dropped either still contradicts t174's no value at -1 (KCore, 2026-12-05),
    // so the contrast drops both attributes as well: chr is then function{}() and its hook only.
    let mut stripped = 0;
    for s in &mut m.sentences {
        if let Sentence::SymbolDeclaration { symbol, attributes, .. } = s {
            if symbol.name == "Lblchr" {
                let n = attributes.0.len();
                attributes.0.retain(|a| {
                    !matches!(a, Pattern::Application { symbol, .. }
                        if symbol.name == "total" || symbol.name == "functional")
                });
                stripped += n - attributes.0.len();
            }
        }
    }
    assert_eq!(stripped, 2, "total{{}}() and functional{{}}() dropped from chr");
    let dropped = Text::load(&definition, &module).expect("text in scope");
    for r in readings {
        let v = sweep::check(&dropped, &start, &end, r, None);
        eprintln!("(b) {}: {} | {}", r.label(), v.0, v.1);
        // No sentence then gives chr a value at -1 (t174), so the text has a model: the end is
        // checked against it, not reported as a value on a text with no model.
        assert_ne!(v.0, "VALUE-ON-NO-MODEL", "(b) has a model: {}", v.1);
    }
}
