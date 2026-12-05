//! ENDCHECK lane B1: Bytes as a theory sort (engine.rs, BYTES_SORT and the BYTES rows of
//! THEORY_OPS), its hooks' values, and the validation of row bytes-negative-start
//! (kk:t447-replaceat-memset-negative-start) on the native controls c5342 and c4247.

use std::path::PathBuf;

use super::engine::{Answer, BytesNegativeStart, Reading, Text};
use super::sweep;
use k_rust_kore::kore::{
    ast::{Pattern, Sentence},
    parser::{parse_definition, parse_pattern},
};

fn finals(patterns: &[&str]) -> Answer {
    Answer::Finals(
        patterns
            .iter()
            .map(|p| parse_pattern(p).expect("pattern parses"))
            .collect(),
    )
}

/// go steps to c(EXPR ==Int v), EXPR an Int built from the BYTES hooks at Bytes \dv's.
fn hooks_text(expr: &str, v: &str) -> String {
    format!(
        r#"[]
module BYTES-TEXT
  sort SortS{{}} []
  hooked-sort SortB{{}} [hasDomainValues{{}}(), hook{{}}("BOOL.Bool")]
  hooked-sort SortI{{}} [hasDomainValues{{}}(), hook{{}}("INT.Int")]
  hooked-sort SortY{{}} [hasDomainValues{{}}(), hook{{}}("BYTES.Bytes")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortB{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  hooked-symbol Lbleq{{}}(SortI{{}}, SortI{{}}) : SortB{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("INT.eq")]
  hooked-symbol Lbllen{{}}(SortY{{}}) : SortI{{}} [function{{}}(), hook{{}}("BYTES.length")]
  hooked-symbol Lblget{{}}(SortY{{}}, SortI{{}}) : SortI{{}} [function{{}}(), hook{{}}("BYTES.get")]
  hooked-symbol Lblupd{{}}(SortY{{}}, SortI{{}}, SortI{{}}) : SortY{{}} [function{{}}(), hook{{}}("BYTES.update")]
  hooked-symbol Lblsub{{}}(SortY{{}}, SortI{{}}, SortI{{}}) : SortY{{}} [function{{}}(), hook{{}}("BYTES.substr")]
  hooked-symbol Lblrat{{}}(SortY{{}}, SortI{{}}, SortY{{}}) : SortY{{}} [function{{}}(), hook{{}}("BYTES.replaceAt")]
  hooked-symbol Lblcat{{}}(SortY{{}}, SortY{{}}) : SortY{{}} [function{{}}(), hook{{}}("BYTES.concat")]
  axiom{{}} \rewrites{{SortS{{}}}}(Lblgo{{}}(), Lblc{{}}(Lbleq{{}}({expr}, \dv{{SortI{{}}}}("{v}")))) []
endmodule []
"#
    )
}

/// The BYTES hooks' values where domains.md states them, and no value where it states #False or
/// #Bottom (engine.rs, THEORY_OPS): c(true) is go's one final exactly where EXPR is v; where EXPR
/// has no value go's rule gives no successor (applied-blocks) and there is no final.
#[test]
#[ignore = "research harness"]
fn bytes_hooks_have_their_values() {
    let b = |s: &str| format!(r#"\dv{{SortY{{}}}}("{s}")"#);
    let i = |n: &str| format!(r#"\dv{{SortI{{}}}}("{n}")"#);
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let yes = finals(&[r#"Lblc{}(\dv{SortB{}}("true"))"#]);
    let no = finals(&[r#"Lblc{}(\dv{SortB{}}("false"))"#]);
    let load = |expr: &str, v: &str| {
        let source = hooks_text(expr, v);
        let definition = parse_definition(&source).expect("text parses");
        Text::load(&definition, "BYTES-TEXT").expect("text in scope")
    };
    let valued = [
        (format!("Lbllen{{}}({})", b("abcd")), "4"),
        (format!("Lblget{{}}({}, {})", b("abcd"), i("1")), "98"),
        // replaceat-end-bound (description): index + N = length writes the last bytes.
        (
            format!(
                "Lblget{{}}(Lblrat{{}}({}, {}, {}), {})",
                b("abcd"),
                i("2"),
                b("xy"),
                i("3")
            ),
            "121",
        ),
        (
            format!(
                "Lblget{{}}(Lblrat{{}}({}, {}, {}), {})",
                b("abcd"),
                i("1"),
                b("xy"),
                i("3")
            ),
            "100",
        ),
        // replaceat-empty-off-range (description): an empty src gives dest at every index.
        (
            format!("Lbllen{{}}(Lblrat{{}}({}, {}, {}))", b("abcd"), i("7"), b("")),
            "4",
        ),
        (
            format!(
                "Lblget{{}}(Lblupd{{}}({}, {}, {}), {})",
                b("abcd"),
                i("0"),
                i("120"),
                i("0")
            ),
            "120",
        ),
        (
            format!(
                "Lblget{{}}(Lblupd{{}}({}, {}, {}), {})",
                b("abcd"),
                i("0"),
                i("120"),
                i("1")
            ),
            "98",
        ),
        (
            format!("Lbllen{{}}(Lblsub{{}}({}, {}, {}))", b("abcd"), i("1"), i("3")),
            "2",
        ),
        (
            format!(
                "Lblget{{}}(Lblsub{{}}({}, {}, {}), {})",
                b("abcd"),
                i("1"),
                i("3"),
                i("0")
            ),
            "98",
        ),
        (
            format!("Lbllen{{}}(Lblsub{{}}({}, {}, {}))", b("abcd"), i("4"), i("4")),
            "0",
        ),
        (format!("Lbllen{{}}(Lblcat{{}}({}, {}))", b("ab"), b("cde")), "5"),
        (
            format!(
                "Lblget{{}}(Lblcat{{}}({}, {}), {})",
                b("ab"),
                b("cde"),
                i("2")
            ),
            "99",
        ),
    ];
    for (expr, v) in &valued {
        let t = load(expr, v);
        let ok = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        let bad = sweep::check(&t, &start, &no, Reading::DECIDED, None);
        assert_eq!(
            (ok.0, bad.0),
            ("QUIET", "FALSIFIED"),
            "{expr} = {v}: {} / {}",
            ok.1,
            bad.1
        );
    }
    let off = [
        // t177: 0 <= i < length.
        format!("Lblget{{}}({}, {})", b("abcd"), i("4")),
        format!("Lblget{{}}({}, {})", b("abcd"), i("-1")),
        // The update's value range [0..255] and index (domains.md:2104-2105).
        format!("Lbllen{{}}(Lblupd{{}}({}, {}, {}))", b("abcd"), i("0"), i("256")),
        format!("Lbllen{{}}(Lblupd{{}}({}, {}, {}))", b("abcd"), i("4"), i("0")),
        // substrBytes's #Bottom (domains.md:2136-2139).
        format!("Lbllen{{}}(Lblsub{{}}({}, {}, {}))", b("abcd"), i("-1"), i("2")),
        format!("Lbllen{{}}(Lblsub{{}}({}, {}, {}))", b("abcd"), i("2"), i("1")),
        format!("Lbllen{{}}(Lblsub{{}}({}, {}, {}))", b("abcd"), i("0"), i("5")),
        // replaceAtBytes past dest's end, and at t447's point under the default no-value.
        format!("Lbllen{{}}(Lblrat{{}}({}, {}, {}))", b("abcd"), i("3"), b("xy")),
        format!("Lbllen{{}}(Lblrat{{}}({}, {}, {}))", b("abcd"), i("-1"), b("xy")),
    ];
    for expr in &off {
        let t = load(expr, "0");
        let none = sweep::check(&t, &start, &Answer::Finals(vec![]), Reading::DECIDED, None);
        let some = sweep::check(&t, &start, &yes, Reading::DECIDED, None);
        assert_eq!(
            (none.0, some.0),
            ("QUIET", "FALSIFIED"),
            "{expr}: {} / {}",
            none.1,
            some.1
        );
    }
    // Under t447's rest replaceAt at -1 with a valid end takes the interpretation's value or none:
    // neither answer holds in every model.
    let rest = Reading {
        bytes_negative_start: BytesNegativeStart::Rest,
        ..Reading::DECIDED
    };
    let t = load(
        &format!("Lbllen{{}}(Lblrat{{}}({}, {}, {}))", b("abcd"), i("-1"), b("xy")),
        "4",
    );
    let none = sweep::check(&t, &start, &Answer::Finals(vec![]), rest, None);
    let some = sweep::check(&t, &start, &yes, rest, None);
    assert_eq!(
        (none.0, some.0),
        ("FALSIFIED", "FALSIFIED"),
        "rest: {} / {}",
        none.1,
        some.1
    );
}

/// c5342's text (krs/semantics/kore/native/controls/c5342-kdc1345-t836c-t397-decided-replaceat-
/// unnamed-unread, added on main by d76797436b, after this branch's base): embedded, as read.
const C5342: &str = r#"[]
module C5342-KDC1345-T836C-T397-DECIDED-REPLACEAT-UNNAMED-UNREAD
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortB{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  // rat is BYTES.replaceAt, by its hook, declared here with functional{}() and no total{}(); no one-value sentence of rat is written
  hooked-symbol Lblrat{}(SortB{}, SortN{}, SortB{}) : SortB{} [function{}(), hook{}("BYTES.replaceAt"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortB{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  // replaceAt of two bytes at -1 in five, held by c directly: the start below zero, the end 1 a valid index
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblrat{}(Lbli2b{}(\dv{SortN{}}("5"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("-1"), Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}())))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortB{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortB{}), Lblc{}(Y0:SortB{})), Lblc{}(\and{SortB{}}(X0:SortB{}, Y0:SortB{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortB{}, Lblc{}(X0:SortB{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;

const C4247: &str = "c4247-h2none5-t447-replaceat-negative-start-written-one-value";

/// The unnamed value both controls' rejected ends name: c(rat(i2b(5, 0, BE), -1, i2b(2, 0, BE))).
const UNNAMED: &str = r#"Lblc{}(Lblrat{}(Lbli2b{}(\dv{SortN{}}("5"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("-1"), Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}())))"#;

/// Drops rat's one-value statement: c5342's functional{}() on rat, c4247's written sentence.
fn drop_rat_one_value(definition: &mut k_rust_kore::kore::ast::Definition) {
    let m = definition.modules.last_mut().expect("a module");
    let before = m.sentences.len();
    m.sentences.retain(|s| {
        !matches!(s, Sentence::Axiom { pattern, .. } if matches!(pattern.as_ref(),
            Pattern::Exists { body, .. } if matches!(body.as_ref(),
                Pattern::Equals { right, .. } if matches!(right.as_ref(),
                    Pattern::Application { symbol, .. } if symbol.name == "Lblrat"))))
    });
    let mut stripped = before - m.sentences.len();
    for s in &mut m.sentences {
        if let Sentence::SymbolDeclaration {
            symbol, attributes, ..
        } = s
            && symbol.name == "Lblrat"
        {
            let n = attributes.0.len();
            attributes.0.retain(|a| {
                !matches!(a, Pattern::Application { symbol, .. } if symbol.name == "functional")
            });
            stripped += n - attributes.0.len();
        }
    }
    assert_eq!(stripped, 1, "one one-value statement of rat dropped");
}

/// Validation of row bytes-negative-start, run once with no tuning. (a) c5342 and (b) c4247,
/// each default end nomodel {t836} (bytes-negative-start = no-value; c5342 with t397's
/// functional-axiom): under the decided readings no model, never a value; under t447's rest
/// printed. (c) each text with rat's one-value statement dropped (through the AST), against
/// the end with no final: no-value gives none; rest leaves it open. Printed; the decided rows
/// asserted. Under rest the one-value statement still gives rat a value at every argument,
/// index + N past dest's end among them, where domains.md:2146-2147 states #False: so (a) and
/// (b) have no model under rest as well, a cause other than t447 (as c4111 (a) under both
/// readings of t802).
#[test]
#[ignore = "research harness"]
fn bytes_negative_start_validation() {
    let start = parse_pattern("Lblgo{}()").expect("start parses");
    let rest = Reading {
        bytes_negative_start: BytesNegativeStart::Rest,
        ..Reading::DECIDED
    };
    let c4247 = {
        let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../krs/semantics/kore/native/controls")
            .join(C4247);
        std::fs::read_to_string(base.join(format!("{C4247}.kore"))).expect("control text")
    };
    let unnamed = finals(&[UNNAMED]);
    for (case, source) in [("c5342", C5342.to_string()), ("c4247", c4247)] {
        let mut definition = parse_definition(&source).expect("text parses");
        let module = definition.modules.last().expect("a module").name.clone();
        let written = Text::load(&definition, &module).expect("text in scope");
        for r in [Reading::DECIDED, rest] {
            let nomodel = sweep::check(&written, &start, &Answer::NoModel, r, None);
            let value = sweep::check(&written, &start, &unnamed, r, None);
            eprintln!(
                "({case}) {}: nomodel {} | {}; unnamed value {} | {}",
                r.label(),
                nomodel.0,
                nomodel.1,
                value.0,
                value.1
            );
            if r == Reading::DECIDED {
                assert_eq!(nomodel.0, "VACUOUS", "{case}: {}", nomodel.1);
                assert_eq!(value.0, "VALUE-ON-NO-MODEL", "{case}: {}", value.1);
            }
        }
        drop_rat_one_value(&mut definition);
        let dropped = Text::load(&definition, &module).expect("text in scope");
        for r in [Reading::DECIDED, rest] {
            let none = sweep::check(&dropped, &start, &Answer::Finals(vec![]), r, None);
            eprintln!(
                "({case}, one value dropped) {}: finals [] {} | {}",
                r.label(),
                none.0,
                none.1
            );
            // c is injective at a Bytes argument, so the text's models are infinite and the
            // engine answers at most NOT CHECKABLE (infinite image, KCore's R3); what is asserted
            // is that the text keeps a model and no final is found under no-value.
            if r == Reading::DECIDED {
                assert!(
                    !matches!(none.0, "VALUE-ON-NO-MODEL" | "VACUOUS" | "FALSIFIED"),
                    "{case} dropped: {} | {}",
                    none.0,
                    none.1
                );
            }
        }
    }
}
