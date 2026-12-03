//! The JSON behind `koreKFloatText` (`src/float_text.rs`), compiled here on its own: the crate's
//! library links against Node's symbols and has no test harness.

#[path = "../src/float_text.rs"]
mod float_text;

use serde_json::{Value, json};

fn read(literal: &str) -> Value {
    serde_json::from_str(&float_text::kore_k_float_text(literal)).expect("JSON")
}

#[test]
fn a_value_is_its_text_and_each_refusal_is_its_kind() {
    assert_eq!(read("1.5e3"), json!({ "text": "1500.0p53x11" }));
    assert_eq!(read("-0.0f"), json!({ "text": "-0.0p24x8" }));
    // Above range: the literal's own rational, unrounded.
    assert_eq!(
        read("1.0e39f"),
        json!({ "text": "1000000000000000000000000000000000000000.0p24x8" })
    );
    assert_eq!(
        read("-1.0e309"),
        json!({ "text": format!("-1{}.0p53x11", "0".repeat(309)) })
    );
    for (literal, kind) in [
        ("NaN", "nan"),
        ("-Infinityf", "infinity"),
        ("1.0p24x", "unreadable"),
        ("1.0p0x11", "unreadable"),
    ] {
        let value = read(literal);
        assert_eq!(value["refused"], kind, "{literal}");
        assert!(value["reason"].as_str().is_some_and(|reason| !reason.is_empty()));
        assert!(value.get("text").is_none(), "{literal}");
    }
}
