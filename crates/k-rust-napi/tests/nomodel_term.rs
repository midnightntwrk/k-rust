//! The KAST JSON behind `krustNomodelTermNative` (`src/nomodel_term.rs`), compiled here on its
//! own: the crate's library links against Node's symbols and has no test harness.

#[path = "../src/nomodel_term.rs"]
mod nomodel_term;

use nomodel_term::nomodel_term_json;

fn ids(entries: &[&str]) -> Vec<String> {
    entries.iter().map(|&entry| entry.to_owned()).collect()
}

/// The term's KAST text, by k-rust's printer over the JSON read back by k-rust's reader.
fn printed(json: &str) -> String {
    let term = k_rust::kast::json::from_str(json).expect("KAST JSON v4");
    k_rust::kast::printer::Printer::new()
        .try_print_term(&term)
        .expect("printable")
}

#[test]
fn a_nomodel_term_is_a_function_of_its_set_of_entries() {
    let one = nomodel_term_json(&ids(&["kk:t100-ctor-unit"])).expect("one id");
    assert_eq!(
        printed(&one),
        r#"nomodel(`SetItem`(#token("\"kk:t100-ctor-unit\"","String")))"#
    );

    let forward = nomodel_term_json(&ids(&["kk:t12-a", "kk:t9-b"])).expect("two ids");
    let backward = nomodel_term_json(&ids(&["kk:t9-b", "kk:t12-a"])).expect("two ids");
    let repeated = nomodel_term_json(&ids(&["kk:t9-b", "kk:t12-a", "kk:t9-b"])).expect("ids");
    assert_eq!(forward, backward);
    assert_eq!(forward, repeated);
    assert_eq!(
        printed(&forward),
        r#"nomodel(`_Set_`(`SetItem`(#token("\"kk:t12-a\"","String")),`SetItem`(#token("\"kk:t9-b\"","String"))))"#
    );
}

#[test]
fn an_empty_set_of_entries_is_refused() {
    // The cause is the emptiness alone: the same call with one id gives a term (above).
    let refusal = nomodel_term_json(&[]).expect_err("no entry");
    assert!(refusal.contains("names no entry"), "{refusal}");
}
