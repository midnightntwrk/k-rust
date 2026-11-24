//! `kink/terminology.toml` is kink's vocabulary. This test checks its shape, so that the file
//! stays a registry a reader and a tool can rely on.
//! - Every `[[term]]` has a nonempty `name`, `definition` and `in_kink`.
//! - Every `status` is `exists`, `rename` or `proposed`.
//! - No two terms share a name.
//! - No retired word is still a term.

use std::collections::BTreeSet;
use std::path::Path;

#[test]
fn the_vocabulary_is_a_well_formed_registry() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../terminology.toml");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let document: toml::Table = toml::from_str(&text).unwrap_or_else(|e| panic!("{e}"));
    let keys: BTreeSet<&str> = document.keys().map(String::as_str).collect();
    assert_eq!(keys, BTreeSet::from(["retired", "term"]), "top-level keys");

    let terms = document["term"]
        .as_array()
        .expect("[[term]] is an array of tables");
    let mut names = BTreeSet::new();
    for term in terms {
        let term = term.as_table().expect("each [[term]] is a table");
        let fields: BTreeSet<&str> = term.keys().map(String::as_str).collect();
        assert_eq!(
            fields,
            BTreeSet::from(["definition", "in_kink", "name", "status"]),
            "{term:?}"
        );
        let field = |key: &str| {
            let value = term[key]
                .as_str()
                .unwrap_or_else(|| panic!("{key} of {term:?}"));
            assert!(!value.trim().is_empty(), "an empty {key} in {term:?}");
            value
        };
        let name = field("name");
        field("definition");
        field("in_kink");
        assert!(
            ["exists", "rename", "proposed"].contains(&field("status")),
            "{name}: status"
        );
        assert!(names.insert(name), "{name} is defined twice");
    }

    let retired = document["retired"]
        .as_table()
        .expect("[retired] is a table");
    for (word, replacement) in retired {
        assert!(
            !names.contains(word.as_str()),
            "{word} is retired and still a term"
        );
        assert!(
            replacement
                .as_str()
                .is_some_and(|text| !text.trim().is_empty()),
            "{word}: its replacement"
        );
    }
}
