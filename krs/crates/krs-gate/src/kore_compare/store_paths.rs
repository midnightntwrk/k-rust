//! The Nix store object paths in attribute strings, replaced by one fixed name.
//!
//! K records the path of its prelude (`domains.md`) in the `Source` attributes of the sentences the
//! prelude declares, and that path names K's Nix store object, `/nix/store/<hash>-<name>`, whose
//! hash differs between installations of one K release. A stored reference definition spells each
//! such object path in an attribute string as [`STORE_OBJECT`], keeping the path below it.
//! Attributes are metadata, and the comparator drops `Source`, so the rewrite changes no sentence
//! it compares. Patterns are never rewritten: a string in a pattern is part of what a sentence says.

use std::borrow::Cow;

use k_rust::kore::ast::{Attributes, Definition, KoreString, Pattern};

use super::sentence_attributes_mut;

/// The fixed spelling of a Nix store object path.
pub(super) const STORE_OBJECT: &str = "NIX-STORE";

const STORE: &str = "/nix/store/";
const HASH_LENGTH: usize = 32;

/// Replace each Nix store object path in the attributes of the definition, its modules, and their sentences.
pub(super) fn replace_store_paths(definition: &mut Definition) {
    replace_in_attributes(&mut definition.attributes);
    for module in &mut definition.modules {
        replace_in_attributes(&mut module.attributes);
        for sentence in &mut module.sentences {
            replace_in_attributes(sentence_attributes_mut(sentence));
        }
    }
}

fn replace_in_attributes(attributes: &mut Attributes) {
    let mut pending: Vec<&mut Pattern> = attributes.0.iter_mut().collect();
    while let Some(pattern) = pending.pop() {
        match pattern {
            Pattern::String(text) => {
                if let Ok(value) = text.as_utf8()
                    && let Cow::Owned(replaced) = without_store_objects(value)
                {
                    *text = KoreString::from(replaced);
                }
            }
            Pattern::Application { arguments, .. } => pending.extend(arguments.iter_mut()),
            _ => {}
        }
    }
}

/// `text` with each `/nix/store/<hash>-<name>` replaced by [`STORE_OBJECT`].
///
/// The hash is 32 characters of `[0-9a-z]`, and the name runs to the next `/`, `"`, `)`, or
/// whitespace, which a store object's name never holds.
fn without_store_objects(text: &str) -> Cow<'_, str> {
    let bytes = text.as_bytes();
    let mut result = String::new();
    let mut copied = 0;
    let mut search = 0;
    while let Some(found) = text[search..].find(STORE) {
        let start = search + found;
        let hash = start + STORE.len();
        let is_object = bytes.len() > hash + HASH_LENGTH
            && bytes[hash..hash + HASH_LENGTH]
                .iter()
                .all(|byte| byte.is_ascii_digit() || byte.is_ascii_lowercase())
            && bytes[hash + HASH_LENGTH] == b'-';
        if !is_object {
            search = hash;
            continue;
        }
        let name = hash + HASH_LENGTH + 1;
        let end = text[name..]
            .find(|character: char| {
                matches!(character, '/' | '"' | ')') || character.is_whitespace()
            })
            .map_or(text.len(), |offset| name + offset);
        result.push_str(&text[copied..start]);
        result.push_str(STORE_OBJECT);
        copied = end;
        search = end;
    }
    if result.is_empty() {
        Cow::Borrowed(text)
    } else {
        result.push_str(&text[copied..]);
        Cow::Owned(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_store_object_path_keeps_the_path_below_the_object() {
        let hash = "a".repeat(32);
        let prelude = format!(
            "Source(/nix/store/{hash}-k-7.1.337-4a46d123/include/kframework/builtin/domains.md)"
        );
        assert_eq!(
            without_store_objects(&prelude),
            "Source(NIX-STORE/include/kframework/builtin/domains.md)"
        );
        let two = format!("/nix/store/{hash}-a /nix/store/{hash}-b)");
        assert_eq!(without_store_objects(&two), "NIX-STORE NIX-STORE)");
    }

    #[test]
    fn a_path_that_names_no_store_object_is_kept() {
        for text in [
            "Source(/work/definition.k)",
            "/nix/store/short-name/x",
            &format!("/nix/store/{}-name", "A".repeat(32)),
            &format!("/nix/store/{}", "a".repeat(32)),
        ] {
            assert!(matches!(without_store_objects(text), Cow::Borrowed(kept) if kept == text));
        }
    }
}
