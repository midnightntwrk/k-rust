//! The directory a definition was compiled in, replaced by one fixed name in its `Source` attributes.
//!
//! A K tool records in each `Source` attribute the absolute path of the file a sentence comes from,
//! `Source(PATH)`. For the files of the text itself that path lies in the directory the tool ran
//! in, a scratch directory of one machine and one run, so a stored definition that keeps it names a
//! host path. Given that directory, the source root, as an explicit argument (it is never inferred
//! from the paths), each `Source` path at or below it is spelled [`SOURCE_ROOT`], keeping the path
//! below it: `Source(/work/run/def.k)` with source root `/work/run` becomes `Source(SOURCE-ROOT/def.k)`.
//!
//! The rewrite runs after the Nix store object paths are spelled `NIX-STORE` (`store_paths`), and
//! then every `Source` path must begin with one of the two names or be a krust embedded file,
//! `krust-builtin://NAME` (a file krust carries in its binary, named by no host path, kept as
//! written): any other path, or a `Source` attribute that is not one string `Source(PATH)`, is an
//! error that names it, so no host path is kept silently. A path is under the root by its components, read lexically (the run directory
//! need not exist any more): root `/work/run` holds `/work/run/def.k`, not `/work/run-old/def.k`,
//! and a path whose part below the root has a `..` component is not under it. A path that already
//! begins with either name is kept, so canonicalizing a canonical text changes nothing.
//! `Source` is metadata that the comparator drops, so the rewrite changes no sentence it compares.

use std::collections::BTreeSet;

use k_rust::kore::ast::{Attributes, Definition, KoreString, Pattern};

use super::store_paths::STORE_OBJECT;
use super::{CompareError, sentence_attributes_mut};

/// The fixed spelling of the definition's source root.
pub(super) const SOURCE_ROOT: &str = "SOURCE-ROOT";

const SOURCE_ATTRIBUTE: &str = "org'Stop'kframework'Stop'attributes'Stop'Source";

/// The scheme krust writes for a file embedded in its binary: `krust-builtin://domains.md`.
const KRUST_BUILTIN: &str = "krust-builtin://";

/// Replace the source root in each `Source` attribute of the definition, its modules, and their
/// sentences, and refuse any `Source` path left that names neither the source root, a Nix store
/// object, nor a krust embedded file.
pub(super) fn replace_source_root(
    definition: &mut Definition,
    root: &str,
) -> Result<(), CompareError> {
    let root = source_root(root)?;
    let mut refused = BTreeSet::new();
    replace_in_attributes(&mut definition.attributes, root, &mut refused);
    for module in &mut definition.modules {
        replace_in_attributes(&mut module.attributes, root, &mut refused);
        for sentence in &mut module.sentences {
            replace_in_attributes(sentence_attributes_mut(sentence), root, &mut refused);
        }
    }
    if refused.is_empty() {
        return Ok(());
    }
    let mut message = format!(
        "Source attributes that name neither the source root {root}, a Nix store object, nor a krust embedded file ({} distinct):",
        refused.len()
    );
    for value in &refused {
        message.push_str("\n  ");
        message.push_str(value);
    }
    Err(CompareError::new(message))
}

/// The root without trailing slashes; it must be absolute and not `/` itself.
fn source_root(root: &str) -> Result<&str, CompareError> {
    let trimmed = root.trim_end_matches('/');
    if !root.starts_with('/') || trimmed.is_empty() {
        return Err(CompareError::new(format!(
            "the source root must be an absolute directory other than /, not {root:?}"
        )));
    }
    Ok(trimmed)
}

fn replace_in_attributes(attributes: &mut Attributes, root: &str, refused: &mut BTreeSet<String>) {
    for attribute in &mut attributes.0 {
        let Pattern::Application { symbol, arguments } = attribute else {
            continue;
        };
        if symbol.name.as_str() != SOURCE_ATTRIBUTE {
            continue;
        }
        let value = match arguments.as_mut_slice() {
            [Pattern::String(text)] => text,
            _ => {
                refused.insert(format!(
                    "a Source attribute that is not one string: {} arguments",
                    arguments.len()
                ));
                continue;
            }
        };
        let Ok(written) = value.as_utf8() else {
            refused.insert("a Source attribute whose string is not UTF-8".into());
            continue;
        };
        let Some(path) = written
            .strip_prefix("Source(")
            .and_then(|rest| rest.strip_suffix(')'))
        else {
            refused.insert(written.to_owned());
            continue;
        };
        if names_placeholder(path, STORE_OBJECT)
            || names_placeholder(path, SOURCE_ROOT)
            || names_builtin(path)
        {
            continue;
        }
        match below_root(path, root) {
            Some(below) => *value = KoreString::from(format!("Source({SOURCE_ROOT}{below})")),
            None => {
                refused.insert(written.to_owned());
            }
        }
    }
}

/// Whether `path` is `name` or begins with `name/`.
fn names_placeholder(path: &str, name: &str) -> bool {
    path.strip_prefix(name)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

/// Whether `path` is a krust embedded file: `krust-builtin://` followed by one file name. The
/// name is a single path component, so no host path (`krust-builtin:///abs/path`, `a/b`) passes
/// as an embedded file.
fn names_builtin(path: &str) -> bool {
    path.strip_prefix(KRUST_BUILTIN).is_some_and(|name| {
        !name.is_empty() && !name.contains('/') && name != "." && name != ".."
    })
}

/// The part of `path` below `root`, empty or beginning with `/`, when `path` is at or below `root`
/// and that part has no `..` component.
fn below_root<'a>(path: &'a str, root: &str) -> Option<&'a str> {
    let below = path.strip_prefix(root)?;
    let under = below.is_empty() || below.starts_with('/');
    (under && !below.split('/').any(|component| component == "..")).then_some(below)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_is_below_the_root_by_its_components() {
        assert_eq!(below_root("/work/run/def.k", "/work/run"), Some("/def.k"));
        assert_eq!(below_root("/work/run/a/b.k", "/work/run"), Some("/a/b.k"));
        assert_eq!(below_root("/work/run", "/work/run"), Some(""));
        assert_eq!(below_root("/work/run-old/def.k", "/work/run"), None);
        assert_eq!(below_root("/work/run/../etc/x.k", "/work/run"), None);
        assert_eq!(below_root("/work/def.k", "/work/run"), None);
    }

    #[test]
    fn the_root_is_absolute_and_its_trailing_slashes_do_not_matter() {
        assert_eq!(source_root("/work/run/").unwrap(), "/work/run");
        assert_eq!(source_root("/work/run").unwrap(), "/work/run");
        for root in ["/", "//", "work/run", ""] {
            assert!(source_root(root).is_err(), "{root:?}");
        }
    }

    #[test]
    fn a_placeholder_is_named_only_as_a_whole_component() {
        assert!(names_placeholder("SOURCE-ROOT/def.k", SOURCE_ROOT));
        assert!(names_placeholder("NIX-STORE/include/x.md", STORE_OBJECT));
        assert!(!names_placeholder("SOURCE-ROOTS/def.k", SOURCE_ROOT));
    }

    #[test]
    fn a_krust_embedded_file_is_named_by_its_scheme_and_a_name() {
        assert!(names_builtin("krust-builtin://domains.md"));
        for near in [
            "krust-builtin://",
            "krust-builtin:/domains.md",
            "krust-builtins://domains.md",
            "/work/krust-builtin://domains.md",
            "krust-builtin:///home/user/domains.md",
            "krust-builtin://include/domains.md",
            "krust-builtin://..",
            "krust-builtin://.",
        ] {
            assert!(!names_builtin(near), "{near}");
        }
    }
}
