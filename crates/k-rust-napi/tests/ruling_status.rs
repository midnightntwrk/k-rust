//! The reader behind `entryRulingStatus` (`src/ruling_status.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/ruling_status.rs"]
mod ruling_status;

use std::path::{Path, PathBuf};

fn status(text: &str) -> Option<String> {
    ruling_status::ruling_status("e", text).unwrap_or_else(|error| panic!("{error}"))
}

fn assert_error(text: &str, parts: &[&str]) {
    let error = match ruling_status::ruling_status("e", text) {
        Ok(status) => panic!("expected an error, got {status:?}"),
        Err(error) => error,
    };
    assert!(error.starts_with("e: "), "{error}");
    for part in parts {
        assert!(error.contains(part), "{error:?} does not contain {part:?}");
    }
}

#[test]
fn status_is_the_string_written() {
    assert_eq!(
        status("[ruling]\nstatus = \"settled\"\n").as_deref(),
        Some("settled")
    );
    assert_eq!(
        status("[ruling]\nstatus = \"unsettled\"\n[ruling.kore.end]\nfinals = []\n").as_deref(),
        Some("unsettled")
    );
    // A value the schema does not list is still given as written.
    assert_eq!(
        status("[ruling]\nstatus = \"pending\"\n").as_deref(),
        Some("pending")
    );
}

#[test]
fn no_ruling_or_no_status_is_none() {
    assert_eq!(status(""), None);
    assert_eq!(status("[default]\nstatus = \"settled\"\n"), None);
    assert_eq!(status("status = \"settled\"\n"), None);
    assert_eq!(status("[ruling]\nstatement = \"s\"\n"), None);
    assert_eq!(status("[ruling.kore.end]\nfinals = []\n"), None);
    // Contrast, differing only in the status: the same ruling with one gives it.
    assert_eq!(
        status("[ruling]\nstatus = \"settled\"\n[ruling.kore.end]\nfinals = []\n").as_deref(),
        Some("settled")
    );
}

#[test]
fn a_status_that_is_no_string_is_refused() {
    assert_error(
        "[ruling]\nstatus = 1\n",
        &["[ruling] status is a integer, not a string"],
    );
    assert_error(
        "[ruling]\nstatus = [\"settled\"]\n",
        &["[ruling] status is a array, not a string"],
    );
    assert_error(
        "[ruling.status]\nvalue = \"settled\"\n",
        &["[ruling] status is a table, not a string"],
    );
    assert_error(
        "ruling = \"settled\"\n",
        &["[ruling] is a string, not a table"],
    );
    assert_error("[ruling\nstatus = \"settled\"\n", &["not valid TOML"]);
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("test/fixtures/entries")
        .join(name)
}

/// The fixture entries the TypeScript test reads through the binding give these statuses.
#[test]
fn fixture_entries_give_their_status() {
    let read = |name: &str| ruling_status::read_entry_dir(&fixture(name));
    assert_eq!(read("final-pattern").unwrap().as_deref(), Some("settled"));
    assert_eq!(
        read("malformed-final").unwrap().as_deref(),
        Some("unsettled")
    );
    assert_eq!(read("no-ruling").unwrap(), None);
    assert_eq!(read("no-status").unwrap(), None);
    let error = read("status-not-string").unwrap_err();
    assert!(
        error.contains("status-not-string")
            && error.contains("[ruling] status is a integer, not a string"),
        "{error}"
    );
    let error = read("no-such-entry").unwrap_err();
    assert!(
        error.contains("no-such-entry") && error.contains("cannot read entry.toml"),
        "{error}"
    );
}

#[path = "../../k-rust/tests/support/kore_root.rs"]
mod kore_root;

fn catalogue() -> PathBuf {
    kore_root::kore_root()
}

/// The frozen copies of krs catalogue entries under `test/fixtures/catalogue`, copied at
/// c21cb6e922, so that a krs decision moving a status does not move a test of the reader.
fn frozen() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("test/fixtures/catalogue")
}

/// The named entries are frozen copies (see [`frozen`]); the sweep below reads every live entry
/// and case, stating no status of its own.
#[test]
fn catalogue_entries_and_cases_give_their_status() {
    let read = |relative: &str| {
        ruling_status::read_entry_dir(&frozen().join(relative))
            .unwrap_or_else(|error| panic!("{error}"))
    };
    assert_eq!(read("texts/t01-rule-applies").as_deref(), Some("settled"));
    assert_eq!(
        read("cases/c08-undef-rhs-blocks").as_deref(),
        Some("unsettled")
    );
    assert_eq!(
        read("texts/t420-priority-numerals").as_deref(),
        Some("settled")
    );
    let mut read_some = 0;
    for kind in ["cases", "texts"] {
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(catalogue().join(kind))
            .unwrap()
            .map(|dir| dir.unwrap().path())
            .filter(|dir| dir.join("entry.toml").is_file())
            .collect();
        dirs.sort();
        for dir in dirs {
            ruling_status::read_entry_dir(&dir).unwrap_or_else(|error| panic!("{error}"));
            read_some += 1;
        }
    }
    assert!(read_some > 0);
}
