//! A native sentence's `Location` is the span of the item its author wrote it at, through real
//! collection: the collector reads the file, records each item's line and column in the
//! Definition IR, and `krs build` writes `Location(L1,C1,L2,C2)` beside `Source` (one-based
//! lines and Unicode-scalar columns, `L2,C2` just after the item's last character).
//!
//! A whitespace-only edit of the Rust file moves `Location` and nothing else of the native KORE,
//! and nothing of the Definition IR but its provenance tables (byte ranges, file digests and
//! the items' lines and columns).

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

/// One sentence of each kind the place rule distinguishes: a sort entry, a variant, a
/// function-shorthand function and its equation, the configuration, a readable row, a `rules!`
/// clause, and (with `raw`) a `raw_k!` sentence.
const SOURCE: &str = r#"use k::builtin::{Int, KSequence, int};
use k::{KItem, KResult, Term};

k::sorts! {
    Exp: KItem;
    impl Exp for Int;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("go({value})")]
    Go { value: Int },
    #[k::syntax("done")]
    Done(),
}

/// A function whose one equation the shorthand writes.
#[k::function(total, internal)]
pub fn Double(value: Term<Int>) -> Term<Int> {
    int::add(value, value)
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: k::k![pgm] }
    }
}

k::rules! {
    for Exp;
    use ExpSyntax::*;

    /// A readable row.
    finish: Go { value: 0 } => Done();
}

k::rules! {
    for Machine;
    use ExpSyntax::*;

    step: {
        k: [Done()],
    } => {
        k: [Go { value: Double(1) }],
    };
}
"#;

const RAW: &str = "\nk::raw_k!(r#\"rule <k> done => .K ... </k> [label(raw-done)]\"#);\n";

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

/// A one-package workspace named `located` whose library is `source`.
fn package(root: &Path, source: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), source).unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        format!(
            "[package]\nname = \"located\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-LOCATED\"\nallow-raw-k = true\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    manifest
}

/// `krs <command>` of the package's `main` definition into `directory` (`build` for the
/// Haskell backend): the output directory.
fn krs(target: &Path, manifest: &Path, command: &[&str], directory: &str) -> PathBuf {
    let output = manifest.with_file_name(directory);
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let result = process
        .args(command)
        .arg("--manifest-path")
        .arg(manifest)
        .args(["--package", "located", "--definition", "main", "--output"])
        .arg(&output)
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    output
}

fn native_kore(target: &Path, manifest: &Path, directory: &str) -> String {
    let output = krs(
        target,
        manifest,
        &["build", "--backend", "haskell"],
        directory,
    );
    fs::read_to_string(output.join("definition.kore")).unwrap()
}

/// The KORE sentence (sort, symbol, axiom, claim) or module end that holds `needle`.
fn sentence<'a>(kore: &'a str, needle: &str) -> &'a str {
    let at = kore
        .find(needle)
        .unwrap_or_else(|| panic!("the KORE holds {needle}"));
    let keywords = [
        "\n  sort ",
        "\n  symbol ",
        "\n  axiom",
        "\n  claim",
        "\nendmodule",
    ];
    let start = keywords
        .iter()
        .filter_map(|keyword| kore[..at + needle.len()].rfind(keyword))
        .max()
        .unwrap();
    let end = keywords
        .iter()
        .filter_map(|keyword| kore[at + 1..].find(keyword).map(|offset| at + 1 + offset))
        .min()
        .unwrap_or(kore.len());
    &kore[start..end]
}

/// The `Location` of the sentence that holds `needle`, `L1,C1,L2,C2`.
fn location<'a>(kore: &'a str, needle: &str) -> Option<&'a str> {
    let sentence = sentence(kore, needle);
    let start = sentence.find("\"Location(")? + "\"Location(".len();
    let end = start + sentence[start..].find(')')?;
    Some(&sentence[start..end])
}

/// The span in `source` from the start of `first` to the end of the first `last` after it, as a
/// `Location`'s `L1,C1,L2,C2`: one-based lines and Unicode-scalar columns, the end exclusive.
fn span(source: &str, first: &str, last: &str) -> String {
    let start = source.find(first).unwrap();
    let end = start + source[start..].find(last).unwrap() + last.len();
    let position = |offset: usize| {
        let line = source[..offset].matches('\n').count() + 1;
        let line_start = source[..offset]
            .rfind('\n')
            .map_or(0, |newline| newline + 1);
        (line, source[line_start..offset].chars().count() + 1)
    };
    let (start_line, start_column) = position(start);
    let (end_line, end_column) = position(end);
    format!("{start_line},{start_column},{end_line},{end_column}")
}

/// `text` with every `Location` attribute removed and every whitespace character dropped.
fn without_locations(text: &str) -> String {
    const LOCATION: &str = "org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(";
    let mut rest = text;
    let mut kept = String::new();
    while let Some(start) = rest.find(LOCATION) {
        kept.push_str(&rest[..start]);
        let after = &rest[start..];
        let end = after.find(")\")").expect("a Location attribute closes") + 3;
        rest = after[end..].trim_start().trim_start_matches(',');
    }
    kept.push_str(rest);
    kept.chars()
        .filter(|character| !character.is_whitespace())
        .collect::<String>()
        .replace(",]", "]")
}

/// Each placed sentence's `Location` is its item's span, whatever the kind; a package's module
/// is no item and has none.
#[test]
fn each_placed_sentence_s_location_is_the_span_of_its_item() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let source = format!("{SOURCE}{RAW}");
    let manifest = package(temporary.path(), &source);
    let kore = native_kore(target.path(), &manifest, "native");
    let cases = [
        ("sort SortExp{}", span(&source, "Exp: KItem;", ";")),
        (
            "symbol LblexpSyntaxGo{}",
            span(&source, "#[k::syntax(\"go", "Go { value: Int }"),
        ),
        (
            "symbol Lbldouble{}",
            span(&source, "/// A function whose", "value)\n}"),
        ),
        (
            "label{}(\"org_krs_located--double\")",
            span(&source, "/// A function whose", "value)\n}"),
        ),
        (
            "symbol Lbl'-LT-'k'-GT-'{}",
            span(&source, "#[k::configuration]", "KSequence,\n}"),
        ),
        (
            "label{}(\"ORG-KRS-LOCATED.finish\")",
            span(&source, "/// A readable row.", "Done();"),
        ),
        (
            "label{}(\"ORG-KRS-LOCATED.step\")",
            span(&source, "step: {", "    };"),
        ),
        // A `raw_k!` text written as a raw string maps into the file exactly: its K sentence.
        (
            "label{}(\"raw-done\")",
            span(&source, "rule <k> done", "[label(raw-done)]"),
        ),
    ];
    for (needle, expected) in &cases {
        assert_eq!(location(&kore, needle), Some(expected.as_str()), "{needle}");
    }
    assert_eq!(location(&kore, "\nendmodule"), None);
}

/// A whitespace-only edit (lines before every item, spaces inside a row) moves each `Location`
/// after it and nothing else of the native KORE: every other attribute, every label and every
/// `UNIQUE'Unds'ID`. The Definition IR's body is unchanged; its provenance tables (file digests,
/// byte ranges, the items' lines and columns) move, as its byte ranges always did.
#[test]
fn a_whitespace_edit_moves_location_and_nothing_else() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(temporary.path(), SOURCE);
    let before = native_kore(target.path(), &manifest, "before");
    let before_ir = krs(target.path(), &manifest, &["emit-k", "--ir"], "before-ir");
    let edited = format!(
        "\n\n{}",
        SOURCE.replace(
            "    finish: Go { value: 0 } => Done();",
            "      finish: Go { value: 0 }   =>   Done();",
        )
    );
    fs::write(manifest.with_file_name("src").join("lib.rs"), &edited).unwrap();
    let after = native_kore(target.path(), &manifest, "after");
    let after_ir = krs(target.path(), &manifest, &["emit-k", "--ir"], "after-ir");

    assert_ne!(before, after);
    assert_eq!(without_locations(&before), without_locations(&after));
    for (needle, first, last) in [
        ("label{}(\"ORG-KRS-LOCATED.step\")", "step: {", "    };"),
        (
            "label{}(\"ORG-KRS-LOCATED.finish\")",
            "/// A readable row.",
            "Done();",
        ),
        ("sort SortExp{}", "Exp: KItem;", ";"),
    ] {
        assert_eq!(
            location(&before, needle),
            Some(span(SOURCE, first, last).as_str())
        );
        assert_eq!(
            location(&after, needle),
            Some(span(&edited, first, last).as_str())
        );
    }

    for artifact in [
        "definition-ir.json",
        "semantic-ir.json",
        "descriptor-bundle.json",
    ] {
        let read = |directory: &Path| {
            let mut value: serde_json::Value =
                serde_json::from_str(&fs::read_to_string(directory.join(artifact)).unwrap())
                    .unwrap();
            let tables = value.as_object_mut().unwrap().remove("provenance").unwrap();
            (value, tables)
        };
        let (before_body, before_tables) = read(&before_ir);
        let (after_body, after_tables) = read(&after_ir);
        assert_eq!(before_body, after_body, "{artifact}");
        for table in ["packages", "labels"] {
            assert_eq!(
                before_tables[table], after_tables[table],
                "{artifact} {table}"
            );
        }
        // The files' content digests and the frames' ranges and lines move.
        assert_ne!(before_tables["files"], after_tables["files"], "{artifact}");
        assert_ne!(
            before_tables["frames"], after_tables["frames"],
            "{artifact}"
        );
        assert_eq!(before_tables["items"], after_tables["items"], "{artifact}");
    }
    // The emitted K's `// KRS` lines hold no position.
    assert_eq!(
        fs::read_to_string(before_ir.join("definition.k")).unwrap(),
        fs::read_to_string(after_ir.join("definition.k")).unwrap()
    );
}
