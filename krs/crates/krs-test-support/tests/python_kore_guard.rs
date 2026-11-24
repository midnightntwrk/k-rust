//! The guard against Python that handles KORE or K text (owner rule, 2026-11-24).
//!
//! The test reads every tracked `.py` file of the repository (`git ls-files -z -- '*.py'`) as raw
//! bytes, comments and strings included, and flags the file when one of [`MARKERS`] occurs in it.
//! A flagged file passes only when `python_kore_guard.allowlist` lists it with the git blob id of
//! its exact bytes. The list is debt, not permission: a listed file that changes in any way fails
//! the test, so a listed file is never edited or grown, only ported (deleted, or rid of every
//! marker, which makes its entry stale). A listed file that is no longer flagged, or no longer
//! tracked, fails the test as stale, so the list only shrinks.
//!
//! The markers are KORE syntax that ordinary Python plumbing has no reason to spell:
//! - `sentence`: a KORE sentence keyword at a token boundary: `axiom{` or `claim{` (the brace
//!   right after the keyword, so prose such as `f"claim {label}"` is not one), `symbol NAME{` or
//!   `sort NAME{` (a name before the brace, so `f"symbol {name}"` is not one), and `hooked-symbol`
//!   or `hooked-sort`;
//! - `domain-value`: `\dv{`;
//! - `injection`: `inj{` at a token boundary;
//! - `label-mangling`: `Lbl` at a token boundary followed by a letter, `'`, `#` or `{`
//!   (`Lbl'Unds'`, `LblfooBar`, `f"Lbl{name}"`);
//! - `sort-mangling`: `Sort` at a token boundary, an optional capitalized name, then `{`
//!   (`SortInt{}`, `f"Sort{name}{{}}"`);
//! - `connective`: a matching-logic connective applied to its sort parameters: `\and{`, `\or{`,
//!   `\not{`, `\implies{`, `\iff{`, `\rewrites{`, `\equals{`, `\ceil{`, `\floor{`, `\in{`,
//!   `\top{`, `\bottom{`, `\exists{`, `\forall{`, `\next{`, `\mu{`, `\nu{`;
//! - `attribute`: a KORE attribute opening an attribute list, `[name{}(`.
//!
//! A brace (or parenthesis) may be written regex-escaped (`\{`, `\}`, `\(`), so a Python regex
//! that matches KORE text is flagged as KORE text is. K surface syntax that holds none of these
//! (a K module written as a test fixture, `endmodule` alone) is not detected.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The allowlist's file name, next to this test.
const ALLOWLIST: &str = "python_kore_guard.allowlist";

/// The rule and the Rust alternative, which every failure states.
const RULE: &str = "\
Rule (owner, 2026-11-24): no Python parses, prints, encodes, decodes, compares, normalizes or interprets KORE or K text; Python may only plumb the JSON or TOML that the Rust tools emit.
Use the Rust surface instead: crates/k-rust-kore (KORE parse, print, normalize, compare) or the krs crates; only the owner may add an allowlist entry.";

/// A marker: whether it occurs at a position of the bytes.
type Matcher = fn(&[u8], usize) -> bool;

/// The markers, by name, each a matcher over the bytes at one position.
const MARKERS: [(&str, Matcher); 7] = [
    ("sentence", sentence),
    ("domain-value", domain_value),
    ("injection", injection),
    ("label-mangling", label_mangling),
    ("sort-mangling", sort_mangling),
    ("connective", connective),
    ("attribute", attribute),
];

/// The matching-logic connectives the `connective` marker names.
const CONNECTIVES: [&str; 17] = [
    "and", "or", "not", "implies", "iff", "rewrites", "equals", "ceil", "floor", "in", "top",
    "bottom", "exists", "forall", "next", "mu", "nu",
];

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Whether `at` begins a token: no word byte (nor `-`, with `dash`) precedes it.
fn boundary(text: &[u8], at: usize, dash: bool) -> bool {
    at == 0 || {
        let before = text[at - 1];
        !(is_word(before) || dash && before == b'-')
    }
}

/// The position after `word` when it occurs at `at`.
fn literal(text: &[u8], at: usize, word: &str) -> Option<usize> {
    text[at..]
        .starts_with(word.as_bytes())
        .then_some(at + word.len())
}

/// The position after `byte`, optionally regex-escaped, when it occurs at `at`.
fn delimiter(text: &[u8], at: usize, byte: u8) -> Option<usize> {
    let at = if text.get(at) == Some(&b'\\') {
        at + 1
    } else {
        at
    };
    (text.get(at) == Some(&byte)).then_some(at + 1)
}

fn skip(text: &[u8], mut at: usize, class: fn(u8) -> bool) -> usize {
    while text.get(at).is_some_and(|&byte| class(byte)) {
        at += 1;
    }
    at
}

fn blank(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

fn name_byte(byte: u8) -> bool {
    is_word(byte) || byte == b'\'' || byte == b'-'
}

fn sentence(text: &[u8], at: usize) -> bool {
    if !boundary(text, at, true) {
        return false;
    }
    let braced = ["axiom", "claim"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| delimiter(text, end, b'{').is_some())
    });
    let named = ["symbol", "sort"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| {
            let start = skip(text, end, blank);
            let after = skip(text, start, name_byte);
            start > end
                && text.get(start).is_some_and(u8::is_ascii_alphabetic)
                && delimiter(text, after, b'{').is_some()
        })
    });
    let hooked = ["hooked-symbol", "hooked-sort"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| text.get(end).is_none_or(|&byte| !is_word(byte)))
    });
    braced || named || hooked
}

fn domain_value(text: &[u8], at: usize) -> bool {
    literal(text, at, "\\dv").is_some_and(|end| delimiter(text, end, b'{').is_some())
}

fn injection(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "inj").is_some_and(|end| delimiter(text, end, b'{').is_some())
}

fn label_mangling(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "Lbl")
            .and_then(|end| text.get(end))
            .is_some_and(|&byte| byte.is_ascii_alphabetic() || matches!(byte, b'\'' | b'#' | b'{'))
}

fn sort_mangling(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "Sort").is_some_and(|end| {
            let after = if text.get(end).is_some_and(u8::is_ascii_uppercase) {
                skip(text, end, |byte| {
                    byte.is_ascii_alphanumeric() || byte == b'\''
                })
            } else {
                end
            };
            delimiter(text, after, b'{').is_some()
        })
}

fn connective(text: &[u8], at: usize) -> bool {
    text[at] == b'\\'
        && CONNECTIVES.iter().any(|word| {
            literal(text, at + 1, word).is_some_and(|end| delimiter(text, end, b'{').is_some())
        })
}

fn attribute(text: &[u8], at: usize) -> bool {
    if text[at] != b'[' {
        return false;
    }
    let start = skip(text, at + 1, blank);
    if !text.get(start).is_some_and(u8::is_ascii_lowercase) {
        return false;
    }
    let after = skip(text, start, name_byte);
    delimiter(text, after, b'{')
        .and_then(|at| delimiter(text, at, b'}'))
        .and_then(|at| delimiter(text, at, b'('))
        .is_some()
}

/// The first occurrence of each marker in `text`, as the marker's name and a 1-based line.
fn hits(text: &[u8]) -> Vec<(&'static str, usize)> {
    MARKERS
        .iter()
        .filter_map(|&(name, matcher)| {
            let at = (0..text.len()).find(|&at| matcher(text, at))?;
            Some((name, text[..at].split(|&byte| byte == b'\n').count()))
        })
        .collect()
}

/// The repository root: `krs/crates/krs-test-support` is three levels below it.
fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// The tracked `.py` paths; the test fails closed when git fails or lists none.
fn tracked_python(root: &Path) -> Vec<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-files", "-z", "--", "*.py"])
        .output()
        .unwrap_or_else(|error| panic!("cannot run git ls-files in {}: {error}", root.display()));
    assert!(
        output.status.success(),
        "git ls-files failed in {}: {}",
        root.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let paths: Vec<String> = String::from_utf8(output.stdout)
        .expect("git ls-files prints UTF-8 paths")
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect();
    assert!(
        !paths.is_empty(),
        "git ls-files lists no .py file in {}",
        root.display()
    );
    paths
}

/// An allowlist entry: the port ticket, and the git blob id of the file's bytes when listed.
#[derive(Debug)]
struct Entry {
    ticket: String,
    blob: String,
}

/// The allowlist's entries by path; a malformed, duplicate or unsorted line is an error.
fn parse_allowlist(text: &str) -> Result<BTreeMap<String, Entry>, String> {
    let mut entries = BTreeMap::new();
    let mut previous: Option<String> = None;
    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [path, ticket, blob] = fields[..] else {
            return Err(format!(
                "line {}: expected `PATH TICKET BLOB`, found {line:?}",
                index + 1
            ));
        };
        if ticket == "unassigned" {
            return Err(format!(
                "line {}: {path} names no owner; give its port ticket, or the session that owns \
                 it (kcore, k-rust or krs)",
                index + 1
            ));
        }
        if blob.len() != 40 || !blob.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(format!(
                "line {}: {blob:?} is not a git blob id (40 hex digits)",
                index + 1
            ));
        }
        if previous.as_deref().is_some_and(|previous| previous >= path) {
            return Err(format!(
                "line {}: {path} is out of order or repeated; keep the paths sorted",
                index + 1
            ));
        }
        previous = Some(path.to_owned());
        entries.insert(
            path.to_owned(),
            Entry {
                ticket: ticket.to_owned(),
                blob: blob.to_ascii_lowercase(),
            },
        );
    }
    Ok(entries)
}

/// The git blob ids of the working-tree bytes of `paths` under `root` (no filters, so the id is
/// that of the exact bytes the guard read).
fn blob_ids(root: &Path, paths: &[&String]) -> BTreeMap<String, String> {
    if paths.is_empty() {
        return BTreeMap::new();
    }
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["hash-object", "--no-filters", "--"])
        .args(paths.iter().map(|path| path.as_str()))
        .output()
        .unwrap_or_else(|error| {
            panic!("cannot run git hash-object in {}: {error}", root.display())
        });
    assert!(
        output.status.success(),
        "git hash-object failed in {}: {}",
        root.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let ids: Vec<String> = String::from_utf8(output.stdout)
        .expect("git hash-object prints hex")
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(
        ids.len(),
        paths.len(),
        "git hash-object printed one id per path"
    );
    paths.iter().map(|path| (*path).clone()).zip(ids).collect()
}

/// The problems of the tracked files against the allowlist, one line each. `blobs` holds the blob
/// id of every flagged file the allowlist lists.
fn problems(
    flagged: &BTreeMap<String, Vec<(&'static str, usize)>>,
    allowlist: &BTreeMap<String, Entry>,
    blobs: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, hits) in flagged {
        if !allowlist.contains_key(path) {
            let markers: Vec<String> = hits
                .iter()
                .map(|(name, line)| format!("{name} at line {line}"))
                .collect();
            problems.push(format!(
                "{path}: handles KORE or K text ({}) and is not on the allowlist",
                markers.join(", ")
            ));
        }
    }
    for (path, entry) in allowlist {
        let ticket = &entry.ticket;
        if !flagged.contains_key(path) {
            problems.push(format!(
                "{path}: on the allowlist ({ticket}) but no longer flagged or no longer tracked; remove its entry"
            ));
        } else if blobs.get(path).is_some_and(|blob| *blob != entry.blob) {
            problems.push(format!(
                "{path}: changed since it was listed (blob {}, listed {}); a listed file is debt, \
                 never edited or grown: revert the change, or port the file ({ticket}) and remove its entry",
                blobs[path], entry.blob
            ));
        }
    }
    problems
}

/// The flagged files among `paths` under `root`; a tracked file absent from the working tree is
/// not flagged (so its allowlist entry is stale).
fn flagged(root: &Path, paths: &[String]) -> BTreeMap<String, Vec<(&'static str, usize)>> {
    paths
        .iter()
        .filter_map(|path| {
            let text = std::fs::read(root.join(path)).ok()?;
            let hits = hits(&text);
            (!hits.is_empty()).then(|| (path.clone(), hits))
        })
        .collect()
}

#[test]
fn tracked_python_holds_no_kore_or_k_text_handling_beyond_the_allowlist() {
    let root = repository();
    let list_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(ALLOWLIST);
    let list = std::fs::read_to_string(&list_path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", list_path.display()));
    let allowlist =
        parse_allowlist(&list).unwrap_or_else(|error| panic!("{}: {error}", list_path.display()));
    let flagged = flagged(&root, &tracked_python(&root));
    let listed: Vec<&String> = flagged
        .keys()
        .filter(|path| allowlist.contains_key(*path))
        .collect();
    let blobs = blob_ids(&root, &listed);
    let problems = problems(&flagged, &allowlist, &blobs);
    if !problems.is_empty() {
        let mut message = format!("{RULE}\n\n");
        for problem in &problems {
            writeln!(message, "- {problem}").expect("a String takes writes");
        }
        write!(message, "\nallowlist: {}", list_path.display()).expect("a String takes writes");
        panic!("{message}");
    }
}

fn marker_names(text: &str) -> Vec<&'static str> {
    hits(text.as_bytes())
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

#[test]
fn each_marker_matches_kore_and_not_plumbing() {
    let cases: [(&str, &str, &str); 8] = [
        (
            "sentence",
            "out.append(f'  axiom{{}} {body}')",
            "raise Refused(f\"symbol {name}: no row\")",
        ),
        (
            "sentence",
            "rule = \"  claim{} \\\\implies(b)\"",
            "raise GateError(f\"claim {label} reported\")",
        ),
        (
            "domain-value",
            "pattern = '\\\\dv{SortInt{}}(\"0\")'",
            "help = 'divides: dv {x}'",
        ),
        ("injection", "f'inj{{{a}, {b}}}({x})'", "self.maxinj{x}"),
        (
            "label-mangling",
            "name = \"Lbl'Unds'Map\"",
            "label = 'Lbl: counted'",
        ),
        (
            "sort-mangling",
            "f\"Sort{name}{{}}\"",
            "SortKey = sorted(rows)",
        ),
        (
            "connective",
            "r'\\rewrites\\{[^(]*\\('",
            "print('\\n and {x}')",
        ),
        (
            "attribute",
            "'[functional{}(), total{}()]'",
            "rows = [row for row in table]",
        ),
    ];
    for (name, positive, negative) in cases {
        assert!(
            marker_names(positive).contains(&name),
            "{name} misses {positive:?}"
        );
        assert!(
            marker_names(negative).is_empty(),
            "{negative:?} is flagged: {:?}",
            marker_names(negative)
        );
    }
    assert_eq!(
        marker_names("sort SortInt{} []"),
        ["sentence", "sort-mangling"]
    );
    assert_eq!(
        marker_names("  hooked-symbol Lblfoo{}()"),
        ["sentence", "label-mangling"]
    );
    assert!(marker_names("unhooked-symbolic").is_empty());
    assert!(marker_names("the sort of a term, the symbol table").is_empty());
    assert_eq!(hits(b"a\nb\n  axiom{}"), [("sentence", 3)]);
}

#[test]
fn the_allowlist_only_shrinks() {
    let flagged: BTreeMap<String, Vec<(&'static str, usize)>> = [
        ("listed.py".to_owned(), vec![("injection", 1)]),
        ("new.py".to_owned(), vec![("connective", 4)]),
    ]
    .into_iter()
    .collect();
    let id = "0123456789abcdef0123456789abcdef01234567";
    let allowlist = parse_allowlist(&format!(
        "# header\n\nlisted.py PY.port-kk {id}\nported.py PY.port-kk {id}\n"
    ))
    .unwrap();
    let same: BTreeMap<String, String> = [("listed.py".to_owned(), id.to_owned())].into();
    let problems = problems(&flagged, &allowlist, &same);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(problems[0].starts_with("new.py: handles KORE or K text (connective at line 4)"));
    assert!(
        problems[1].starts_with("ported.py: on the allowlist (PY.port-kk) but no longer flagged")
    );
    assert!(parse_allowlist(&format!("b.py T {id}\na.py T {id}\n")).is_err());
    assert!(parse_allowlist(&format!("a.py T {id}\na.py T {id}\n")).is_err());
    assert!(parse_allowlist("a.py T\n").is_err());
    assert!(parse_allowlist("a.py T 1234\n").is_err());
}

#[test]
fn every_entry_names_an_owner() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let error = parse_allowlist(&format!("a.py unassigned {id}\n")).unwrap_err();
    assert!(error.starts_with("line 1: a.py names no owner"), "{error}");
    for owner in ["kcore", "k-rust", "krs", "PY.port-kk"] {
        assert_eq!(
            parse_allowlist(&format!("a.py {owner} {id}\n")).unwrap()["a.py"].ticket,
            owner
        );
    }
}

#[test]
fn a_listed_file_that_changes_fails() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let flagged: BTreeMap<String, Vec<(&'static str, usize)>> =
        [("listed.py".to_owned(), vec![("injection", 1)])].into();
    let allowlist = parse_allowlist(&format!("listed.py PY.port-kk {id}\n")).unwrap();
    let grown: BTreeMap<String, String> = [("listed.py".to_owned(), "f".repeat(40))].into();
    let problems = problems(&flagged, &allowlist, &grown);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(problems[0].starts_with("listed.py: changed since it was listed"));
}

#[test]
fn blob_ids_are_git_blob_ids_of_the_bytes() {
    let dir = tempfile::tempdir().unwrap();
    assert!(
        Command::new("git")
            .arg("-C")
            .arg(dir.path())
            .arg("init")
            .arg("-q")
            .status()
            .unwrap()
            .success()
    );
    std::fs::write(dir.path().join("a.py"), b"hello\n").unwrap();
    let path = "a.py".to_owned();
    // git's blob id of b"hello\n" (`printf 'hello\n' | git hash-object --stdin`).
    assert_eq!(
        blob_ids(dir.path(), &[&path])["a.py"],
        "ce013625030ba8dba906f756967f9e9ca394464a"
    );
}

#[test]
fn a_missing_tracked_file_is_not_flagged() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert!(flagged(root, &["no-such-file.py".to_owned()]).is_empty());
}
