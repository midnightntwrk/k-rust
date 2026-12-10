//! `[[program]]` entries that name a pattern of case files (`files`, `cases`): each match is a
//! program whose id is its path relative to the manifest's directory; adding or removing a
//! matching file adds or removes a program; the program order is the ids' order; a pattern that
//! matches nothing, an invalid pattern and an id given twice are manifest errors; a case
//! document's inputs name files relative to the document; every document reports the ids.

use kink_corpus::ProgramSource;
use kink_flow::{
    FlowManifest,
    admit::{FlowAdmission, admit},
    cli::{check, coverage, run},
    coverage::CoverageOptions,
    manifest::{ManifestError, Program},
    search::RunOptions,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-cases-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

const SPEC: &str = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n";

fn read(dir: &Path) -> Result<FlowManifest, ManifestError> {
    FlowManifest::read(&dir.join("FLOW.toml"))
}

fn ids(manifest: &FlowManifest) -> Vec<&str> {
    manifest.programs.iter().map(|p| p.id.as_str()).collect()
}

/// A scratch directory holding `files` (empty unless given) and the manifest `SPEC + programs`.
fn corpus(name: &str, files: &[&str], programs: &str) -> PathBuf {
    let dir = scratch(name);
    for file in files {
        write(&dir.join(file), "1 + 2");
    }
    write(&dir.join("FLOW.toml"), &format!("{SPEC}{programs}"));
    dir
}

#[track_caller]
fn assert_error(dir: &Path, key: &str, message: &str) {
    let error = read(dir).expect_err("the manifest must be refused");
    assert_eq!(error.key, key, "{error}");
    assert!(error.message.contains(message), "{error}");
}

/// A `files` entry is replaced in place by its matches, sorted by id, each a program text
/// `file = <match>` with the entry's other keys; the id is the matched path. Wildcards skip names
/// that start with `.` (the cache directory among them), `**` matches zero or more directories,
/// and a directory is no match.
#[test]
fn a_files_entry_is_its_matches_in_place_sorted_by_path() {
    let dir = corpus(
        "files",
        &[
            "programs/sub.calc",
            "programs/add.calc",
            "programs/deep/er/mul.calc",
            "programs/.hidden.calc",
            "programs/.kink-flow/cached.calc",
            "programs/notes.txt",
        ],
        r#"
[[program]]
id = "first"
text = "1"

[[program]]
files = "programs/**/*.calc"
start_sort = "Exp"
variables = { N = "1" }

[[program]]
id = "last"
text = "2"
"#,
    );
    fs::create_dir_all(dir.join("programs/dir.calc")).unwrap();
    let manifest = read(&dir).unwrap();
    assert_eq!(
        ids(&manifest),
        [
            "first",
            "programs/add.calc",
            "programs/deep/er/mul.calc",
            "programs/sub.calc",
            "last"
        ]
    );
    assert_eq!(
        manifest.programs[1],
        Program {
            id: "programs/add.calc".into(),
            source: Some(ProgramSource::File("programs/add.calc".into())),
            start_sort: Some("Exp".into()),
            variables: vec![("N".into(), "1".into())],
            inputs: toml::Table::new(),
            auxiliary: toml::Table::new(),
            case: None,
            case_file: None,
            expect: None,
            expect_for: Default::default(),
            provenance: None,
            rejected: None,
            stop_count: None,
            scope: Default::default(),
        }
    );
    // A literal component may name a hidden directory; `*` and `?` match within one name.
    let hidden = corpus(
        "hidden-literal",
        &[".cases/t1.calc", ".cases/t22.calc", ".cases/u1.calc"],
        "[[program]]\nfiles = \".cases/t?.calc\"\n",
    );
    assert_eq!(ids(&read(&hidden).unwrap()), [".cases/t1.calc"]);
    // A glob whose own first character is `.` matches dot names; one starting with a wildcard
    // does not.
    let dot_glob = corpus(
        "hidden-glob",
        &[".cases1/a.calc", ".cases2/b.calc", "cases3/c.calc"],
        "[[program]]\nfiles = \".cases*/*.calc\"\n\n[[program]]\nfiles = \"?ases*/*.calc\"\n",
    );
    assert_eq!(
        ids(&read(&dot_glob).unwrap()),
        [".cases1/a.calc", ".cases2/b.calc", "cases3/c.calc"]
    );
    // A trailing `**` matches every file below.
    let below = corpus(
        "trailing-double-star",
        &["all/a.calc", "all/x/b.txt", "all/.c"],
        "[[program]]\nfiles = \"all/**\"\n",
    );
    assert_eq!(ids(&read(&below).unwrap()), ["all/a.calc", "all/x/b.txt"]);
}

/// Adding a matching file adds a program and removing one removes it, without editing the
/// manifest; the other programs keep their ids. The same corpus in another directory has the same
/// programs: no id depends on where the corpus is.
#[test]
fn adding_or_removing_a_matching_file_adds_or_removes_its_program() {
    let entry = "[[program]]\nfiles = \"cases/*.calc\"\n";
    let dir = corpus("add-remove", &["cases/b.calc", "cases/d.calc"], entry);
    assert_eq!(ids(&read(&dir).unwrap()), ["cases/b.calc", "cases/d.calc"]);
    write(&dir.join("cases/c.calc"), "3");
    assert_eq!(
        ids(&read(&dir).unwrap()),
        ["cases/b.calc", "cases/c.calc", "cases/d.calc"]
    );
    fs::remove_file(dir.join("cases/b.calc")).unwrap();
    assert_eq!(ids(&read(&dir).unwrap()), ["cases/c.calc", "cases/d.calc"]);

    let elsewhere = corpus(
        "add-remove-elsewhere/nested",
        &["cases/d.calc", "cases/c.calc"],
        entry,
    );
    let (here, there) = (read(&dir).unwrap(), read(&elsewhere).unwrap());
    assert_eq!(here.programs, there.programs);
}

/// `**` never descends through a link (a link cycle cannot make the walk infinite); a literal or
/// glob component follows one; a dangling link is a match, refused when its file is read.
#[cfg(unix)]
#[test]
fn double_star_does_not_follow_links() {
    let dir = corpus(
        "links",
        &["real/a.calc"],
        "[[program]]\nfiles = \"**/*.calc\"\n\n[[program]]\nfiles = \"linked/*.calc\"\n",
    );
    std::os::unix::fs::symlink(dir.join("real"), dir.join("linked")).unwrap();
    std::os::unix::fs::symlink(&dir, dir.join("real/cycle")).unwrap();
    std::os::unix::fs::symlink(dir.join("missing.calc"), dir.join("real/dangling.calc")).unwrap();
    assert_eq!(
        ids(&read(&dir).unwrap()),
        [
            "real/a.calc",
            "real/dangling.calc",
            "linked/a.calc",
            "linked/dangling.calc"
        ]
    );
}

/// A name that is not UTF-8 is ignored unless the pattern matches a path through it, which no id
/// could name: then it is an error naming the match.
#[cfg(unix)]
#[test]
fn a_name_that_is_not_utf8_is_an_error_only_when_matched() {
    use std::os::unix::ffi::OsStrExt;
    let not_utf8 = |name: &[u8]| std::ffi::OsStr::from_bytes(name).to_owned();
    let dir = corpus(
        "not-utf8",
        &["programs/sum.imp", "programs/deep/mul.imp"],
        "[[program]]\nfiles = \"programs/*.imp\"\n",
    );
    let programs = dir.join("programs");
    fs::write(programs.join(not_utf8(b"\xff.bak")), "").unwrap();
    fs::write(programs.join(not_utf8(b".\xff.imp")), "").unwrap();
    fs::create_dir(programs.join(not_utf8(b"\xfe"))).unwrap();
    fs::write(programs.join(not_utf8(b"\xfe")).join("notes.txt"), "").unwrap();
    assert_eq!(ids(&read(&dir).unwrap()), ["programs/sum.imp"]);
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}[[program]]\nfiles = \"programs/**/*.imp\"\n"),
    );
    assert_eq!(
        ids(&read(&dir).unwrap()),
        ["programs/deep/mul.imp", "programs/sum.imp"]
    );
    fs::write(programs.join(not_utf8(b"\xfe")).join("lost.imp"), "").unwrap();
    assert_error(&dir, "program[0].files", "\u{fffd}/lost.imp (read lossily)");
    fs::remove_file(programs.join(not_utf8(b"\xfe")).join("lost.imp")).unwrap();
    fs::write(programs.join(not_utf8(b"\xff.imp")), "").unwrap();
    assert_error(&dir, "program[0].files", "not UTF-8");
}

/// A named pipe the pattern matches is an error at decoding (reading it could block for good);
/// one the pattern does not match is ignored.
#[cfg(unix)]
#[test]
fn a_special_file_that_matches_is_an_error() {
    let dir = corpus(
        "special",
        &["tests/a.toml"],
        "[[program]]\ncases = \"tests/**/*.toml\"\n",
    );
    write(&dir.join("tests/a.toml"), "[inputs]\nn = 1\n");
    let fifo = |path: &Path| {
        let status = std::process::Command::new("mkfifo")
            .arg(path)
            .status()
            .unwrap();
        assert!(status.success());
    };
    fifo(&dir.join("tests/ctl.pipe"));
    assert_eq!(ids(&read(&dir).unwrap()), ["tests/a.toml"]);
    fifo(&dir.join("tests/ctl.toml"));
    assert_error(
        &dir,
        "program[0].cases",
        "tests/ctl.toml matches and is not a regular file",
    );
}

/// A pattern that matches nothing is an error, not an empty corpus; so is every pattern the
/// syntax refuses, and every key that does not belong beside a pattern.
#[test]
fn pattern_errors_name_the_entry() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "files = \"cases/*.calc\"",
            "program[0].files",
            "matches no file",
        ),
        (
            "cases = \"cases/*.toml\"",
            "program[0].cases",
            "matches no file",
        ),
        ("files = \"\"", "program[0].files", "must not be empty"),
        ("files = 3", "program[0].files", "expected a string"),
        (
            "files = \"/cases/*.calc\"",
            "program[0].files",
            "is absolute",
        ),
        (
            "files = \"cases//*.calc\"",
            "program[0].files",
            "empty component",
        ),
        ("files = \"cases/\"", "program[0].files", "empty component"),
        (
            "files = \"../*.calc\"",
            "program[0].files",
            "a `..` component",
        ),
        (
            "files = \"./*.calc\"",
            "program[0].files",
            "a `.` component",
        ),
        ("files = \"cases/[ab].calc\"", "program[0].files", "has `[`"),
        (
            "files = \"cases/{a,b}.calc\"",
            "program[0].files",
            "has `{`",
        ),
        ("files = 'cases\\*.calc'", "program[0].files", "has `\\`"),
        (
            "files = \"cases/a**.calc\"",
            "program[0].files",
            "whole component",
        ),
        (
            "files = \"cases/one.calc\"",
            "program[0].files",
            "has no wildcard",
        ),
        (
            "cases = \"cases/*.json\"",
            "program[0].cases",
            "must end in `.toml`",
        ),
        (
            "cases = \"cases/*\"",
            "program[0].cases",
            "must end in `.toml`",
        ),
        (
            "files = \"cases/*.calc\"\ncases = \"cases/*.toml\"",
            "program[0]",
            "has both files and cases",
        ),
        (
            "files = \"cases/*.calc\"\nid = \"x\"",
            "program[0].id",
            "remove id",
        ),
        (
            "cases = \"cases/*.toml\"\nid = \"x\"",
            "program[0].id",
            "remove id",
        ),
        (
            "files = \"cases/*.calc\"\nfile = \"a.calc\"",
            "program[0].file",
            "the matches of `files` are the program texts",
        ),
        (
            "files = \"cases/*.calc\"\ntext = \"1\"",
            "program[0].text",
            "the matches of `files` are the program texts",
        ),
        (
            "files = \"cases/*.calc\"\nfrom = \"x\"",
            "program[0].from",
            "unknown key",
        ),
        (
            "files = \"cases/*.calc\"\nvariables = { N = 1 }",
            "program[0].variables.N",
            "expected a string",
        ),
        (
            "cases = \"cases/*.toml\"\nvariables = { N = \"1\" }",
            "program[0].variables",
            "states its whole case",
        ),
    ];
    for (entry, key, message) in cases {
        let dir = corpus("pattern-errors", &[], &format!("[[program]]\n{entry}\n"));
        let error = read(&dir).expect_err(entry);
        assert_eq!(error.key, *key, "{entry}: {error}");
        assert!(error.message.contains(message), "{entry}: {error}");
    }
}

/// `exclude` drops from a `files` entry the matches a pattern of it holds, by the `files` grammar
/// matched against the match's id without the file system (a wildcard skips names that start
/// with `.`); a pattern or an array of patterns. A pattern that removes nothing, an entry left
/// empty, and an exclude on a listed program are refused.
#[test]
fn an_exclude_drops_the_matches_it_holds() {
    let files = &[
        "programs/add.calc",
        "programs/sub.calc",
        "programs/slow/mul.calc",
        "programs/slow/div.calc",
    ];
    let dir = corpus(
        "exclude-files",
        files,
        "[[program]]\nfiles = \"programs/**/*.calc\"\nexclude = [\"programs/slow/**\", \
         \"programs/sub.calc\"]\n",
    );
    assert_eq!(ids(&read(&dir).unwrap()), ["programs/add.calc"]);
    let dir = corpus(
        "exclude-one",
        files,
        "[[program]]\nfiles = \"programs/**/*.calc\"\nexclude = \"programs/slow/d*\"\n",
    );
    assert_eq!(
        ids(&read(&dir).unwrap()),
        [
            "programs/add.calc",
            "programs/slow/mul.calc",
            "programs/sub.calc"
        ]
    );
    // An exclude lets two entries give disjoint programs of one tree.
    let dir = corpus(
        "exclude-disjoint",
        files,
        "[[program]]\nfiles = \"programs/**/*.calc\"\nexclude = \"programs/slow/*\"\n\n\
         [[program]]\nfiles = \"programs/slow/*.calc\"\nvariables = { N = \"1\" }\n",
    );
    let manifest = read(&dir).unwrap();
    assert_eq!(
        ids(&manifest),
        [
            "programs/add.calc",
            "programs/sub.calc",
            "programs/slow/div.calc",
            "programs/slow/mul.calc"
        ]
    );
    let refusals: &[(&str, &str, &str)] = &[
        (
            "files = \"programs/*.calc\"\nexclude = [\"programs/slow/*\"]",
            "program[0].exclude[0]",
            "removes nothing",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = [\"programs/add.calc\", \"programs/.*\"]",
            "program[0].exclude[1]",
            "removes nothing",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = \"programs/*.k\"",
            "program[0].exclude",
            "removes nothing",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = [\"programs/add.calc\", \"programs/s*\"]",
            "program[0].exclude",
            "removes every program",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = []",
            "program[0].exclude",
            "names no pattern",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = 1",
            "program[0].exclude",
            "expected a pattern or an array of patterns",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = [\"programs/add.calc\", \"programs/add.calc\"]",
            "program[0].exclude",
            "names `programs/add.calc` twice",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = [1]",
            "program[0].exclude[0]",
            "expected a string",
        ),
        (
            "files = \"programs/*.calc\"\nexclude = [\"../x\"]",
            "program[0].exclude[0]",
            "a `..` component",
        ),
        (
            "id = \"p\"\ntext = \"1\"\nexclude = \"p\"",
            "program \"p\".exclude",
            "unknown key",
        ),
    ];
    for (entry, key, message) in refusals {
        let dir = corpus("exclude-errors", files, &format!("[[program]]\n{entry}\n"));
        let error = read(&dir).expect_err(entry);
        assert_eq!(error.key, *key, "{entry}: {error}");
        assert!(error.message.contains(message), "{entry}: {error}");
    }
}

/// A `cases` entry's `exclude` drops a document whose path a pattern matches, unread, and a named
/// case whose id one matches: the rule a projection's `domain` selects by.
#[test]
fn an_exclude_drops_documents_and_named_cases() {
    let dir = corpus(
        "exclude-cases",
        &[],
        "[[program]]\ncases = \"cases/*.toml\"\nexclude = [\"cases/broken.toml\", \
         \"cases/runs.toml#second\"]\n",
    );
    write(&dir.join("cases/one.toml"), "[inputs]\nn = 1\n");
    write(
        &dir.join("cases/runs.toml"),
        "[[case]]\nname = \"first\"\ninputs = { n = 2 }\n\n\
         [[case]]\nname = \"second\"\ninputs = { n = 3 }\n",
    );
    // Not a case document: excluded, so never read.
    write(&dir.join("cases/broken.toml"), "this is no TOML [");
    let manifest = read(&dir).unwrap();
    assert_eq!(ids(&manifest), ["cases/one.toml", "cases/runs.toml#first"]);
    let refused = |name: &str, exclude: &str, key: &str, message: &str| {
        let dir = corpus(
            name,
            &[],
            &format!("[[program]]\ncases = \"cases/*.toml\"\nexclude = {exclude}\n"),
        );
        write(&dir.join("cases/one.toml"), "[inputs]\nn = 1\n");
        write(
            &dir.join("cases/runs.toml"),
            "[[case]]\nname = \"first\"\ninputs = { n = 2 }\n",
        );
        let error = read(&dir).expect_err(exclude);
        assert_eq!(error.key, key, "{exclude}: {error}");
        assert!(error.message.contains(message), "{exclude}: {error}");
    };
    refused(
        "exclude-cases-nothing",
        "[\"cases/runs.toml#third\"]",
        "program[0].exclude[0]",
        "removes nothing",
    );
    // A case of a document another pattern drops whole is not read, so the pattern of its id
    // removes nothing.
    refused(
        "exclude-cases-unread",
        "[\"cases/runs.toml\", \"cases/runs.toml#first\"]",
        "program[0].exclude[1]",
        "removes nothing",
    );
    refused(
        "exclude-cases-every",
        "[\"cases/one.toml\", \"cases/runs.toml#*\"]",
        "program[0].exclude",
        "removes every program",
    );
}

/// An id that a listed program or another entry's match also gives is refused, naming both
/// entries; a file two entries match is the same case twice.
#[test]
fn a_matched_id_given_twice_is_refused() {
    let dir = corpus(
        "duplicate-listed",
        &["cases/a.calc"],
        "[[program]]\nid = \"cases/a.calc\"\ntext = \"1\"\n\n[[program]]\nfiles = \"cases/*.calc\"\n",
    );
    assert_error(
        &dir,
        "program \"cases/a.calc\"",
        "duplicate program id: program[0] and program[1].files both give it",
    );
    let dir = corpus(
        "duplicate-matches",
        &["cases/a.calc"],
        "[[program]]\nfiles = \"cases/*.calc\"\n\n[[program]]\nfiles = \"*/a.calc\"\n",
    );
    assert_error(
        &dir,
        "program \"cases/a.calc\"",
        "program[0].files and program[1].files both give it",
    );
    // Two listed programs keep their error.
    let dir = corpus(
        "duplicate-plain",
        &[],
        "[[program]]\nid = \"a\"\ntext = \"1\"\n\n[[program]]\nid = \"a\"\ntext = \"2\"\n",
    );
    assert_error(
        &dir,
        "program \"a\"",
        "duplicate program id: program[0] and program[1] both give it",
    );
}

/// A `cases` match is a case document: its `inputs`, no program text, and the document's name,
/// whose directory its inputs' paths are relative to. Its structural errors are manifest errors
/// naming the program.
#[test]
fn a_case_document_is_the_whole_case() {
    let dir = corpus(
        "case-documents",
        &[],
        "[[program]]\ncases = \"cases/*/case.toml\"\n",
    );
    write(
        &dir.join("cases/boot/case.toml"),
        "[inputs]\nrom = { \"$file\" = \"rom.bin\" }\nn = 1\n",
    );
    write(&dir.join("cases/empty/case.toml"), "");
    let manifest = read(&dir).unwrap();
    let mut inputs = toml::Table::new();
    inputs.insert("rom".into(), toml::toml! { "$file" = "rom.bin" }.into());
    inputs.insert("n".into(), 1.into());
    assert_eq!(
        manifest.programs,
        [
            Program {
                id: "cases/boot/case.toml".into(),
                source: None,
                start_sort: None,
                variables: Vec::new(),
                inputs,
                auxiliary: toml::Table::new(),
                case: Some("cases/boot/case.toml".into()),
                case_file: None,
                expect: None,
                expect_for: Default::default(),
                provenance: None,
                rejected: None,
                stop_count: None,
                scope: Default::default(),
            },
            Program {
                id: "cases/empty/case.toml".into(),
                source: None,
                start_sort: None,
                variables: Vec::new(),
                inputs: toml::Table::new(),
                auxiliary: toml::Table::new(),
                case: Some("cases/empty/case.toml".into()),
                case_file: None,
                expect: None,
                expect_for: Default::default(),
                provenance: None,
                rejected: None,
                stop_count: None,
                scope: Default::default(),
            }
        ]
    );
    let refused = |document: &str, key: &str, message: &str| {
        write(&dir.join("cases/empty/case.toml"), document);
        let error = read(&dir).expect_err(document);
        assert_eq!(error.key, key, "{error}");
        assert!(error.message.contains(message), "{error}");
    };
    let id = "program \"cases/empty/case.toml\"";
    refused("inputs = 3", &format!("{id}.inputs"), "expected a table");
    refused(
        "[inputs]\n\"\" = 1",
        &format!("{id}.inputs."),
        "empty input name",
    );
    refused(
        "program = 1",
        &format!("{id}.program"),
        "a case has the keys `inputs`, `auxiliary`, `start_sort`, `expect`, `expect_for` and `provenance`",
    );
    refused("[inputs", id, "no TOML document");

    // A `cases` pattern without a wildcard names one case document.
    write(&dir.join("cases/empty/case.toml"), "");
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}[[program]]\ncases = \"cases/boot/case.toml\"\n"),
    );
    assert_eq!(ids(&read(&dir).unwrap()), ["cases/boot/case.toml"]);
    write(
        &dir.join("FLOW.toml"),
        &format!("{SPEC}[[program]]\ncases = \"cases/gone/case.toml\"\n"),
    );
    assert_error(&dir, "program[0].cases", "matches no file");
}

/// A case document is read inside the manifest's directory: one that resolves outside it through
/// a link is refused.
#[cfg(unix)]
#[test]
fn a_case_document_stays_inside_the_manifest_directory() {
    let dir = corpus(
        "case-escape",
        &[],
        "[[program]]\ncases = \"cases/*.toml\"\n",
    );
    let outside = dir.parent().unwrap().join("case-escape-outside.toml");
    fs::write(&outside, "[inputs]\nn = 1\n").unwrap();
    fs::create_dir_all(dir.join("cases")).unwrap();
    std::os::unix::fs::symlink(&outside, dir.join("cases/out.toml")).unwrap();
    assert_error(
        &dir,
        "program \"cases/out.toml\"",
        "escapes the manifest's directory",
    );
}

/// The definition of kink-flow's `tests/all/check.rs` typed-input cases: no `$PGM`; `$ENTRY`, `$N`
/// and `$ROM` bound by name.
const CASES_K: &str = "module CASES
  imports INT
  imports BOOL
  imports BYTES
  imports BASIC-K
  syntax KItem ::= \"go\" [symbol(go)]
  configuration <k> $ENTRY:K </k> <n> $N:Int </n> <rom> $ROM:Bytes </rom> <out> 0 </out>
  rule [go]: <k> go => .K ... </k> <n> N </n> <rom> R </rom> <out> _ => N +Int lengthBytes(R) </out>
endmodule
";

/// A test front end's decoder: an input's K name is its name in upper case; an integer is an Int,
/// `{"$file" = path}` the file's bytes, `{"$chain" = [first, second]}` the bytes of `second`
/// named relative to `first`, and `{"$go" = true}` the item `go`.
struct TestDecoder;

impl kink_flow::InputDecoder for TestDecoder {
    fn decode(
        &self,
        name: &str,
        document: &toml::Value,
        files: &mut dyn kink_flow::InputFiles,
    ) -> Result<(String, k_rust::kast::Term), String> {
        let bytes = |bytes: &[u8]| k_rust::kast::Term::Token {
            token: format!(
                "b\"{}\"",
                bytes
                    .iter()
                    .map(|b| format!("\\x{b:02x}"))
                    .collect::<String>()
            ),
            sort: k_rust::kast::Sort::new("Bytes"),
        };
        let term = match document {
            toml::Value::Integer(value) => k_rust::kast::Term::Token {
                token: value.to_string(),
                sort: k_rust::kast::Sort::new("Int"),
            },
            toml::Value::Table(form) if form.len() == 1 => {
                let (tag, value) = form.iter().next().unwrap();
                match (tag.as_str(), value) {
                    ("$file", toml::Value::String(path)) => bytes(&files.read(None, path)?.1),
                    ("$chain", toml::Value::Array(paths)) => {
                        let (first, _) = files.read(None, paths[0].as_str().unwrap())?;
                        bytes(&files.read(Some(&first), paths[1].as_str().unwrap())?.1)
                    }
                    ("$go", _) => k_rust::kast::Term::Apply {
                        label: k_rust::kast::Label::new("go"),
                        arguments: Vec::new(),
                    },
                    _ => return Err(format!("no reading of the form {tag}")),
                }
            }
            _ => return Err("the declared type does not decide this document".into()),
        };
        Ok((name.to_uppercase(), term))
    }
}

fn on_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap()
}

fn outcomes(admission: &FlowAdmission) -> Vec<(String, Option<(String, String)>)> {
    admission
        .programs
        .iter()
        .map(|p| {
            let refusal = p.outcome.as_ref().err();
            (
                p.id.clone(),
                refusal.map(|r| (r.stage.clone(), r.reason.clone())),
            )
        })
        .collect()
}

/// A case document's inputs name files relative to the document's directory, as `krs run --case`
/// reads them: `cases/a/case.toml`'s `rom.bin` is `cases/a/rom.bin`, not the manifest's
/// `rom.bin`, and a file named from another is relative to that one. Each case's initial
/// configuration is the one its inputs written out as K text give. Read at the K level, without a
/// decoder, each case is refused (`typed-inputs`), as a listed program with `inputs` is.
#[test]
fn case_document_inputs_are_relative_to_the_document() {
    let dir = scratch("case-inputs");
    write(&dir.join("cases.k"), CASES_K);
    fs::write(dir.join("rom.bin"), [0xaa, 0xbb, 0xcc]).unwrap();
    fs::create_dir_all(dir.join("cases/a")).unwrap();
    fs::create_dir_all(dir.join("cases/b/sub")).unwrap();
    fs::write(dir.join("cases/a/rom.bin"), [0x00, 0xff]).unwrap();
    fs::write(dir.join("cases/b/sub/first.bin"), []).unwrap();
    fs::write(dir.join("cases/b/sub/second.bin"), [0x01]).unwrap();
    write(
        &dir.join("cases/a/case.toml"),
        "[inputs]\nentry = { \"$go\" = true }\nn = 1\nrom = { \"$file\" = \"rom.bin\" }\n",
    );
    write(
        &dir.join("cases/b/case.toml"),
        "[inputs]\nentry = { \"$go\" = true }\nn = 2\n\
         rom = { \"$chain\" = [\"sub/first.bin\", \"second.bin\"] }\n",
    );
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "cases.k"
main_module = "CASES"

[[program]]
cases = "cases/*/case.toml"

[[program]]
id = "a-as-text"
variables = { ENTRY = "go", N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "b-as-text"
variables = { ENTRY = "go", N = "2", ROM = 'b"\x01"' }
"#,
    );
    let manifest = read(&dir).unwrap();
    let k_level = manifest.clone();
    let manifest = manifest.with_input_decoder(std::sync::Arc::new(TestDecoder));
    let admission = on_stack(move || admit(&manifest));
    assert_eq!(
        outcomes(&admission),
        [
            ("cases/a/case.toml".to_owned(), None),
            ("cases/b/case.toml".to_owned(), None),
            ("a-as-text".to_owned(), None),
            ("b-as-text".to_owned(), None),
        ]
    );
    let initial = |id: &str| {
        let program = admission.programs.iter().find(|p| p.id == id).unwrap();
        program.outcome.as_ref().unwrap().initial_state.clone()
    };
    assert_eq!(initial("cases/a/case.toml"), initial("a-as-text"));
    assert_eq!(initial("cases/b/case.toml"), initial("b-as-text"));

    let admission = on_stack(move || admit(&k_level));
    let typed = Some(("inputs".to_owned(), "typed-inputs".to_owned()));
    assert_eq!(
        outcomes(&admission),
        [
            ("cases/a/case.toml".to_owned(), typed.clone()),
            ("cases/b/case.toml".to_owned(), typed),
            ("a-as-text".to_owned(), None),
            ("b-as-text".to_owned(), None),
        ]
    );
}

/// A case document reached through a link names its files relative to the directory it was
/// matched in, as `krs run --case cases/a/case.toml` reads them, not relative to the file the
/// link leads to: two links to one document are two cases, each with its own `rom.bin`. A file
/// named from another is relative to that file's name, links resolved.
#[cfg(unix)]
#[test]
fn a_linked_case_document_names_files_beside_the_link() {
    let dir = scratch("case-links");
    write(&dir.join("cases.k"), CASES_K);
    write(
        &dir.join("shared/case.toml"),
        "[inputs]\nentry = { \"$go\" = true }\nn = 1\nrom = { \"$file\" = \"rom.bin\" }\n",
    );
    fs::create_dir_all(dir.join("cases/a")).unwrap();
    fs::create_dir_all(dir.join("cases/b")).unwrap();
    fs::write(dir.join("cases/a/rom.bin"), [0x00, 0xff]).unwrap();
    fs::write(dir.join("cases/b/rom.bin"), [0x01]).unwrap();
    for case in ["a", "b"] {
        std::os::unix::fs::symlink(
            dir.join("shared/case.toml"),
            dir.join(format!("cases/{case}/case.toml")),
        )
        .unwrap();
    }
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "cases.k"
main_module = "CASES"

[[program]]
cases = "cases/*/case.toml"

[[program]]
id = "a-as-text"
variables = { ENTRY = "go", N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "b-as-text"
variables = { ENTRY = "go", N = "1", ROM = 'b"\x01"' }
"#,
    );
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder));
    assert_eq!(
        manifest.programs[0].case.as_deref(),
        Some("cases/a/case.toml")
    );
    let admission = on_stack(move || admit(&manifest));
    assert_eq!(
        outcomes(&admission),
        [
            ("cases/a/case.toml".to_owned(), None),
            ("cases/b/case.toml".to_owned(), None),
            ("a-as-text".to_owned(), None),
            ("b-as-text".to_owned(), None),
        ]
    );
    let initial = |id: &str| {
        let program = admission.programs.iter().find(|p| p.id == id).unwrap();
        program.outcome.as_ref().unwrap().initial_state.clone()
    };
    assert_eq!(initial("cases/a/case.toml"), initial("a-as-text"));
    assert_eq!(initial("cases/b/case.toml"), initial("b-as-text"));
}

/// A test front end that binds programs as the krs front end binds them to a main parameter
/// that is not `$PGM`: a `.bin` file is the bytes of `$ROM`, as a term; any other file, and
/// inline text, is the text of `$ENTRY`; a file named `bad.*` is refused. Typed inputs are
/// [`TestDecoder`]'s.
struct MainDecoder;

impl kink_flow::InputDecoder for MainDecoder {
    fn decode(
        &self,
        name: &str,
        document: &toml::Value,
        files: &mut dyn kink_flow::InputFiles,
    ) -> Result<(String, k_rust::kast::Term), String> {
        TestDecoder.decode(name, document, files)
    }

    fn program(
        &self,
        name: Option<&str>,
        bytes: &[u8],
    ) -> Option<Result<kink_flow::ProgramBinding, String>> {
        Some(match name {
            Some(name) if name.starts_with("bad.") => Err("no reading of this file".into()),
            Some(name) if name.ends_with(".bin") => Ok(kink_flow::ProgramBinding::Term {
                variable: "ROM".into(),
                term: k_rust::kast::Term::Token {
                    token: format!(
                        "b\"{}\"",
                        bytes
                            .iter()
                            .map(|b| format!("\\x{b:02x}"))
                            .collect::<String>()
                    ),
                    sort: k_rust::kast::Sort::new("Bytes"),
                },
            }),
            _ => Ok(kink_flow::ProgramBinding::Text {
                variable: "$ENTRY".into(),
                text: String::from_utf8(bytes.to_vec()).unwrap(),
            }),
        })
    }
}

/// A front end that knows the definition's main input binds a program to it
/// (`InputDecoder::program`): on a definition without `$PGM`, a file binds `$ENTRY` as text and
/// a binary file binds `$ROM` as a term, and each gives the initial configuration the same
/// values written under `variables` give. The program digest holds the SHA-256 of the program's
/// bytes whichever way they bind, so a program bound as `$PGM` text keeps its digest. A variable
/// the program and `variables` or an input both bind, a start sort beside a binding that is not
/// `$PGM` text, and a program the decoder refuses are refused (`inputs`/`input-value`). Without a
/// decoder the program is `$PGM` text, which this definition refuses (`stray-program`).
#[test]
fn a_front_end_binds_a_program_to_its_main_input() {
    let dir = scratch("program-binding");
    write(&dir.join("cases.k"), CASES_K);
    write(&dir.join("go.txt"), "go");
    write(&dir.join("bad.txt"), "go");
    fs::write(dir.join("rom.bin"), [0x00, 0xff]).unwrap();
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "cases.k"
main_module = "CASES"

[[program]]
id = "entry-file"
file = "go.txt"
variables = { N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "entry-text"
text = "go"
variables = { N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "rom-file"
file = "rom.bin"
variables = { ENTRY = "go", N = "1" }

[[program]]
id = "as-text"
variables = { ENTRY = "go", N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "twice-by-variables"
file = "go.txt"
variables = { ENTRY = "go", N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "twice-by-input"
file = "rom.bin"
variables = { ENTRY = "go", N = "1" }
inputs = { rom = { "$file" = "rom.bin" } }

[[program]]
id = "start-sort"
file = "go.txt"
start_sort = "KItem"
variables = { N = "1", ROM = 'b"\x00\xff"' }

[[program]]
id = "refused"
file = "bad.txt"
variables = { N = "1", ROM = 'b"\x00\xff"' }
"#,
    );
    let k_level = read(&dir).unwrap();
    let manifest = k_level
        .clone()
        .with_input_decoder(std::sync::Arc::new(MainDecoder));
    let digests = {
        let manifest = manifest.clone();
        on_stack(move || {
            let (_, admitted) = kink_flow::admit_spec(&manifest);
            let (_, inputs) = admitted.expect("the specification is admitted");
            manifest
                .programs
                .iter()
                .take(3)
                .map(|program| {
                    let read = inputs.read(program).unwrap();
                    (
                        kink_flow::digest::program_payload(program, &read)["program_sha256"]
                            .clone(),
                        read.bound.map(|bound| bound.variable),
                    )
                })
                .collect::<Vec<_>>()
        })
    };
    let sha256 = |bytes: &[u8]| serde_json::json!(kink_patch::sha256(bytes).to_string());
    assert_eq!(
        digests,
        [
            (sha256(b"go"), Some("ENTRY".to_owned())),
            (sha256(b"go"), Some("ENTRY".to_owned())),
            (sha256(&[0x00, 0xff]), Some("ROM".to_owned())),
        ]
    );
    let admission = on_stack(move || admit(&manifest));
    let value = Some(("inputs".to_owned(), "input-value".to_owned()));
    assert_eq!(
        outcomes(&admission),
        [
            ("entry-file".to_owned(), None),
            ("entry-text".to_owned(), None),
            ("rom-file".to_owned(), None),
            ("as-text".to_owned(), None),
            ("twice-by-variables".to_owned(), value.clone()),
            ("twice-by-input".to_owned(), value.clone()),
            ("start-sort".to_owned(), value.clone()),
            ("refused".to_owned(), value),
        ]
    );
    // The configuration variables' values, by variable: the initial configuration's map, whose
    // concatenation follows the binding order, as the set of its bindings.
    fn bindings(pattern: &k_rust::kore::ast::Pattern, into: &mut Vec<String>) {
        match pattern {
            k_rust::kore::ast::Pattern::Application { symbol, arguments }
                if symbol.name.as_str() == "Lbl'Unds'Map'Unds'"
                    || symbol.name.as_str() == "LblinitGeneratedTopCell" =>
            {
                for argument in arguments {
                    bindings(argument, into);
                }
            }
            other => into.push(format!("{other:?}")),
        }
    }
    let initial = |id: &str| {
        let program = admission.programs.iter().find(|p| p.id == id).unwrap();
        let mut found = Vec::new();
        bindings(&program.outcome.as_ref().unwrap().initial_state, &mut found);
        found.sort();
        found
    };
    assert_eq!(initial("as-text").len(), 3);
    assert_eq!(initial("entry-file"), initial("as-text"));
    assert_eq!(initial("entry-text"), initial("as-text"));
    assert_eq!(initial("rom-file"), initial("as-text"));
    let detail = |id: &str| {
        let program = admission.programs.iter().find(|p| p.id == id).unwrap();
        program.outcome.as_ref().unwrap_err().detail.clone()
    };
    assert_eq!(
        detail("twice-by-variables"),
        "the program file go.txt binds $ENTRY, which `variables` binds too; bind it once"
    );
    assert_eq!(
        detail("twice-by-input"),
        "input `rom` binds $ROM, which the program binds too; bind it once"
    );
    assert_eq!(
        detail("start-sort"),
        "the program file go.txt binds $ENTRY, and a start_sort reads $PGM text only; give no \
         start_sort"
    );
    assert_eq!(
        detail("refused"),
        "the program file bad.txt: no reading of this file"
    );

    let admission = on_stack(move || admit(&k_level));
    let stray = Some(("inputs".to_owned(), "stray-program".to_owned()));
    let outcomes = outcomes(&admission);
    assert_eq!(outcomes[0], ("entry-file".to_owned(), stray.clone()));
    assert_eq!(outcomes[1], ("entry-text".to_owned(), stray));
}

/// The ids of a document's `programs` rows (`check`, `results`), or of a run document's corpus
/// (`programs` of its header).
fn program_ids(document: &Value) -> Vec<String> {
    document["programs"]
        .as_array()
        .unwrap_or_else(|| panic!("no programs in {document:#}"))
        .iter()
        .map(|p| p["id"].as_str().unwrap().to_owned())
        .collect()
}

/// Every mutation's killer, where it has one.
fn mutation_killers(document: &Value) -> Vec<String> {
    document["mutations"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|m| m["killer"].as_str().map(str::to_owned))
        .collect()
}

/// `value` with every wall-clock field (a key ending in `_ms`) set to null.
fn without_times(value: &mut Value) {
    match value {
        Value::Object(map) => {
            for (key, field) in map.iter_mut() {
                if key.ends_with("_ms") {
                    *field = Value::Null;
                } else {
                    without_times(field);
                }
            }
        }
        Value::Array(items) => items.iter_mut().for_each(without_times),
        _ => {}
    }
}

/// A case document of named cases: each case of `case` is a program whose id is the document's
/// path, `#` and its name, in document order, an included file's cases at the include's place
/// (`.toml` or `.json`, a path relative to the file that names it), each with the file it is
/// written in and the end it expects. Names are distinct across the includes; a cycle of includes,
/// an empty list, an unnamed case, a key a case does not have and a case's `run` are refused,
/// naming the position.
#[test]
fn named_cases_are_programs_named_by_their_document_and_name() {
    let dir = corpus(
        "named-cases",
        &[],
        "[[program]]\ncases = \"cases/*.toml\"\n",
    );
    write(
        &dir.join("cases/one.toml"),
        "[inputs]\nn = 1\n\n[expect]\nhalt = \"stuck\"\n",
    );
    let document = "[[case]]\nname = \"first\"\ninputs = { n = 2 }\n\n\
                    [[case]]\nname = \"second\"\ninputs = { n = 3 }\nexpect = { halt = \"stuck\" }\n";
    write(
        &dir.join("cases/runs.toml"),
        &format!("{document}\n[[case]]\n\"$data-file\" = \"data/more.json\"\n"),
    );
    write(
        &dir.join("cases/data/more.json"),
        r#"[{"name": "third", "inputs": {"n": 4}, "expect": {"cells": {"n": 4}}},
            {"$data-file": "deeper/last.toml"}]"#,
    );
    write(
        &dir.join("cases/data/deeper/last.toml"),
        "[[case]]\nname = \"fourth\"\ninputs = { n = 5 }\n",
    );
    let manifest = read(&dir).unwrap();
    assert_eq!(
        ids(&manifest),
        [
            "cases/one.toml",
            "cases/runs.toml#first",
            "cases/runs.toml#second",
            "cases/runs.toml#third",
            "cases/runs.toml#fourth",
        ]
    );
    let table = |text: &str| toml::from_str::<toml::Table>(text).unwrap();
    let facts = manifest
        .programs
        .iter()
        .map(|program| {
            (
                program.case.as_deref(),
                program.case_file.as_deref(),
                program.inputs.clone(),
                program.expect.clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        facts,
        [
            (
                Some("cases/one.toml"),
                None,
                table("n = 1"),
                Some(table("halt = \"stuck\"")),
            ),
            (Some("cases/runs.toml"), None, table("n = 2"), None),
            (
                Some("cases/runs.toml"),
                None,
                table("n = 3"),
                Some(table("halt = \"stuck\"")),
            ),
            (
                Some("cases/runs.toml"),
                Some("cases/data/more.json"),
                table("n = 4"),
                Some(table("cells = { n = 4 }")),
            ),
            (
                Some("cases/runs.toml"),
                Some("cases/data/deeper/last.toml"),
                table("n = 5"),
                None,
            ),
        ]
    );
    let id = "program \"cases/runs.toml\"";
    let refused = |text: &str, key: &str, message: &str| {
        write(&dir.join("cases/runs.toml"), text);
        let error = read(&dir).expect_err(text);
        assert_eq!(error.key, key, "{error}");
        assert!(error.message.contains(message), "{error}");
    };
    // A case's `run`: in a named case, at the top of a document of named cases, in a document
    // of one case.
    let run = "kink runs every program as the corpus says";
    refused(
        "[[case]]\nname = \"a\"\nrun = { depth = 3 }\n",
        &format!("{id}.case[0].run"),
        run,
    );
    refused(
        &format!("[run]\ndepth = 3\n\n{document}"),
        &format!("{id}.run"),
        run,
    );
    refused("[run]\ndepth = 3\n", &format!("{id}.run"), run);
    // A `run` that holds a stop condition says that kink asks none, wherever it stands.
    let condition = "its `stop_when` is a stop condition, which the corpus states as `[stop] when`";
    refused(
        "[run]\nstop_before = [\"X.a\"]\nstop_when = { function = \"F\", cells = [\"n\"] }\n",
        &format!("{id}.run"),
        condition,
    );
    refused(
        "[[case]]\nname = \"a\"\nrun = { stop_when = { function = \"F\", cells = [\"n\"] } }\n",
        &format!("{id}.case[0].run"),
        condition,
    );
    refused(
        &format!("{document}\n[[case]]\nname = \"first\"\n"),
        &format!("{id}.case[2].name"),
        "`first` is also the name of the case at program \"cases/runs.toml\".case[0]",
    );
    write(
        &dir.join("cases/data/deeper/last.toml"),
        "[[case]]\nname = \"first\"\n",
    );
    refused(
        "[[case]]\nname = \"first\"\n\n[[case]]\n\"$data-file\" = \"data/more.json\"\n",
        &format!("{id}.case[1]$data-file(data/more.json)[1]$data-file(deeper/last.toml)[0].name"),
        "also the name",
    );
    write(
        &dir.join("cases/data/deeper/last.toml"),
        "case = { \"$data-file\" = \"../more.json\" }\n",
    );
    refused(
        "case = { \"$data-file\" = \"data/more.json\" }\n",
        &format!("{id}.case$data-file(data/more.json)[1]$data-file(deeper/last.toml)"),
        "`cases/data/more.json` includes `cases/data/deeper/last.toml` includes \
         `cases/data/more.json`",
    );
    refused("case = []\n", &format!("{id}.case"), "lists no case");
    refused(
        "[[case]]\ninputs = { n = 1 }\n",
        &format!("{id}.case[0]"),
        "has a `name`",
    );
    refused(
        "[[case]]\nname = \"a\"\nfile = \"x\"\n",
        &format!("{id}.case[0].file"),
        "it has the keys `name`, `inputs`, `auxiliary`, `start_sort`, `expect`, `expect_for` and `provenance`",
    );
    refused(
        "[[case]]\nname = \"a\"\nexpect = 1\n",
        &format!("{id}.case[0].expect"),
        "expected a table",
    );
    refused(
        "[[case]]\n\"$file\" = \"x\"\n",
        &format!("{id}.case[0]"),
        "`$file` is no case",
    );
    refused(
        "name = \"a\"\n",
        &format!("{id}.name"),
        "a document of one case names none",
    );
    write(
        &dir.join("cases/data/null.json"),
        r#"[{"name": "a", "inputs": {"n": null}}]"#,
    );
    refused(
        "case = { \"$data-file\" = \"data/null.json\" }\n",
        &format!("{id}.case"),
        "`$data-file` `cases/data/null.json`",
    );
}

/// A case's expectation of a value is read by the front end that reads the definition's ends:
/// without one (here a K-level manifest with a decoder of typed inputs but no renderer of ends,
/// whose K front end reads only K patterns over the end, `ends`) the case is refused at stage
/// `inputs`, reason `typed-expectation`, as typed inputs are without a decoder, and a case
/// without an expectation is admitted.
#[test]
fn an_expectation_needs_a_front_end_that_reads_ends() {
    let dir = scratch("expect-k-level");
    write(&dir.join("cases.k"), CASES_K);
    fs::create_dir_all(dir.join("cases/data")).unwrap();
    fs::write(dir.join("cases/data/rom.bin"), [0x07]).unwrap();
    write(
        &dir.join("cases/runs.toml"),
        "[[case]]\nname = \"plain\"\ninputs = { entry = { \"$go\" = true }, n = 1, rom = { \"$file\" = \"data/rom.bin\" } }\n\n\
         [[case]]\nname = \"expecting\"\ninputs = { entry = { \"$go\" = true }, n = 2, rom = { \"$file\" = \"data/rom.bin\" } }\n\
         expect = { halt = \"stuck\" }\n\n\
         [[case]]\n\"$data-file\" = \"data/more.toml\"\n",
    );
    // An included case's paths are relative to its file.
    fs::write(dir.join("cases/data/data.bin"), [0x01, 0x02]).unwrap();
    write(
        &dir.join("cases/data/more.toml"),
        "[[case]]\nname = \"included\"\ninputs = { entry = { \"$go\" = true }, n = 3, rom = { \"$file\" = \"data.bin\" } }\n",
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n[[program]]\ncases = \"cases/*.toml\"\n\n\
         [[program]]\nid = \"included-as-text\"\nvariables = { ENTRY = \"go\", N = \"3\", ROM = 'b\"\\x01\\x02\"' }\n",
    );
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder));
    let admission = on_stack(move || admit(&manifest));
    assert_eq!(
        outcomes(&admission),
        [
            ("cases/runs.toml#plain".to_owned(), None),
            (
                "cases/runs.toml#expecting".to_owned(),
                Some(("inputs".to_owned(), "typed-expectation".to_owned()))
            ),
            ("cases/runs.toml#included".to_owned(), None),
            ("included-as-text".to_owned(), None),
        ]
    );
    let initial = |id: &str| {
        let program = admission.programs.iter().find(|p| p.id == id).unwrap();
        program.outcome.as_ref().unwrap().initial_state.clone()
    };
    assert_eq!(
        initial("cases/runs.toml#included"),
        initial("included-as-text")
    );
}

/// A test front end's renderer of ends: it shows no kill, refuses an expectation with the key
/// `bad`, and meets an expectation exactly when it states the count of the baseline's ends
/// (`ends = N`), saying under `[stop]` that it did not compare a halt.
struct TestRenderer;

impl kink_flow::EndRenderer for TestRenderer {
    fn format(&self) -> &'static str {
        "test/1"
    }

    fn identity(&self) -> Result<Value, String> {
        Ok(Value::Null)
    }

    fn difference(
        &self,
        _: &std::collections::BTreeSet<k_rust::kore::ast::Pattern>,
        _: &std::collections::BTreeSet<k_rust::kore::ast::Pattern>,
        _: bool,
        _: &[String],
    ) -> Result<Value, String> {
        Err("the test renderer shows no kill".into())
    }

    fn read_expectation(
        &self,
        expect: &toml::Table,
        _: &mut dyn kink_flow::InputFiles,
    ) -> Result<(), String> {
        if expect.contains_key("bad") {
            return Err("`bad` is no part of an expectation".into());
        }
        Ok(())
    }

    fn check_expectation(
        &self,
        check: kink_flow::ExpectationCheck<'_>,
    ) -> Result<kink_flow::CheckedExpectation, String> {
        let stated = check.expect["ends"].as_integer().unwrap();
        let met = usize::try_from(stated).unwrap() == check.ends.len();
        Ok(kink_flow::CheckedExpectation {
            verdict: if met {
                kink_flow::ExpectationVerdict::Met
            } else {
                kink_flow::ExpectationVerdict::Unmet
            },
            detail: check.stop.map(|_| "no halt compared".to_owned()),
            difference: (!met)
                .then(|| serde_json::json!({"format": "test/1", "ends": check.ends.len()})),
        })
    }
}

/// With a front end's renderer, each case's expectation is checked against its baseline's ends
/// and reported in its row of `results`, `run` and `check` (`check` reads the current result
/// record), and decides no verdict: an unmet expectation leaves `results` and `check` ok. Only
/// `results`, which asks whether each baseline meets its expectation, exits by it: 1 for the
/// unmet one.
/// A program whose expectation the renderer refuses is refused (`inputs`/`expectation-value`),
/// and so is its expectation's report inconclusive. A program without `expect` has no
/// `expectation`.
#[test]
fn a_case_expectation_is_checked_by_the_front_ends_renderer() {
    let dir = scratch("expect-renderer");
    write(&dir.join("cases.k"), CASES_K);
    fs::create_dir_all(dir.join("cases")).unwrap();
    fs::write(dir.join("cases/rom.bin"), [0x07]).unwrap();
    let case = |name: &str, n: u8, expect: &str| {
        format!(
            "[[case]]\nname = \"{name}\"\ninputs = {{ entry = {{ \"$go\" = true }}, n = {n}, rom = {{ \"$file\" = \"rom.bin\" }} }}\n{expect}\n"
        )
    };
    write(
        &dir.join("cases/runs.toml"),
        &[
            case("met", 1, "expect = { ends = 1 }"),
            case("unmet", 2, "expect = { ends = 2 }"),
            case("none", 3, ""),
        ]
        .concat(),
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder))
        .with_end_renderer(std::sync::Arc::new(TestRenderer));
    let expectations = |document: &Value| {
        document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                (
                    row["id"].as_str().unwrap().to_owned(),
                    row.get("expectation").cloned(),
                )
            })
            .collect::<Vec<_>>()
    };
    let met = serde_json::json!({"verdict": "holds", "detail": null, "difference": null});
    let unmet = serde_json::json!({
        "verdict": "does-not-hold",
        "detail": null,
        "difference": {"format": "test/1", "ends": 1},
    });
    let reported = [
        ("cases/runs.toml#met".to_owned(), Some(met)),
        ("cases/runs.toml#unmet".to_owned(), Some(unmet)),
        ("cases/runs.toml#none".to_owned(), None),
    ];
    let checking = manifest.clone();
    let (results, results_ok) =
        on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
    assert!(results_ok, "{results:#}");
    assert_eq!(expectations(&results), reported, "{results:#}");
    assert_eq!(
        kink_flow::cli::coverage_status(&results),
        kink_flow::cli::EXIT_NO,
        "{results:#}"
    );
    let (check, status) = on_stack(move || {
        kink_flow::cli::run_command(
            &checking,
            &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions::default()),
            &kink_flow::FrontEnd::default(),
        )
    });
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{check:#}");
    assert_eq!(expectations(&check), reported, "{check:#}");

    // A refused expectation refuses its case.
    write(
        &dir.join("cases/runs.toml"),
        &case("bad", 1, "expect = { bad = 1 }"),
    );
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder))
        .with_end_renderer(std::sync::Arc::new(TestRenderer));
    let (check, status) = on_stack(move || {
        kink_flow::cli::run_command(
            &manifest,
            &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions::default()),
            &kink_flow::FrontEnd::default(),
        )
    });
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{check:#}");
    let row = &check["programs"][0];
    assert_eq!(
        (&row["outcome"], &row["stage"], &row["reason"]),
        (
            &Value::from("refused"),
            &Value::from("inputs"),
            &Value::from("expectation-value")
        ),
        "{check:#}"
    );
    assert_eq!(
        row["detail"], "expect: `bad` is no part of an expectation",
        "{check:#}"
    );
    assert_eq!(row["expectation"]["verdict"], "inconclusive", "{check:#}");
}

/// A flow checks a case's `expect` and the expectation its `expect_for` scopes to the flow's
/// definition (the main module, `CASES`), both where the case states both, and no expectation
/// scoped to another definition: that one is neither read at admission nor reported. Without a
/// renderer of ends, the K flow reads an expectation scoped to its definition as it reads
/// `expect`, as K patterns over the end, so a case whose scoped `ends` is no list of patterns
/// (the renderer's `ends = 1`) is refused (`expectation-value`) as one with such an `expect` is,
/// and one scoped to another definition only is admitted. With one, a scoped expectation the
/// renderer refuses refuses its case, naming it.
#[test]
fn a_flow_checks_the_expectation_scoped_to_its_definition() {
    let dir = scratch("expect-for");
    write(&dir.join("cases.k"), CASES_K);
    fs::create_dir_all(dir.join("cases")).unwrap();
    fs::write(dir.join("cases/rom.bin"), [0x07]).unwrap();
    let case = |name: &str, expect: &str| {
        format!(
            "[[case]]\nname = \"{name}\"\ninputs = {{ entry = {{ \"$go\" = true }}, n = 1, rom = {{ \"$file\" = \"rom.bin\" }} }}\n{expect}\n"
        )
    };
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    let runs = dir.join("cases/runs.toml");
    write(
        &runs,
        &[
            case("scoped", "expect_for = { CASES = { ends = 1 } }"),
            case(
                "both",
                "expect = { ends = 1 }\nexpect_for = { CASES = { ends = 2 } }",
            ),
            case("other", "expect_for = { OTHER = { bad = 1 } }"),
        ]
        .concat(),
    );
    let k_level = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder));
    let admission = on_stack(move || admit(&k_level));
    let typed = Some(("inputs".to_owned(), "expectation-value".to_owned()));
    assert_eq!(
        outcomes(&admission),
        [
            ("cases/runs.toml#scoped".to_owned(), typed.clone()),
            ("cases/runs.toml#both".to_owned(), typed),
            ("cases/runs.toml#other".to_owned(), None),
        ]
    );

    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder))
        .with_end_renderer(std::sync::Arc::new(TestRenderer));
    let checking = manifest.clone();
    let (results, results_ok) =
        on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
    assert!(results_ok, "{results:#}");
    // `check` reads the records coverage wrote: a case whose only expectation its flow checks is
    // scoped to the flow's definition has its row's `expectation` there too (version 17 left it
    // out, testing `expect` alone).
    let (check, status) = on_stack(move || {
        kink_flow::cli::run_command(
            &checking,
            &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions::default()),
            &kink_flow::FrontEnd::default(),
        )
    });
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{check:#}");
    let checked = |id: &str| {
        check["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()
            .get("expectation")
            .cloned()
    };
    assert_eq!(
        checked("cases/runs.toml#scoped"),
        Some(serde_json::json!({"verdict": "holds", "detail": null, "difference": null})),
        "{check:#}"
    );
    assert_eq!(
        checked("cases/runs.toml#both").map(|both| both["verdict"].clone()),
        Some(Value::from("does-not-hold")),
        "{check:#}"
    );
    assert_eq!(checked("cases/runs.toml#other"), None, "{check:#}");
    let expectation = |id: &str| {
        results["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()
            .get("expectation")
            .cloned()
    };
    assert_eq!(
        expectation("cases/runs.toml#scoped"),
        Some(serde_json::json!({"verdict": "holds", "detail": null, "difference": null})),
        "{results:#}"
    );
    assert_eq!(
        expectation("cases/runs.toml#both"),
        Some(serde_json::json!({
            "verdict": "does-not-hold",
            "detail": "`expect_for.CASES`: does-not-hold",
            "difference": {"format": "test/1", "ends": 1},
        })),
        "{results:#}"
    );
    assert_eq!(expectation("cases/runs.toml#other"), None, "{results:#}");
    assert_eq!(
        kink_flow::cli::coverage_status(&results),
        kink_flow::cli::EXIT_NO,
        "{results:#}"
    );

    write(&runs, &case("bad", "expect_for = { CASES = { bad = 1 } }"));
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder))
        .with_end_renderer(std::sync::Arc::new(TestRenderer));
    let (check, status) = on_stack(move || {
        kink_flow::cli::run_command(
            &manifest,
            &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions::default()),
            &kink_flow::FrontEnd::default(),
        )
    });
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{check:#}");
    let row = &check["programs"][0];
    assert_eq!(row["reason"], "expectation-value", "{check:#}");
    assert_eq!(
        row["detail"], "expect_for.CASES: `bad` is no part of an expectation",
        "{check:#}"
    );
}

/// `check FLOW.toml FLOW.toml...` (PJ-30, PJ-31): the flows given, the checked one among them,
/// are the flows on the corpus root `check` knows of; the library reads the other flows from
/// `CheckOptions::with`, and a case's expectation scoped to a definition is warned about
/// (`unread-scope`, on the case's row, no exit status) when no flow given has that definition
/// and reads the case. Without other flows no such warning is given and the document has no
/// `with`. A flow given is decoded, not built (its specification here names files that do not
/// exist), and one that reads its cases from another tree, or does not decode, is refused
/// (exit 2), with no warning given. The flows are read with or without a mutation list.
#[test]
fn check_warns_of_a_scope_no_flow_given_reads() {
    let dir = scratch("check-with");
    let corpus = dir.join("corpus");
    fs::create_dir_all(corpus.join("cases")).unwrap();
    fs::write(corpus.join("cases/rom.bin"), [0x07]).unwrap();
    let case = |name: &str, expect: &str| {
        format!(
            "[[case]]\nname = \"{name}\"\ninputs = {{ entry = {{ \"$go\" = true }}, n = 1, rom = {{ \"$file\" = \"rom.bin\" }} }}\n{expect}\n"
        )
    };
    write(
        &corpus.join("cases/runs.toml"),
        &[
            case("own", "expect_for = { CASES = { ends = 1 } }"),
            case("read", "expect_for = { OTHER = { ends = 1 } }"),
            case("typo", "expect_for = { OTHR = { ends = 1 } }"),
            case("unread", "expect_for = { SECOND = { ends = 1 } }"),
        ]
        .concat(),
    );
    write(&corpus.join("cases/second.toml"), &case("only", ""));
    write(&dir.join("spec/cases.k"), CASES_K);
    write(
        &dir.join("spec/FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n[corpus]\nroot = \"../corpus\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    // Flows of other definitions, never built: their entries do not exist.
    let flow = |module: &str, root: &str, cases: &str| {
        format!(
            "[spec]\nentry = \"absent.k\"\nmain_module = \"{module}\"\n\n[corpus]\nroot = \"{root}\"\n\n[[program]]\ncases = \"{cases}\"\n"
        )
    };
    let other = dir.join("other/kink/FLOW.toml");
    write(&other, &flow("OTHER", "../../corpus", "cases/*.toml"));
    let second = dir.join("second/FLOW-second.toml");
    write(&second, &flow("SECOND", "../corpus", "cases/second.toml"));
    fs::create_dir_all(dir.join("elsewhere/cases")).unwrap();
    write(&dir.join("elsewhere/cases/x.toml"), &case("x", ""));
    let elsewhere = dir.join("third/FLOW.toml");
    write(&elsewhere, &flow("OTHR", "../elsewhere", "cases/*.toml"));
    let broken = dir.join("broken/FLOW.toml");
    write(&broken, "[spec]\n");

    let checked = |with: Vec<PathBuf>, mutations: Option<PathBuf>| {
        let manifest = read(&dir.join("spec"))
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder))
            .with_end_renderer(std::sync::Arc::new(TestRenderer));
        on_stack(move || {
            kink_flow::cli::run_command(
                &manifest,
                &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions {
                    mutations,
                    cache: None,
                    with,
                }),
                &kink_flow::FrontEnd::default(),
            )
        })
    };
    let warnings = |document: &Value| {
        document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|row| {
                let warnings = row.get("warnings")?.as_array().unwrap();
                Some((
                    row["id"].as_str().unwrap().to_owned(),
                    warnings
                        .iter()
                        .map(|warning| {
                            (
                                warning["reason"].as_str().unwrap().to_owned(),
                                warning["definition"].as_str().unwrap().to_owned(),
                            )
                        })
                        .collect::<Vec<_>>(),
                ))
            })
            .collect::<Vec<_>>()
    };

    let (alone, status) = checked(Vec::new(), None);
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{alone:#}");
    assert_eq!(alone.get("with"), None, "{alone:#}");
    assert!(warnings(&alone).is_empty(), "{alone:#}");

    let (given, status) = checked(vec![other.clone(), second.clone()], None);
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{given:#}");
    assert_eq!(
        given["with"],
        serde_json::json!([
            {"flow": other.display().to_string(), "outcome": "ok", "definition": "OTHER", "detail": null},
            {"flow": second.display().to_string(), "outcome": "ok", "definition": "SECOND", "detail": null},
        ]),
        "{given:#}"
    );
    let unread = |definition: &str| ("unread-scope".to_owned(), definition.to_owned());
    assert_eq!(
        warnings(&given),
        [
            ("cases/runs.toml#typo".to_owned(), vec![unread("OTHR")]),
            ("cases/runs.toml#unread".to_owned(), vec![unread("SECOND")]),
        ],
        "{given:#}"
    );
    let row = |document: &Value, id: &str| {
        document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()
            .clone()
    };
    let typo = &row(&given, "cases/runs.toml#typo")["warnings"][0];
    assert_eq!(
        typo["detail"],
        format!(
            "no flow given reads `expect_for.OTHR` of this case: of the flows given, this flow \
             (definition `CASES`), `{}` (definition `OTHER`), `{}` (definition `SECOND`), none \
             has the definition `OTHR` and reads the case, so none checks the expectation; a \
             flow not given may read it",
            other.display(),
            second.display()
        ),
        "{given:#}"
    );
    assert!(
        typo["next"]
            .as_str()
            .unwrap()
            .contains("name the flow of `OTHR` that reads the case beside this one"),
        "{given:#}"
    );
    let unread_detail = row(&given, "cases/runs.toml#unread")["warnings"][0]["detail"]
        .as_str()
        .unwrap()
        .to_owned();
    assert!(
        unread_detail.contains(&format!(
            "(`{}` has that definition but does not read the case)",
            second.display()
        )),
        "{unread_detail}"
    );
    // The scoped expectations of the checked flow and of a flow given that reads the case are
    // not warned about; a case with no `expect_for` has no `warnings`.
    assert_eq!(row(&given, "cases/runs.toml#own").get("warnings"), None);
    assert_eq!(row(&given, "cases/runs.toml#read").get("warnings"), None);
    assert_eq!(row(&given, "cases/second.toml#only").get("warnings"), None);

    // The checked flow given again changes nothing.
    let (again, _) = checked(
        vec![dir.join("spec/FLOW.toml"), other.clone(), second.clone()],
        None,
    );
    assert_eq!(warnings(&again), warnings(&given), "{again:#}");

    // A flow on another tree, and one that does not decode, are refused, and no warning is
    // given: the flows on the root are then not known.
    let (refused, status) = checked(vec![other.clone(), elsewhere.clone(), broken.clone()], None);
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{refused:#}");
    assert!(warnings(&refused).is_empty(), "{refused:#}");
    let with = refused["with"].as_array().unwrap();
    assert_eq!(
        with.iter()
            .map(|flow| flow["outcome"].clone())
            .collect::<Vec<_>>(),
        ["ok", "refused", "refused"],
        "{refused:#}"
    );
    assert_eq!(
        with[1]["detail"],
        "it reads its cases from the corpus root `../elsewhere` of its manifest, which is not \
         the corpus root `../corpus` of this flow: the flows a check names read one corpus root",
        "{refused:#}"
    );
    assert_eq!(with[1]["definition"], Value::Null, "{refused:#}");
    assert!(
        with[2]["detail"]
            .as_str()
            .unwrap()
            .starts_with("the manifest does not decode: "),
        "{refused:#}"
    );

    // With a mutation list (here one that does not decode), the flows are read as well.
    let list = dir.join("spec/MUTATIONS.toml");
    write(&list, "not a list");
    let (listed, status) = checked(vec![other, second], Some(list));
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{listed:#}");
    assert_eq!(listed["mutation_list"]["outcome"], "refused", "{listed:#}");
    assert_eq!(warnings(&listed), warnings(&given), "{listed:#}");
    assert_eq!(listed["with"], given["with"], "{listed:#}");
}

/// A case's `provenance` is shown in its row of `coverage` and `check` as its document states
/// it, and a case without one has none; it is in no digest or key: stating it leaves the
/// program's digest as it was, and its result record, keyed by that digest, answers again.
#[test]
fn a_case_provenance_is_shown_and_in_no_digest_or_key() {
    let dir = scratch("provenance");
    write(&dir.join("cases.k"), CASES_K);
    fs::create_dir_all(dir.join("cases")).unwrap();
    fs::write(dir.join("cases/rom.bin"), [0x07]).unwrap();
    let case = |name: &str, provenance: &str| {
        format!(
            "[[case]]\nname = \"{name}\"\n{provenance}inputs = {{ entry = {{ \"$go\" = true }}, n = 1, rom = {{ \"$file\" = \"rom.bin\" }} }}\n"
        )
    };
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n[[program]]\ncases = \"cases/*.toml\"\n",
    );
    let coverage = |provenance: &str| {
        write(
            &dir.join("cases/runs.toml"),
            &[case("found", provenance), case("plain", "")].concat(),
        );
        let manifest = read(&dir)
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder));
        let (document, ok) =
            on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
        assert!(ok, "{document:#}");
        document
    };
    let before = coverage("");
    let after =
        coverage("provenance = { found_by = \"cargo-fuzz\", reason = \"a prefix read twice\" }\n");
    let stated = serde_json::json!({"found_by": "cargo-fuzz", "reason": "a prefix read twice"});
    // The second run reads each record the first wrote, under a key that names the program
    // digest: a key that held the provenance would miss, and the program would run again.
    assert_eq!(after["result_cache"]["enabled"], true, "{after:#}");
    for (index, provenance) in [(0, Some(&stated)), (1, None)] {
        let (was, is) = (&before["programs"][index], &after["programs"][index]);
        assert_eq!(was.get("provenance"), None, "{before:#}");
        assert_eq!(is.get("provenance"), provenance, "{after:#}");
        assert!(was["digest"].is_string(), "{before:#}");
        assert_eq!(was["digest"], is["digest"], "{after:#}");
        assert_eq!(is["cached"], true, "{after:#}");
    }

    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder));
    let (check, status) = on_stack(move || {
        kink_flow::cli::run_command(
            &manifest,
            &kink_flow::FlowCommand::Check(kink_flow::cli::CheckOptions::default()),
            &kink_flow::FrontEnd::default(),
        )
    });
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{check:#}");
    assert_eq!(check["programs"][0]["provenance"], stated, "{check:#}");
    assert_eq!(check["programs"][1].get("provenance"), None, "{check:#}");
}

/// A listed program may state that it must be rejected before it runs (PJ-32). With a decoder,
/// `input` is met where the decoder refuses a typed input's document, and `parse` where a K text
/// the program binds (a `variables` text) does not parse; such a program is not refused, and its
/// statement is met. One admission admits is not refused either, its statement unmet. One refused
/// at the other stage, or by a decoder that could not read a file the document names, is refused
/// as any program is, its detail naming the statement. Only refused programs keep `check` from
/// passing; neither a met nor an unmet statement decides its exit status.
#[test]
fn a_listed_program_is_rejected_at_the_stage_it_states() {
    let dir = scratch("rejected-stage");
    write(&dir.join("cases.k"), CASES_K);
    fs::write(dir.join("rom.bin"), [0xaa]).unwrap();
    let entry = "entry = { \"$go\" = true }\nrom = { \"$file\" = \"rom.bin\" }\n";
    write(
        &dir.join("FLOW.toml"),
        &format!(
            r#"[spec]
entry = "cases.k"
main_module = "CASES"

[[program]]
id = "input-met"
expect = {{ rejected = "input" }}
[program.inputs]
{entry}n = "one"

[[program]]
id = "input-unmet"
expect = {{ rejected = "input" }}
[program.inputs]
{entry}n = 1

[[program]]
id = "parse-met"
variables = {{ N = "true" }}
expect = {{ rejected = "parse" }}
[program.inputs]
{entry}
[[program]]
id = "input-missing-file"
expect = {{ rejected = "input" }}
[program.inputs]
entry = {{ "$go" = true }}
n = 1
rom = {{ "$file" = "missing.bin" }}

[[program]]
id = "input-at-parse"
variables = {{ N = "true" }}
expect = {{ rejected = "input" }}
[program.inputs]
{entry}
[[program]]
id = "plain"
[program.inputs]
{entry}n = 2
"#
        ),
    );
    let manifest = read(&dir)
        .unwrap()
        .with_input_decoder(std::sync::Arc::new(TestDecoder));
    let admission = on_stack(move || admit(&manifest));
    let decided = admission
        .programs
        .iter()
        .map(|p| {
            (
                p.id.as_str(),
                p.rejected.map(kink_flow::RejectedStage::as_str),
                p.outcome
                    .as_ref()
                    .err()
                    .map(|r| format!("{}/{}", r.stage, r.reason)),
                p.expectation.as_ref().map(|e| e["verdict"].clone()),
            )
        })
        .collect::<Vec<_>>();
    let refusal = |name: &str| Some(name.to_owned());
    let verdict = |name: &str| Some(Value::from(name));
    assert_eq!(
        decided,
        [
            (
                "input-met",
                Some("input"),
                refusal("inputs/input-value"),
                verdict("holds")
            ),
            ("input-unmet", Some("input"), None, verdict("does-not-hold")),
            (
                "parse-met",
                Some("parse"),
                refusal("inputs/parse"),
                verdict("holds")
            ),
            (
                "input-missing-file",
                None,
                refusal("inputs/input-value"),
                None
            ),
            ("input-at-parse", None, refusal("inputs/parse"), None),
            ("plain", None, None, None),
        ]
    );
    let program = |id: &str| admission.programs.iter().find(|p| p.id == id).unwrap();
    let detail = program("input-met").expectation.as_ref().unwrap()["detail"]
        .as_str()
        .unwrap()
        .to_owned();
    assert!(
        detail.starts_with("rejected at `input`") && detail.contains("input `n`"),
        "{detail}"
    );
    for id in ["input-missing-file", "input-at-parse"] {
        let detail = &program(id).outcome.as_ref().unwrap_err().detail;
        assert!(
            detail.starts_with("the program states `expect = { rejected = \"input\" }`"),
            "{id}: {detail}"
        );
    }
    assert!(!admission.all_admitted());
    // Without the two programs refused otherwise, every program is admitted and `check` can pass:
    // a met or unmet statement decides no exit status.
    let mut admission = admission;
    admission
        .programs
        .retain(|p| !p.id.starts_with("input-missing") && p.id != "input-at-parse");
    assert!(admission.all_admitted());
    assert!(admission.all_judgeable());
}

/// A test front end's renderer that declares ends: an end whose `<out>` holds 2 is `finished`,
/// one whose `<out>` holds 4 is `refused`, and any other end's class is not decided.
struct DeclaringRenderer;

impl kink_flow::EndRenderer for DeclaringRenderer {
    fn format(&self) -> &'static str {
        "test-declaring/1"
    }

    fn identity(&self) -> Result<Value, String> {
        Ok(Value::Null)
    }

    fn difference(
        &self,
        _: &std::collections::BTreeSet<k_rust::kore::ast::Pattern>,
        _: &std::collections::BTreeSet<k_rust::kore::ast::Pattern>,
        _: bool,
        _: &[String],
    ) -> Result<Value, String> {
        Err("the test renderer shows no kill".into())
    }

    fn declared_ends(
        &self,
        ends: &[k_rust::kore::ast::Pattern],
        _: &[String],
    ) -> Option<Vec<kink_flow::DeclaredEnd>> {
        Some(
            ends.iter()
                .map(|end| {
                    let text = format!("{end:?}");
                    let out = text.split("Lbl'-LT-'out'-GT-'").nth(1).unwrap_or_default();
                    let holds = |value: &str| {
                        out.split(')')
                            .next()
                            .is_some_and(|head| head.contains(value))
                    };
                    if holds("\"2\"") {
                        kink_flow::DeclaredEnd::Finished { item: "two".into() }
                    } else if holds("\"4\"") {
                        kink_flow::DeclaredEnd::Refused {
                            item: "four".into(),
                            reason: None,
                            text: Some("four is refused".into()),
                            incomplete: false,
                        }
                    } else {
                        kink_flow::DeclaredEnd::Undecided(format!(
                            "no declared end of {}",
                            out.chars().take(60).collect::<String>()
                        ))
                    }
                })
                .collect(),
        )
    }
}

/// Every file, directory and link under `dir`, with each file's bytes and each link's target.
fn tree(dir: &Path) -> Vec<(PathBuf, String, Vec<u8>)> {
    let mut found = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        for entry in fs::read_dir(&at).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            let kind = entry.file_type().unwrap();
            let relative = path.strip_prefix(dir).unwrap().to_path_buf();
            if kind.is_symlink() {
                let target = fs::read_link(&path).unwrap();
                found.push((
                    relative,
                    "link".into(),
                    target.into_os_string().into_encoded_bytes(),
                ));
            } else if kind.is_dir() {
                found.push((relative, "dir".into(), Vec::new()));
                pending.push(path);
            } else {
                found.push((relative, "file".into(), fs::read(&path).unwrap()));
            }
        }
    }
    found.sort();
    found
}

/// `admit` reads each FILE as a case document under the case root, each of its cases one
/// candidate, and says of each what the flow says: refused by today's admission with its reason,
/// accepted, rejected at its end, or unknown, by the declared classes of its baseline's ends. Each
/// admitted candidate newly discharges, against the corpus alone, the rule and the pattern no
/// corpus case discharges, and is printed as a document of one case with the flags' provenance.
/// Nothing under the flow's directory changes, its cache included, which `admit` reads: so the
/// first `coverage` that holds the case runs it. A FILE outside the case root is no case of the
/// flow, and the command exits 2.
#[test]
fn admit_reports_each_candidate_and_writes_nothing() {
    let dir = scratch("admit");
    write(&dir.join("cases.k"), CASES_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n\
         [[program]]\nid = \"idle\"\nvariables = { ENTRY = \"0\", N = \"0\", ROM = 'b\"\"' }\n\n\
         [[patterns]]\nfiles = \"patterns/*.toml\"\n",
    );
    write(
        &dir.join("patterns/out.toml"),
        "[[pattern]]\nid = \"two\"\npattern = \"<out> 2 </out>\"\n",
    );
    fs::create_dir_all(dir.join("cand")).unwrap();
    fs::write(dir.join("cand/rom.bin"), [0x07]).unwrap();
    let inputs = |n: &str| {
        format!(
            "inputs = {{ entry = {{ \"$go\" = true }}, n = {n}, rom = {{ \"$file\" = \"rom.bin\" }} }}\n"
        )
    };
    write(
        &dir.join("cand/two.toml"),
        &format!(
            "provenance = {{ reason = \"an extreme of the decoder\" }}\n{}",
            inputs("1")
        ),
    );
    write(
        &dir.join("cand/named.toml"),
        &[
            format!("[[case]]\nname = \"four\"\n{}", inputs("3")),
            format!("[[case]]\nname = \"six\"\n{}", inputs("5")),
            format!("[[case]]\nname = \"bad\"\n{}", inputs("\"x\"")),
        ]
        .concat(),
    );
    let manifest = || {
        read(&dir)
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder))
            .with_end_renderer(std::sync::Arc::new(DeclaringRenderer))
    };
    // The corpus's record is in the cache before `admit` reads it.
    let corpus = manifest();
    let (coverage, _) =
        on_stack(move || kink_flow::coverage::coverage(&corpus, &CoverageOptions::default()));
    assert_eq!(coverage["result_cache"]["enabled"], true, "{coverage:#}");
    assert_eq!(
        coverage["programs"][0]["class"], "comparable",
        "{coverage:#}"
    );
    let before = tree(&dir);
    let args = |files: &[PathBuf]| {
        let mut args: Vec<String> = files.iter().map(|f| f.display().to_string()).collect();
        args.extend(["--found-by", "cargo-fuzz decode"].map(str::to_owned));
        args
    };
    let command = kink_flow::FlowCommand::parse(
        "admit",
        kink_flow::cli::CommandFiles::default(),
        &args(&[dir.join("cand/two.toml"), dir.join("cand/named.toml")]),
    )
    .unwrap();
    let admitting = manifest();
    let (document, status) = on_stack(move || {
        kink_flow::cli::run_command(&admitting, &command, &kink_flow::FrontEnd::default())
    });
    assert_eq!(tree(&dir), before, "admit wrote under the flow's directory");
    assert_eq!(document["schema"], "kink-flow-admit", "{document:#}");
    // `six` is unknown: no answer, and no finding.
    assert_eq!(status, kink_flow::cli::EXIT_UNANSWERED, "{document:#}");
    assert_eq!(
        document["corpus"],
        serde_json::json!({"programs": 1, "cached": 1})
    );
    let rows = document["candidates"].as_array().unwrap();
    let summary = rows
        .iter()
        .map(|row| {
            (
                row["id"].as_str().unwrap().to_owned(),
                row["outcome"].as_str().unwrap().to_owned(),
                row["stage"].as_str().map(str::to_owned),
                row["reason"].as_str().map(str::to_owned),
            )
        })
        .collect::<Vec<_>>();
    let owned = |id: &str, outcome: &str, stage: Option<&str>, reason: Option<&str>| {
        (
            id.to_owned(),
            outcome.to_owned(),
            stage.map(str::to_owned),
            reason.map(str::to_owned),
        )
    };
    assert_eq!(
        summary,
        [
            owned("cand/two.toml", "accepted", None, None),
            owned("cand/named.toml#four", "rejected", Some("end"), None),
            owned("cand/named.toml#six", "unknown", None, Some("undecided")),
            owned(
                "cand/named.toml#bad",
                "refused",
                Some("inputs"),
                Some("input-value")
            ),
        ],
        "{document:#}"
    );
    let newly = |row: &Value| {
        row["newly_discharged"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["family"].as_str().unwrap().to_owned())
            .collect::<std::collections::BTreeSet<_>>()
    };
    // Each is judged against the corpus alone: `four` discharges the rule `two` already does.
    assert!(newly(&rows[0]).contains("rules"), "{document:#}");
    assert!(newly(&rows[0]).contains("patterns"), "{document:#}");
    assert!(newly(&rows[1]).contains("rules"), "{document:#}");
    assert!(!newly(&rows[1]).contains("patterns"), "{document:#}");
    assert!(rows[3].get("newly_discharged").is_none(), "{document:#}");
    assert!(rows[3].get("fragment").is_none(), "{document:#}");
    assert_eq!(document["families"]["mutations"]["computed"], false);
    assert_eq!(document["families"]["flips"]["computed"], false);
    assert_eq!(document["families"]["patterns"]["computed"], true);
    // The fragment is a document of one case: the flag's member over the candidate's own.
    let stated =
        serde_json::json!({"found_by": "cargo-fuzz decode", "reason": "an extreme of the decoder"});
    assert_eq!(rows[0]["provenance"], stated, "{document:#}");
    assert_eq!(
        rows[1]["provenance"],
        serde_json::json!({"found_by": "cargo-fuzz decode", "reason": null}),
        "{document:#}"
    );
    let fragment: toml::Table = toml::from_str(rows[1]["fragment"].as_str().unwrap()).unwrap();
    assert_eq!(
        fragment["inputs"]["n"].as_integer(),
        Some(3),
        "{document:#}"
    );
    assert!(!fragment.contains_key("case"), "{document:#}");

    // Saved under a `cases` pattern, the fragment is the case: the first coverage that holds it
    // runs it, since admit kept no record of it, and it carries the provenance printed.
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"cases.k\"\nmain_module = \"CASES\"\n\n\
         [[program]]\nid = \"idle\"\nvariables = { ENTRY = \"0\", N = \"0\", ROM = 'b\"\"' }\n\n\
         [[program]]\ncases = \"cand/saved.toml\"\n",
    );
    write(
        &dir.join("cand/saved.toml"),
        rows[0]["fragment"].as_str().unwrap(),
    );
    let saved = manifest();
    let (coverage, _) =
        on_stack(move || kink_flow::coverage::coverage(&saved, &CoverageOptions::default()));
    let row = &coverage["programs"][1];
    assert_eq!(row["id"], "cand/saved.toml", "{coverage:#}");
    assert_eq!(row["cached"], false, "{coverage:#}");
    assert_eq!(row["provenance"], stated, "{coverage:#}");

    // A FILE outside the case root is no case of the flow.
    let outside = scratch("admit-outside").join("case.toml");
    write(&outside, &inputs("1"));
    let command = kink_flow::FlowCommand::parse(
        "admit",
        kink_flow::cli::CommandFiles::default(),
        &args(&[outside, dir.join("cand/two.toml")]),
    )
    .unwrap();
    let admitting = manifest();
    let (document, status) = on_stack(move || {
        kink_flow::cli::run_command(&admitting, &command, &kink_flow::FrontEnd::default())
    });
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{document:#}");
    let row = &document["candidates"][0];
    assert_eq!(
        (&row["outcome"], &row["stage"]),
        (&Value::from("refused"), &Value::from("case-document")),
        "{document:#}"
    );
    assert!(
        row["detail"]
            .as_str()
            .unwrap()
            .contains("outside the manifest's directory"),
        "{document:#}"
    );
    assert_eq!(
        document["candidates"][1]["outcome"], "accepted",
        "{document:#}"
    );
}

/// A definition with a program (`$PGM` of sort `Exp`) and one more configuration variable
/// (`$N`), for the case documents of the K level (PJ-36).
const VARS_K: &str = "module VARS-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int | Exp \"+\" Exp [strict, symbol(add)]
endmodule

module VARS
  imports VARS-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k> <n> $N:Int </n>
  syntax KResult ::= Int
  rule [add]: I1:Int + I2:Int => I1 +Int I2
endmodule
";

const VARS_SPEC: &str =
    "[spec]\nentry = \"vars.k\"\nmain_module = \"VARS\"\nsyntax_module = \"VARS-SYNTAX\"\n";

/// PJ-36: at the K level a case document's `[inputs]` binds configuration variables to K texts,
/// `PGM` the program text: a string, or `{ "$file" = path }` named relative to the file the case
/// is written in (an included file's case relative to that file). Each is read as a
/// `[[program]]`'s `file`/`text` and `variables` are, so the case has the initial configuration
/// and the program digest of the `[[program]]` with the same texts, and the two share their
/// result record. A value that is no text is a typed value (`typed-inputs`, as before), a name
/// written with `$` is refused, a file that cannot be read or is no UTF-8 is refused at `load`,
/// a text that does not parse at `parse`, and a listed program's `inputs` stay typed.
#[test]
fn a_k_case_document_binds_configuration_variables_to_texts() {
    let dir = scratch("k-case-texts");
    write(&dir.join("vars.k"), VARS_K);
    write(&dir.join("cases/progs/add.calc"), "1 + 2");
    write(&dir.join("cases/data/progs/add.calc"), "1 + 2");
    fs::write(dir.join("cases/progs/latin1.calc"), [0x31, 0xe9]).unwrap();
    write(
        &dir.join("cases/inline.toml"),
        "[inputs]\nPGM = \"1 + 2\"\nN = \"3\"\n",
    );
    write(
        &dir.join("cases/file.toml"),
        "[inputs]\nPGM = { \"$file\" = \"progs/add.calc\" }\nN = \"3\"\n",
    );
    write(
        &dir.join("cases/sorted.toml"),
        "start_sort = \"Exp\"\n[inputs]\nPGM = \"1 + 2\"\nN = \"3\"\n",
    );
    write(
        &dir.join("cases/named.toml"),
        "[[case]]\n\"$data-file\" = \"data/more.toml\"\n\
         [[case]]\nname = \"typed\"\ninputs = { PGM = \"1\", N = 3 }\n\
         [[case]]\nname = \"dollar\"\ninputs = { PGM = \"1\", \"$N\" = \"3\" }\n\
         [[case]]\nname = \"missing\"\ninputs = { PGM = { \"$file\" = \"progs/gone.calc\" }, N = \"3\" }\n\
         [[case]]\nname = \"latin1\"\ninputs = { PGM = { \"$file\" = \"progs/latin1.calc\" }, N = \"3\" }\n\
         [[case]]\nname = \"unparsed\"\ninputs = { PGM = \"1 +\", N = \"3\" }\n\
         [[case]]\nname = \"ill-sorted\"\ninputs = { PGM = \"1\", N = \"1 + 2\" }\n",
    );
    write(
        &dir.join("cases/data/more.toml"),
        "[[case]]\nname = \"included\"\ninputs = { PGM = { \"$file\" = \"progs/add.calc\" }, N = \"3\" }\n",
    );
    let flow = |programs: &str| write(&dir.join("FLOW.toml"), &format!("{VARS_SPEC}{programs}"));
    flow(
        "\n[[program]]\ncases = \"cases/*.toml\"\n\n\
         [[program]]\nid = \"as-program\"\nfile = \"cases/progs/add.calc\"\nvariables = { N = \"3\" }\n\n\
         [[program]]\nid = \"as-sorted-program\"\ntext = \"1 + 2\"\nstart_sort = \"Exp\"\nvariables = { N = \"3\" }\n\n\
         [[program]]\nid = \"listed-inputs\"\ntext = \"1\"\ninputs = { N = \"3\" }\n",
    );
    let manifest = read(&dir).unwrap();
    let programs = manifest.programs.clone();
    let (record, admitted) = on_stack({
        let manifest = manifest.clone();
        move || kink_flow::admit::admit_spec(&manifest)
    });
    assert!(record.refusal.is_none(), "{}", record.text());
    let (spec, mut inputs) = admitted.unwrap();
    let mut session = inputs.session(&spec);
    let mut digests = std::collections::BTreeMap::new();
    let mut initial = std::collections::BTreeMap::new();
    let mut refused = Vec::new();
    for program in &programs {
        match session
            .read(program)
            .and_then(|read| Ok((session.test_case(program, &read)?, read)))
        {
            Ok((test, read)) => {
                digests.insert(
                    program.id.clone(),
                    kink_flow::digest::program_digest(program, &read),
                );
                initial.insert(program.id.clone(), test.initial_state);
            }
            Err(refusal) => refused.push((program.id.clone(), refusal)),
        }
    }
    let at = |stage: &str, reason: &str| format!("{stage}/{reason}");
    assert_eq!(
        refused
            .iter()
            .map(|(id, r)| (id.as_str(), at(&r.stage, &r.reason)))
            .collect::<Vec<_>>(),
        [
            ("cases/named.toml#typed", at("inputs", "typed-inputs")),
            ("cases/named.toml#dollar", at("inputs", "input-value")),
            ("cases/named.toml#missing", at("load", "load-error")),
            ("cases/named.toml#latin1", at("load", "load-error")),
            ("cases/named.toml#unparsed", at("inputs", "parse")),
            ("cases/named.toml#ill-sorted", at("inputs", "parse")),
            ("listed-inputs", at("inputs", "typed-inputs")),
        ],
        "{refused:#?}"
    );
    let detail = |id: &str| {
        refused
            .iter()
            .find(|(refused, _)| refused == id)
            .unwrap()
            .1
            .detail
            .clone()
    };
    assert!(
        detail("cases/named.toml#typed").contains("input `N` is no K text"),
        "{refused:#?}"
    );
    assert!(
        detail("cases/named.toml#dollar").contains("without `$` (`N`)"),
        "{refused:#?}"
    );
    assert!(
        detail("cases/named.toml#missing").contains("cases/progs/gone.calc"),
        "{refused:#?}"
    );
    assert!(
        detail("cases/named.toml#latin1").contains("is not UTF-8"),
        "{refused:#?}"
    );
    // One program to every store, however it is stated.
    let program = &digests["as-program"];
    for id in [
        "cases/inline.toml",
        "cases/file.toml",
        "cases/named.toml#included",
    ] {
        assert_eq!(&digests[id], program, "{id}");
        assert_eq!(initial[id], initial["as-program"], "{id}");
    }
    // The start sort is part of the statement, as it is of a `[[program]]`'s.
    assert_eq!(digests["cases/sorted.toml"], digests["as-sorted-program"]);
    assert_ne!(digests["cases/sorted.toml"], *program);

    // A record the `[[program]]` wrote answers the case: the same digest, read from the cache.
    flow(
        "\n[[program]]\nid = \"as-program\"\nfile = \"cases/progs/add.calc\"\nvariables = { N = \"3\" }\n",
    );
    let manifest = read(&dir).unwrap();
    let (first, _) =
        on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
    assert_eq!(first["programs"][0]["class"], "comparable", "{first:#}");
    flow("\n[[program]]\ncases = \"cases/inline.toml\"\n");
    let manifest = read(&dir).unwrap();
    let (second, _) =
        on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
    let row = &second["programs"][0];
    assert_eq!(row["id"], "cases/inline.toml", "{second:#}");
    assert_eq!(row["digest"], first["programs"][0]["digest"], "{second:#}");
    assert_eq!(row["cached"], true, "{second:#}");
}

/// PJ-36: `admit` takes a K case document: each candidate binds K texts, is admitted and run, and
/// its newly discharged obligations are computed; without declared ends or `[stop]` a comparable
/// candidate is `unknown`. A candidate that states it is rejected before it runs is `rejected`
/// at that stage where the grammar rejects it and `accepted` (an unmet statement, exit 1) where
/// it does not, and each prints its fragment, which states `start_sort` and the rejection, so the
/// saved fragment is the same case.
#[test]
fn admit_takes_a_k_case_document() {
    let dir = scratch("admit-k");
    write(&dir.join("vars.k"), VARS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{VARS_SPEC}\n[[program]]\nid = \"one\"\ntext = \"1\"\nvariables = {{ N = \"0\" }}\n"
        ),
    );
    write(&dir.join("cand/progs/add.calc"), "1 + 2");
    write(
        &dir.join("cand/found.toml"),
        "provenance = { found_by = \"a grammar fuzzer\" }\nstart_sort = \"Exp\"\n\
         [inputs]\nPGM = { \"$file\" = \"progs/add.calc\" }\nN = \"3\"\n",
    );
    write(
        &dir.join("cand/malformed.toml"),
        "[[case]]\nname = \"bad\"\nexpect = { rejected = \"parse\" }\ninputs = { PGM = \"1 +\", N = \"3\" }\n\
         [[case]]\nname = \"good\"\nexpect = { rejected = \"parse\" }\ninputs = { PGM = \"1\", N = \"3\" }\n",
    );
    let before = tree(&dir);
    let command = kink_flow::FlowCommand::parse(
        "admit",
        kink_flow::cli::CommandFiles::default(),
        &[
            dir.join("cand/found.toml").display().to_string(),
            dir.join("cand/malformed.toml").display().to_string(),
            "--reason".to_owned(),
            "the grammar's edge".to_owned(),
        ],
    )
    .unwrap();
    let manifest = read(&dir).unwrap();
    let (document, status) = on_stack(move || {
        kink_flow::cli::run_command(&manifest, &command, &kink_flow::FrontEnd::default())
    });
    assert_eq!(tree(&dir), before, "admit wrote under the flow's directory");
    // `good` states a rejection the grammar does not make: a finding.
    assert_eq!(status, kink_flow::cli::EXIT_NO, "{document:#}");
    let rows = document["candidates"].as_array().unwrap();
    let summary = rows
        .iter()
        .map(|row| {
            (
                row["id"].as_str().unwrap(),
                row["outcome"].as_str().unwrap(),
                row["stage"].as_str(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        summary,
        [
            ("cand/found.toml", "unknown", None),
            ("cand/malformed.toml#bad", "rejected", Some("parse")),
            ("cand/malformed.toml#good", "accepted", None),
        ],
        "{document:#}"
    );
    assert_eq!(rows[0]["class"], "comparable", "{document:#}");
    // Its end is off any stop and of no class (the definition declares no end, so no
    // `finished` one): not told from an end the run completed at (RTB-1).
    assert_eq!(rows[0]["reason"], "no-finished-end", "{document:#}");
    assert_eq!(rows[1]["reason"], "parse", "{document:#}");
    assert_eq!(
        rows[2]["expectation"]["verdict"], "does-not-hold",
        "{document:#}"
    );
    // The corpus's `1` applies no rule; the candidate's `1 + 2` applies `add`.
    let rules = rows[0]["newly_discharged"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["family"] == "rules")
        .count();
    assert!(rules > 0, "{document:#}");
    for row in rows {
        assert_eq!(
            row["provenance"]["reason"], "the grammar's edge",
            "{document:#}"
        );
    }
    let fragment = |index: usize| -> toml::Table {
        toml::from_str(rows[index]["fragment"].as_str().unwrap()).unwrap()
    };
    assert_eq!(
        fragment(0)["start_sort"].as_str(),
        Some("Exp"),
        "{document:#}"
    );
    assert_eq!(
        fragment(0)["inputs"]["PGM"]["$file"].as_str(),
        Some("progs/add.calc"),
        "{document:#}"
    );
    assert_eq!(
        fragment(1)["expect"]["rejected"].as_str(),
        Some("parse"),
        "{document:#}"
    );

    // Saved beside the candidate, each fragment is the case it was: the same statement, and the
    // same program digest.
    write(
        &dir.join("cand/saved-found.toml"),
        rows[0]["fragment"].as_str().unwrap(),
    );
    write(
        &dir.join("cand/saved-bad.toml"),
        rows[1]["fragment"].as_str().unwrap(),
    );
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{VARS_SPEC}\n[[program]]\ncases = \"cand/found.toml\"\n\n\
             [[program]]\ncases = \"cand/saved-*.toml\"\n"
        ),
    );
    let manifest = read(&dir).unwrap();
    let saved = manifest
        .programs
        .iter()
        .find(|p| p.id == "cand/saved-bad.toml")
        .unwrap();
    assert_eq!(saved.rejected, Some(kink_flow::RejectedStage::Parse));
    let (coverage, _) =
        on_stack(move || kink_flow::coverage::coverage(&manifest, &CoverageOptions::default()));
    let digest = |id: &str| {
        coverage["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()["digest"]
            .clone()
    };
    assert!(digest("cand/found.toml").is_string(), "{coverage:#}");
    assert_eq!(
        digest("cand/found.toml"),
        digest("cand/saved-found.toml"),
        "{coverage:#}"
    );
}

/// KCore feedback kc1, R8: `admit --mutations` takes `--only ID`, as `run` does: each candidate
/// is judged on the selected mutations alone (here `plus-literal`, the list's third, whose row is
/// the run document's first), the corpus's verdicts are those of the same selection, and
/// `families.mutations.only` names it. An id the list does not have is a usage error listing the
/// list's ids, and `--only` without `--mutations` is one too. `--progress` reports each phase
/// (the coverage, the corpus's kill search, each candidate's run) and each run's rows, through
/// the front end's progress; the document is the same without it.
#[test]
fn admit_narrows_its_mutation_list_with_only_and_reports_progress() {
    use serde_json::json;
    use std::sync::Mutex;
    let dir = scratch("admit-only");
    write(&dir.join("vars.k"), VARS_K);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{VARS_SPEC}\n[stop]\nafter = [\"VARS.add\"]\ncount = 1\n\n[[program]]\nid = \"one\"\n\
             text = \"1\"\nvariables = {{ N = \"0\" }}\n\n\
             [[program]]\nid = \"two\"\ntext = \"2 + 0\"\nvariables = {{ N = \"0\" }}\n"
        ),
    );
    write(
        &dir.join("cand/found.toml"),
        "[inputs]\nPGM = \"1 + 2\"\nN = \"3\"\n",
    );
    let mutations = dir.join("MUTATIONS.toml");
    write(
        &mutations,
        "[[mutation]]\nid = \"add-sub\"\nmisunderstanding = \"add subtracts\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  find = \"+Int\"\n  replace = \"-Int\"\n\n\
         [[mutation]]\nid = \"add-second\"\nmisunderstanding = \"add keeps its second operand\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  find = \"I1 +Int I2\"\n  replace = \"I2\"\n\n\
         [[mutation]]\nid = \"plus-literal\"\nmisunderstanding = \"`+` is spelt `plus`\"\n\n  [[mutation.edit]]\n  production = \"add\"\n  find = \"\\\"+\\\"\"\n  replace = \"\\\"plus\\\"\"\n",
    );
    let parse = |extra: &[&str]| {
        let mut args = vec![dir.join("cand/found.toml").display().to_string()];
        args.extend(extra.iter().map(|arg| (*arg).to_owned()));
        kink_flow::FlowCommand::parse("admit", kink_flow::cli::CommandFiles::default(), &args)
    };
    let list = mutations.display().to_string();
    let error = parse(&["--mutations", &list, "--only", "nope"]).unwrap_err();
    assert!(
        error.starts_with("--only nope: no mutation of ")
            && error.ends_with("(it has add-sub, add-second, plus-literal)"),
        "{error}"
    );
    let error = parse(&["--only", "add-sub"]).unwrap_err();
    assert!(error.starts_with("--only needs --mutations"), "{error}");
    let command = parse(&["--mutations", &list, "--only", "plus-literal", "--progress"]).unwrap();
    assert!(command.shows_progress());
    let lines = std::sync::Arc::new(Mutex::new(Vec::new()));
    let manifest = read(&dir).unwrap();
    let (document, status) = on_stack({
        let lines = std::sync::Arc::clone(&lines);
        move || {
            let progress = |line: &str| lines.lock().unwrap().push(line.to_owned());
            kink_flow::cli::run_command(
                &manifest,
                &command,
                &kink_flow::FrontEnd {
                    progress: Some(&progress),
                    ..kink_flow::FrontEnd::default()
                },
            )
        }
    });
    assert_eq!(status, kink_flow::cli::EXIT_YES, "{document:#}");
    let candidate = &document["candidates"][0];
    assert_eq!(
        candidate["kills"],
        json!([{"mutation": "plus-literal", "projection": "default",
                "direction": "mutant-rejects"}]),
        "{document:#}"
    );
    // The corpus's `2 + 0` kills `plus-literal` today.
    assert_eq!(candidate["newly_killed"], json!([]), "{document:#}");
    assert_eq!(
        document["families"]["mutations"]["only"],
        json!(["plus-literal"]),
        "{document:#}"
    );
    let lines = lines.lock().unwrap().clone();
    for expected in [
        "admit: the tier-1 coverage of the corpus's 2 cases and 1 candidate",
        "admit: the corpus's kill search of the list (no --lock), on 2 cases",
        "admit: candidate 1 of 1, `cand/found.toml`: its cells of the list's mutations",
    ] {
        assert!(
            lines.iter().any(|line| line == expected),
            "{expected}: {lines:#?}"
        );
    }
    assert!(
        lines.iter().any(|line| line.contains("plus-literal")),
        "each run reports its rows: {lines:#?}"
    );
    assert!(
        !lines.iter().any(|line| line.contains("add-sub")),
        "only the selected mutation runs: {lines:#?}"
    );
}

mod kink_tier {
    use super::*;

    /// Reply W5: `admit --mutations MUTATIONS` judges each admitted candidate on the list as `run`
    /// judges a case added to the corpus, its cell alone under every listed projection. Under
    /// `[stop] after VARS.add`, `1 + 2` is accepted (its run reaches the stop): it kills the rule
    /// mutants `add-sub` and `add-second`, and the grammar mutant `plus-literal` (`mutant-rejects`:
    /// the mutant does not parse it). Of those the corpus (`1`, `2 + 0`) kills `add-second` and
    /// `plus-literal` today, so `add-sub` alone is newly killed, with the corpus's status. The
    /// candidate `1 plus 2`, which states that the specification rejects it at parse, is judged by
    /// the grammar mutant's run alone: `plus-literal` parses it to `1 + 2`, whose run reaches the
    /// stop, so it kills it `mutant-accepts`; no rule mutant runs it. What the corpus kills is
    /// computed by its `run`, or read from `--lock`'s `[run]` section, with the same answer. Under
    /// projections, a projection whose domain does not hold the candidate gives it no cell. Nothing
    /// under the flow's directory changes, its lock and cache included; a lock that records no
    /// `[run]` section refuses the command.
    #[test]
    #[ignore = "kink"]
    fn admit_judges_each_candidate_on_a_mutation_list() {
        use serde_json::json;
        let dir = scratch("admit-kills");
        write(&dir.join("vars.k"), VARS_K);
        let flow = |projections: &str| {
            write(
                &dir.join("FLOW.toml"),
                &format!(
                    "{VARS_SPEC}\n[stop]\nafter = [\"VARS.add\"]\ncount = 1\n\n[[program]]\nid = \"one\"\ntext = \"1\"\nvariables = {{ N = \"0\" }}\n\n\
                 [[program]]\nid = \"two\"\ntext = \"2 + 0\"\nvariables = {{ N = \"0\" }}\n{projections}"
                ),
            );
        };
        flow("");
        write(
            &dir.join("cand/found.toml"),
            "[inputs]\nPGM = \"1 + 2\"\nN = \"3\"\n",
        );
        write(
            &dir.join("cand/bad.toml"),
            "expect = { rejected = \"parse\" }\n[inputs]\nPGM = \"1 plus 2\"\nN = \"3\"\n",
        );
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"add-sub\"\nmisunderstanding = \"add subtracts\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  find = \"+Int\"\n  replace = \"-Int\"\n\n\
         [[mutation]]\nid = \"add-second\"\nmisunderstanding = \"add keeps its second operand\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  find = \"I1 +Int I2\"\n  replace = \"I2\"\n\n\
         [[mutation]]\nid = \"plus-literal\"\nmisunderstanding = \"`+` is spelt `plus`\"\n\n  [[mutation.edit]]\n  production = \"add\"\n  find = \"\\\"+\\\"\"\n  replace = \"\\\"plus\\\"\"\n",
        );
        let admit = |extra: &[String]| {
            let mut args = vec![
                dir.join("cand/found.toml").display().to_string(),
                "--mutations".to_owned(),
                mutations.display().to_string(),
            ];
            args.extend_from_slice(extra);
            let command = kink_flow::FlowCommand::parse(
                "admit",
                kink_flow::cli::CommandFiles::default(),
                &args,
            )
            .unwrap();
            let manifest = read(&dir).unwrap();
            on_stack(move || {
                kink_flow::cli::run_command(&manifest, &command, &kink_flow::FrontEnd::default())
            })
        };
        let kills = |document: &Value, key: &str| document["candidates"][0][key].clone();
        let killed = |projection: &str| {
            json!([
                {"mutation": "add-sub", "projection": projection, "direction": null},
                {"mutation": "add-second", "projection": projection, "direction": null},
                {"mutation": "plus-literal", "projection": projection, "direction": "mutant-rejects"},
            ])
        };
        let newly = |projection: &str| {
            json!([{"mutation": "add-sub", "projection": projection, "direction": null,
                "corpus": "survived"}])
        };
        let accepted = |projection: &str| {
            json!([{"mutation": "plus-literal", "projection": projection,
                "direction": "mutant-accepts"}])
        };

        // What the corpus kills, computed by its `run`.
        let before = tree(&dir);
        let (document, status) = admit(&[dir.join("cand/bad.toml").display().to_string()]);
        assert_eq!(tree(&dir), before, "admit wrote under the flow's directory");
        // `1 + 2` is accepted at the stop and `1 plus 2` rejected at parse, as stated; no kill
        // decides the status.
        assert_eq!(status, kink_flow::cli::EXIT_YES, "{document:#}");
        assert_eq!(kills(&document, "kills"), killed("default"), "{document:#}");
        assert_eq!(
            kills(&document, "newly_killed"),
            newly("default"),
            "{document:#}"
        );
        assert_eq!(
            kills(&document, "kills_undecided"),
            json!([]),
            "{document:#}"
        );
        assert_eq!(
            document["families"]["mutations"],
            json!({"computed": true, "reason": null, "list": mutations.display().to_string(),
               "corpus": "run"}),
            "{document:#}"
        );
        // The stated rejection: killed by the grammar mutant's run alone, which the corpus's
        // `2 + 0` kills already (`mutant-rejects`).
        let bad = &document["candidates"][1];
        assert_eq!(
            (&bad["outcome"], &bad["stage"]),
            (&json!("rejected"), &json!("parse")),
            "{document:#}"
        );
        assert_eq!(bad["kills"], accepted("default"), "{document:#}");
        assert_eq!(bad["newly_killed"], json!([]), "{document:#}");
        assert_eq!(bad["kills_undecided"], json!([]), "{document:#}");

        // Read from the corpus record: the same answer.
        let lock = dir.join("kink.lock");
        let list = kink_flow::mutation::MutationList::read(&mutations).unwrap();
        let manifest = read(&dir).unwrap();
        let options = kink_flow::search::RunOptions {
            lock: Some(lock.clone()),
            ..kink_flow::search::RunOptions::default()
        };
        let (run, _) = on_stack(move || kink_flow::search::run(&manifest, &list, &options));
        assert_eq!(run["lock"]["status"], "created", "{:#}", run["lock"]);
        let before = tree(&dir);
        let (document, _) = admit(&["--lock".to_owned(), lock.display().to_string()]);
        assert_eq!(tree(&dir), before, "admit wrote under the flow's directory");
        assert_eq!(kills(&document, "kills"), killed("default"), "{document:#}");
        assert_eq!(
            kills(&document, "newly_killed"),
            newly("default"),
            "{document:#}"
        );
        assert_eq!(document["families"]["mutations"]["corpus"], "lock");

        // A record with no `[run]` section states nothing the corpus kills.
        let empty = dir.join("empty.lock");
        write(&empty, "schema = \"kink-flow-verdicts\"\n");
        let (document, status) = admit(&["--lock".to_owned(), empty.display().to_string()]);
        assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{document:#}");
        assert_eq!(document["refusal"]["stage"], "lock", "{document:#}");

        // Under projections: `one-only`'s domain does not hold the candidate, so it has no cell there.
        flow(
            "\n[[projection]]\nname = \"all\"\n\n\
         [[projection]]\nname = \"one-only\"\ndomain = [\"one\"]\n",
        );
        let (document, _) = admit(&[dir.join("cand/bad.toml").display().to_string()]);
        assert_eq!(kills(&document, "kills"), killed("all"), "{document:#}");
        assert_eq!(
            kills(&document, "newly_killed"),
            newly("all"),
            "{document:#}"
        );
        assert_eq!(
            kills(&document, "kills_undecided"),
            json!([]),
            "{document:#}"
        );
        assert_eq!(
            document["candidates"][1]["kills"],
            accepted("all"),
            "{document:#}"
        );
    }

    /// The calc fixture's programs, matched by a pattern in one directory and listed by id in
    /// another: `check`, `results` and `run` give the same documents (each program reported by its
    /// path id, in the ids' order), and a second command gives the same ids again.
    #[test]
    #[ignore = "kink"]
    fn a_pattern_corpus_is_reported_as_its_listed_programs() {
        let fixture = kink_patch::repo::kink_root().join("testdata/flow/calc");
        let make = |name: &str, programs: &str| {
            let dir = scratch(name);
            fs::copy(fixture.join("calc.k"), dir.join("calc.k")).unwrap();
            fs::copy(fixture.join("MUTATIONS.toml"), dir.join("MUTATIONS.toml")).unwrap();
            for program in ["add", "nested", "sub"] {
                fs::create_dir_all(dir.join("cases")).unwrap();
                fs::copy(
                    fixture.join(format!("programs/{program}.calc")),
                    dir.join(format!("cases/{program}.calc")),
                )
                .unwrap();
            }
            write(
                &dir.join("FLOW.toml"),
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\nsyntax_module = \
                 \"CALC-SYNTAX\"\n{programs}"
                ),
            );
            dir
        };
        let pattern = make("report-pattern", "[[program]]\nfiles = \"cases/*.calc\"\n");
        let listed = make(
            "report-listed",
            &["add", "nested", "sub"]
                .map(|p| {
                    format!("[[program]]\nid = \"cases/{p}.calc\"\nfile = \"cases/{p}.calc\"\n")
                })
                .concat(),
        );
        let expected = ["cases/add.calc", "cases/nested.calc", "cases/sub.calc"];
        let documents = |dir: &Path| {
            let manifest = dir.join("FLOW.toml");
            let (check, check_status) = check(&manifest);
            let results_options = CoverageOptions {
                verify: false,
                cache: None,
                ..CoverageOptions::default()
            };
            let (first, results_status) = coverage(&manifest, &results_options);
            let (again, _) = coverage(&manifest, &results_options);
            let (run, run_status) = run(
                &manifest,
                &dir.join("MUTATIONS.toml"),
                &RunOptions {
                    ..RunOptions::default()
                },
            );
            assert_eq!(program_ids(&check), expected, "{check:#}");
            assert_eq!(program_ids(&first), expected, "{first:#}");
            assert_eq!(program_ids(&again), expected, "{again:#}");
            assert_eq!(program_ids(&run), expected, "{run:#}");
            (
                (check, check_status),
                (first, results_status),
                (run, run_status),
            )
        };
        let (from_pattern, from_list) = (documents(&pattern), documents(&listed));
        let killers = mutation_killers(&from_pattern.2.0);
        assert!(
            killers.iter().any(|k| expected.contains(&k.as_str())),
            "some mutation is killed by a matched program: {killers:?}"
        );
        // Wall-clock times are the host's; every other field must agree.
        let strip = |document: &Value, dir: &Path| {
            let mut document = document.clone();
            without_times(&mut document);
            document
                .to_string()
                .replace(&dir.display().to_string(), "<dir>")
        };
        assert_eq!(
            strip(&from_pattern.0.0, &pattern),
            strip(&from_list.0.0, &listed)
        );
        assert_eq!(from_pattern.0.1, from_list.0.1);
        assert_eq!(
            strip(&from_pattern.1.0, &pattern),
            strip(&from_list.1.0, &listed)
        );
        assert_eq!(
            strip(&from_pattern.2.0, &pattern),
            strip(&from_list.2.0, &listed)
        );
    }

    /// RTB-1: `run` judges an `accepts` projection over a definition that declares no `finished`
    /// end (kink-flow's own front end declares no end at all) wherever each side's ends read no
    /// missing class. Under `[stop] after VARS.add`, `2 + 1` reaches the stop on both sides of a
    /// rule mutant, `1` ends on its own (an end of no class, whose acceptance is undecided without
    /// a `finished` end), and `1 plus 2` states that the specification rejects it at parse.
    ///
    /// - `spelling` (domain `bad`): the grammar mutant `plus-literal` parses `1 plus 2` to `1 + 2`,
    ///   whose run alone reaches the stop, so it is killed there `mutant-accepts`; the rule mutant
    ///   `add-sub` rejects `bad` at parse as the specification does (a rule edit reads no grammar),
    ///   an agreement, so its only program agrees: `survived`, not `error` (`no-comparable-program`).
    /// - `every` (no domain): `add-sub` agrees on `2 + 1` (both at the stop) and on `bad`, and `1`
    ///   is `unknown` with the code `no-finished-end`, which is then the row's reason.
    /// - An `end` projection over the stated rejection alone still has no program to compare.
    /// - `typed` (domain `typed-bad`, whose input the decoder refuses, as it states): the decoder
    ///   reads inputs before any parse and reads no grammar, so the grammar mutant rejects it at
    ///   `input` as the specification does, as the rule mutant does: both rows are `survived`.
    /// - Under the first-kill search, `five` (`5`, an end of no class off the stop) is not run for
    ///   `every`: its baseline's acceptance is undecided, so no mutant run decides it, and it is
    ///   `unknown` (`no-finished-end`) with no call of the search under the projections.
    #[test]
    #[ignore = "kink"]
    fn run_judges_acceptance_without_a_finished_end_where_the_ends_decide() {
        use serde_json::json;
        let dir = scratch("rtb1-accepts");
        write(&dir.join("vars.k"), VARS_K);
        write(
            &dir.join("FLOW.toml"),
            &format!(
                "{VARS_SPEC}\n[stop]\nafter = [\"VARS.add\"]\ncount = 1\n\n\
                 [[program]]\nid = \"one\"\ntext = \"1\"\nvariables = {{ N = \"0\" }}\n\n\
                 [[program]]\nid = \"two\"\ntext = \"2 + 1\"\nvariables = {{ N = \"0\" }}\n\n\
                 [[program]]\nid = \"bad\"\ntext = \"1 plus 2\"\nvariables = {{ N = \"0\" }}\n\
                 expect = {{ rejected = \"parse\" }}\n\n\
                 [[program]]\nid = \"typed-bad\"\ntext = \"1 + 2\"\nexpect = {{ rejected = \"input\" }}\n\
                 [program.inputs]\nn = \"one\"\n\n\
                 [[program]]\nid = \"five\"\ntext = \"5\"\nvariables = {{ N = \"0\" }}\n\n\
                 [[projection]]\nname = \"typed\"\nkind = \"accepts\"\ndomain = [\"typed-bad\"]\n\n\
                 [[projection]]\nname = \"spelling\"\nkind = \"accepts\"\ndomain = [\"bad\"]\n\n\
                 [[projection]]\nname = \"every\"\nkind = \"accepts\"\n\n\
                 [[projection]]\nname = \"ends\"\ndomain = [\"bad\"]\n"
            ),
        );
        let mutations = dir.join("MUTATIONS.toml");
        write(
            &mutations,
            "[[mutation]]\nid = \"add-sub\"\nmisunderstanding = \"add subtracts\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  find = \"+Int\"\n  replace = \"-Int\"\n\n\
             [[mutation]]\nid = \"plus-literal\"\nmisunderstanding = \"`+` is spelt `plus`\"\n\n  [[mutation.edit]]\n  production = \"add\"\n  find = \"\\\"+\\\"\"\n  replace = \"\\\"plus\\\"\"\n",
        );
        let list = kink_flow::mutation::MutationList::read(&mutations).unwrap();
        let manifest = read(&dir)
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder));
        let (document, _) = on_stack(move || {
            kink_flow::search::run(
                &manifest,
                &list,
                &kink_flow::search::RunOptions {
                    schedule: kink_campaign::ScheduleMode::Full,
                    ..kink_flow::search::RunOptions::default()
                },
            )
        });
        let row = |id: &str| {
            document["mutations"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["id"] == id)
                .unwrap_or_else(|| panic!("{document:#}"))
                .clone()
        };
        let projection = |row: &Value, name: &str| {
            row["projections"]
                .as_array()
                .unwrap()
                .iter()
                .find(|entry| entry["name"] == name)
                .unwrap_or_else(|| panic!("{row:#}"))
                .clone()
        };

        let rule = row("add-sub");
        assert_eq!(rule["status"], "killed", "{rule:#}");
        assert_eq!(
            projection(&rule, "spelling"),
            json!({"name": "spelling", "status": "survived", "killer": null, "reason": null}),
            "{rule:#}"
        );
        assert_eq!(
            projection(&rule, "every"),
            json!({"name": "every", "status": "unknown", "killer": null,
                   "reason": "no-finished-end"}),
            "{rule:#}"
        );
        assert_eq!(
            projection(&rule, "ends"),
            json!({"name": "ends", "status": "error", "killer": null,
                   "reason": "no-comparable-program"}),
            "{rule:#}"
        );
        let verdicts = rule["executed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["program"].clone(),
                    entry["projections"]["every"].clone(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            verdicts,
            [
                (json!("one"), json!("unknown")),
                (json!("two"), json!("agree")),
                (json!("five"), json!("unknown")),
            ],
            "{rule:#}"
        );
        assert_eq!(
            projection(&rule, "typed"),
            json!({"name": "typed", "status": "survived", "killer": null, "reason": null}),
            "{rule:#}"
        );

        let grammar = row("plus-literal");
        let spelling = projection(&grammar, "spelling");
        assert_eq!(
            (
                &spelling["status"],
                &spelling["killer"],
                &spelling["direction"]
            ),
            (&json!("killed"), &json!("bad"), &json!("mutant-accepts")),
            "{grammar:#}"
        );
        let typed = projection(&grammar, "typed");
        assert_eq!(
            (&typed["status"], &typed["reason"]),
            (&json!("survived"), &Value::Null),
            "{grammar:#}"
        );

        // The first-kill search: `add-sub` is killed at `two`, and `every` needs `one` and `five`
        // only where it runs them; their baselines' acceptance is undecided, so they are judged
        // `unknown` with no run, and no call is made for the projections.
        // A fresh directory, so that no stored record of the `--full` run above is at hand.
        let first = scratch("rtb1-accepts-first-kill");
        for file in ["vars.k", "FLOW.toml", "MUTATIONS.toml"] {
            fs::copy(dir.join(file), first.join(file)).unwrap();
        }
        let list = kink_flow::mutation::MutationList::read(&first.join("MUTATIONS.toml")).unwrap();
        let manifest = read(&first)
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder));
        let (document, _) = on_stack(move || {
            kink_flow::search::run(&manifest, &list, &kink_flow::search::RunOptions::default())
        });
        let rule = document["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == "add-sub")
            .unwrap_or_else(|| panic!("{document:#}"))
            .clone();
        assert_eq!(rule["killer"], "two", "{rule:#}");
        assert_eq!(
            projection(&rule, "every"),
            json!({"name": "every", "status": "unknown", "killer": null,
                   "reason": "no-finished-end"}),
            "{rule:#}"
        );
        let calls = rule["projection_search"]["calls"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        // Nothing is needed of `one` or `five`: no call, and nothing judged for the projections.
        assert!(calls.is_empty(), "{rule:#}");
        assert_eq!(
            rule["projection_search"]["executed"]
                .as_array()
                .map_or(0, Vec::len),
            0,
            "{rule:#}"
        );
        assert!(
            rule["executed"]
                .as_array()
                .unwrap()
                .iter()
                .all(|entry| entry["program"] != "five"),
            "{rule:#}"
        );

        // Stopping only after a second `add`, the grammar mutant's run alone of `1 plus 2` (one
        // `add`) ends on its own, an end of no class: its acceptance is undecided, so `spelling` is
        // `unknown` with the code `no-finished-end`, while the row keeps its grammar reason.
        let flow = std::fs::read_to_string(dir.join("FLOW.toml")).unwrap();
        write(
            &dir.join("FLOW.toml"),
            &flow.replace("count = 1", "count = 2"),
        );
        let list = kink_flow::mutation::MutationList::read(&mutations).unwrap();
        let manifest = read(&dir)
            .unwrap()
            .with_input_decoder(std::sync::Arc::new(TestDecoder));
        let (document, _) = on_stack(move || {
            kink_flow::search::run(&manifest, &list, &kink_flow::search::RunOptions::default())
        });
        let grammar = document["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == "plus-literal")
            .unwrap_or_else(|| panic!("{document:#}"))
            .clone();
        assert_eq!(
            projection(&grammar, "spelling"),
            json!({"name": "spelling", "status": "unknown", "killer": null,
                   "reason": "no-finished-end", "direction": null}),
            "{grammar:#}"
        );
        assert_eq!(grammar["status"], "unknown", "{grammar:#}");
        assert!(
            grammar["reason"]
                .as_str()
                .is_some_and(|reason| reason.starts_with("grammar-")),
            "{grammar:#}"
        );
        let bad = grammar["grammar"]
            .as_array()
            .unwrap()
            .iter()
            .find(|case| case["program"] == "bad")
            .unwrap_or_else(|| panic!("{grammar:#}"))
            .clone();
        assert_eq!(
            (&bad["verdict"], &bad["reason"]),
            (
                &json!("unknown"),
                &json!("grammar-mutant-acceptance-not-decided")
            ),
            "{grammar:#}"
        );
    }
}
