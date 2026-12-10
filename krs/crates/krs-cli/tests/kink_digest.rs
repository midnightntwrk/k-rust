//! rtb2 RTB2-1, the consumer's acceptance case: a KRS machine whose one rule sets a `Bytes` cell
//! to the raw SHA-256 of `b"abc"`, through the typed catalog hook `krypto::sha256_raw`
//! (`KRYPTO.sha256raw`), is compared by kink.
//!
//! k-rust's crypto contract determines every value of the hook (SHA-256 of FIPS 180-4, the 32
//! digest bytes in order), so kink's census no longer reads it (kink-native
//! `exclusion::K_RUST_CRYPTO_CONTRACT_HOOKS`); before, the definition was excluded whole
//! (`implementation-chosen-hook`), and `coverage` counted the program `1 programs, 0 comparable`.
//! The frontend's constant fold evaluates no `KRYPTO` hook, so the run computes the digest, and it
//! lists no value on `implementationChosenValues`.
//!
//! The corpus observes the cell after the rule (`cells = ["digest"]`) and compares it at the end
//! (the projection `digest`). Its case states the end it expects: the cell `digest` holds the
//! standard digest of `abc`, written here from FIPS 180-4's value. The mutation `abc -> abd` of
//! the hashed literal is killed under that projection.

#![cfg(feature = "kink")]

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

/// The machine, with `INPUT` the term its one rule hashes.
const LIBRARY: &str = r##"
use k::builtin::{Bytes, KSequence};
use k::{KItem, KResult, Term};

k::sorts! {
    Cmd: KItem;
}

#[k::constructors(sort = Cmd, result = KResult)]
pub enum CmdSyntax {
    #[k::syntax("sample")]
    Sample(),
}

/// The raw SHA-256 digest of `value`, by the backend's hook.
#[k::function(total, sort = Bytes, syntax = "#sha({value})", hook = krypto::sha256_raw)]
pub struct Sha {
    pub value: Term<Bytes>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub digest: Bytes,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Cmd) -> Self {
        Self {
            k: k::k![pgm],
            digest: k::bytes!(b""),
        }
    }
}

k::rules! {
    for Machine;
    use CmdSyntax::*;

    sample: { k: [Sample(), ..], digest: _ } => {
        k: [..],
        digest: crate::Sha { value: INPUT },
    };
}
"##;

/// The flow: its cases, the cell `digest` observed after the rule and compared at the end.
const FLOW: &str = "[budget]\ntime_ms = 600000\n\n\
     [[program]]\ncases = \"cases/*.toml\"\n\n\
     [[observe.point]]\nname = \"digest\"\nafter = [\"crate::sample\"]\n\
     cells = [\"digest\"]\nstutter = \"count\"\n\n\
     [[projection]]\nname = \"digest\"\ncompare = [\"digest\"]\n";

/// SHA-256 of `abc` (FIPS 180-4, its first example).
const ABC_SHA256: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

struct Package {
    name: &'static str,
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    /// The package `name` whose rule hashes `input`, with its corpus: the case `sample`, which
    /// expects the end `digest = SHA-256(abc)`.
    fn new(name: &'static str, input: &str) -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let package = Self {
            name,
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        package.write("src/lib.rs", &LIBRARY.replace("INPUT", input));
        package.write(
            "Cargo.toml",
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"DIGEST\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
                serde_json::to_string(krs.to_str().unwrap()).unwrap(),
            ),
        );
        package.write(
            "kink/FLOW.toml",
            &format!("[spec]\nkrs = {{ package = \"{name}\", definition = \"main\" }}\n\n{FLOW}"),
        );
        package.write(
            "kink/cases/sample.toml",
            &format!(
                "inputs.pgm = \"Sample\"\n\n[expect]\nhalt = \"stuck\"\n\
                 compare = [\"digest\"]\ncells = {{ digest = {{ \"$hex\" = \"{ABC_SHA256}\" }} }}\n"
            ),
        );
        package
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn read(&self, relative: &str) -> String {
        fs::read_to_string(self.directory.path().join(relative)).unwrap()
    }

    /// `krs kink VERB` with this package selected, from its directory: its document.
    fn kink(&self, verb: &str) -> Value {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        let output = process
            .current_dir(self.directory.path())
            .args(["kink", verb])
            .args(["--package", self.name, "--definition", "main"])
            .output()
            .unwrap();
        json_of(&output)
    }

    /// `coverage` counts the one program comparable, with one normal end that meets the case's
    /// expectation; the emitted definition applies the hook and holds no digest, so the run
    /// computed it. Returns the emitted definition.
    fn assert_compared(&self) -> String {
        let coverage = self.kink("coverage");
        let programs = coverage["programs"]
            .as_array()
            .unwrap_or_else(|| panic!("{coverage:#}"));
        assert_eq!(programs.len(), 1, "{coverage:#}");
        let program = &programs[0];
        assert_eq!(program["class"], "comparable", "{program:#}");
        // The end lists the readings its path took: the start's (kk:t439), and kk:t397's and
        // kk:t400's.
        assert_eq!(
            program["ends"],
            serde_json::json!([{"class": "normal", "head": null, "readings": [
                "kk:t397-functional-attribute-alone#functional-axiom",
                "kk:t400-ctor-functional#one-value",
                "kk:t439-kompiled-start#initializer-value",
            ]}]),
            "{program:#}"
        );
        assert_eq!(program["expectation"]["verdict"], "holds", "{program:#}");
        let definition = self.read("kink/definition.k");
        assert!(
            definition.contains("hook(KRYPTO.sha256raw)"),
            "{definition}"
        );
        assert!(
            !definition.contains(&bytes_literal(ABC_SHA256)),
            "the fold wrote no digest:\n{definition}"
        );
        definition
    }

    /// `run` with the one mutation `id` of the rule `sample`, which replaces `find` by
    /// `replace`: its row and the row's verdict under the projection `digest`.
    fn mutate(&self, id: &str, find: &str, replace: &str) -> (Value, Value) {
        self.write(
            "kink/mutations/sample.toml",
            &format!(
                "[[mutation]]\nid = {id:?}\nmisunderstanding = {id:?}\n\n  [[mutation.edit]]\n  \
                 rule = \"sample\"\n  find = {}\n  replace = {}\n",
                toml_string(find),
                toml_string(replace)
            ),
        );
        let run = self.kink("run");
        let rows = run["mutations"]
            .as_array()
            .unwrap_or_else(|| panic!("{run:#}"));
        assert_eq!(rows.len(), 1, "{run:#}");
        let row = rows[0].clone();
        let projection = row["projections"]
            .as_array()
            .unwrap_or_else(|| panic!("{row:#}"))
            .iter()
            .find(|projection| projection["name"] == "digest")
            .unwrap_or_else(|| panic!("{row:#}"))
            .clone();
        (row, projection)
    }
}

fn json_of(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

/// The K `Bytes` literal of the bytes `hex` spells: each byte a printable ASCII character but `"`
/// and `\`, one of the escapes `\t \n \f \r \" \\`, or `\xhh` (`domains.md`, `BYTES-SYNTAX`).
fn bytes_literal(hex: &str) -> String {
    let mut literal = String::from("b\"");
    for at in (0..hex.len()).step_by(2) {
        let byte = u8::from_str_radix(&hex[at..at + 2], 16).unwrap();
        match byte {
            b'\t' => literal.push_str("\\t"),
            b'\n' => literal.push_str("\\n"),
            0x0c => literal.push_str("\\f"),
            b'\r' => literal.push_str("\\r"),
            b'"' => literal.push_str("\\\""),
            b'\\' => literal.push_str("\\\\"),
            0x20..=0x7e => literal.push(char::from(byte)),
            _ => write!(literal, "\\x{byte:02x}").unwrap(),
        }
    }
    literal.push('"');
    literal
}

/// `text` as a TOML basic string.
fn toml_string(text: &str) -> String {
    let mut quoted = String::from("\"");
    for character in text.chars() {
        match character {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            _ => quoted.push(character),
        }
    }
    quoted.push('"');
    quoted
}

/// The consumer's machine: `sample` sets `digest` to `Sha(k::bytes!(b"abc"))`. `coverage` counts
/// it comparable and its end meets the expected digest, and the mutation `abc -> abd` of the
/// literal, the input whose digest differs, is killed under the projection `digest`. The mutant's
/// new `Bytes` token is read as the literal `k::bytes!(b"abd")` (rtb2 RTB2-2; before, KRS's lift
/// refused every new `Bytes` token and the row was `invalid-mutation`).
#[test]
fn a_raw_sha256_cell_is_compared_and_its_mutated_input_is_killed() {
    let package = Package::new("krs-cli-kink-digest", "k::bytes!(b\"abc\")");
    let definition = package.assert_compared();
    assert!(definition.contains("# sha ( b\"abc\" )"), "{definition}");
    let (row, digest) = package.mutate("abd", "b\"abc\"", "b\"abd\"");
    assert_eq!(digest["status"], "killed", "{row:#}");
    assert_eq!(row["status"], "killed", "{row:#}");
}

/// `krs kink` reuses `DefinitionCache` (`krs-definition.bin`) across verbs on unchanged Rust
/// sources, reuses it on warm `krs kink run` once `JudgeCache` is populated, persists the compiled
/// baseline under `.kink-flow/memo/baseline/`, and invalidates `DefinitionCache` when a `.rs` file
/// changes.
#[test]
fn krs_kink_reuses_definition_cache_and_invalidates_on_source_edit() {
    let package = Package::new("krs-cli-kink-def-cache", "k::bytes!(b\"abc\")");
    let run_counted = |verb: &str, tag: &str| -> (Value, Value) {
        let counters = package.directory.path().join(format!("counters-{tag}.json"));
        let mut process = krs_command!();
        fixture_build_env(&mut process, package.target.path());
        let output = process
            .current_dir(package.directory.path())
            .args(["kink", verb])
            .args(["--package", package.name, "--definition", "main"])
            .arg("--counters")
            .arg(&counters)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "krs kink {verb} ({tag}) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        let doc = if verb == "emit" {
            Value::Null
        } else {
            json_of(&output)
        };
        let counts: Value = serde_json::from_slice(&fs::read(&counters).unwrap()).unwrap();
        (doc, counts)
    };

    // 1. Cold `krs kink emit` populates `DefinitionCache`.
    let (_, c1) = run_counted("emit", "emit-cold");
    assert_eq!(c1["counters"]["definition.reused"], 0, "{c1:#}");

    // 2. Subsequent `krs kink check` reuses `DefinitionCache` without re-collecting/re-lowering.
    let (_, c2) = run_counted("check", "check-warm");
    assert_eq!(c2["counters"]["definition.reused"], 1, "{c2:#}");

    // 3. Add a mutation and run cold `krs kink run`: misses `JudgeCache` (so lazy retained
    //    lowering runs once) and writes both `JudgeCache` and `.kink-flow/memo/baseline/<spec>.bin`.
    package.write(
        "kink/mutations/sample.toml",
        "[[mutation]]\nid = \"abd\"\nmisunderstanding = \"abd\"\n\n  [[mutation.edit]]\n  \
         rule = \"sample\"\n  find = \"b\\\"abc\\\"\"\n  replace = \"b\\\"abd\\\"\"\n",
    );
    let (run1, c3) = run_counted("run", "run-cold");
    assert_eq!(run1["mutations"][0]["status"], "killed", "{run1:#}");
    assert_eq!(c3["counters"]["definition.reused"], 0, "{c3:#}");
    let baseline_dir = package
        .directory
        .path()
        .join("kink/.kink-flow/memo/baseline");
    let baseline_files = fs::read_dir(&baseline_dir)
        .unwrap_or_else(|e| panic!("missing {}: {e}", baseline_dir.display()))
        .count();
    assert_eq!(baseline_files, 1, "expected 1 persisted baseline memo");

    // 4. Warm `krs kink run` hits `DefinitionCache`, `JudgeCache`, and the baseline memo.
    let (run2, c4) = run_counted("run", "run-warm");
    assert_eq!(run2["mutations"][0]["status"], "killed", "{run2:#}");
    assert_eq!(c4["counters"]["definition.reused"], 1, "{c4:#}");

    // 5. Editing `src/lib.rs` invalidates `DefinitionCache`.
    let mut source = package.read("src/lib.rs");
    source.push_str("\n// touch rust source to invalidate definition cache\n");
    package.write("src/lib.rs", &source);
    let (_, c5) = run_counted("check", "check-after-edit");
    assert_eq!(c5["counters"]["definition.reused"], 0, "{c5:#}");

    // 6. A second `krs kink check` hits `DefinitionCache` again.
    let (_, c6) = run_counted("check", "check-warm-again");
    assert_eq!(c6["counters"]["definition.reused"], 1, "{c6:#}");
}
