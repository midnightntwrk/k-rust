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
//! standard digest of `abc`, written here from FIPS 180-4's value.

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
use k::builtin::{Bytes, KSequence, bytes};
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
        assert_eq!(
            program["ends"],
            serde_json::json!([{"class": "normal", "head": null}]),
            "{program:#}"
        );
        assert_eq!(program["expectation"]["verdict"], "met", "{program:#}");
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
/// it comparable and its end meets the expected digest.
///
/// The mutation `abc -> abd` of the literal is not judged: KRS's check of whether a Rust source
/// writes a mutation's K (krs-k-rust `lift.rs`) refuses a new `Bytes` token, whose spelling is not
/// in the K text alone, so the row is `invalid-mutation` before any run. That is a KRS gap, not
/// kink's census: `the_mutated_input_of_the_digest_is_killed_by_its_projection` writes the same
/// input with an `Int` token and kills the same change of the hashed bytes.
#[test]
fn a_raw_sha256_of_a_bytes_literal_is_compared_and_meets_the_standard_digest() {
    let package = Package::new("krs-cli-kink-digest-literal", "k::bytes!(b\"abc\")");
    let definition = package.assert_compared();
    assert!(definition.contains("# sha ( b\"abc\" )"), "{definition}");
    let (row, digest) = package.mutate("abd", "b\"abc\"", "b\"abd\"");
    assert_eq!(digest["status"], "invalid-mutation", "{row:#}");
    assert!(
        row["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("a new Bytes token")),
        "{row:#}"
    );
}

/// The same machine with the input written `bytes::from_int(3, 6382179, bytes::big_endian())`,
/// the bytes `61 62 63` (`abc`): comparable, with the standard digest at its end, and the
/// mutation `6382179 -> 6382180`, the bytes `61 62 64` (`abd`), is killed under the projection
/// `digest`.
#[test]
fn the_mutated_input_of_the_digest_is_killed_by_its_projection() {
    assert_eq!(0x61_62_63, 6_382_179);
    let package = Package::new(
        "krs-cli-kink-digest-int",
        "bytes::from_int(3, 6382179, bytes::big_endian())",
    );
    let definition = package.assert_compared();
    let rule = definition
        .lines()
        .find(|line| line.contains("6382179"))
        .unwrap_or_else(|| panic!("no rule hashes 6382179:\n{definition}"));
    assert!(rule.contains("# sha ("), "{rule}");
    let (row, digest) = package.mutate("abd", "6382179", "6382180");
    assert_eq!(digest["status"], "killed", "{row:#}");
    assert_eq!(row["status"], "killed", "{row:#}");
}
