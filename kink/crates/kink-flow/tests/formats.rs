//! fz26 FZ-REPLAY-WHOLE (final review S2): the `kink-flow fuzz` document's version is tied to its
//! format, as k-rust-fuzz's `tests/formats.rs` ties the report's and the witness's versions to
//! theirs.
//!
//! The document is built as JSON values in `src/fuzz.rs`, not from types, so its shape is read
//! from that source's JSON literals: every object key a `json!` literal writes (`"stopped":`),
//! every key the code sets or reads by index (`document["stopped"]`), and every string the code
//! writes as a whole value (`json!("client-refused")`, `"outcome": "admitted"`), comments left out. A key, a `stopped`
//! value, a warning kind or a refusal reason added, renamed or removed moves it; a message's
//! wording does not. The document embeds a k-rust-fuzz report and k-rust-fuzz's hole
//! declarations, so the pin also names the report version and the witness version (which names
//! `HoleDecl`'s shape) it embeds. A shape or report version that changes without a bump of
//! [`FUZZ_VERSION`] fails here until the version is bumped and the digest re-pinned (a literal
//! that changes without changing the document, such as a key read and never written, is
//! re-pinned under the same version, with the reason beside the pin).
//!
//! Not read: keys and values another module of kink-flow builds (the admission's and kink's
//! confirmation documents, whose own schemas carry them). `KINK_FLOW_FORMATS_PRINT=1` prints
//! the digest and the literals.

use std::collections::BTreeSet;

use k_rust_fuzz::report::{REPORT_VERSION, digest_hex};
use kink_flow::fuzz::FUZZ_VERSION;

/// The document's shape at [`FUZZ_VERSION`] 4 (fz26 FZ-REPLAY-WHOLE: it embeds report version
/// 10), with the report version and the witness version whose types it embeds: the report as
/// `attempts[].fuzz`, and `template.holes`, k-rust-fuzz's `HoleDecl`, whose shape the witness
/// version names (k-rust-fuzz `tests/formats.rs`; fix round S-D). Re-pinned within version 4 by
/// FZ-ENGINE-R4, in the same wave: the `stopped` value `domain-exhausted` and the warning
/// `witness-not-terminating`. Version 5 adds the warning `reaching-not-computed` and lets
/// `template.last_run.mutation.reaching` be null; the digest is unchanged, since the reader takes
/// neither a warning kind passed to `warning(..)` nor a value computed by an expression. Version 6
/// renames the coverage names (`--matched`, `--fired`, `witnesses`); of the literals the reader
/// takes, the key `reaching` became `witnesses` and the key `mode` of a rule job's `job.rule`
/// (k-rust-fuzz's goal name, which `job.kind` says again) is gone, so the digest moved by those
/// two alone (the job kinds, the confirmation statuses, `not-comparable` among them, the refusal
/// stage and the warning kinds are values the reader does not take). Version 7 adds the refusal
/// of a corpus with `[stop]`; the digest is unchanged, since its stage and reason are arguments of
/// `Refusal::new`, which the reader does not take, its `action` is a message, not a token, and its
/// `stopped` value `refused` and its key `action` were already in the document. Version 8 adds
/// `template.last_run.mutation.witnesses_global` and the warning `global-witnesses`; the digest
/// moved by the key `witnesses_global` alone, since a warning kind passed to `warning(..)` is not
/// a value the reader takes. Version 9 refuses a kill job of a mutation kink decides from its edit
/// (stage `mutation`, with `job.weakening`), drops the warning `unkillable`, and adds the
/// `stopped` value `stack-stops` and the warnings `stack-stop` and `not-ceil-free`; the digest
/// moved by the key `weakening` and the value `stack-stops`, since the refusal's reason is an
/// argument of `Refusal::new` and a warning kind one of `warning(..)`. Version 10 adds the
/// `stopped` value `open-stops` and the warnings `open-application` and
/// `last-run-without-mutation`; the digest moved by the value `open-stops`. Version 11 adds the
/// kill job of a condition flip a front end derives, `job.flip`, and the refusal of a refused
/// flip; the digest moved by the key `flip` and the value `kill`, the job kind the refusal of a
/// flip writes as a literal (every other kill job's kind is computed by `FuzzJob::kind`); the
/// refusal's stage and reason are arguments of `Refusal::new` and its `job.status` a constant,
/// neither of which the reader takes. Version 12 adds `z3` under the Z3 profile, the Z3 build the
/// confirmations were decided on; the digest is unchanged, since the member is written by
/// `kink_flow::with_z3_build` in `src/lib.rs`, which the reader does not read. Version 13 adds the
/// coverage-gap jobs `--refuted` and `--cover`; the digest moved by the key `item` alone, since
/// their job kinds are computed by `FuzzJob::kind`, their refusal's stage and reasons are
/// arguments of `Refusal::new`, and their confirmation statuses are values of a `match` the
/// reader does not take. Version 14 adds a kill job's `job.expect` and the warning
/// `expected-to-survive`; the digest moved by the key `expect` alone, since a warning kind passed
/// to `warning(..)` is not a value the reader takes and `job.expect`'s value is computed.
/// Version 15 runs a corpus with `[stop]` or `[observe]` and embeds report
/// version 11, whose identity records the stop; the digest moved by the keys `stop`, `observe`,
/// `ignored` and `stop_count` and the values `not-admitted` and `stop-unresolved`, the status and
/// reason of a kill job whose mutant the stop does not resolve, and by the keys `count` and
/// `counts`, which the last run document's `stop` is read by; the narrowed refusals' stages and
/// reasons are arguments of `Refusal::new`, and the warning `stop-hides-edit` one of `warning(..)`.
/// Version 16 (KINK-FINDING-NAMES) names every finding by its kind, sentences and digest, where it
/// named it by generated-K positions, in `findings`, `assumed`, `spec.unnamed_findings` and the
/// premises, refuses a genuine finding's name, and embeds report version 12; the digest is
/// version 15's, since the keys are unchanged and the names are computed. Version 17 embeds
/// report version 13 (CF-33, the solver budget); the document's own keys are unchanged.
/// Version 18 adds the refusal reason `chain-pattern` of a pattern job whose pattern is a chain;
/// the digest is version 17's, since a refusal's reason is an argument of `Refusal::new`.
/// Version 19 names the projections of a flow that declares `[[projection]]`; the digest moved by
/// the key `projections` alone, whose value is computed (`FlowManifest::projections_value`).
/// Version 20 (R23) refuses a pattern job whose pattern writes a variable spelled as a token
/// where it stands, with the reason `invalid-pattern` it had; the digest is version 19's, since
/// the refusal's detail is a message. It also embeds report version 14 (the unjudged reason
/// `halt-open-point`); the document's own keys are unchanged.
/// Version 21 (KN-1) admits a specification that declares a token conversion at an unhooked
/// token sort, and a case whose `[expect] ends` states cells as a table; the document's own keys
/// are unchanged.
const DOCUMENT_SHAPE: (u32, u32, u32, &str) = (
    21,
    14,
    2,
    "a35495835093bb8501e27d5c3da6bb5974e749ffb01df625b2117e6290ca5df7",
);

/// `source` without `//` comments, string literals kept whole.
fn without_comments(source: &str) -> String {
    let mut out = String::new();
    for line in source.lines() {
        let mut in_string = false;
        let mut escaped = false;
        let mut previous = None;
        let mut cut = line.len();
        for (index, character) in line.char_indices() {
            if in_string {
                if escaped {
                    escaped = false;
                } else if character == '\\' {
                    escaped = true;
                } else if character == '"' {
                    in_string = false;
                }
            } else if character == '"' && previous != Some('\'') {
                in_string = true;
            } else if character == '/' && previous == Some('/') {
                cut = index - 1;
                break;
            }
            previous = Some(character);
        }
        out.push_str(&line[..cut]);
        out.push('\n');
    }
    out
}

/// Whether `text` reads as a key or a value of the document: lowercase ASCII words joined by
/// `-` or `_`, as every key and enumerated value of it is.
fn is_token(text: &str) -> bool {
    !text.is_empty()
        && text.starts_with(|c: char| c.is_ascii_lowercase())
        && text
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
}

/// The document's literals in `source`: `key:` for an object key or an index, `=value` for a
/// whole string value.
fn literals(source: &str) -> BTreeSet<String> {
    let source = without_comments(source);
    let mut found = BTreeSet::new();
    let bytes = source.as_bytes();
    let mut index = 0;
    while let Some(start) = source[index..].find('"').map(|at| index + at) {
        // A quote character (`'"'`) opens no string.
        if start > 0 && bytes[start - 1] == b'\'' && bytes.get(start + 1) == Some(&b'\'') {
            index = start + 1;
            continue;
        }
        let Some(length) = source[start + 1..].find('"') else {
            break;
        };
        let end = start + 1 + length;
        let text = &source[start + 1..end];
        let before = source[..start].trim_end();
        let after = source[end + 1..].trim_start();
        if is_token(text) {
            if (after.starts_with(':') && !after.starts_with("::"))
                || (before.ends_with('[') && after.starts_with(']'))
            {
                found.insert(format!("{text}:"));
            } else if (before.ends_with("json!(") && after.starts_with(')'))
                || (before.ends_with(':') && !before.ends_with("::"))
            {
                found.insert(format!("={text}"));
            }
        }
        // Past the literal, its escapes included.
        let mut cursor = start + 1;
        while cursor < bytes.len() && bytes[cursor] != b'"' {
            if bytes[cursor] == b'\\' {
                cursor += 1;
            }
            cursor += 1;
        }
        index = cursor + 1;
    }
    found
}

/// The krust-fuzz witness version, read from the executable's source (the executable is no
/// library): it names the shape of k-rust-fuzz's `HoleDecl`, which the document embeds.
fn witness_version() -> u32 {
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../crates/k-rust-fuzz/src/bin/krust-fuzz/replay.rs"
    ))
    .expect("krust-fuzz's replay.rs reads");
    source
        .lines()
        .find_map(|line| line.strip_prefix("pub const WITNESS_VERSION: u32 = "))
        .and_then(|rest| rest.trim_end_matches(';').parse().ok())
        .expect("replay.rs declares WITNESS_VERSION")
}

#[test]
fn the_fuzz_document_version_names_its_shape() {
    let source = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/src/fuzz.rs"))
        .expect("src/fuzz.rs reads");
    let found = literals(&source);
    for literal in [
        "stopped:",
        "attempts:",
        "=client-refused",
        "=budget",
        "action:",
    ] {
        assert!(found.contains(literal), "{literal}: {found:?}");
    }
    let digest = digest_hex(
        found
            .iter()
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
            .as_bytes(),
    );
    if std::env::var_os("KINK_FLOW_FORMATS_PRINT").is_some() {
        println!("document shape at version {FUZZ_VERSION}: {digest}\n  {found:?}");
    }
    let (version, report, witness, pinned) = DOCUMENT_SHAPE;
    assert_eq!(
        version, FUZZ_VERSION,
        "FUZZ_VERSION moved to {FUZZ_VERSION}: re-pin the document's shape for the new version"
    );
    assert_eq!(
        report, REPORT_VERSION,
        "the embedded k-rust-fuzz report moved to version {REPORT_VERSION}, which changes the \
         document: bump FUZZ_VERSION and re-pin"
    );
    assert_eq!(
        witness,
        witness_version(),
        "the krust-fuzz witness version moved to {}, so the shape of the hole declarations the \
         document embeds (`template.holes`) may have changed: bump FUZZ_VERSION and re-pin",
        witness_version()
    );
    assert_eq!(
        digest, pinned,
        "the document's shape changed without a FUZZ_VERSION bump: bump it and re-pin \
         ({FUZZ_VERSION}, {REPORT_VERSION}, \"{digest}\"), or, when the document is unchanged, \
         re-pin under the same version and say why"
    );
}

/// The reader takes keys, indexed keys and whole string values, and leaves messages and comments.
#[test]
fn the_shape_reader_takes_keys_and_values() {
    let found = literals(
        "let d = json!({\"stopped\": null, \"kind\": \"kill\", \"action\": format!(\"no witness: {x}\")});\n\
         d[\"job\"][\"kind\"] = json!(\"matched\"); // \"commented\": 1\n\
         let path = \"a::b\"; let s = json!(\"Not a token\");\n",
    );
    let expected: BTreeSet<String> = ["stopped:", "kind:", "=kill", "action:", "job:", "=matched"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(found, expected);
}
