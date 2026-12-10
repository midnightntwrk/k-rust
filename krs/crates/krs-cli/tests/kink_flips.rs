//! Condition flips of a KRS package (`krs_cli::kink::condition_flips`): every flip obligation of
//! its guard families, spelled as a K patch of `kink/definition.k` and judged by the front end's
//! checks through the corpus's judge cache.
//!
//! The fixture (`fixtures/guard-mutations`) is a small machine whose `boundary` step is four
//! transitions kept apart by complementary conditions, with an `if`/`else` chain, a 4-bit
//! `k::bits!` decode, two transitions kept apart by a `k::matches!` test, two transitions that
//! share a `k::matches!` test and are kept apart by `ime` beside it, and a transition whose
//! condition reads a looked-up value; a variant adds a guarded function only a claim applies. The
//! introduction's story package has no guarded sentence.

#![cfg(feature = "kink")]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use krs_cli::kink::{
    DerivedFlip, DerivedFlips, FlipStatus, KinkRequest, KinkVerb, condition_flips_reading,
};
use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const LIBRARY: &str = include_str!("fixtures/guard-mutations/src/lib.rs");
const STORY: &str = include_str!("../../../../docs-site/story/plus/src/lib.rs");
const STORY_FLOW: &str = include_str!("../../../../docs-site/story/plus/kink/FLOW.toml");
const FLOW: &str = "[spec]\nkrs = { definition = \"main\" }\n";
/// Added to the fixture: a function only a claim applies, an `if`/`else` on an `Int`, so its two
/// equations are a guard family of claim helpers.
const CLAIMED: &str = r#"
/// The vector a claim expects of a raised request.
#[k::function(total, internal)]
pub fn ExpectedVector(p: Term<Int>) -> Term<Int> {
    if p >= 1 { 64 } else { 0 }
}

#[k::claim(all_paths, label = "raise-expected")]
pub fn raise_expected(
    p: Term<Int>,
    k::cells! { k: k::configuration::KCell(CmdSyntax::Raise(p), tail @ ..), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(CmdSyntax::Raise(ExpectedVector(p)), ..tail), ..state }
}
"#;

/// A package holding `library` and a corpus manifest `flow`, in a fresh directory.
struct Package {
    name: &'static str,
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    fn new(name: &'static str, namespace: &str, library: &str, flow: &str) -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let directory = temp_dir();
        let root = directory.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("kink")).unwrap();
        fs::write(root.join("src/lib.rs"), library).unwrap();
        fs::write(
            root.join("kink/FLOW.toml"),
            krs_test_support::flow_of_package(flow, name),
        )
        .unwrap();
        fs::write(
            root.join("Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"{namespace}\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
                serde_json::to_string(krs.to_str().unwrap()).unwrap(),
            ),
        )
        .unwrap();
        Self {
            name,
            directory,
            target: shared_fixture_target(),
        }
    }

    fn path(&self) -> &Path {
        self.directory.path()
    }

    /// The package's condition flips, judged in this process.
    fn flips(&self) -> DerivedFlips {
        self.flips_reading(None)
    }

    /// The package's condition flips, judged in this process reading the authored sources from
    /// `authored` when given, in place of the package's directory.
    fn flips_reading(&self, authored: Option<&Path>) -> DerivedFlips {
        let request = KinkRequest {
            manifest_path: self.path().join("Cargo.toml"),
            root: krs_cli::FacetSelector {
                package: krs_cli::PackageSelector::Name(self.name.into()),
                definition: "main".into(),
            },
            dependencies: Vec::new(),
            cfg: Vec::new(),
            registration: krs_cli::RegistrationMode::Inventory,
            profile: None,
            message_format: krs_cli::MessageFormat::Human,
            corpus: None,
            locked: false,
            no_reuse: false,
            verb: KinkVerb::Emit { check: false },
        };
        let mut measurement = krs_ir::measure::Measurement::default();
        condition_flips_reading(
            &request,
            Some(self.target.path()),
            &mut measurement,
            authored,
        )
        .unwrap_or_else(|outcome| panic!("no flips: {:?}", outcome.notes))
    }

    /// `krs kink VERB ARGUMENTS` with this package selected, from its directory.
    fn kink(&self, verb: &str, arguments: &[&str]) -> Value {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        let output = process
            .current_dir(self.path())
            .args(["kink", verb])
            .args(arguments)
            .args(["--package", self.name, "--definition", "main"])
            .output()
            .unwrap();
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        })
    }

    /// The judge cache entries of the corpus, as files.
    fn cache_entries(&self) -> Vec<PathBuf> {
        let mut entries = fs::read_dir(self.path().join("kink/.kink-flow/krs-judge"))
            .map(|entries| {
                entries
                    .map(|entry| entry.unwrap().path())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        entries.sort();
        entries
    }
}

/// The fixture package and its flips, derived once.
fn fixture() -> &'static (Package, DerivedFlips) {
    static FIXTURE: OnceLock<(Package, DerivedFlips)> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let package = Package::new("krs-cli-kink-flips", "FLIPS", LIBRARY, FLOW);
        let flips = package.flips();
        (package, flips)
    })
}

/// A second copy of the fixture package in another directory, its flips derived once, and the
/// lock its judge-cache test holds.
fn copy() -> &'static (Package, DerivedFlips, Mutex<()>) {
    static COPY: OnceLock<(Package, DerivedFlips, Mutex<()>)> = OnceLock::new();
    COPY.get_or_init(|| {
        let package = Package::new("krs-cli-kink-flips", "FLIPS", LIBRARY, FLOW);
        let flips = package.flips();
        (package, flips, Mutex::new(()))
    })
}

fn flip<'d>(flips: &'d DerivedFlips, id: &str) -> &'d DerivedFlip {
    flips
        .flips
        .iter()
        .find(|flip| flip.id == id)
        .unwrap_or_else(|| panic!("no flip {id}: {:#}", flips.value()))
}

/// Each edit of `flip` as `(rule, find, replace)`.
fn edits(flip: &DerivedFlip) -> Vec<(String, String, String)> {
    flip.edits
        .iter()
        .map(|edit| match &edit.action {
            kink_flow::EditAction::Replace { find, replace } => {
                (edit.rule.clone().unwrap(), find.clone(), replace.clone())
            }
            kink_flow::EditAction::Delete => panic!("a flip deletes no rule"),
        })
        .collect()
}

fn admitted(flip: &DerivedFlip) -> bool {
    matches!(flip.status, FlipStatus::Admitted { .. })
}

fn triples(rows: &[(&str, &str, &str)]) -> Vec<(String, String, String)> {
    rows.iter()
        .map(|(rule, find, replace)| ((*rule).into(), (*find).into(), (*replace).into()))
        .collect()
}

/// A flip that swaps two encodings of the decode table, and a flip of an `if`/`else` chain's first
/// condition in every branch that renders it, are definitions KRS admits: the K patch of each is
/// the emission of a Rust source (the two templates' bit 0 exchanged; `if !(p >= 4)`).
#[test]
fn a_bit_pair_flip_and_a_chain_flip_are_judged() {
    let (_, flips) = fixture();
    let bits = flip(flips, "bitflip--decode_dec+decode_inc--bit0");
    assert!(admitted(bits), "{:#}", flips.value());
    assert_eq!(
        edits(bits),
        triples(&[
            (
                "flips--decode_dec",
                "(bitRangeInt(Bits:Int, 0, 1)) ==Int 1",
                "(bitRangeInt(Bits:Int, 0, 1)) ==Int 0"
            ),
            (
                "flips--decode_inc",
                "(bitRangeInt(Bits:Int, 0, 1)) ==Int 0",
                "(bitRangeInt(Bits:Int, 0, 1)) ==Int 1"
            ),
        ])
    );
    let chain = flip(flips, "flip--vector_of_1+3--IntGreaterEqual");
    assert!(admitted(chain), "{:#}", flips.value());
    assert!(chain.whole);
    assert_eq!(
        edits(chain),
        triples(&[
            (
                "flips--vector_of_1",
                "P:Int >=Int 4",
                "(notBool (P:Int >=Int 4))"
            ),
            (
                "flips--vector_of_2",
                "notBool (P:Int >=Int 4)",
                "P:Int >=Int 4"
            ),
            (
                "flips--vector_of_3",
                "notBool (P:Int >=Int 4)",
                "P:Int >=Int 4"
            ),
            (
                "flips--vector_of_4",
                "notBool (P:Int >=Int 4)",
                "P:Int >=Int 4"
            ),
        ])
    );
    // The flip of the interrupt request across the halted machine's two transitions, which a
    // corpus that never halts cannot tell apart.
    let requested = flip(flips, "flip--boundary_halted+boundary_wake--Requested");
    assert!(admitted(requested), "{:#}", flips.value());
    assert_eq!(
        edits(requested),
        triples(&[
            (
                "boundary-halted",
                "notBool requested ( Pending:Int )",
                "requested ( Pending:Int )"
            ),
            (
                "boundary-wake",
                "requested ( Pending:Int )",
                "(notBool (requested ( Pending:Int )))"
            ),
        ])
    );
    // Every flip of the fixture but the one the next test names is admitted: the generator and
    // KRS's admission agree.
    let refused = flips
        .flips
        .iter()
        .filter(|flip| !admitted(flip))
        .map(|flip| flip.id.as_str())
        .collect::<Vec<_>>();
    assert_eq!(refused, ["flip--peek--IntGreater"], "{:#}", flips.value());
}

/// A flip the judge refuses is reported with the judge's reason and detail, not dropped: the
/// condition of `peek` shares its `requires` with the lookup guard KRS writes for `ix[a]`, whose
/// derivation reads more than the edited atom, so the edit is not judged.
#[test]
fn a_flip_the_judge_refuses_is_reported_with_its_reason() {
    let (_, flips) = fixture();
    let peek = flip(flips, "flip--peek--IntGreater");
    let FlipStatus::Refused {
        reason,
        next,
        detail,
    } = &peek.status
    else {
        panic!("{:#}", flips.value());
    };
    assert_eq!(reason, "not-judged");
    assert!(next.is_some());
    assert!(detail.contains("a lookup guard KRS inserts"), "{detail}");
    assert!(
        detail.starts_with("`peek` (crate::peek, src/lib.rs:"),
        "{detail}"
    );
}

/// The two transitions kept apart by a `k::matches!` test that binds nothing have the flip of that
/// test, an atom like any other: a `:=K` whose pattern names only `_` is a Boolean test, which a
/// source writes as `k::matches!(..)` or `!k::matches!(..)`, so the test moved out of `notBool` in
/// `tag_other` and into it in `tag_raise` is a definition KRS admits.
#[test]
fn a_flip_of_a_matches_test_that_binds_nothing_is_admitted() {
    let (_, flips) = fixture();
    let tag = flip(flips, "flip--tag_other+tag_raise--matches");
    assert!(admitted(tag), "{:#}", flips.value());
    assert!(tag.whole);
    assert_eq!(
        edits(tag),
        triples(&[
            (
                "tag-other",
                "notBool ( raise _:Int :=K Next:Cmd )",
                "( raise _:Int :=K Next:Cmd )"
            ),
            (
                "tag-raise",
                "( raise _:Int :=K Next:Cmd )",
                "(notBool (( raise _:Int :=K Next:Cmd )))"
            ),
        ])
    );
}

/// A condition that conjoins a `k::matches!` test with another atom is flipped in that atom, the
/// test left as written: the `mark` transitions share the test and are kept apart by `ime`, and
/// the flip of `ime` is a definition KRS admits (`k::matches!(next, Raise { .. }) && !ime` and
/// `... && ime` exchanged). In `mark_raise` the edit's `find` holds the rendered test, since
/// `Ime:Bool` alone also occurs in the sentence's `<ime>` cell. The shared test is flipped in each
/// transition alone, and, as the `tag` pair's, is a definition KRS admits
/// (`!k::matches!(next, Raise { .. }) && ime` in `mark_raise`, `... && !ime` in `mark_held`).
#[test]
fn a_flip_beside_a_matches_test_is_admitted() {
    let (_, flips) = fixture();
    let ime = flip(flips, "flip--mark_held+mark_raise--ime");
    assert!(admitted(ime), "{:#}", flips.value());
    assert!(ime.whole);
    assert_eq!(
        edits(ime),
        triples(&[
            ("mark-held", "notBool Ime:Bool", "Ime:Bool"),
            (
                "mark-raise",
                "( raise _:Int :=K Next:Cmd ) andThenBool Ime:Bool",
                "( raise _:Int :=K Next:Cmd ) andThenBool (notBool (Ime:Bool))"
            ),
        ])
    );
    for (id, rule) in [
        ("flip--mark_held--matches", "mark-held"),
        ("flip--mark_raise--matches", "mark-raise"),
    ] {
        let matches = flip(flips, id);
        assert!(admitted(matches), "{:#}", flips.value());
        assert!(!matches.whole);
        assert_eq!(
            edits(matches),
            triples(&[(
                rule,
                "( raise _:Int :=K Next:Cmd )",
                "(notBool (( raise _:Int :=K Next:Cmd )))"
            )])
        );
    }
}

/// Generation and judgement are functions of the definition: a second copy of the package, built
/// and judged with a cache of its own, gives byte-identical flips.
#[test]
fn generation_is_byte_stable() {
    let (_, flips) = fixture();
    let (_, again, _) = copy();
    assert_eq!(
        serde_json::to_string(&again.value()).unwrap(),
        serde_json::to_string(&flips.value()).unwrap()
    );
    assert_eq!(flips.families, 6, "{:#}", flips.value());
    assert_eq!(flips.flips.len(), 13, "{:#}", flips.value());
}

/// A flip that changes only claim helpers is not generated, and is neither spelled nor judged:
/// the equations of `ExpectedVector`, which only a claim applies, are no obligation of any
/// coverage family, so the flip of its condition is a `claim-helper` entry under
/// `not_generated`, and the fixture's flips and other entries are the same as without it.
#[test]
fn a_flip_of_claim_helpers_alone_is_not_generated() {
    let (_, base) = fixture();
    let package = Package::new(
        "krs-cli-kink-flips",
        "FLIPS",
        &format!("{LIBRARY}{CLAIMED}"),
        FLOW,
    );
    let flips = package.flips();
    let helpers = ["flips--expected_vector_1", "flips--expected_vector_2"];
    assert!(
        flips.flips.iter().all(|flip| flip
            .sentences
            .iter()
            .all(|sentence| !helpers.contains(&sentence.label.as_str()))),
        "{:#}",
        flips.value()
    );
    let ids = |flips: &DerivedFlips| {
        flips
            .flips
            .iter()
            .map(|flip| flip.id.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(ids(&flips), ids(base), "{:#}", flips.value());
    // One judge cache entry per flip: the helper's flip was not judged.
    assert_eq!(package.cache_entries().len(), flips.flips.len());
    assert_eq!(flips.families, base.families + 1, "{:#}", flips.value());
    let (claimed, others): (Vec<_>, Vec<_>) = flips
        .not_generated
        .iter()
        .cloned()
        .partition(|not| not.reason == "claim-helper");
    assert_eq!(others, base.not_generated, "{:#}", flips.value());
    let [claimed] = claimed.as_slice() else {
        panic!("{:#}", flips.value());
    };
    let id = claimed.id.as_deref().unwrap();
    assert_eq!(claimed.sentences, helpers, "{:#}", flips.value());
    assert!(claimed.atom.is_some());
    assert_eq!(claimed.pair, None);
    assert!(
        claimed.detail.starts_with(&format!(
            "`{id}` changes only claim helpers (`flips--expected_vector_1`, \
             `flips--expected_vector_2`, equations of `ExpectedVector`, "
        )),
        "{}",
        claimed.detail
    );
    // The entry names its flip as kink-flow names one it moves out of scope; the generator's
    // own entries name none.
    let value = flips.value();
    for entry in value["not_generated"].as_array().unwrap() {
        if entry["reason"] == "claim-helper" {
            assert_eq!(entry["id"], id, "{entry:#}");
        } else {
            assert_eq!(entry.get("id"), None, "{entry:#}");
        }
    }
}

/// The front end's judgements are read back from the corpus's judge cache, by the flips and by
/// `check --mutations` alike: an entry rewritten in place is what the next command reports.
#[test]
fn judgements_come_from_the_judge_cache() {
    let (package, flips, lock) = copy();
    let _turn = lock
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let tamper = |marker: &str| {
        let mut changed = 0;
        for entry in package.cache_entries() {
            let text = fs::read_to_string(&entry).unwrap();
            if text.contains("a lookup guard KRS inserts") {
                fs::write(&entry, text.replace("a lookup guard KRS inserts", marker)).unwrap();
                changed += 1;
            }
        }
        changed
    };
    // The flips: one entry per judged flip, read back as the judge gave it, and the refused one
    // read back as stored.
    assert_eq!(package.cache_entries().len(), flips.flips.len());
    assert_eq!(package.flips().value(), flips.value());
    assert_eq!(tamper("a stored lookup guard"), 1);
    let again = package.flips();
    let FlipStatus::Refused { detail, .. } = &flip(&again, "flip--peek--IntGreater").status else {
        panic!("{:#}", again.value());
    };
    assert!(detail.contains("a stored lookup guard"), "{detail}");

    // `check --mutations` of the same patch: the krs executable is another build, so it judges
    // the mutation once and writes its own entry, which the next check reads.
    let peek = flip(flips, "flip--peek--IntGreater");
    let mut list = String::from(
        "[[mutation]]\nid = \"peek\"\nmisunderstanding = \"the looked-up value's bound is the \
         other way\"\n",
    );
    for (rule, find, replace) in edits(peek) {
        for (key, value) in [
            ("\n[[mutation.edit]]\nrule", rule),
            ("find", find),
            ("replace", replace),
        ] {
            list += key;
            list += " = ";
            list += &serde_json::to_string(&value).unwrap();
            list += "\n";
        }
    }
    fs::create_dir_all(package.path().join("kink/mutations")).unwrap();
    fs::write(package.path().join("kink/mutations/peek.toml"), list).unwrap();
    let refusal = |document: &Value| {
        document["mutations"][0]["refusals"][0]["detail"]
            .as_str()
            .unwrap_or_else(|| panic!("{document:#}"))
            .to_owned()
    };
    let checked = package.kink("check", &[]);
    assert!(
        refusal(&checked).contains("a lookup guard KRS inserts"),
        "{checked:#}"
    );
    assert_eq!(package.cache_entries().len(), flips.flips.len() + 1);
    assert_eq!(tamper("a checked lookup guard"), 1);
    let checked = package.kink("check", &[]);
    assert!(
        refusal(&checked).contains("a checked lookup guard"),
        "{checked:#}"
    );
}

/// A cache entry holds what a judgement of its key gives, so a judgement that cannot read an
/// authored source is not written: with `src/lib.rs` read from another revision than the build's,
/// the flips are judged, their Rust locations without positions, and no entry is written; the next
/// judgement, reading the build's revision, is written with its positions.
#[test]
fn a_judgement_that_cannot_read_its_source_is_not_cached() {
    let package = Package::new("krs-cli-kink-flips", "FLIPS", LIBRARY, FLOW);
    let elsewhere = temp_dir();
    fs::create_dir_all(elsewhere.path().join("src")).unwrap();
    fs::write(
        elsewhere.path().join("src/lib.rs"),
        format!("// another revision\n{LIBRARY}"),
    )
    .unwrap();
    let unread = package.flips_reading(Some(elsewhere.path()));
    assert!(!unread.flips.is_empty(), "{:#}", unread.value());
    assert_eq!(package.cache_entries(), Vec::<PathBuf>::new());

    let read = package.flips();
    let outcomes = |flips: &DerivedFlips| {
        flips
            .flips
            .iter()
            .map(|flip| (flip.id.clone(), admitted(flip)))
            .collect::<Vec<_>>()
    };
    assert_eq!(outcomes(&unread), outcomes(&read));
    let entries = package.cache_entries();
    assert_eq!(entries.len(), read.flips.len());
    let mut positioned = 0;
    for entry in entries {
        let stored: Value = serde_json::from_str(&fs::read_to_string(&entry).unwrap()).unwrap();
        for edit in stored["judged"]["edits"].as_array().unwrap() {
            if edit["judged"] != "authored" && edit["judged"] != "inserted" {
                continue;
            }
            for span in edit["rust"].as_array().unwrap() {
                assert!(
                    span["line"].is_u64() && span["text"].is_string(),
                    "{stored:#}"
                );
                positioned += 1;
            }
        }
    }
    assert!(positioned > 0);
}

/// The story's rules have no guard and no `k::bits!` argument, so it has no flip, and says so.
#[test]
fn the_story_has_no_flip_and_says_why() {
    let package = Package::new("story-plus", "NAT", STORY, STORY_FLOW);
    let flips = package.flips();
    assert_eq!(flips.families, 0);
    assert!(flips.flips.is_empty());
    assert!(flips.not_generated.is_empty());
    assert_eq!(
        flips.none_reason().as_deref(),
        Some(
            "no sentence of the definition has a guard or a k::bits! argument, so no sentences \
             are kept apart by a condition a flip could negate"
        )
    );
    assert_eq!(flips.value()["none"], flips.none_reason().unwrap().as_str());
}

/// Self-contained fixture covering:
/// 1. Derived definedness guard re-derivation (adding `b != 0` on `div_pos`, dropping `b != 0` on
///    `div_neg`) and definedness contradictions (`div_nonzero`, `lookup_pos`).
/// 2. Boolean parameter occurring in both the LHS argument list and a bare `requires flag` guard
///    (`Choose`).
/// 3. Single-equation partial function without fallback (`CheckByte`, reported `open-function`) vs
///    a function with an `owise` fallback (`CheckByteFallback`, generated and killed).
const FLIP_REGRESSIONS: &str = r#"
use k::builtin::{map, Bool, Int, KSequence, Map};
use k::{KItem, KResult, Term};

k::sorts! {
    Cmd: KItem;
}

#[k::constructors(sort = Cmd, result = KResult)]
pub enum CmdSyntax {
    #[k::syntax("divpos {a} {b}")]
    DivPos { a: Int, b: Int },
    #[k::syntax("divneg {a} {b}")]
    DivNeg { a: Int, b: Int },
    #[k::syntax("divnz {a} {b}")]
    DivNz { a: Int, b: Int },
    #[k::syntax("divord {a} {b} {c} {d}")]
    DivOrd { a: Int, b: Int, c: Int, d: Int },
    #[k::syntax("divnest {x}")]
    DivNest { x: Int },
    #[k::syntax("divinner {x}")]
    DivInner { x: Int },
    #[k::syntax("divlet {a} {b}")]
    DivLet { a: Int, b: Int },
    #[k::syntax("divletadd {a} {b} {c}")]
    DivLetAdd { a: Int, b: Int, c: Int },
    #[k::syntax("divletkept {a} {b} {d} {e}")]
    DivLetKept { a: Int, b: Int, d: Int, e: Int },
    #[k::syntax("divletbox {a} {b}")]
    DivLetBox { a: Int, b: Int },
    #[k::syntax("divmatch {a} {b}")]
    DivMatch { a: Int, b: Int },
    #[k::syntax("divbig {a} {b}")]
    DivBig { a: Int, b: Int },
    #[k::syntax("lookup {k}")]
    Lookup { k: Int },
    #[k::syntax("choose {flag} {x}")]
    DoChoose { flag: Bool, x: Int },
    #[k::syntax("byte {n}")]
    DoByte { n: Int },
    #[k::syntax("bytefb {n}")]
    DoByteFb { n: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub out: Int,
    #[k::cell]
    pub mem: Map,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Cmd) -> Self {
        Self {
            k: k::k![pgm],
            out: 0,
            mem: map![1 -> 5],
        }
    }
}

#[k::function(total, internal)]
pub fn Choose(flag: Term<Bool>, x: Term<Int>) -> Term<Int>;

k::equations! {
    for Choose;
    #[k::requires(flag)]
    yes: (flag, x) => x + 1;
    #[k::requires(!flag)]
    no: (flag, _) => 0;
}

#[k::function(partial, internal)]
pub fn CheckByte(n: Term<Int>) -> Term<Int>;

k::equations! {
    for CheckByte;
    #[k::requires(n >= 0 && n <= 255)]
    in_range: (n) => n;
}

#[k::function(total, internal)]
pub fn CheckByteFallback(n: Term<Int>) -> Term<Int>;

k::equations! {
    for CheckByteFallback;
    #[k::requires(n >= 0 && n <= 255)]
    in_range_fb: (n) => n;
    #[k::equation(owise)]
    out_of_range_fb: (_) => -1;
}

k::sorts! {
    Wrap: KItem;
}

#[k::constructors(sort = Wrap, result = KResult)]
pub enum WrapSyntax {
    #[k::syntax("boxed {v}")]
    Boxed { v: Int },
    #[k::syntax("empty")]
    Empty(),
}

#[k::function(total, internal)]
pub fn MakeBox(v: Term<Int>) -> Term<Wrap> {
    WrapSyntax::Boxed(v)
}

k::rules! {
    for Machine;
    use CmdSyntax::*;

    #[k::requires(b > 0 && a / b > 0)]
    div_pos: { k: [DivPos(a, b), ..], out: _ } => { k: [..], out: 1 };

    #[k::requires(!(b > 0) && a / b > 0)]
    div_neg: { k: [DivNeg(a, b), ..], out: _ } => { k: [..], out: 2 };

    #[k::requires(b != 0 && a / b > 0)]
    div_nonzero: { k: [DivNz(a, b), ..], out: _ } => { k: [..], out: 3 };

    #[k::requires(b > 0 && ((a / b > 0) || (c / d > 0)))]
    div_before_kept: { k: [DivOrd(a, b, c, d), ..], out: _ } => { k: [..], out: 5 };

    #[k::requires(!(x > 0) && (((10 / x) / (x + 1)) > 0))]
    div_nested_drop: { k: [DivNest(x), ..], out: _ } => { k: [..], out: 6 };

    #[k::requires(!(x > 0) && ((x > 0) || (10 / x > 0)))]
    div_drop_with_inner_edit: { k: [DivInner(x), ..], out: _ } => { k: [..], out: 7 };

    #[k::requires(b != 0 && { let x = b; a / x > 0 })]
    div_let_contradiction: { k: [DivLet(a, b), ..], out: _ } => { k: [..], out: 8 };

    #[k::requires(b > 0 && { let x = a / b; x + c / (b + 1) > 0 })]
    div_let_inner_add: { k: [DivLetAdd(a, b, c), ..], out: _ } => { k: [..], out: 9 };

    #[k::requires(b > 0 && { let x = a / b; x + d / e > 0 })]
    div_let_inner_kept: { k: [DivLetKept(a, b, d, e), ..], out: _ } => { k: [..], out: 10 };

    #[k::requires(b > 0 && { let WrapSyntax::Boxed { v: x } = crate::MakeBox(a / b); x > 0 })]
    div_let_defined_binder: { k: [DivLetBox(a, b), ..], out: _ } => { k: [..], out: 11 };

    #[k::requires(b > 0 && k::matches!(m[a / b], 1))]
    div_matches_prepended: { k: [DivMatch(a, b), ..], mem: m, out: _ } => { k: [..], out: 13 };

    #[k::requires(((b + 170141183460469231731687303715884105727) + 1) != 170141183460469231731687303715884105727 && a / b > 0)]
    div_i128_overflow: { k: [DivBig(a, b), ..], out: _ } => { k: [..], out: 12 };

    #[k::requires(m.contains_key(key) && m[key] > 0)]
    lookup_pos: { k: [Lookup(key), ..], mem: m, out: _ } => { k: [..], out: 4 };

    do_choose: { k: [DoChoose(flag, x), ..], out: _ } => { k: [..], out: crate::Choose(flag, x) };
    do_byte: { k: [DoByte(n), ..], out: _ } => { k: [..], out: crate::CheckByte(n) };
    do_byte_fb: { k: [DoByteFb(n), ..], out: _ } => { k: [..], out: crate::CheckByteFallback(n) };
}
"#;

const FLIP_REGRESSIONS_FLOW: &str = "\
[spec]
krs = { definition = \"main\" }

[[program]]
id = \"div_pos_hit\"
file = \"cases/div_pos_hit.cmd\"

[[program]]
id = \"div_neg_hit\"
file = \"cases/div_neg_hit.cmd\"

[[program]]
id = \"choose_true\"
file = \"cases/choose_true.cmd\"

[[program]]
id = \"byte_one\"
file = \"cases/byte_one.cmd\"

[[program]]
id = \"byte_fb_one\"
file = \"cases/byte_fb_one.cmd\"
";

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "End-to-end verification of all three Tier-2 flip regressions on one fixture."
)]
fn definedness_rederivation_bool_param_guard_and_open_partial_function() {
    let package = Package::new(
        "krs-cli-kink-flip-regressions",
        "FLIPREG",
        FLIP_REGRESSIONS,
        FLIP_REGRESSIONS_FLOW,
    );
    fs::create_dir_all(package.path().join("kink/cases")).unwrap();
    for (id, body) in [
        ("div_pos_hit", "divpos 6 2\n"),
        ("div_neg_hit", "divneg -6 -2\n"),
        ("choose_true", "choose true 5\n"),
        ("byte_one", "byte 1\n"),
        ("byte_fb_one", "bytefb 1\n"),
    ] {
        fs::write(package.path().join(format!("kink/cases/{id}.cmd")), body).unwrap();
    }

    let flips = package.flips();

    // 1a. Re-derived definedness guards: flipping `b > 0` in `div_pos` attaches `B:Int =/=Int 0`,
    //     and flipping `!(b > 0)` in `div_neg` drops the baseline's derived `B:Int =/=Int 0`.
    //     Both are admitted by KRS's judge.
    let div_pos_sign = flips
        .flips
        .iter()
        .find(|candidate| {
            candidate.id.starts_with("flip--div_pos--IntGreater")
                && candidate
                    .edits
                    .iter()
                    .any(|edit| matches!(&edit.action, kink_flow::EditAction::Replace { replace, .. } if replace.contains("=/=Int 0")))
        })
        .unwrap_or_else(|| panic!("no re-derived div_pos flip:\n{:#}", flips.value()));
    assert!(admitted(div_pos_sign), "{:#}", flips.value());

    let div_neg_sign = flips
        .flips
        .iter()
        .find(|candidate| {
            candidate.id.starts_with("flip--div_neg--IntGreater")
                && candidate.edits.len() == 2
        })
        .unwrap_or_else(|| panic!("no re-derived div_neg flip:\n{:#}", flips.value()));
    assert!(admitted(div_neg_sign), "{:#}", flips.value());

    // 1a (tricky re-derivation edge cases):
    // - added test `B =/=Int 0` preceding kept test `D =/=Int 0` (`div_before_kept`),
    // - added test `B =/=Int 0` preceding kept `in_keys` join on unparenthesized `:=K` (`div_matches_prepended`),
    // - two nested dropped tests (`div_nested_drop`),
    // - dropped test alongside an authored edit inside the guarded core (`div_drop_with_inner_edit`),
    // - `i128::MAX` boundary arithmetic not falsely flagged as `definedness-contradiction` (`div_i128_overflow`).
    for prefix in [
        "flip--div_before_kept--IntGreater",
        "flip--div_matches_prepended--IntGreater",
        "flip--div_nested_drop--IntGreater",
        "flip--div_drop_with_inner_edit--IntGreater",
        "flip--div_i128_overflow--IntNotEqual",
    ] {
        let matching = flips
            .flips
            .iter()
            .filter(|candidate| candidate.id.starts_with(prefix))
            .collect::<Vec<_>>();
        assert!(!matching.is_empty(), "missing {prefix}:\n{:#}", flips.value());
        for candidate in matching {
            assert!(admitted(candidate), "{prefix}:\n{:#}", flips.value());
        }
    }
    // Rules whose newly derived test wraps a `#let` receive the exact re-derived edits (not
    // `derived-mismatch`); KRS's lift independently reports `not-judged` because it never lifts a
    // shifted `#let`.
    for (prefix, expected_test) in [
        ("flip--div_let_inner_add--IntGreater", "(B:Int +Int 1) =/=Int 0"),
        ("flip--div_let_inner_kept--IntGreater", "B:Int =/=Int 0"),
        ("flip--div_let_defined_binder--IntGreater", "B:Int =/=Int 0"),
    ] {
        let candidate = flip(&flips, prefix);
        assert!(
            candidate.edits.iter().any(|edit| matches!(
                &edit.action,
                kink_flow::EditAction::Replace { replace, .. } if replace.contains(expected_test)
            )),
            "missing derived test {expected_test} in {prefix}:\n{:#}",
            flips.value()
        );
        assert!(
            matches!(
                &candidate.status,
                FlipStatus::Refused { reason, detail, .. }
                    if reason == "not-judged" && detail.contains("a new `#let`")
            ),
            "{prefix}:\n{:#}",
            flips.value()
        );
    }

    // 1b. Genuinely unsatisfiable flips contradicting a required definedness guard are reported
    //     under `not_generated` with `definedness-contradiction` (never refused as
    //     `derived-mismatch`), including through a `let x = b;` name binding.
    let contradicted = flips
        .not_generated
        .iter()
        .filter(|entry| entry.reason == "definedness-contradiction")
        .flat_map(|entry| entry.sentences.iter().cloned())
        .collect::<Vec<_>>();
    for expected in ["div-nonzero", "div-let-contradiction", "lookup-pos"] {
        assert!(
            contradicted.iter().any(|label| label == expected),
            "expected {expected} in {contradicted:?}:\n{:#}",
            flips.value()
        );
    }

    // 2. Boolean parameter in both LHS and bare `requires flag` guard (`Choose`): admitted with a
    //    `requires Flag:Bool` edit instead of `not-judged`.
    let choose_flip = flip(&flips, "flip--no+yes--flag");
    assert!(admitted(choose_flip), "{:#}", flips.value());
    assert!(
        edits(choose_flip)
            .iter()
            .any(|(rule, find, replace)| {
                rule.ends_with("yes")
                    && find == "requires Flag:Bool"
                    && replace == "requires (notBool (Flag:Bool))"
            }),
        "{:#?}",
        edits(choose_flip)
    );

    // 3a. Single-equation partial function without fallback (`CheckByte`): reported under
    //     `not_generated` as `open-function`, while the sister function with `owise`
    //     (`CheckByteFallback`) keeps both flips and is admitted.
    let open_fn = flips
        .not_generated
        .iter()
        .filter(|entry| entry.reason == "open-function")
        .filter_map(|entry| entry.id.as_deref())
        .collect::<Vec<_>>();
    assert_eq!(
        open_fn,
        [
            "flip--in_range--IntGreaterEqual",
            "flip--in_range--IntLessEqual",
        ],
        "{:#}",
        flips.value()
    );
    assert!(
        admitted(flip(&flips, "flip--in_range_fb--IntGreaterEqual")),
        "{:#}",
        flips.value()
    );
    assert!(
        admitted(flip(&flips, "flip--in_range_fb--IntLessEqual")),
        "{:#}",
        flips.value()
    );

    // End-to-end `krs kink coverage`: all admitted flips above are distinguished, the only
    // refused flips are the 3 `#let` rules that `lift` does not read, and zero `unknown`
    // (open-application) noise.
    let coverage = package.kink("coverage", &[]);
    let family = &coverage["families"]["flips"];
    assert_eq!(family["counts"]["refused"], 3, "{family:#}");
    assert_eq!(family["counts"]["unknown"], 0, "{family:#}");
    let flip_row = |id: &str| {
        family["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["id"] == id)
            .unwrap_or_else(|| panic!("no coverage flip {id}: {family:#}"))
    };
    assert_eq!(flip_row(&div_pos_sign.id)["status"], "distinguished");
    assert_eq!(flip_row(&div_pos_sign.id)["killer"], "div_pos_hit");
    assert_eq!(flip_row(&div_neg_sign.id)["status"], "distinguished");
    assert_eq!(flip_row(&div_neg_sign.id)["killer"], "div_neg_hit");
    assert_eq!(flip_row("flip--no+yes--flag")["status"], "distinguished");
    assert_eq!(flip_row("flip--no+yes--flag")["killer"], "choose_true");
    assert_eq!(
        flip_row("flip--in_range_fb--IntGreaterEqual")["status"],
        "distinguished"
    );
    assert_eq!(
        flip_row("flip--in_range_fb--IntGreaterEqual")["killer"],
        "byte_fb_one"
    );

    // 1c. Invalid hand-authored mutant (omitting the required `B:Int =/=Int 0` derived guard on
    //     `div_pos`) is still refused as `derived-mismatch`.
    // 3b. Hand-authored mutant narrowing partial `CheckByte` (`N:Int >=Int 0` -> `notBool`) still
    //     soundly yields `unknown` with reason `open-application` (never a false kill).
    fs::create_dir_all(package.path().join("kink/mutations")).unwrap();
    fs::write(
        package.path().join("kink/mutations/check.toml"),
        "[[mutation]]\n\
         id = \"missing-derived-guard\"\n\
         misunderstanding = \"flip sign without re-deriving divisor guard\"\n\
         [[mutation.edit]]\n\
         rule = \"div-pos\"\n\
         find = \"B:Int >Int 0\"\n\
         replace = \"(notBool (B:Int >Int 0))\"\n",
    )
    .unwrap();
    let checked = package.kink("check", &[]);
    assert_eq!(
        checked["mutations"][0]["refusals"][0]["reason"],
        "derived-mismatch",
        "{checked:#}"
    );

    fs::write(
        package.path().join("kink/mutations/open.toml"),
        "[[mutation]]\n\
         id = \"partial-narrow\"\n\
         misunderstanding = \"flip lower bound of single partial equation\"\n\
         [[mutation.edit]]\n\
         rule = \"in_range\"\n\
         find = \"N:Int >=Int 0\"\n\
         replace = \"(notBool (N:Int >=Int 0))\"\n",
    )
    .unwrap();
    let mut process = krs_command!();
    fixture_build_env(&mut process, package.target.path());
    let output = process
        .current_dir(package.path())
        .args([
            "kink",
            "run",
            "--mutations",
            "kink/mutations/open.toml",
            "--package",
            package.name,
            "--definition",
            "main",
        ])
        .output()
        .unwrap();
    let ran: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let open_row = &ran["mutations"][0];
    assert_eq!(open_row["status"], "unknown", "{open_row:#}");
    assert_eq!(open_row["reason"], "open-application", "{open_row:#}");
}

/// Regression test: literal Unicode line terminators (`\u{85}`, `\u{2028}`, `\u{2029}`) inside
/// `k::lexical!` / `k::layout!` regexes emitted before guarded rules must not skew `kink-flow`'s
/// line-to-offset mapping and cause `Speller::sentence` to refuse flips as `not-judged`.
#[test]
fn condition_flips_spell_cleanly_after_unicode_line_terminators_in_layout_regexes() {
    let library = format!(
        "{LIBRARY}\n\
         k::lexical! {{\n\
             LineComment = \"(//[^\\\\n\\\\r\\u{{85}}\\u{{2028}}\\u{{2029}}]*)\";\n\
         }}\n\n\
         k::layout! {{\n\
             \"[ \\\\t\\\\n\\\\r\\u{{85}}\\u{{2028}}\\u{{2029}}]\",\n\
             \"{{LineComment}}\",\n\
         }}\n"
    );
    let package = Package::new(
        "krs-cli-unicode-layout-flips",
        "UNICODE-LAYOUT-FLIPS",
        &library,
        FLOW,
    );
    let flips = package.flips();
    // Every admitted flip from the baseline fixture must stay admitted with resolved sentences
    // (only `peek`, whose lookup guard is not judged by the front end, is refused).
    let admitted_count = flips
        .flips
        .iter()
        .filter(|flip| matches!(flip.status, FlipStatus::Admitted { .. }))
        .count();
    assert!(
        admitted_count >= 5,
        "expected admitted flips after Unicode layout terminators, got: {:#}",
        flips.value()
    );
    for flip in &flips.flips {
        assert!(
            !flip.sentences.is_empty(),
            "flip `{}` must carry resolved sentences even if refused: {:#}",
            flip.id,
            flips.value()
        );
        if let FlipStatus::Refused { detail, .. } = &flip.status {
            assert!(
                !detail.contains("reads no rule labelled")
                    && !detail.contains("could not slice its source text"),
                "flip `{}` failed rule text lookup after Unicode layout terminators: {detail}",
                flip.id
            );
        }
    }
}

/// Regression test: a semantics module whose only Boolean guard uses a non-`BOOL` predicate
/// (`set::contains(x, s)`) paired with `#[k::equation(owise)]` and no `!`/`&&`/`||` anywhere in
/// the module must emit `imports BOOL` (not `BOOL-SYNTAX`) so condition-flip negation
/// (`notBool (...)`) loads, admits, and distinguishes cleanly.
#[test]
fn condition_flip_in_module_without_bool_operators_admits_and_distinguishes() {
    const SET_GUARD_LIBRARY: &str = r#"
#![allow(non_snake_case)]

use k::builtin::{Int, KSequence, Set, set};
use k::{KItem, KResult, Term};

k::sorts! {
    Cmd: KItem;
}

#[k::constructors(sort = Cmd, result = KResult)]
pub enum CmdSyntax {
    #[k::syntax("check {x}")]
    Check { x: Int },
}

#[k::configuration]
pub struct State {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub out: Int,
}

impl State {
    #[k::init]
    pub fn init(pgm: Cmd) -> Self {
        Self {
            k: k::k![pgm],
            out: 0,
        }
    }
}

#[k::function(total, internal)]
pub fn MemberScore(x: Term<Int>, s: Term<Set>) -> Term<Int>;

k::equations! {
    for MemberScore;
    #[k::requires(set::contains(x, s))]
    member_hit: (x, s) => 1;
    #[k::equation(owise)]
    member_miss: (_, _) => 0;
}

k::rules! {
    for State;
    use CmdSyntax::*;

    eval_check: { k: [Check(x), ..], out: _ } => { k: [..], out: crate::MemberScore(x, set::item(1)) };
}
"#;
    const SET_GUARD_FLOW: &str = "\
[spec]
krs = { definition = \"main\" }

[[program]]
id = \"in-set\"
text = \"check 1\"

[[program]]
id = \"not-in-set\"
text = \"check 2\"
";
    let package = Package::new(
        "krs-cli-set-guard-flips",
        "SET-GUARD",
        SET_GUARD_LIBRARY,
        SET_GUARD_FLOW,
    );
    let flips = package.flips();
    let definition_k = fs::read_to_string(package.path().join("kink/definition.k")).unwrap();
    let (_, semantics_module) = definition_k
        .split_once("module SET-GUARD\n")
        .unwrap_or_else(|| panic!("expected `module SET-GUARD`:\n{definition_k}"));
    assert!(
        semantics_module.contains("imports BOOL\n"),
        "expected `imports BOOL` in semantics module:\n{semantics_module}"
    );
    assert!(
        !semantics_module.contains("imports BOOL-SYNTAX\n"),
        "unexpected `imports BOOL-SYNTAX` in semantics module:\n{semantics_module}"
    );
    assert_eq!(flips.flips.len(), 1, "{:#}", flips.value());
    assert!(
        matches!(flips.flips[0].status, FlipStatus::Admitted { .. }),
        "expected set::contains flip to be admitted, got: {:#}",
        flips.value()
    );
    let covered = package.kink("coverage", &[]);
    let items = covered["families"]["flips"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{covered:#}"));
    assert_eq!(items.len(), 1, "{covered:#}");
    assert_eq!(
        items[0]["status"], "distinguished",
        "expected set::contains flip to distinguish cleanly (not edited-load-failed): {covered:#}"
    );
}
