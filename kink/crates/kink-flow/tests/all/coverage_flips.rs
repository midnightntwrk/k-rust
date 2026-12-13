//! The flips family of `coverage` (tier 2): a front end's derived flips, each deduced unreached
//! with no mutant run or run by the kill search, on the guards fixture, whose corpus never halts
//! (so `I` is never reached in `wake` and `halted`) and writes only address 0 (so swapping `low`
//! and `high` changes no result); and the coverage lock (`--lock`, `--locked`), which records each
//! distinguished flip's killer by the killer-record rule.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_flow::{
    CommandFiles, EditAction, EditSpec, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_NO, EXIT_UNASKED, EXIT_YES, dispatch},
    flips::{Derived, DerivedEntry, DerivedList, Judged, Occurrence, Reach},
    lock::stale_lines,
    verdicts::verdicts,
};
use kink_patch::SentenceRef;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A private copy of the guards fixture for one test, its `write` program writing address 0.
fn guards(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-coverage-flips-{}", std::process::id()))
        .join(test)
        .join("guards");
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow("guards"), &dir);
    fs::write(dir.join("programs/write.guards"), "write(0)\n").unwrap();
    dir
}

/// `coverage` on `dir` with `options`, for a front end that derives `derived`.
fn coverage(dir: &Path, options: &[&str], derived: Derived<'_>) -> (Value, u8) {
    let options = options.iter().map(|o| (*o).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("coverage", CommandFiles::default(), &options).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let front = FrontEnd {
        derived,
        ..FrontEnd::default()
    };
    dispatch(manifest, command, front).expect("the command's thread does not panic")
}

/// [`coverage`] with a front end that also marks `helpers` (each a label of module `GUARDS`) as
/// claim helpers.
fn coverage_marked(
    dir: &Path,
    options: &[&str],
    derived: Derived<'_>,
    helpers: &[&str],
) -> (Value, u8) {
    let options = options.iter().map(|o| (*o).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("coverage", CommandFiles::default(), &options).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml"))
        .unwrap()
        .with_claim_helpers(
            helpers
                .iter()
                .map(|label| ("GUARDS".to_owned(), (*label).to_owned())),
        );
    let front = FrontEnd {
        derived,
        ..FrontEnd::default()
    };
    dispatch(manifest, command, front).expect("the command's thread does not panic")
}

/// The sentence of the rule labelled `label` in `document`'s rules family.
fn sentence(document: &Value, label: &str) -> SentenceRef {
    let item = document["families"]["rules"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| {
            item["label"]
                .as_str()
                .is_some_and(|l| l == label || l.ends_with(&format!(".{label}")))
        })
        .unwrap_or_else(|| panic!("no rule {label}: {document:#}"));
    SentenceRef {
        module: item["module"].as_str().unwrap().to_owned(),
        index: u32::try_from(item["index"].as_u64().unwrap()).unwrap(),
    }
}

fn edit(rule: &str, find: &str, replace: &str) -> EditSpec {
    EditSpec {
        file: None,
        rule: Some(rule.to_owned()),
        production: None,
        line: None,
        action: EditAction::Replace {
            find: find.to_owned(),
            replace: replace.to_owned(),
        },
    }
}

/// An admitted Boolean flip of `text`, with its edits and the operand nodes it changes.
fn flip(
    document: &Value,
    id: &str,
    text: &str,
    edits: Vec<EditSpec>,
    occurrences: &[(&str, &str)],
) -> DerivedEntry {
    DerivedEntry {
        id: id.to_owned(),
        operator: "flip".to_owned(),
        text: text.to_owned(),
        atom: json!({"kind": "boolean", "head": text}),
        occurrences: occurrences
            .iter()
            .map(|(label, path)| Occurrence {
                sentence: sentence(document, label),
                reach: Reach::Operand {
                    path: (*path).to_owned(),
                },
            })
            .collect(),
        sentences: None,
        judged: Judged::Admitted { edits },
    }
}

/// The edits of the whole flip of `H` across the four step rules: `dispatch` and `wake` swap, as
/// do `run` and `halted`.
fn h_edits() -> Vec<EditSpec> {
    vec![
        edit("dispatch", "notBool H andThenBool I", "H andThenBool I"),
        edit(
            "run",
            "notBool H andThenBool notBool I",
            "H andThenBool notBool I",
        ),
        edit("wake", "H andThenBool I", "notBool H andThenBool I"),
        edit(
            "halted",
            "H andThenBool notBool I",
            "notBool H andThenBool notBool I",
        ),
    ]
}

/// The edits of the flip of `I` across `wake` and `halted`, which only a halted machine reaches.
fn i_edits() -> Vec<EditSpec> {
    vec![
        edit("wake", "H andThenBool I", "H andThenBool notBool I"),
        edit("halted", "H andThenBool notBool I", "H andThenBool I"),
    ]
}

fn h_flip(document: &Value) -> DerivedEntry {
    flip(
        document,
        "flip--dispatch+run+wake+halted--H",
        "H",
        h_edits(),
        &[
            ("dispatch", "0.0.0"),
            ("run", "0.0.0"),
            ("wake", "0.0"),
            ("halted", "0.0"),
        ],
    )
}

fn i_flip(document: &Value) -> DerivedEntry {
    flip(
        document,
        "flip--halted+wake--I",
        "I",
        i_edits(),
        &[("wake", "0.1"), ("halted", "0.1.0")],
    )
}

/// The rules family as kink-flow's own front end reports it: what the derived lists name.
fn baseline(dir: &Path) -> Value {
    let (document, status) = coverage(dir, &["--tier", "1"], Derived::default());
    assert_eq!(status, EXIT_YES, "{document:#}");
    document
}

fn item<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["families"]["flips"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["id"] == id)
        .unwrap_or_else(|| panic!("no flip {id}: {document:#}"))
}

fn target<'d>(document: &'d Value, id: &str) -> Option<&'d Value> {
    document["targets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|target| target["family"] == "flips" && target["item"] == id)
}

/// The outcome files the cache holds.
fn outcome_files(dir: &Path) -> usize {
    let outcomes = dir.join(".kink-flow").join("outcomes");
    fs::read_dir(&outcomes).map_or(0, |contexts| {
        contexts
            .flatten()
            .map(|context| fs::read_dir(context.path()).map_or(0, Iterator::count))
            .sum()
    })
}

/// The id of the flip of `H`, which `irq` and `idle` both distinguish (`irq` first in the
/// search's order).
const H: &str = "flip--dispatch+run+wake+halted--H";
/// The id of the flip of `I`, which no program reaches.
const I: &str = "flip--halted+wake--I";

/// The parser: `--lock FILE` once, `--locked` once and only with `--lock`, and neither with
/// `--tier 1` nor with `--depth`, which run other settings than the manifest's; `--depth` a
/// positive integer.
#[test]
fn the_coverage_lock_options_parse() {
    let parse = |args: &[&str]| {
        FlowCommand::parse(
            "coverage",
            CommandFiles::default(),
            &args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>(),
        )
    };
    let FlowCommand::Coverage { options, .. } =
        parse(&["--locked", "--lock", "kink.lock"]).unwrap()
    else {
        panic!("coverage");
    };
    assert_eq!(
        (options.lock, options.locked, options.depth),
        (Some(PathBuf::from("kink.lock")), true, None)
    );
    let FlowCommand::Coverage { options, .. } = parse(&["--depth", "2", "--lock", "c"]).unwrap()
    else {
        panic!("coverage");
    };
    assert_eq!(options.depth.map(std::num::NonZeroU64::get), Some(2));
    assert_eq!(
        parse(&["--locked"]).unwrap_err(),
        "--locked compares the run with its lock: give --lock FILE"
    );
    for args in [
        &["--lock", "c", "--locked", "--tier", "1"][..],
        &["--lock", "c", "--locked", "--depth", "1"][..],
    ] {
        let error = parse(args).unwrap_err();
        assert!(
            error.starts_with("--locked compares a run of the manifest's own settings"),
            "{error}"
        );
    }
    assert_eq!(
        parse(&["--depth", "0"]).unwrap_err(),
        "--depth \"0\": expected a positive integer"
    );
    assert_eq!(
        parse(&["--lock", "a", "--lock", "b"]).unwrap_err(),
        "--lock specified more than once"
    );
}

/// A coverage lock that does not decode refuses the command before admission: not TOML, a
/// coverage section that names `version`, a lock whose top level names a `document`, or a
/// repeated flip. Exit 2, `lock.outcome` refused, the rendering's `[lock]` section, no program,
/// and the file is left as it was.
#[test]
fn an_undecodable_coverage_lock_refuses_the_command() {
    let dir = guards("undecodable");
    let lock = dir.join("kink.lock");
    let flip = "[[coverage.flip]]\nid = \"f\"\nstatus = \"unreached\"\n";
    for (text, detail) in [
        ("not = toml = at all\n".to_owned(), "is not TOML"),
        (
            "schema = \"kink-flow-verdicts\"\n\n[coverage]\nversion = 29\nprofile = \"no-z3\"\n"
                .to_owned(),
            "it names `version`, which a lock no longer states",
        ),
        (
            "schema = \"kink-flow-verdicts\"\ndocument = \"coverage\"\n\n[[flip]]\nid = \"f\"\n"
                .to_owned(),
            "it names a `document` at its top",
        ),
        (
            format!("schema = \"kink-flow-verdicts\"\n\n[coverage]\n\n{flip}\n{flip}"),
            "the flip \"f\" is listed twice",
        ),
    ] {
        fs::write(&lock, &text).unwrap();
        let (document, status) = coverage(
            &dir,
            &["--lock", lock.to_str().unwrap()],
            Derived::default(),
        );
        assert_eq!(status, EXIT_UNASKED, "{document:#}");
        assert_eq!(document["lock"]["outcome"], "refused", "{document:#}");
        let message = document["lock"]["detail"].as_str().unwrap();
        assert!(message.contains(detail), "{message}");
        assert!(document.get("programs").is_none(), "{document:#}");
        let rendering = verdicts(&document).unwrap();
        assert!(
            rendering.ends_with("\n[coverage.lock]\noutcome = \"refused\"\n"),
            "{rendering}"
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), text);
    }
}

/// The flips of `H` and `I`.
fn h_and_i(rules: &Value) -> DerivedList {
    DerivedList {
        entries: vec![h_flip(rules), i_flip(rules)],
        ..DerivedList::default()
    }
}

mod kink_tier {
    use super::*;

    /// A flip none of whose occurrences any comparable program reached is `unreached` with no
    /// mutant run: no campaign call, no outcome record, and its target names the open
    /// requirements that explain it.
    #[test]
    #[ignore = "kink"]
    fn an_occurrence_no_program_reached_is_unreached_with_no_mutant_run() {
        let dir = guards("unreached");
        let rules = baseline(&dir);
        let list = DerivedList {
            entries: vec![i_flip(&rules)],
            ..DerivedList::default()
        };
        let (document, status) = coverage(&dir, &[], Derived::Flips(&list));
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(document["settings"]["tiers"], json!([1, 2]));
        let family = &document["families"]["flips"];
        assert_eq!(family["run"], true, "{family:#}");
        let flip = item(&document, "flip--halted+wake--I");
        assert_eq!(flip["status"], "unreached", "{flip:#}");
        for occurrence in flip["occurrences"].as_array().unwrap() {
            assert_eq!(occurrence["reached_by"], json!([]), "{flip:#}");
            assert_eq!(occurrence["undecided_by"], json!([]), "{flip:#}");
            assert_eq!(occurrence["unplaced"], Value::Null, "{flip:#}");
        }
        assert!(flip["digest"].is_string(), "{flip:#}");
        // Zero mutant runs: no live run, no call, nothing searched, no record written.
        assert_eq!(flip["live_runs"], 0);
        assert_eq!(flip["calls"], 0);
        assert_eq!(family["search"]["live_runs"], 0, "{family:#}");
        assert_eq!(family["search"]["outcome_cache"]["records_written"], 0);
        assert_eq!(outcome_files(&dir), 0);
        // It waits on the open requirements of `I` in both sentences.
        let waits = flip["waits_on"].as_array().unwrap();
        assert!(
            waits
                .iter()
                .all(|id| id.as_str().unwrap().starts_with("requirement:")),
            "{flip:#}"
        );
        assert!(waits.len() >= 2, "{flip:#}");
        let target = target(&document, "flip--halted+wake--I").expect("an open target");
        assert!(
            target["text"]
                .as_str()
                .unwrap()
                .starts_with("a case that reaches I in "),
            "{target:#}"
        );
        assert_eq!(family["counts"]["unreached"], 1);
        assert_eq!(family["measure"], json!(0.0));
        assert_eq!(document["summary"]["per_family"]["flips"]["open"], 1);
    }

    /// Every status but `unreached` comes from the kill search: a reached flip is distinguished
    /// with its killer, the first killing program in the search's order; a flip whose
    /// occurrences the guard rows cannot place is undecided, so it runs; a reached flip no
    /// program tells apart is undistinguished, with a target naming the values the corpus
    /// reached and the programs that reached them; a refused flip runs nothing.
    #[test]
    #[ignore = "kink"]
    fn the_search_decides_every_flip_it_cannot_deduce() {
        let dir = guards("statuses");
        let rules = baseline(&dir);
        let mut unplaced = i_flip(&rules);
        unplaced.id = "flip--halted+wake--I-unplaced".to_owned();
        for occurrence in &mut unplaced.occurrences {
            occurrence.reach = Reach::Operand {
                path: "0.9".to_owned(),
            };
        }
        let list = DerivedList {
            entries: vec![
                h_flip(&rules),
                i_flip(&rules),
                unplaced,
                flip(
                    &rules,
                    "flip--high+low--A",
                    "A <Int 32768",
                    vec![
                        edit("low", "A <Int 32768", "A >=Int 32768"),
                        edit("high", "A >=Int 32768", "A <Int 32768"),
                    ],
                    &[("low", "0"), ("high", "0")],
                ),
                DerivedEntry {
                    id: "flip--refused".to_owned(),
                    operator: "flip".to_owned(),
                    text: "matches!(x)".to_owned(),
                    atom: json!({"kind": "boolean", "head": "matches"}),
                    occurrences: Vec::new(),
                    sentences: None,
                    judged: Judged::Refused {
                        reason: "not-judged".to_owned(),
                        next: Some("write the test as a guard".to_owned()),
                        detail: "a k::matches! test".to_owned(),
                    },
                },
            ],
            not_generated: vec![json!({"reason": "theory-separated"})],
            none: None,
        };
        let (document, status) = coverage(&dir, &[], Derived::Flips(&list));
        assert_eq!(status, EXIT_YES, "{document:#}");
        let distinguished = item(&document, "flip--dispatch+run+wake+halted--H");
        assert_eq!(
            distinguished["status"], "distinguished",
            "{distinguished:#}"
        );
        assert_eq!(distinguished["killer"], "irq", "{distinguished:#}");
        assert!(distinguished["live_runs"].as_u64().unwrap() >= 1);
        for occurrence in distinguished["occurrences"].as_array().unwrap() {
            assert_eq!(occurrence["unplaced"], Value::Null, "{distinguished:#}");
            assert_eq!(
                occurrence["reached_by"],
                json!(["irq", "idle"]),
                "{distinguished:#}"
            );
        }
        assert!(target(&document, "flip--dispatch+run+wake+halted--H").is_none());
        assert_eq!(
            item(&document, "flip--halted+wake--I")["status"],
            "unreached"
        );
        // The unplaced flip has the unreached flip's patch: its guard occurrences are unplaced,
        // so it enters the kill search. Agreement pruning proves `write` agrees with no run: its
        // baseline matched neither of the flip's sentences. `irq` and `idle` matched both (their
        // runs never reached the flipped conjunct, but matching the rule is what the proof
        // reads), so they run live, and agree.
        let runs = item(&document, "flip--halted+wake--I-unplaced");
        assert_eq!(runs["status"], "undistinguished", "{runs:#}");
        assert_eq!(runs["live_runs"].as_u64().unwrap(), 2, "{runs:#}");
        assert!(
            runs["occurrences"]
                .as_array()
                .unwrap()
                .iter()
                .all(|o| o["unplaced"].is_string()),
            "{runs:#}"
        );
        let swap = item(&document, "flip--high+low--A");
        assert_eq!(swap["status"], "undistinguished", "{swap:#}");
        let swap_target = target(&document, "flip--high+low--A").expect("an open target");
        let text = swap_target["text"].as_str().unwrap();
        // `high`'s occurrence is reached at the low store too, where `low` applied and `high`'s
        // condition was entered untried.
        assert!(
            text.starts_with("a case whose result changes when A <Int 32768 is negated in "),
            "{swap_target:#}"
        );
        assert!(
            text.ends_with(
                "; the corpus reached it true in GUARDS.low (write) and false in GUARDS.high \
                 (write)"
            ),
            "{swap_target:#}"
        );
        assert_eq!(swap_target["programs"], json!(["write"]));
        assert_eq!(
            swap_target["fuzz"],
            "kink-flow fuzz FLOW.toml TEMPLATES.toml --template ID --kill flip--high+low--A"
        );
        let refused = item(&document, "flip--refused");
        assert_eq!(refused["status"], "refused");
        assert_eq!(refused["judge"], "front-end");
        assert_eq!(refused["reason"], "not-judged");
        assert_eq!(refused["live_runs"], 0);
        let family = &document["families"]["flips"];
        assert_eq!(
            family["counts"],
            json!({"distinguished": 1, "undistinguished": 2, "unreached": 1, "unknown": 0,
                   "refused": 1, "equivalent": 0, "not_generated": 1, "waived": 0})
        );
        assert_eq!(family["obligations"], 5);
        assert_eq!(family["measure"], json!(0.25));
        assert_eq!(
            document["summary"]["per_family"]["flips"],
            json!({"obligations": 4, "covered": 1, "waived": 0, "open": 3})
        );
        // The verdicts rendering lists each flip with the condition it negates and the rules it
        // edits, its status, a distinguished one's killer and a refused one's reason.
        let verdicts = kink_flow::verdicts::verdicts(&document).unwrap();
        let legend = kink_flow::verdicts::FLIPS_LEGEND
            .iter()
            .map(|line| format!("# {line}\n"))
            .collect::<String>();
        assert!(
            verdicts.ends_with(&format!(
                "\n{legend}[coverage.flips]\nrun = true\n\
                 \n[[coverage.flip]]\nid = \"flip--dispatch+run+wake+halted--H\"\nnegates = \"H\"\n\
                 rules = [\n  \"rule:GUARDS.dispatch\",\n  \"rule:GUARDS.run\",\n  \
                 \"rule:GUARDS.wake\",\n  \"rule:GUARDS.halted\",\n]\n\
                 status = \"distinguished\"\nkiller = \"irq\"\n\
                 \n[[coverage.flip]]\nid = \"flip--halted+wake--I\"\nnegates = \"I\"\n\
                 rules = [\n  \"rule:GUARDS.wake\",\n  \"rule:GUARDS.halted\",\n]\n\
                 status = \"unreached\"\n\
                 \n[[coverage.flip]]\nid = \"flip--halted+wake--I-unplaced\"\nnegates = \"I\"\n\
                 rules = [\n  \"rule:GUARDS.wake\",\n  \"rule:GUARDS.halted\",\n]\n\
                 status = \"undistinguished\"\n\
                 \n[[coverage.flip]]\nid = \"flip--high+low--A\"\nnegates = \"A <Int 32768\"\n\
                 rules = [\n  \"rule:GUARDS.low\",\n  \"rule:GUARDS.high\",\n]\n\
                 status = \"undistinguished\"\n\
                 \n[[coverage.flip]]\nid = \"flip--refused\"\nnegates = \"matches!(x)\"\nrules = [\n]\n\
                 status = \"refused\"\nreason = \"not-judged\"\n"
            )),
            "{verdicts}"
        );
        // A lock is written only where both tiers ran, which `[flips] run` states: no `tiers`.
        assert!(
            verdicts.contains("\n[coverage.settings]\ndepth = 1\n"),
            "{verdicts}"
        );
        // A second command decides every flip from the outcome cache, with the same statuses.
        let (again, status) = coverage(&dir, &[], Derived::Flips(&list));
        assert_eq!(status, EXIT_YES, "{again:#}");
        assert_eq!(again["families"]["flips"]["search"]["live_runs"], 0);
        assert_eq!(kink_flow::verdicts::verdicts(&again).unwrap(), verdicts);
    }

    /// A derived flip equal to an authored mutation (the same patch) shares its outcome records:
    /// after `run` judges the authored one, `coverage` decides the flip from the cache.
    #[test]
    #[ignore = "kink"]
    fn a_derived_flip_equal_to_an_authored_mutation_shares_its_outcomes() {
        let dir = guards("shared");
        let rules = baseline(&dir);
        let mut list = String::from(
            "[[mutation]]\nid = \"swap-halted\"\nmisunderstanding = \"the halted flag is read \
             the wrong way round\"\n",
        );
        for edit in h_edits() {
            let (EditAction::Replace { find, replace }, Some(rule)) = (&edit.action, &edit.rule)
            else {
                unreachable!()
            };
            list.push_str(&format!(
                "\n[[mutation.edit]]\nrule = \"{rule}\"\nfind = \"{find}\"\nreplace = \"{replace}\"\n"
            ));
        }
        fs::write(dir.join("MUTATIONS.toml"), list).unwrap();
        let command = FlowCommand::parse(
            "run",
            CommandFiles {
                mutations: Some(dir.join("MUTATIONS.toml")),
                ..CommandFiles::default()
            },
            &[],
        )
        .unwrap();
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let (run, status) = dispatch(manifest, command, FrontEnd::default()).unwrap();
        assert_eq!(status, EXIT_YES, "{run:#}");
        let row = &run["mutations"][0];
        assert_eq!(row["status"], "killed", "{row:#}");
        assert_eq!(row["killer"], "irq", "{row:#}");
        let derived = DerivedList {
            entries: vec![h_flip(&rules)],
            ..DerivedList::default()
        };
        let (document, status) = coverage(&dir, &[], Derived::Flips(&derived));
        assert_eq!(status, EXIT_YES, "{document:#}");
        let flip = item(&document, "flip--dispatch+run+wake+halted--H");
        assert_eq!(flip["status"], "distinguished", "{flip:#}");
        assert_eq!(flip["killer"], "irq");
        assert_eq!(flip["digest"], row["digest"]);
        assert_eq!(flip["killer_source"], "outcome-cache", "{flip:#}");
        assert_eq!(flip["live_runs"], 0, "{flip:#}");
        let search = &document["families"]["flips"]["search"];
        assert_eq!(
            search["outcome_cache"]["mutations_from_cache"], 1,
            "{search:#}"
        );
        assert_eq!(search["outcome_cache"]["records_written"], 0, "{search:#}");
    }

    /// `--tier 1` runs no mutant: the flips family shows only its number of obligations, with
    /// no status, whatever the cache holds; a front end that derives no flips gives its reason.
    #[test]
    #[ignore = "kink"]
    fn tier_one_runs_no_flip() {
        let dir = guards("tier-one");
        let rules = baseline(&dir);
        let list = DerivedList {
            entries: vec![h_flip(&rules), i_flip(&rules)],
            ..DerivedList::default()
        };
        let (document, status) = coverage(&dir, &["--tier", "1"], Derived::Flips(&list));
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(document["settings"]["tiers"], json!([1]));
        assert_eq!(
            document["families"]["flips"],
            json!({"tier": 2, "run": false, "obligations": 2, "items": [],
                   "reason": kink_flow::flips::FLIPS_TIER_ONE})
        );
        assert_eq!(outcome_files(&dir), 0);
        assert!(document["summary"]["per_family"].get("flips").is_none());
        let verdicts = kink_flow::verdicts::verdicts(&document).unwrap();
        assert!(
            verdicts.ends_with("\n[coverage.flips]\nrun = false\n"),
            "{verdicts}"
        );
        assert_eq!(
            rules["families"]["flips"]["reason"],
            kink_flow::flips::DERIVES_NONE
        );
    }

    /// The flip of `H` in `dispatch` and `wake` alone, the two rules `H` keeps apart when `I`
    /// holds.
    fn d_flip(document: &Value) -> DerivedEntry {
        flip(
            document,
            D,
            "H",
            vec![
                edit("dispatch", "notBool H andThenBool I", "H andThenBool I"),
                edit("wake", "H andThenBool I", "notBool H andThenBool I"),
            ],
            &[("dispatch", "0.0.0"), ("wake", "0.0")],
        )
    }

    #[test]
    #[ignore = "kink"]
    fn intended_sentences_set_scope_before_mutant_preparation() {
        let dir = guards("planned-scope");
        let rules = baseline(&dir);
        let obligation = |id: &str, labels: &[&str]| DerivedEntry {
            id: id.to_owned(),
            operator: "flip".into(),
            text: "H".into(),
            atom: json!({"kind": "boolean", "head": "H"}),
            occurrences: Vec::new(),
            sentences: Some(labels.iter().map(|label| sentence(&rules, label)).collect()),
            judged: (),
        };
        let obligations = DerivedList {
            entries: vec![
                obligation("flip--excluded", &["dispatch"]),
                obligation("flip--mixed", &["dispatch", "wake"]),
            ],
            ..DerivedList::default()
        };
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let prepare = |_: &FlowManifest, selected: &DerivedList<()>| {
            calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            assert_eq!(selected.entries.len(), 1);
            let entry = &selected.entries[0];
            assert_eq!(entry.id, "flip--mixed");
            DerivedList {
                entries: vec![DerivedEntry {
                    id: entry.id.clone(),
                    operator: entry.operator.clone(),
                    text: entry.text.clone(),
                    atom: entry.atom.clone(),
                    // Only the excluded sentence's edit could be spelled.
                    occurrences: vec![Occurrence {
                        sentence: sentence(&rules, "dispatch"),
                        reach: Reach::Operand { path: "0.0".into() },
                    }],
                    sentences: entry.sentences.clone(),
                    judged: Judged::Refused {
                        reason: "not-judged".into(),
                        next: None,
                        detail: "could not spell the edit of wake".into(),
                    },
                }],
                ..DerivedList::default()
            }
        };
        let derived = Derived::Planned {
            obligations: &obligations,
            prepare: &prepare,
        };
        let (tier_one, status) = coverage_marked(&dir, &["--tier", "1"], derived, &["dispatch"]);
        assert_eq!(status, EXIT_YES, "{tier_one:#}");
        assert_eq!(tier_one["families"]["flips"]["obligations"], 1);
        assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 0);
        let (tier_two, status) = coverage_marked(&dir, &[], derived, &["dispatch"]);
        assert_eq!(status, EXIT_YES, "{tier_two:#}");
        assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 1);
        let family = &tier_two["families"]["flips"];
        assert_eq!(family["obligations"], 1, "{family:#}");
        assert_eq!(family["items"][0]["status"], "refused", "{family:#}");
        assert_eq!(
            family["not_generated"][0]["id"], "flip--excluded",
            "{family:#}"
        );
    }

    /// The id of [`d_flip`].
    const D: &str = "flip--dispatch+wake--H";

    /// Every family shares one static scope, which sets sentences aside, not flips. With
    /// `dispatch` marked a claim helper, its rules item is `claim-helper` although programs fire
    /// it, and is no obligation; the flip of `H`, which also changes `run`, `wake` and `halted`,
    /// stays an obligation of those, with only their occurrences, which the unreached deduction
    /// reads, and runs with all its edits; so does the flip of `H` in `dispatch` and `wake`
    /// alone, through its occurrence in `wake`. With `wake` marked as well, that flip changes
    /// only claim helpers and is moved to `not_generated` with reason `claim-helper` before any
    /// run, so it is neither counted nor run nor a target, under tier 2 and in tier 1's count,
    /// and a kill job of it is refused as an unknown mutation that says why it is not generated;
    /// the flip of `I`, which still changes `halted`, keeps its status with only that occurrence.
    #[test]
    #[ignore = "kink"]
    fn a_flip_of_a_claim_helper_is_not_generated_whatever_programs_did() {
        let dir = guards("claim-helper");
        let rules = baseline(&dir);
        let at = sentence(&rules, "dispatch");
        let at = json!({"module": at.module, "index": at.index});
        let list = DerivedList {
            entries: vec![h_flip(&rules), i_flip(&rules), d_flip(&rules)],
            ..DerivedList::default()
        };
        let ids = |family: &Value| -> Vec<String> {
            family["items"]
                .as_array()
                .unwrap()
                .iter()
                .map(|item| item["id"].as_str().unwrap().to_owned())
                .collect()
        };
        let occurrences = |document: &Value, id: &str| -> Vec<Value> {
            item(document, id)["occurrences"]
                .as_array()
                .unwrap()
                .iter()
                .map(|occurrence| occurrence["index"].clone())
                .collect()
        };
        let index = |label: &str| json!(sentence(&rules, label).index);

        let (document, status) = coverage_marked(&dir, &[], Derived::Flips(&list), &["dispatch"]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let helper = document["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["module"] == at["module"] && item["index"] == at["index"])
            .unwrap();
        assert_eq!(helper["status"], "claim-helper", "{helper:#}");
        assert_eq!(helper["obligation"], false, "{helper:#}");
        assert_ne!(helper["fired_by"], json!([]), "{helper:#}");
        let family = &document["families"]["flips"];
        assert_eq!(ids(family), [H, I, D], "{family:#}");
        assert_eq!(family["obligations"], 3, "{family:#}");
        assert_eq!(family["counts"]["not_generated"], 0, "{family:#}");
        assert_eq!(item(&document, H)["status"], "distinguished", "{family:#}");
        assert_eq!(
            occurrences(&document, H),
            [index("run"), index("wake"), index("halted")],
            "{family:#}"
        );
        assert_eq!(item(&document, I)["status"], "unreached", "{family:#}");
        assert_eq!(item(&document, D)["status"], "distinguished", "{family:#}");
        assert_eq!(occurrences(&document, D), [index("wake")], "{family:#}");

        let helpers = ["dispatch", "wake"];
        let (document, status) = coverage_marked(&dir, &[], Derived::Flips(&list), &helpers);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let family = &document["families"]["flips"];
        assert_eq!(ids(family), [H, I], "{family:#}");
        assert_eq!(item(&document, I)["status"], "unreached", "{family:#}");
        assert_eq!(occurrences(&document, I), [index("halted")], "{family:#}");
        assert_eq!(family["obligations"], 2, "{family:#}");
        assert_eq!(family["counts"]["not_generated"], 1, "{family:#}");
        let not = &family["not_generated"][0];
        assert_eq!(
            (&not["reason"], &not["id"], &not["sentences"]),
            (
                &json!("claim-helper"),
                &json!(D),
                &json!(["GUARDS.dispatch", "GUARDS.wake"])
            ),
            "{not:#}"
        );
        assert!(
            not["detail"].as_str().unwrap().starts_with(&format!(
                "`{D}` changes only sentences that are no obligation of any coverage family: \
                 GUARDS.dispatch (claim-helper), GUARDS.wake (claim-helper) (claim-helper: "
            )),
            "{not:#}"
        );
        assert!(target(&document, D).is_none(), "{document:#}");

        let (tier_one, status) =
            coverage_marked(&dir, &["--tier", "1"], Derived::Flips(&list), &helpers);
        assert_eq!(status, EXIT_YES, "{tier_one:#}");
        assert_eq!(tier_one["families"]["flips"]["obligations"], 2);

        fs::write(
            dir.join("TEMPLATES.toml"),
            "[[template]]\nid = \"t\"\nprogram = \"irq\"\n",
        )
        .unwrap();
        let mut refused = list.clone();
        let excluded = refused
            .entries
            .iter_mut()
            .find(|entry| entry.id == D)
            .unwrap();
        excluded.sentences = Some(
            excluded
                .occurrences
                .iter()
                .map(|occurrence| occurrence.sentence.clone())
                .collect(),
        );
        excluded.occurrences.clear();
        excluded.judged = Judged::Refused {
            reason: "not-judged".into(),
            next: None,
            detail: "could not spell the first edit".into(),
        };
        for list in [&list, &refused] {
            let command = FlowCommand::parse(
                "fuzz",
                CommandFiles {
                    templates: Some(dir.join("TEMPLATES.toml")),
                    ..CommandFiles::default()
                },
                &["--template", "t", "--kill", D]
                    .iter()
                    .map(|o| (*o).to_owned())
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            let manifest = FlowManifest::read(&dir.join("FLOW.toml"))
                .unwrap()
                .with_claim_helpers(
                    helpers
                        .iter()
                        .map(|label| ("GUARDS".to_owned(), (*label).to_owned())),
                );
            let front = FrontEnd {
                derived: Derived::Flips(list),
                ..FrontEnd::default()
            };
            let (fuzzed, status) = dispatch(manifest, command, front).unwrap();
            assert_eq!(status, EXIT_UNASKED, "{fuzzed:#}");
            let refusal = &fuzzed["job"]["refusal"];
            assert_eq!(refusal["reason"], "unknown-mutation", "{fuzzed:#}");
            assert!(
                refusal["detail"]
                    .as_str()
                    .unwrap()
                    .contains("it is not generated (claim-helper)"),
                "{fuzzed:#}"
            );
            assert!(fuzzed["template"].is_null(), "{fuzzed:#}");
            assert_eq!(fuzzed["job"]["flip"], false, "{fuzzed:#}");
        }
    }

    /// `text` with the `[[coverage.flip]]` row of `id` given `key = "value"` in place of its own (or
    /// added after its status).
    fn with_row_key(text: &str, id: &str, key: &str, value: &str) -> String {
        let start = text
            .find(&format!("\n[[coverage.flip]]\nid = \"{id}\"\n"))
            .unwrap_or_else(|| panic!("no row {id}: {text}"));
        let end = text[start + 1..]
            .find("\n[[coverage.flip]]")
            .map_or(text.len(), |at| start + 1 + at);
        let mut row = text[start..end]
            .lines()
            .filter(|line| !line.starts_with(&format!("{key} = ")))
            .collect::<Vec<_>>()
            .join("\n");
        row.push_str(&format!("\n{key} = \"{value}\"\n"));
        format!("{}{row}{}", &text[..start], &text[end..])
    }

    /// A distinguished flip's killer is the lock's while it still kills: `idle` recorded stays
    /// the killer although `irq` comes first in the search's order. A recorded killer that no
    /// longer kills (`write`) or is no longer in the corpus is replaced by the first killer in the
    /// search's order, the coverage witnesses first, and the lock is rewritten with it. A flip
    /// decided with no run keeps no killer. The lock is the `--output verdicts` rendering.
    #[test]
    #[ignore = "kink"]
    fn a_distinguished_flips_killer_is_the_recorded_one_while_it_kills() {
        let dir = guards("killer");
        let rules = baseline(&dir);
        let list = h_and_i(&rules);
        let lock = dir.join("kink.lock");
        let options = ["--lock", lock.to_str().unwrap()];
        let run = || {
            let (document, status) = coverage(&dir, &options, Derived::Flips(&list));
            assert_eq!(status, EXIT_YES, "{document:#}");
            document
        };

        // No record: the first killer in the search's order, and the lock is created.
        let first = run();
        let h = item(&first, H);
        assert_eq!(
            (&h["killer"], &h["recorded_killer"], &h["killer_change"]),
            (&json!("irq"), &Value::Null, &json!("no-record")),
            "{h:#}"
        );
        assert_eq!(first["lock"]["status"], "created", "{:#}", first["lock"]);
        let recorded = fs::read_to_string(&lock).unwrap();
        assert_eq!(recorded, verdicts(&first).unwrap());
        assert!(
            recorded.contains(&format!(
                "\n[[coverage.flip]]\nid = \"{H}\"\nnegates = \"H\"\nrules = [\n  \"rule:GUARDS.dispatch\",\n  \
                 \"rule:GUARDS.run\",\n  \"rule:GUARDS.wake\",\n  \"rule:GUARDS.halted\",\n]\n\
                 status = \"distinguished\"\nkiller = \"irq\"\n"
            )),
            "{recorded}"
        );

        // `idle` also distinguishes the mutant: recorded, it stays the killer, from the
        // one-program call over it, and the lock does not move.
        let idle = with_row_key(&recorded, H, "killer", "idle");
        fs::write(&lock, &idle).unwrap();
        let kept = run();
        let h = item(&kept, H);
        assert_eq!(
            (&h["killer"], &h["killer_source"], &h["killer_change"]),
            (&json!("idle"), &json!("record"), &Value::Null),
            "{h:#}"
        );
        assert_eq!(h["recorded_killer"], "idle");
        assert_eq!(kept["lock"]["status"], "unchanged", "{:#}", kept["lock"]);
        assert_eq!(fs::read_to_string(&lock).unwrap(), idle);

        // `write` never steps, so it does not distinguish the mutant; `gone` is no program.
        for (killer, change) in [("write", "no-longer-kills"), ("gone", "not-in-corpus")] {
            fs::write(&lock, with_row_key(&recorded, H, "killer", killer)).unwrap();
            let replaced = run();
            let h = item(&replaced, H);
            assert_eq!(
                (&h["killer"], &h["recorded_killer"], &h["killer_change"]),
                (&json!("irq"), &json!(killer), &json!(change)),
                "{h:#}"
            );
            assert_eq!(replaced["lock"]["status"], "written");
            assert_eq!(fs::read_to_string(&lock).unwrap(), recorded);
        }

        // A killer recorded for the unreached flip is not run, and the rendering names none.
        fs::write(&lock, with_row_key(&recorded, I, "killer", "irq")).unwrap();
        let unreached = run();
        let i = item(&unreached, I);
        assert_eq!(
            (
                &i["status"],
                &i["killer"],
                &i["recorded_killer"],
                &i["killer_change"]
            ),
            (
                &json!("unreached"),
                &Value::Null,
                &json!("irq"),
                &json!("not-run")
            ),
            "{i:#}"
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), recorded);
    }

    /// The lock is left as it is by a command that runs other settings than the manifest's:
    /// `--tier 1` (no flip runs) and a `--depth` other than `[coverage] depth`, which still reads
    /// the recorded killers. A refused specification leaves it too.
    #[test]
    #[ignore = "kink"]
    fn the_lock_is_unchanged_under_tier_one_and_another_depth() {
        let dir = guards("partial");
        let rules = baseline(&dir);
        let list = h_and_i(&rules);
        let lock = dir.join("kink.lock");
        let run = |extra: &[&str]| {
            let mut options = vec!["--lock", lock.to_str().unwrap()];
            options.extend_from_slice(extra);
            coverage(&dir, &options, Derived::Flips(&list))
        };
        // A lock recording `idle` as `H`'s killer, which a run with the manifest's settings would
        // keep but rewrite (its header and open obligations are a hand's).
        let text = format!(
            "schema = \"kink-flow-verdicts\"\n\n[coverage]\n\n\
             [[coverage.flip]]\nid = \"{H}\"\nstatus = \"distinguished\"\nkiller = \"idle\"\n"
        );
        fs::write(&lock, &text).unwrap();

        let (tier_one, status) = run(&["--tier", "1"]);
        assert_eq!(status, EXIT_YES, "{tier_one:#}");
        assert_eq!(
            (&tier_one["lock"]["status"], &tier_one["lock"]["reason"]),
            (&json!("not-written"), &json!("tier-1"))
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), text);

        // A refused specification (an `mcdc` name that selects no rule) leaves the lock.
        let manifest = dir.join("FLOW.toml");
        let original = fs::read_to_string(&manifest).unwrap();
        fs::write(
            &manifest,
            format!("{original}\n[coverage]\nmcdc = [\"GUARDS.nowhere\"]\n"),
        )
        .unwrap();
        let (refused, status) = run(&[]);
        assert_eq!(status, EXIT_UNASKED, "{refused:#}");
        assert_eq!(refused["spec"]["reason"], "mcdc-stale");
        assert_eq!(refused["lock"]["reason"], "refused");
        assert_eq!(fs::read_to_string(&lock).unwrap(), text);

        // `[coverage] depth = 2`, explored at `--depth 1`.
        fs::write(&manifest, format!("{original}\n[coverage]\ndepth = 2\n")).unwrap();
        let (explored, status) = run(&["--depth", "1"]);
        assert_eq!(status, EXIT_YES, "{explored:#}");
        assert_eq!(explored["settings"]["depth"], 1);
        assert_eq!(
            (&explored["lock"]["status"], &explored["lock"]["reason"]),
            (&json!("not-written"), &json!("depth"))
        );
        let h = item(&explored, H);
        assert_eq!(
            (&h["killer"], &h["killer_change"]),
            (&json!("idle"), &Value::Null)
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), text);
    }

    /// `--locked` writes nothing: an absent lock, or one the command would change, is a finding
    /// (exit 1, `stale`), and each change is named, as `kink-flow` prints it on stderr: a flip's
    /// killer and status, an obligation that is no longer open, and a header from another Z3
    /// build, which is stale although every row agrees. An unchanged lock gives the statuses'
    /// exit.
    #[test]
    #[ignore = "kink"]
    fn locked_names_each_change_and_exits_one() {
        let dir = guards("locked");
        let rules = baseline(&dir);
        let list = h_and_i(&rules);
        let lock = dir.join("kink.lock");
        let path = lock.to_str().unwrap();
        let run = |locked: bool| {
            let mut options = vec!["--lock", path];
            if locked {
                options.push("--locked");
            }
            coverage(&dir, &options, Derived::Flips(&list))
        };
        let (absent, status) = run(true);
        assert_eq!(status, EXIT_NO, "{absent:#}");
        assert_eq!(
            (&absent["lock"]["status"], &absent["lock"]["header"]),
            (&json!("stale"), &json!(true))
        );
        assert!(!lock.exists());
        let (written, status) = run(false);
        assert_eq!(status, EXIT_YES, "{written:#}");
        let recorded = fs::read_to_string(&lock).unwrap();
        let (unchanged, status) = run(true);
        assert_eq!(status, EXIT_YES, "{unchanged:#}");
        assert_eq!(unchanged["lock"]["status"], "unchanged");
        assert_eq!(unchanged["lock"]["changes"], json!([]));
        assert_eq!(unchanged["lock"]["open_changes"], json!([]));

        let edited = with_row_key(&recorded, H, "killer", "gone");
        let edited = with_row_key(&edited, I, "status", "distinguished");
        let edited = edited.replacen(
            "\n[coverage.rules]\nopen = [\n",
            "\n[coverage.rules]\nopen = [\n  \"rule:gone\",\n",
            1,
        );
        assert!(edited.contains("\"rule:gone\""), "{edited}");
        fs::write(&lock, &edited).unwrap();
        let (stale, status) = run(true);
        assert_eq!(status, EXIT_NO, "{stale:#}");
        assert_eq!(stale["lock"]["status"], "stale");
        assert_eq!(stale["lock"]["header"], false, "{:#}", stale["lock"]);
        assert_eq!(
            stale["lock"]["open_changes"],
            json!([{"family": "rules", "obligation": "rule:gone", "recorded": "open", "now": null}])
        );
        assert_eq!(
            stale_lines(&stale),
            [
                format!("{path}: rules: rule:gone is no longer open"),
                format!("{path}: {H}: killer gone -> irq (gone: not-in-corpus)"),
                format!("{path}: {I}: distinguished -> unreached"),
            ]
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), edited);

        // A lock recorded on another Z3 build differs in its header alone, and each moved build
        // line is named. Under the Z3 profile the rendering names the build (`z3_version`, and
        // `z3_library_sha256` where the build knows its library); without it, it names none, so
        // the recorded line is one the rendering does not have.
        let other_build = match recorded
            .lines()
            .find(|line| line.starts_with("z3_library_sha256 = "))
        {
            Some(line) => recorded.replacen(line, "z3_library_sha256 = \"another-build\"", 1),
            None => recorded.replacen(
                "\nprofile = ",
                "\nz3_library_sha256 = \"another-build\"\nprofile = ",
                1,
            ),
        };
        assert_ne!(other_build, recorded);
        fs::write(&lock, &other_build).unwrap();
        let (stale, status) = run(true);
        assert_eq!(status, EXIT_NO, "{stale:#}");
        assert_eq!(
            (&stale["lock"]["status"], &stale["lock"]["header"]),
            (&json!("stale"), &json!(true))
        );
        assert_eq!(stale["lock"]["changes"], json!([]));
        assert_eq!(stale["lock"]["open_changes"], json!([]));
        let header_changes = stale["lock"]["header_changes"].as_array().unwrap();
        assert_eq!(header_changes.len(), 1, "{:#}", stale["lock"]);
        assert_eq!(header_changes[0]["key"], "z3_library_sha256");
        assert_eq!(header_changes[0]["recorded"], "another-build");
        let lines = stale_lines(&stale);
        assert_eq!(lines.len(), 1, "{lines:#?}");
        assert!(
            lines[0].starts_with(&format!(
                "{path}: [coverage] z3_library_sha256 differs: recorded \"another-build\", now "
            )) && lines[0].ends_with(" (another Z3 build)"),
            "{lines:#?}"
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), other_build);

        // The binary names each change on stderr: kink-flow's own front end derives no flips,
        // so the recorded flips would be removed.
        fs::write(&lock, &recorded).unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_kink-flow"))
            .args(["coverage", "FLOW.toml", "--lock", "kink.lock", "--locked"])
            .current_dir(&dir)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(i32::from(EXIT_NO)));
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(
            stderr.contains(&format!(
                "kink-flow: kink.lock: {H}: removed, was distinguished"
            )),
            "{stderr}"
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), recorded);
    }

    /// A definition whose `go N` prints `N` below 10 (`small`) and from 10 on moves to
    /// `later(N)` (`large`), where no rule applies and the end `unsupported` holds, its reason
    /// `ticket`. `large` tests `I >=Int 0` before `I >=Int 10`, so every run of `go N` with `N`
    /// at least 0 reaches that atom true.
    const GATE_K: &str = r#"
module GATE-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "go" Int [symbol(go)]
endmodule

module GATE
  imports GATE-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports STRING
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  syntax KItem ::= later(Int) [symbol(later)]

  rule [small]: <k> go I => .K ... </k> <out> _ => I </out> requires I <Int 10
  rule [large]: <k> go I => later(I) ... </k> requires I >=Int 0 andThenBool I >=Int 10

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= unsupported(TCell) [function, total, symbol(unsupported)]
  rule unsupported(<T> <k> later(_) </k> _:OutCell </T>) => true
  rule unsupported(_) => false [owise]

  syntax String ::= ticket(TCell) [function, symbol(ticket)]
  rule ticket(<T> <k> later(I) </k> _:OutCell </T>) => "KK-" +String Int2String(I)
endmodule
"#;

    /// The flow of `GATE_K` for one test: `low` (`go 3`, finished) and `high` (`go 12`, at
    /// `unsupported`), with `unsupported` declared incomplete where `incomplete` holds and a
    /// plain refused end otherwise.
    fn gate(test: &str, incomplete: bool) -> PathBuf {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("kink-flow-coverage-flips-{}", std::process::id()))
            .join(test)
            .join("gate");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("gate.k"), GATE_K).unwrap();
        fs::write(
            dir.join("FLOW.toml"),
            format!(
                "[spec]\nentry = \"gate.k\"\nmain_module = \"GATE\"\n\
                 syntax_module = \"GATE-SYNTAX\"\n\n\
                 [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                 [[end]]\nclass = \"refused\"\nfunction = \"unsupported\"\n\
                 reason = \"ticket\"\nincomplete = {incomplete}\n\n\
                 [[program]]\nid = \"low\"\ntext = \"go 3\"\n\n\
                 [[program]]\nid = \"high\"\ntext = \"go 12\"\n"
            ),
        )
        .unwrap();
        dir
    }

    /// A program whose run ends at an end the flow declares incomplete kills no flip in
    /// `coverage`: the flip of `I >=Int 0` in `large` leaves `go 3` printing 3 (`small` still
    /// applies, `large` still does not) and leaves `go 12` at `go 12` with no rule (neither
    /// applies), so only `high` tells the mutant apart. With `unsupported` declared incomplete,
    /// `high` covers nothing: the atom is reached by `low` alone, so the flip runs, and the search
    /// asks only `low`, which agrees: `undistinguished`, no killer. With the same end a plain
    /// refused one, `high` reaches the atom too and kills the flip: `distinguished` by `high`.
    #[test]
    #[ignore = "kink"]
    fn a_program_at_an_incomplete_end_distinguishes_no_flip() {
        const FLIP: &str = "flip--large--I>=Int0";
        for (incomplete, reached_by, status, killer) in [
            (true, json!(["low"]), "undistinguished", Value::Null),
            (
                false,
                json!(["low", "high"]),
                "distinguished",
                json!("high"),
            ),
        ] {
            let dir = gate(&format!("incomplete-{incomplete}"), incomplete);
            let rules = baseline(&dir);
            let list = DerivedList {
                entries: vec![flip(
                    &rules,
                    FLIP,
                    "I >=Int 0",
                    vec![edit(
                        "large",
                        "I >=Int 0 andThenBool",
                        "notBool (I >=Int 0) andThenBool",
                    )],
                    &[("large", "0.0")],
                )],
                ..DerivedList::default()
            };
            let (document, code) = coverage(&dir, &[], Derived::Flips(&list));
            let high = document["programs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["id"] == "high")
                .unwrap_or_else(|| panic!("{document:#}"));
            assert_eq!(
                high.get("incomplete").is_some(),
                incomplete,
                "{incomplete}: {high:#}"
            );
            let flip = item(&document, FLIP);
            let occurrence = &flip["occurrences"][0];
            assert_eq!(
                json!([
                    &occurrence["unplaced"],
                    &occurrence["reached_by"],
                    &occurrence["undecided_by"]
                ]),
                json!([null, reached_by, []]),
                "{incomplete}: {flip:#}"
            );
            assert_eq!(
                json!([&flip["status"], &flip["killer"]]),
                json!([status, killer]),
                "{incomplete}: {flip:#}"
            );
            assert!(flip["live_runs"].as_u64().unwrap() >= 1, "{flip:#}");
            assert_eq!(
                document["families"]["flips"]["counts"][status], 1,
                "{incomplete}: {document:#}"
            );
            assert_eq!(code, EXIT_YES, "{incomplete}: {document:#}");
        }
    }

    /// A front-end-refused flip that has no resolved occurrences (e.g. spelling failed before
    /// occurrences were placed) still populates `item["sentences"]` and `verdicts`'s
    /// `rules = [...]` from its `DerivedEntry::sentences`, while preserving `detail`.
    #[test]
    #[ignore = "kink"]
    fn refused_flip_preserves_sentences_rules_and_detail_even_without_occurrences() {
        let dir = guards("refused-sentences-preserved");
        let (base_doc, base_status) = coverage(&dir, &["--tier", "1"], Derived::default());
        assert_eq!(base_status, EXIT_YES, "{base_doc:#}");
        let wake = sentence(&base_doc, "wake");
        let list = DerivedList {
            entries: vec![DerivedEntry {
                id: "flip--wake--unspelled".into(),
                operator: "flip".into(),
                text: "X >Int 0".into(),
                atom: json!({"kind": "boolean", "head": "IntGreater", "rust": "X >Int 0"}),
                occurrences: Vec::new(),
                sentences: Some(vec![wake.clone()]),
                judged: Judged::Refused {
                    reason: "not-judged".into(),
                    next: Some("fix the speller".into()),
                    detail: "kink-flow read rule `wake` but could not slice its source text".into(),
                },
            }],
            not_generated: Vec::new(),
            none: None,
        };
        let (doc, status) = coverage(&dir, &[], Derived::Flips(&list));
        assert_eq!(status, EXIT_YES, "{doc:#}");
        let item = &doc["families"]["flips"]["items"][0];
        assert_eq!(item["status"], "refused", "{item:#}");
        assert_eq!(item["reason"], "not-judged", "{item:#}");
        assert_eq!(
            item["detail"], "kink-flow read rule `wake` but could not slice its source text",
            "{item:#}"
        );
        let sentences = item["sentences"].as_array().unwrap();
        assert_eq!(sentences.len(), 1, "{item:#}");
        let rule_id = sentences[0]["rule"].as_str().unwrap();
        let rendered = verdicts(&doc).unwrap();
        assert!(
            rendered.contains(&format!("rules = [\n  \"{rule_id}\",\n]")),
            "expected non-empty rules in verdicts:\n{rendered}"
        );
        assert!(
            rendered.contains("negates = \"X >Int 0\""),
            "expected Rust-spelled negates in verdicts:\n{rendered}"
        );
        let text = kink_flow::coverage::text(&doc).unwrap();
        assert!(
            text.contains("kink-flow read rule `wake` but could not slice its source text"),
            "expected detail in text output:\n{text}"
        );
        // Re-running `coverage::derive` on an already-derived document is idempotent.
        let mut rederived = doc.clone();
        kink_flow::coverage::derive(&mut rederived, &kink_flow::KinkFlowSpelling);
        assert_eq!(
            rederived["families"]["flips"]["items"][0]["sentences"],
            doc["families"]["flips"]["items"][0]["sentences"],
            "{rederived:#}"
        );

        // Multi-sentence refused flip with partial occurrences (one sentence placed in
        // `occurrences`, one only in `sentences`) preserves BOTH rules in `item["sentences"]` and
        // `verdicts`, while an out-of-scope (claim-helper) sentence in `entry.sentences` is
        // stripped and never leaks.
        let halted = sentence(&base_doc, "halted");
        let low = sentence(&base_doc, "low");
        let multi = DerivedList {
            entries: vec![DerivedEntry {
                id: "flip--multi--partial".into(),
                operator: "flip".into(),
                text: "X >Int 0".into(),
                atom: json!({"kind": "boolean", "head": "IntGreater", "rust": "X >Int 0"}),
                occurrences: vec![Occurrence {
                    sentence: wake.clone(),
                    reach: Reach::Match,
                }],
                sentences: Some(vec![wake, low, halted]),
                judged: Judged::Refused {
                    reason: "not-judged".into(),
                    next: Some("fix the speller".into()),
                    detail: "second sentence could not be spelled".into(),
                },
            }],
            not_generated: Vec::new(),
            none: None,
        };
        let (scoped_doc, scoped_status) =
            coverage_marked(&dir, &[], Derived::Flips(&multi), &["halted"]);
        assert_eq!(scoped_status, EXIT_YES, "{scoped_doc:#}");
        let scoped_item = &scoped_doc["families"]["flips"]["items"][0];
        let scoped_rules = scoped_item["sentences"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["label"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert!(
            scoped_rules.iter().any(|l| l.ends_with("wake")),
            "expected wake in sentences: {scoped_rules:?}"
        );
        assert!(
            scoped_rules.iter().any(|l| l.ends_with("low")),
            "expected unplaced in-scope sibling `low` in sentences: {scoped_rules:?}"
        );
        assert!(
            !scoped_rules.iter().any(|l| l.ends_with("halted")),
            "excluded claim-helper `halted` must not leak into sentences: {scoped_rules:?}"
        );
    }
}

/// `fuzz --kill FLIP` where no list holds the id: a flip the front end's judge refused is refused
/// at stage `mutation` with the judge's reason and next step, and an id that is no derived flip
/// either names what the list and the derived flips hold; kink-flow's own front end derives none
/// and says why. None of these reads a template's program, so nothing runs.
#[test]
fn a_kill_job_of_a_refused_or_unknown_flip_is_refused() {
    let dir = guards("fuzz-derived");
    fs::write(
        dir.join("TEMPLATES.toml"),
        "[[template]]\nid = \"t\"\nprogram = \"irq\"\n",
    )
    .unwrap();
    let list = DerivedList {
        entries: vec![DerivedEntry {
            id: "flip--wake--I".to_owned(),
            operator: "flip".to_owned(),
            text: "I".to_owned(),
            atom: json!({"kind": "boolean", "head": "I"}),
            occurrences: Vec::new(),
            sentences: None,
            judged: Judged::Refused {
                reason: "not-judged".to_owned(),
                next: Some("report the flip".to_owned()),
                detail: "the edit is not read back".to_owned(),
            },
        }],
        not_generated: vec![json!({"reason": "claim-helper", "id": "flip--gone",
                                    "detail": "it changes a claim helper"})],
        none: None,
    };
    let fuzz = |id: &str, derived: Derived<'_>| {
        let command = FlowCommand::parse(
            "fuzz",
            CommandFiles {
                templates: Some(dir.join("TEMPLATES.toml")),
                ..CommandFiles::default()
            },
            &["--template", "t", "--kill", id]
                .iter()
                .map(|o| (*o).to_owned())
                .collect::<Vec<_>>(),
        )
        .unwrap();
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let front = FrontEnd {
            derived,
            ..FrontEnd::default()
        };
        dispatch(manifest, command, front).expect("the command's thread does not panic")
    };
    let (document, status) = fuzz("flip--wake--I", Derived::Flips(&list));
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{document:#}");
    let job = &document["job"];
    assert_eq!(
        (&job["kind"], &job["flip"], &job["status"], &job["outcome"]),
        (
            &json!("kill"),
            &json!(true),
            &json!("refused"),
            &json!("refused")
        ),
        "{document:#}"
    );
    assert_eq!(job["refusal"]["stage"], "mutation", "{document:#}");
    assert_eq!(job["refusal"]["reason"], "not-judged", "{document:#}");
    assert_eq!(
        job["refusal"]["detail"], "the edit is not read back",
        "{document:#}"
    );
    assert!(
        document["action"]
            .as_str()
            .unwrap()
            .ends_with(": report the flip"),
        "{document:#}"
    );
    assert!(document["template"].is_null(), "{document:#}");

    let (document, _) = fuzz("flip--nope", Derived::Flips(&list));
    assert_eq!(document["job"]["flip"], false, "{document:#}");
    assert_eq!(
        document["job"]["refusal"]["reason"], "unknown-mutation",
        "{document:#}"
    );
    assert_eq!(
        document["job"]["refusal"]["detail"],
        "no condition flip the front end derives has this id (1 flip)",
        "{document:#}"
    );
    let (document, _) = fuzz("flip--gone", Derived::Flips(&list));
    assert_eq!(
        document["job"]["refusal"]["detail"],
        "no condition flip the front end derives has this id (1 flip): it is not generated \
         (claim-helper): it changes a claim helper",
        "{document:#}"
    );
    let (document, _) = fuzz("flip--nope", Derived::default());
    assert_eq!(
        document["job"]["refusal"]["detail"],
        format!("no flip has this id: {}", kink_flow::flips::DERIVES_NONE),
        "{document:#}"
    );

    // A refused flip with no addresses needs no admission. A placeable flip needs the admitted
    // specification for scope, so an admission failure must show up as a specification refusal.
    fs::remove_file(dir.join("guards.k")).unwrap();
    let (document, status) = fuzz("flip--wake--I", Derived::Flips(&list));
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(
        document["job"]["refusal"]["reason"], "not-judged",
        "{document:#}"
    );
    assert!(document["spec"].is_null(), "{document:#}");
    assert_eq!(
        document["action"],
        "no mutant stands for a refused flip: report the flip"
    );

    let mut list = list;
    list.entries[0].sentences = Some(vec![SentenceRef {
        module: "GUARDS".into(),
        index: 0,
    }]);
    let (document, status) = fuzz("flip--wake--I", Derived::Flips(&list));
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(document["spec"]["stage"], "spec", "{document:#}");
    assert_eq!(document["job"]["refusal"], document["spec"], "{document:#}");
    assert!(
        document["action"]
            .as_str()
            .unwrap()
            .starts_with("fix the specification"),
        "{document:#}"
    );
}

/// End-to-end `[[coverage.pending]]` on the real `overlap` fixture (whose widened `pos` equation
/// produces a real k-rust `consistency-open` refusal):
/// - Valid `[[coverage.pending]]` on the `consistency-open` flip exits 0 under `coverage`,
///   `coverage --lock`, `coverage --lock --locked`, and `coverage --tier 1`, leaves the flip
///   `refused` / `consistency-open` outside `counted`, and writes the exact same `kink.lock` bytes
///   as without `[[coverage.pending]]`.
/// - A stale flip id is refused (`pending-stale`, exit 2) under both tier 1 and tier 2 / `--locked`.
/// - A `[[coverage.pending]]` on a flip that gets a verdict (`distinguished`) lapses (exit 1)
///   under both plain `coverage` and `coverage --locked`.
/// - A `[[coverage.pending]]` on a flip whose refusal reason is not `consistency-open`
///   (`not-judged` or `inconsistent-mutant`) fails (`not-pending`, exit 1) under both plain
///   `coverage` and `coverage --locked`.
#[test]
fn coverage_pending_tracks_consistency_open_flips_and_fails_on_stale_lapse_or_reason_change() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-coverage-pending-{}", std::process::id()))
        .join("overlap");
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow("overlap"), &dir);

    let flow_path = dir.join("FLOW.toml");
    let base_flow = fs::read_to_string(&flow_path).unwrap();
    let write_flow = |extra: &str| {
        fs::write(&flow_path, format!("{base_flow}\n{extra}")).unwrap();
    };

    // Baseline tier-1 run to get exact SentenceRefs for `pos` and `neg`.
    let (base_doc, base_status) = coverage(&dir, &["--tier", "1"], Derived::default());
    assert_eq!(base_status, EXIT_YES, "{base_doc:#}");

    let open_flip = flip(
        &base_doc,
        "flip--pos--widened",
        "I >=Int 0",
        vec![edit("pos", "I >=Int 0", "I >=Int -5")],
        &[("pos", "0")],
    );
    let killed_flip = flip(
        &base_doc,
        "flip--pos+neg--IntLess",
        "I <Int 0",
        vec![
            edit("pos", "I >=Int 0", "I <Int 0"),
            edit("neg", "I <Int 0", "I >=Int 0"),
        ],
        &[("pos", "0"), ("neg", "0")],
    );
    let not_judged_flip = DerivedEntry {
        id: "flip--pos--not-judged".into(),
        operator: "flip".into(),
        text: "I >=Int 0".into(),
        atom: json!({"kind": "boolean", "head": "I >=Int 0"}),
        occurrences: vec![Occurrence {
            sentence: sentence(&base_doc, "pos"),
            reach: Reach::Operand { path: "0".into() },
        }],
        sentences: None,
        judged: Judged::Refused {
            reason: "not-judged".into(),
            next: Some("report the flip".into()),
            detail: "synthetic front-end refusal".into(),
        },
    };
    let inconsistent_flip = flip(
        &base_doc,
        "flip--pos--inconsistent",
        "I >=Int 0",
        vec![
            edit("pos", "requires I >=Int 0", ""),
            edit("neg", "requires I <Int 0", ""),
        ],
        &[("pos", "0")],
    );
    let list = DerivedList {
        entries: vec![open_flip, killed_flip, not_judged_flip, inconsistent_flip],
        not_generated: Vec::new(),
        none: None,
    };

    // 1. Without `[[coverage.pending]]`: write `kink.lock` to capture baseline lock bytes.
    let lock_path = dir.join("kink.lock");
    let lock_str = lock_path.to_str().unwrap();
    let (plain, status) = coverage(&dir, &["--lock", lock_str], Derived::Flips(&list));
    assert_eq!(status, EXIT_YES, "{plain:#}");
    assert!(plain["families"]["flips"].get("pending").is_none());
    let plain_lock = fs::read_to_string(&lock_path).unwrap();

    // 2. With valid `[[coverage.pending]]` on the `consistency-open` flip:
    //    exits 0 under `--lock`, `--lock --locked`, `--tier 1`, `Derived::Planned`,
    //    `Derived::Unjudged` under `--tier 2`, and `admit`, and lock bytes are identical!
    write_flow(
        "[[coverage.pending]]\n\
         flip = \"flip--pos--widened\"\n\
         ticket = \"KR-OPEN-1\"\n\
         reason = \"pos/neg overlap is left ConditionOpen by the solver-free checker\"\n",
    );
    let (doc, status) = coverage(&dir, &["--lock", lock_str], Derived::Flips(&list));
    assert_eq!(status, EXIT_YES, "{doc:#}");
    assert_eq!(fs::read_to_string(&lock_path).unwrap(), plain_lock);
    let flips = &doc["families"]["flips"];
    assert_eq!(flips["counted"], 1, "{flips:#}");
    assert_eq!(flips["counts"]["refused"], 3, "{flips:#}");
    assert_eq!(flips["counts"]["distinguished"], 1, "{flips:#}");
    assert_eq!(
        flips["pending"],
        json!({
            "count": 1,
            "rows": [{"id": "flip--pos--widened", "ticket": "KR-OPEN-1"}],
            "lapsed": [],
            "not_pending": [],
        })
    );
    let open_item = &flips["items"][0];
    assert_eq!(open_item["status"], "refused");
    assert_eq!(open_item["kink_status"], "not-admitted");
    assert_eq!(open_item["reason"], "consistency-open");
    assert_eq!(open_item["pending"]["outcome"], "pending");

    let (locked, status) = coverage(
        &dir,
        &["--lock", lock_str, "--locked"],
        Derived::Flips(&list),
    );
    assert_eq!(status, EXIT_YES, "{locked:#}");
    assert_eq!(locked["lock"]["status"], "unchanged");

    let unjudged = DerivedList {
        entries: list
            .entries
            .iter()
            .map(|entry| DerivedEntry {
                id: entry.id.clone(),
                operator: entry.operator.clone(),
                text: entry.text.clone(),
                atom: entry.atom.clone(),
                occurrences: entry.occurrences.clone(),
                sentences: entry.sentences.clone(),
                judged: (),
            })
            .collect(),
        not_generated: Vec::new(),
        none: None,
    };

    // Valid under `--tier 1`, under `Derived::Unjudged` with `--tier 2`, and under
    // `Derived::Planned`.
    let (tier1, status) = coverage(&dir, &["--tier", "1"], Derived::Unjudged(&unjudged));
    assert_eq!(status, EXIT_YES, "{tier1:#}");
    assert!(tier1["families"]["flips"].get("pending").is_none());

    let (unjudged_t2, status) = coverage(&dir, &[], Derived::Unjudged(&unjudged));
    assert_eq!(status, EXIT_YES, "{unjudged_t2:#}");
    assert_eq!(unjudged_t2["families"]["flips"]["run"], false);
    assert!(unjudged_t2["families"]["flips"].get("pending").is_none());

    let planned_list = list.clone();
    let prepare = |_: &FlowManifest, _: &DerivedList<()>| planned_list.clone();
    let (planned_ok, status) = coverage(
        &dir,
        &[],
        Derived::Planned {
            obligations: &unjudged,
            prepare: &prepare,
        },
    );
    assert_eq!(status, EXIT_YES, "{planned_ok:#}");
    assert_eq!(planned_ok["families"]["flips"]["pending"]["count"], 1);

    // `Derived::None` refuses `[[coverage.pending]]` with `pending-stale` and includes the
    // front end's reason.
    let (none_refused, status) = coverage(&dir, &[], Derived::default());
    assert_eq!(status, EXIT_UNASKED, "{none_refused:#}");
    assert_eq!(none_refused["spec"]["reason"], "pending-stale");
    assert!(
        none_refused["spec"]["detail"]
            .as_str()
            .unwrap()
            .contains(kink_flow::flips::DERIVES_NONE),
        "{none_refused:#}"
    );

    // `admit` runs tier-1 coverage without deriving flips and must NOT be broken by
    // `[[coverage.pending]]` in `FLOW.toml`.
    let candidate = dir.join("candidate.toml");
    fs::write(&candidate, "[inputs]\nPGM = \"sgn(2)\"\n").unwrap();
    let admit_cmd = FlowCommand::parse(
        "admit",
        CommandFiles::default(),
        &[candidate.to_str().unwrap().to_owned()],
    )
    .unwrap();
    let admit_manifest = FlowManifest::read(&flow_path).unwrap();
    let (admit_doc, admit_status) =
        dispatch(admit_manifest, admit_cmd, FrontEnd::default()).unwrap();
    assert_ne!(admit_status, EXIT_UNASKED, "{admit_doc:#}");
    assert_eq!(admit_doc["spec"]["outcome"], "admitted", "{admit_doc:#}");
    assert!(
        admit_doc["candidates"][0]["newly_discharged"]
            .as_array()
            .is_some_and(|items| items.iter().any(|item| item["item"] == "rule:OVERLAP.pos")),
        "{admit_doc:#}"
    );

    // 3. Stale flip id: refused (`pending-stale`, exit 2) under `--locked`, `--tier 1`, and
    //    `Derived::Planned` (failing fast before `prepare` is invoked).
    write_flow(
        "[[coverage.pending]]\n\
         flip = \"flip--does-not-exist\"\n\
         ticket = \"KR-STALE\"\n\
         reason = \"renamed rule\"\n",
    );
    let (stale, status) = coverage(
        &dir,
        &["--lock", lock_str, "--locked"],
        Derived::Flips(&list),
    );
    assert_eq!(status, EXIT_UNASKED, "{stale:#}");
    assert_eq!(stale["spec"]["stage"], "coverage");
    assert_eq!(stale["spec"]["reason"], "pending-stale");
    assert_eq!(fs::read_to_string(&lock_path).unwrap(), plain_lock);

    let (stale_t1, status) = coverage(&dir, &["--tier", "1"], Derived::Unjudged(&unjudged));
    assert_eq!(status, EXIT_UNASKED, "{stale_t1:#}");
    assert_eq!(stale_t1["spec"]["reason"], "pending-stale");

    let prepare_panics = |_: &FlowManifest, _: &DerivedList<()>| -> DerivedList {
        panic!("stale_pending must fail fast before prepare runs");
    };
    let (stale_planned, status) = coverage(
        &dir,
        &[],
        Derived::Planned {
            obligations: &unjudged,
            prepare: &prepare_panics,
        },
    );
    assert_eq!(status, EXIT_UNASKED, "{stale_planned:#}");
    assert_eq!(stale_planned["spec"]["reason"], "pending-stale");

    // 4. Lapsed: `[[coverage.pending]]` naming the distinguished flip exits 1 under both plain
    //    `coverage` and `coverage --locked` (even though the lock itself is unchanged).
    write_flow(
        "[[coverage.pending]]\n\
         flip = \"flip--pos+neg--IntLess\"\n\
         ticket = \"KR-LANDED\"\n\
         reason = \"used to be consistency-open\"\n",
    );
    for args in [&[][..], &["--lock", lock_str, "--locked"][..]] {
        let (lapsed, status) = coverage(&dir, args, Derived::Flips(&list));
        assert_eq!(status, EXIT_NO, "{args:?}: {lapsed:#}");
        assert_eq!(
            lapsed["families"]["flips"]["pending"]["lapsed"],
            json!([{"id": "flip--pos+neg--IntLess", "ticket": "KR-LANDED", "status": "distinguished"}])
        );
        let lines = kink_flow::report::expectation_lines(&lapsed);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].contains("KR-LANDED"), "{lines:?}");
    }

    // 5. Changed refusal reason: `[[coverage.pending]]` naming either a `not-judged` front-end
    //    refusal or a real `inconsistent-mutant` refusal fails (`not-pending`, exit 1) under both
    //    plain `coverage` and `coverage --locked`.
    for (flip_id, expected_reason) in [
        ("flip--pos--not-judged", "not-judged"),
        ("flip--pos--inconsistent", "inconsistent-mutant"),
    ] {
        write_flow(&format!(
            "[[coverage.pending]]\n\
             flip = \"{flip_id}\"\n\
             ticket = \"KR-DRIFT\"\n\
             reason = \"thought it was consistency-open\"\n"
        ));
        for args in [&[][..], &["--lock", lock_str, "--locked"][..]] {
            let (drift, status) = coverage(&dir, args, Derived::Flips(&list));
            assert_eq!(status, EXIT_NO, "{flip_id} {args:?}: {drift:#}");
            assert_eq!(
                drift["families"]["flips"]["pending"]["not_pending"],
                json!([{
                    "id": flip_id,
                    "ticket": "KR-DRIFT",
                    "status": "refused",
                    "reason": expected_reason,
                }])
            );
            let lines = kink_flow::report::expectation_lines(&drift);
            assert_eq!(lines.len(), 1, "{lines:?}");
            assert!(
                lines[0].contains(&format!("refused ({expected_reason})")),
                "{lines:?}"
            );
        }
    }
}

/// `--output summary-json` compacts coverage documents to O(open obligations + anomalies):
/// omits covered and non-obligation items (recording `omitted_items`), collapses
/// `flips.not_generated` to per-reason `not_generated_counts`, filters top-level `programs` to
/// anomalous entries with `programs_summary`, and strips witness arrays on kept items while
/// preserving structured `summary`, family `counts`, `targets`, and `lock`.
#[test]
fn summary_json_compacts_witnesses_and_preserves_structure() {
    let dir = guards("summary-json");
    let rules = baseline(&dir);
    let list = h_and_i(&rules);
    let (full, status) = coverage(&dir, &[], Derived::Flips(&list));
    assert_eq!(status, EXIT_YES, "{full:#}");
    assert_eq!(
        kink_flow::report::render(&full),
        kink_flow::report::render_owned(full.clone()),
        "render_owned must match render byte-for-byte"
    );

    // Parse `--output summary-json` via FlowCommand to verify CLI wiring too, and ensure other
    // verbs reject it cleanly.
    let parsed = kink_flow::FlowCommand::parse(
        "coverage",
        kink_flow::CommandFiles::default(),
        &["--output".into(), "summary-json".into()],
    )
    .expect("coverage accepts --output summary-json");
    assert_eq!(parsed.output(), kink_flow::OutputFormat::SummaryJson);
    for other_verb in ["run", "compare", "prune", "report", "accept"] {
        assert!(
            kink_flow::FlowCommand::parse(
                other_verb,
                kink_flow::CommandFiles::default(),
                &["--output".into(), "summary-json".into()],
            )
            .is_err(),
            "{other_verb} must reject --output summary-json"
        );
    }

    let mut compact = full.clone();
    kink_flow::coverage::compact(&mut compact);
    assert_eq!(compact["summary"], full["summary"]);
    assert_eq!(compact["lock"], full["lock"]);

    // Top-level `programs`: clean comparable programs omitted, totals in `programs_summary`.
    let full_programs = full["programs"].as_array().unwrap();
    let compact_programs = compact["programs"].as_array().unwrap();
    assert!(compact_programs.is_empty(), "{compact_programs:#?}");
    assert_eq!(
        compact["programs_summary"],
        json!({
            "total": full_programs.len(),
            "comparable": full_programs.len(),
            "omitted": full_programs.len(),
        })
    );

    let find_full = |family: &str, id: &Value| {
        full["families"][family]["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| &item["id"] == id)
            .unwrap_or_else(|| panic!("missing {family} item {id} in full doc"))
    };

    // Rules family: covered/non-obligation items omitted; kept items strip witness arrays.
    assert_eq!(
        compact["families"]["rules"]["counts"],
        full["families"]["rules"]["counts"]
    );
    let full_rules = full["families"]["rules"]["items"].as_array().unwrap();
    let compact_rules = compact["families"]["rules"]["items"].as_array().unwrap();
    let omitted_rules = compact["families"]["rules"]["omitted_items"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(compact_rules.len() + omitted_rules, full_rules.len());
    assert!(omitted_rules > 0, "expected fired rules to be omitted");
    for compact_item in compact_rules {
        let full_item = find_full("rules", &compact_item["id"]);
        assert_eq!(compact_item["status"], full_item["status"]);
        assert_ne!(compact_item["status"], "fired");
        assert!(compact_item.get("matched_by").is_none());
        assert!(compact_item.get("fired_by").is_none());
        assert!(compact_item.get("guard").is_none());
        assert!(compact_item.get("binders").is_none());
        assert!(compact_item.get("uncounted").is_none());
        assert!(compact_item.get("touched_only_by").is_none());
        assert_eq!(
            compact_item["matched_by_count"],
            json!(full_item["matched_by"].as_array().unwrap().len())
        );
        assert_eq!(
            compact_item["fired_by_count"],
            json!(full_item["fired_by"].as_array().unwrap().len())
        );
    }

    // Requirements family: covered items omitted; kept items replace arrays with `*_count`.
    assert_eq!(
        compact["families"]["requirements"]["counts"],
        full["families"]["requirements"]["counts"]
    );
    let full_reqs = full["families"]["requirements"]["items"].as_array().unwrap();
    let compact_reqs = compact["families"]["requirements"]["items"]
        .as_array()
        .unwrap();
    let omitted_reqs = compact["families"]["requirements"]["omitted_items"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(compact_reqs.len() + omitted_reqs, full_reqs.len());
    for compact_item in compact_reqs {
        let full_item = find_full("requirements", &compact_item["id"]);
        assert_ne!(compact_item["status"], "covered");
        assert!(compact_item.get("covered_by").is_none());
        assert!(compact_item.get("entered_by").is_none());
        assert!(compact_item.get("undecided_by").is_none());
        assert!(compact_item.get("truncated_by").is_none());
        assert!(compact_item.get("witness").is_none());
        assert!(compact_item.get("touched_only_by").is_none());
        assert_eq!(
            compact_item["covered_by_count"],
            json!(full_item["covered_by"].as_array().unwrap().len())
        );
        if let Some(entered) = full_item["entered_by"].as_array() {
            assert_eq!(compact_item["entered_by_count"], json!(entered.len()));
        }
    }

    // Syntax family: `binders` dropped, reached items omitted, kept items drop `TOUCHES` and raw
    // `inspecting`/`building`.
    assert_eq!(
        compact["families"]["syntax"]["counts"],
        full["families"]["syntax"]["counts"]
    );
    assert!(compact["families"]["syntax"].get("binders").is_none());
    let full_syntax = full["families"]["syntax"]["items"].as_array().unwrap();
    let compact_syntax = compact["families"]["syntax"]["items"].as_array().unwrap();
    let omitted_syntax = compact["families"]["syntax"]["omitted_items"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(compact_syntax.len() + omitted_syntax, full_syntax.len());
    for compact_item in compact_syntax {
        let full_item = find_full("syntax", &compact_item["id"]);
        assert_ne!(compact_item["status"], "reached");
        assert!(compact_item.get("reached_by").is_none());
        assert!(compact_item.get("inspected_by").is_none());
        assert!(compact_item.get("operand_of").is_none());
        assert!(compact_item.get("built_by").is_none());
        assert!(compact_item.get("inspecting").is_none());
        assert!(compact_item.get("building").is_none());
        assert!(compact_item.get("uncounted").is_none());
        assert_eq!(
            compact_item["reached_by_count"],
            json!(full_item["reached_by"].as_array().unwrap().len())
        );
    }

    // Flips family: distinguished/equivalent omitted, `not_generated` collapsed to counts, kept
    // items preserve status & killer and compact occurrences.
    assert_eq!(
        compact["families"]["flips"]["counts"],
        full["families"]["flips"]["counts"]
    );
    assert!(compact["families"]["flips"].get("not_generated").is_none());
    assert!(compact["families"]["flips"]["not_generated_counts"].is_object());
    let full_flips = full["families"]["flips"]["items"].as_array().unwrap();
    let compact_flips = compact["families"]["flips"]["items"].as_array().unwrap();
    let omitted_flips = compact["families"]["flips"]["omitted_items"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(compact_flips.len() + omitted_flips, full_flips.len());
    for compact_item in compact_flips {
        let full_item = find_full("flips", &compact_item["id"]);
        assert_eq!(compact_item["status"], full_item["status"]);
        assert_ne!(compact_item["status"], "distinguished");
        assert_ne!(compact_item["status"], "equivalent");
        assert_eq!(compact_item["killer"], full_item["killer"]);
        for (full_occ, compact_occ) in full_item["occurrences"]
            .as_array()
            .unwrap()
            .iter()
            .zip(compact_item["occurrences"].as_array().unwrap())
        {
            assert!(compact_occ.get("reached_by").is_none());
            assert!(compact_occ.get("true_by").is_none());
            assert!(compact_occ.get("false_by").is_none());
            assert!(compact_occ.get("undecided_by").is_none());
            assert_eq!(
                compact_occ["reached_by_count"],
                json!(full_occ["reached_by"].as_array().unwrap().len())
            );
        }
    }

    // Targets: `programs` -> `programs_count`, keeping item/family/text.
    for (full_t, compact_t) in full["targets"]
        .as_array()
        .unwrap()
        .iter()
        .zip(compact["targets"].as_array().unwrap())
    {
        assert_eq!(compact_t["family"], full_t["family"]);
        assert_eq!(compact_t["item"], full_t["item"]);
        assert_eq!(compact_t["text"], full_t["text"]);
        assert!(compact_t.get("programs").is_none());
        assert_eq!(
            compact_t["programs_count"],
            json!(full_t["programs"].as_array().unwrap().len())
        );
    }
}

/// `coverage --only <flip>` and `--try <spec>` filter flips before preparing/running, try the
/// hinted program first (reporting `killer_source = "try"`), skip unselected `[[coverage.pending]]`
/// markers without false `missing` errors, leave `kink.lock` unwritten (`reason = "only"`), and
/// refuse invalid option combinations cleanly.
#[test]
fn coverage_only_and_try_target_selected_flips_without_writing_lock() {
    let dir = guards("only-try");
    let rules = baseline(&dir);
    let list = h_and_i(&rules);
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap();

    // Add a `scope = "compare"` program (with a minimal `[[implementation]]` so the manifest
    // admits `scope = "compare"`) and an unselected `[[coverage.pending]]` entry for `I`.
    let flow_path = dir.join("FLOW.toml");
    let original_flow = fs::read_to_string(&flow_path).unwrap();
    fs::write(
        &flow_path,
        format!(
            "{original_flow}\n\
             [[projection]]\nname = \"end\"\ncompare = [\"k\"]\n\n\
             [[implementation]]\nname = \"dummy\"\ngiven = \"inputs\"\ncommand = [\"true\"]\n\
             views = [{{ projection = \"end\" }}]\n\n\
             [[program]]\nid = \"cmp-only\"\ntext = \"write\"\nscope = \"compare\"\n\n\
             [[coverage.pending]]\nflip = \"{I}\"\nticket = \"KR-UNSELECTED\"\n\
             reason = \"unselected flip pending marker must not fail --only\"\n"
        ),
    )
    .unwrap();

    // Seed a sentinel lock file; `--only` must leave it untouched byte-for-byte.
    let sentinel = format!(
        "schema = \"kink-flow-verdicts\"\n\n[coverage]\n\n\
         [[coverage.flip]]\nid = \"{H}\"\nstatus = \"distinguished\"\nkiller = \"irq\"\n"
    );
    fs::write(&lock, &sentinel).unwrap();

    // 1. `--only H --try idle --lock kink.lock`: runs only `H` (not `I`), kills with `idle`
    //    (`killer_source = "try"`), does not flag unselected `[[coverage.pending]]`, and leaves
    //    `kink.lock` untouched (`reason = "only"`).
    let (targeted, status) = coverage(
        &dir,
        &["--only", H, "--try", "idle", "--lock", lock_arg],
        Derived::Flips(&list),
    );
    assert_eq!(status, EXIT_YES, "{targeted:#}");
    let items = targeted["families"]["flips"]["items"].as_array().unwrap();
    assert_eq!(items.len(), 1, "{targeted:#}");
    assert_eq!(items[0]["id"], H);
    assert_eq!(items[0]["status"], "distinguished");
    assert_eq!(items[0]["killer"], "idle");
    assert_eq!(items[0]["killer_source"], "try");
    assert_eq!(targeted["families"]["flips"]["only"], json!([H]));
    assert_eq!(
        (&targeted["lock"]["status"], &targeted["lock"]["reason"]),
        (&json!("not-written"), &json!("only"))
    );
    assert_eq!(fs::read_to_string(&lock).unwrap(), sentinel);
    assert_eq!(
        targeted["families"]["flips"]["pending"]["not_pending"],
        json!([]),
        "unselected pending marker must be skipped under --only: {targeted:#}"
    );

    // 2. `--try FLIP=PROG` naming a `scope = "compare"` program is refused cleanly.
    let (bad_scope, status) = coverage(
        &dir,
        &["--only", H, "--try", &format!("{H}=cmp-only")],
        Derived::Flips(&list),
    );
    assert_eq!(status, EXIT_UNASKED, "{bad_scope:#}");
    assert_eq!(bad_scope["spec"]["reason"], "invalid-options");
    assert!(
        bad_scope["spec"]["detail"]
            .as_str()
            .unwrap()
            .contains("scope = \"compare\""),
        "{bad_scope:#}"
    );

    // 3. `--only` naming an unknown flip id is refused cleanly.
    let (bad_flip, status) = coverage(&dir, &["--only", "no-such-flip"], Derived::Flips(&list));
    assert_eq!(status, EXIT_UNASKED, "{bad_flip:#}");
    assert_eq!(bad_flip["spec"]["reason"], "unknown-flip");

    // 4. CLI parse conflicts refused cleanly.
    let parse = |args: &[&str]| {
        kink_flow::FlowCommand::parse(
            "coverage",
            kink_flow::CommandFiles::default(),
            &args.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>(),
        )
    };
    assert!(parse(&["--only", H, "--tier", "1"]).is_err());
    assert!(parse(&["--only", H, "--lock", lock_arg, "--locked"]).is_err());
    assert!(parse(&["--try", "idle"]).is_err());
    assert!(parse(&["--try", &format!("{H}=idle"), "--verify"]).is_err());
    assert!(parse(&["--try", &format!("{H}=idle"), "--tier", "1"]).is_err());
    assert!(parse(&["--try", &format!("{H}=idle"), "--lock", lock_arg, "--locked"]).is_err());
    assert!(parse(&["--try", &format!("{H}=idle"), "--try", &format!("{H}=irq")]).is_err());
}
