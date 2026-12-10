//! `kink-flow run --full --program ID` and `--programs-from SUMMARY` (search.rs module
//! documentation, "A selection of programs"): the baselines and the mutants run on the selected
//! programs alone, under the selection's floor of polls, so where the selection holds the corpus's
//! largest baseline polls every cell recorded is the one an unfiltered `run --full` records; a
//! mutation no selected program kills is `not-killed-on-selection` (never `survived`), and the
//! lock is read, never written.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_campaign::ScheduleMode;
use kink_flow::{
    FlowManifest, MutationList,
    cli::{CommandFiles, EXIT_UNASKED, EXIT_YES, FlowCommand, run_status},
    compare::summary::{SUMMARY_FORMAT, SUMMARY_SCHEMA, selected_programs},
    memo::MemoUse,
    mutant_ends::MUTANT_ENDS_DIRECTORY,
    outcomes::OUTCOMES_DIRECTORY,
    results::CACHE_DIRECTORY,
    search::{
        Candidates, NO_SELECTED_PROGRAM, NOT_KILLED_BY_CANDIDATES, NOT_KILLED_ON_SELECTION,
        PROGRAMS_SELECTED, PollFloor, RunMode, RunOptions, UNDECIDED_ON_SELECTION, run_with,
    },
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-run-programs-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A private copy of the calc fixture, so that each run has a cache of its own.
fn calc(test: &str) -> PathBuf {
    let dir = scratch(test).join("calc");
    copy_dir(&flow("calc"), &dir);
    dir
}

fn parse(args: &[&str]) -> Result<FlowCommand, String> {
    FlowCommand::parse(
        "run",
        CommandFiles {
            mutations: Some(flow("calc").join("MUTATIONS.toml")),
            ..CommandFiles::default()
        },
        &args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>(),
    )
}

/// A hand-built summary document: `sub` has an unexplained difference, `add` an open one and
/// `nested` only an explained one.
fn summary() -> Value {
    json!({
        "schema": SUMMARY_SCHEMA,
        "format": SUMMARY_FORMAT,
        "differences": {
            "explained": [{"implementation": "i", "program": "nested", "view": "v",
                           "required": true, "matching": ["m"]}],
            "unexplained": [{"program": "sub", "differences": [
                {"implementation": "i", "view": "v", "required": true}]}],
            "open": [{"program": "add", "differences": [
                {"implementation": "i", "view": "v", "required": true, "unread": []}],
                "unread_reasons": []}],
            "not-recorded": 0,
            "no-answer": 0,
            "without-explain": 0,
        },
    })
}

fn write_json(path: &Path, value: &Value) {
    fs::write(path, serde_json::to_string_pretty(value).unwrap()).unwrap();
}

/// The parser: `--program` is repeatable, `--programs-from` once; both need `--full`, and neither
/// takes `--verify` or `--locked`; a summary that does not read is a usage error.
#[test]
fn the_selection_options_parse() {
    let FlowCommand::Run { options, .. } = parse(&[
        "--full",
        "--program",
        "add",
        "--program",
        "sub",
        "--program",
        "add",
    ])
    .unwrap() else {
        panic!("run");
    };
    assert_eq!(options.programs, ["add", "sub"]);
    assert!(options.selects_programs());
    for args in [
        &["--program", "add"][..],
        &["--programs-from", "summary.json"],
    ] {
        let error = parse(args).unwrap_err();
        assert!(error.contains("give --full"), "{error}");
    }
    let error = parse(&["--full", "--verify", "--program", "add"]).unwrap_err();
    assert!(error.contains("--verify"), "{error}");
    let error = parse(&[
        "--full",
        "--program",
        "add",
        "--lock",
        "kink.lock",
        "--locked",
    ])
    .unwrap_err();
    assert!(error.contains("--locked"), "{error}");
    let dir = scratch("parse");
    let missing = dir.join("missing.json");
    let error = parse(&["--full", "--programs-from", missing.to_str().unwrap()]).unwrap_err();
    assert!(error.contains("cannot read it"), "{error}");
    let empty = dir.join("no-differences.json");
    write_json(
        &empty,
        &json!({"schema": SUMMARY_SCHEMA, "format": SUMMARY_FORMAT}),
    );
    let error = parse(&["--full", "--programs-from", empty.to_str().unwrap()]).unwrap_err();
    assert!(error.contains("without --explain"), "{error}");
    let other = dir.join("other.json");
    write_json(&other, &json!({"schema": "kink-flow-compare"}));
    let error = parse(&["--full", "--programs-from", other.to_str().unwrap()]).unwrap_err();
    assert!(error.contains("no compare summary"), "{error}");
    let good = dir.join("summary.json");
    write_json(&good, &summary());
    let FlowCommand::Run { options, .. } =
        parse(&["--full", "--programs-from", good.to_str().unwrap()]).unwrap()
    else {
        panic!("run");
    };
    assert_eq!(options.programs_from.as_deref(), Some(good.as_path()));
}

/// `--poll-floor corpus|N` states a selection's floor of polls; it is refused without a
/// selection, twice, or with a value that is neither.
#[test]
fn the_poll_floor_option_parses() {
    let floor = |value: &str| {
        let FlowCommand::Run { options, .. } =
            parse(&["--full", "--program", "add", "--poll-floor", value]).unwrap()
        else {
            panic!("run");
        };
        options.poll_floor
    };
    assert_eq!(floor("corpus"), Some(PollFloor::Corpus));
    assert_eq!(floor("1234"), Some(PollFloor::Given(1234)));
    let FlowCommand::Run { options, .. } = parse(&["--full", "--program", "add"]).unwrap() else {
        panic!("run");
    };
    assert_eq!(options.poll_floor, None);
    for value in ["-3", "+3", "", "selection", "1.5"] {
        let error = parse(&["--full", "--program", "add", "--poll-floor", value]).unwrap_err();
        assert!(error.contains("expected corpus or a number of polls"), "{value}: {error}");
    }
    for args in [
        &["--poll-floor", "corpus"][..],
        &["--full", "--poll-floor", "corpus"],
        &["--program", "add", "--poll-floor", "corpus"],
    ] {
        let error = parse(args).unwrap_err();
        assert!(
            error.contains("--poll-floor") || error.contains("give --full"),
            "{args:?}: {error}"
        );
    }
    let error = parse(&["--full", "--poll-floor", "corpus"]).unwrap_err();
    assert!(error.contains("--program or --programs-from"), "{error}");
    let error = parse(&[
        "--full",
        "--program",
        "add",
        "--poll-floor",
        "corpus",
        "--poll-floor",
        "3",
    ])
    .unwrap_err();
    assert!(error.contains("--poll-floor"), "{error}");
}

/// A row not killed on the selection asks nothing of the corpus: its kill check is not run, so it
/// moves no exit status, and it has no expectation to check.
#[test]
fn not_killed_on_the_selection_is_no_finding() {
    assert_eq!(
        kink_flow::cli::mutation_exit_status(NOT_KILLED_ON_SELECTION, None),
        EXIT_YES
    );
    let row = json!({"id": "m", "status": NOT_KILLED_ON_SELECTION, "expect": "kill"});
    assert!(kink_flow::report::mutation_expectation(&row).is_null());
    let row = json!({"id": "m", "status": NOT_KILLED_ON_SELECTION, "expect": null});
    assert!(kink_flow::report::implied_expectation(&row, None, &[]).is_null());
    // Nor does a row a selected run left undecided: the corpus was asked nothing either.
    assert_eq!(
        kink_flow::cli::mutation_exit_status(UNDECIDED_ON_SELECTION, Some("work-budget")),
        EXIT_YES
    );
    let row = json!({"id": "m", "status": UNDECIDED_ON_SELECTION, "selected_status": "unknown",
        "expect": "kill"});
    assert!(kink_flow::report::mutation_expectation(&row).is_null());
    let row = json!({"id": "m", "status": UNDECIDED_ON_SELECTION, "selected_status": "timeout",
        "expect": null});
    assert!(kink_flow::report::implied_expectation(&row, None, &[]).is_null());
    // Each tells its author what the selection did, never that the runner failed.
    for (status, reason) in [
        (NOT_KILLED_ON_SELECTION, None),
        (
            NOT_KILLED_ON_SELECTION,
            Some(kink_flow::search::NO_SELECTED_PROGRAM),
        ),
        (
            NOT_KILLED_ON_SELECTION,
            Some(kink_flow::search::NO_SELECTED_COUNTING_PROGRAM),
        ),
        (UNDECIDED_ON_SELECTION, None),
        (UNDECIDED_ON_SELECTION, Some("work-budget")),
    ] {
        let action = kink_flow::report::action(status, reason).unwrap();
        assert!(
            !action.starts_with("report it"),
            "{status} {reason:?}: {action}"
        );
        assert!(
            action.contains("--programs-from"),
            "{status} {reason:?}: {action}"
        );
    }
}

/// `--programs-from` selects the programs of the unexplained and the open differences, never a
/// program whose differences are all explained.
#[test]
fn a_summary_selects_its_unexplained_and_open_programs() {
    let path = scratch("summary").join("summary.json");
    write_json(&path, &summary());
    assert_eq!(selected_programs(&path).unwrap(), ["sub", "add"]);
}

/// An id that names no program of the corpus refuses the run before anything runs (exit 2), from
/// `--program` and from a summary alike, and the binary reports the missing `--full` as a usage
/// error.
#[test]
fn an_unknown_program_refuses_the_run() {
    let dir = calc("unknown");
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    let summary_path = dir.join("summary.json");
    let mut named = summary();
    named["differences"]["open"][0]["program"] = json!("nowhere");
    write_json(&summary_path, &named);
    for (options, expected) in [
        (
            RunOptions {
                schedule: ScheduleMode::Full,
                programs: vec!["add".to_owned(), "nope".to_owned()],
                ..RunOptions::default()
            },
            "--program nope",
        ),
        (
            RunOptions {
                schedule: ScheduleMode::Full,
                programs_from: Some(summary_path.clone()),
                ..RunOptions::default()
            },
            "nowhere",
        ),
    ] {
        let (document, ok) = run_with(&manifest, &list, &options, RunMode::Search);
        assert!(!ok);
        assert_eq!(document[PROGRAMS_SELECTED]["outcome"], "refused");
        let detail = document[PROGRAMS_SELECTED]["detail"].as_str().unwrap();
        assert!(detail.contains(expected), "{detail}");
        assert!(document["mutations"].is_null());
    }
    // Nothing ran: no cache was made.
    assert!(!dir.join(CACHE_DIRECTORY).exists());
    let binary = env!("CARGO_BIN_EXE_kink-flow");
    let output = Command::new(binary)
        .arg("run")
        .arg(dir.join("FLOW.toml"))
        .arg(dir.join("MUTATIONS.toml"))
        .args(["--program", "add"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("give --full"), "{stderr}");
    let output = Command::new(binary)
        .arg("run")
        .arg(dir.join("FLOW.toml"))
        .arg(dir.join("MUTATIONS.toml"))
        .args(["--full", "--program", "nope"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let stdout: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(
        stdout[PROGRAMS_SELECTED]["detail"]
            .as_str()
            .unwrap()
            .contains("--program nope")
    );
}

mod kink_tier {
    use super::*;

    fn run(dir: &Path, options: RunOptions) -> Value {
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
        let (document, ok) = run_with(
            &manifest,
            &list,
            &RunOptions {
                schedule: ScheduleMode::Full,
                compile_workers: Some(1),
                memo: MemoUse::On,
                ..options
            },
            RunMode::Search,
        );
        assert!(ok, "{document:#}");
        document
    }

    /// Every file under `<cache>/<directory>`, by path relative to it, with its bytes.
    fn files(dir: &Path, directory: &str) -> BTreeMap<PathBuf, Vec<u8>> {
        let root = dir.join(CACHE_DIRECTORY).join(directory);
        let mut files = BTreeMap::new();
        let mut stack = vec![root.clone()];
        while let Some(at) = stack.pop() {
            let Ok(entries) = fs::read_dir(&at) else {
                continue;
            };
            for entry in entries {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    stack.push(path);
                } else {
                    files.insert(
                        path.strip_prefix(&root).unwrap().to_owned(),
                        fs::read(&path).unwrap(),
                    );
                }
            }
        }
        files
    }

    /// Every tier-1 record, by (outcome file, record key), without `allowance_bytes` (the writing
    /// process's allowance, in neither the key nor the record digest), and each outcome file's
    /// `witness`.
    fn records(dir: &Path) -> (BTreeMap<(PathBuf, String), Value>, BTreeMap<PathBuf, Value>) {
        let mut records = BTreeMap::new();
        let mut witnesses = BTreeMap::new();
        for (path, bytes) in files(dir, OUTCOMES_DIRECTORY) {
            let file: Value = serde_json::from_slice(&bytes).unwrap();
            witnesses.insert(path.clone(), file["witness"].clone());
            for (key, record) in file["records"].as_object().unwrap() {
                let mut record = record.clone();
                record.as_object_mut().unwrap().remove("allowance_bytes");
                records.insert((path.clone(), key.clone()), record);
            }
        }
        (records, witnesses)
    }

    fn digest(document: &Value, id: &str) -> String {
        document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|program| program["id"] == id)
            .unwrap()["digest"]
            .as_str()
            .unwrap()
            .to_owned()
    }

    fn row<'d>(document: &'d Value, id: &str) -> &'d Value {
        document["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()
    }

    /// `--program add --program sub` makes the baselines of add and sub alone, and its floor of
    /// polls is theirs, which in calc is the corpus's; so its cells are byte for byte those an
    /// unfiltered full run records for add and sub, under the same keys, and no other program has
    /// a cell; a mutation only an unselected program kills is not killed on the selection, never
    /// survived; the lock is read and left as it was.
    #[test]
    #[ignore = "kink"]
    fn a_selection_records_the_full_runs_cells_of_its_programs() {
        let whole = calc("whole");
        let lock = whole.join("kink.lock");
        let full = run(
            &whole,
            RunOptions {
                lock: Some(lock.clone()),
                ..RunOptions::default()
            },
        );
        assert_eq!(row(&full, "sub-off-by-one")["killed_by"], json!(["sub"]));
        assert!(full.get(PROGRAMS_SELECTED).is_none());
        assert!(full["counts"].get(NOT_KILLED_ON_SELECTION).is_none());
        assert!(full["counts"].get(UNDECIDED_ON_SELECTION).is_none());
        let selected = calc("selected");
        let selected_lock = selected.join("kink.lock");
        fs::copy(&lock, &selected_lock).unwrap();
        let lock_before = fs::read(&selected_lock).unwrap();
        // `sub` named, `add` from a summary whose only open program it is; two jobs at once.
        let summary_path = selected.join("summary.json");
        let mut only_add = summary();
        only_add["differences"]["unexplained"] = json!([]);
        write_json(&summary_path, &only_add);
        let document = run(
            &selected,
            RunOptions {
                lock: Some(selected_lock.clone()),
                programs: vec!["sub".to_owned()],
                programs_from: Some(summary_path.clone()),
                jobs: std::num::NonZeroUsize::new(2),
                ..RunOptions::default()
            },
        );
        assert_eq!(
            document[PROGRAMS_SELECTED],
            json!({"programs": ["add", "sub"], "from": summary_path.display().to_string()})
        );
        // The verdicts rendering takes the new status.
        let rendered = kink_flow::verdicts::verdicts(&document).unwrap();
        assert!(rendered.contains(NOT_KILLED_ON_SELECTION), "{rendered}");
        // The baselines of the selection alone, and the floor taken over it, which here is the
        // corpus's.
        let baselines = document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|program| program["id"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(baselines, ["add", "sub"], "{document:#}");
        assert!(full["programs"].as_array().unwrap().len() > 2, "{full:#}");
        assert_eq!(document["poll_floor_over"], "selection");
        assert_eq!(full["poll_floor_over"], "corpus");
        assert_eq!(document["poll_floor"], full["poll_floor"]);
        assert_eq!(
            document["outcome_cache"]["context_sha256"],
            full["outcome_cache"]["context_sha256"]
        );
        // The mutants ran on the selection alone, in corpus order.
        for row in document["mutations"].as_array().unwrap() {
            let executed = row["executed"]
                .as_array()
                .unwrap()
                .iter()
                .map(|entry| entry["program"].as_str().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(executed, ["add", "sub"], "{row:#}");
        }
        // Statuses: killed on the selection, or not killed there (sub-off-by-one is killed by sub;
        // mul-becomes-add and no-mul only by nested and inline, which are not selected).
        let statuses = document["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| (row["id"].as_str().unwrap(), row["status"].as_str().unwrap()))
            .collect::<Vec<_>>();
        assert_eq!(
            statuses,
            [
                ("add-becomes-sub", "killed"),
                ("sub-off-by-one", "killed"),
                ("mul-becomes-add", NOT_KILLED_ON_SELECTION),
                ("no-mul", NOT_KILLED_ON_SELECTION),
                ("add-swaps-operands", NOT_KILLED_ON_SELECTION),
            ]
        );
        assert_eq!(
            row(&document, "add-becomes-sub")["killed_by"],
            json!(["add"])
        );
        // The lock's killer of a mutation killed off the selection is read, and is no selected
        // program.
        let recorded = row(&document, "mul-becomes-add")["recorded_killer"].clone();
        assert!(recorded == "nested" || recorded == "inline", "{recorded}");
        assert!(row(&document, "mul-becomes-add")["expectation"].is_null());
        assert_eq!(document["counts"]["survived"], 0);
        assert_eq!(document["counts"][NOT_KILLED_ON_SELECTION], 3);
        assert_eq!(document["counts"][UNDECIDED_ON_SELECTION], 0);
        assert_eq!(document["survivors"], json!([]));
        let matrix_ids = document["matrix"]["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|program| program["id"].clone())
            .collect::<Vec<_>>();
        assert_eq!(matrix_ids, [json!("add"), json!("sub")]);
        // The lock: read, neither compared nor written.
        assert_eq!(document["lock"]["status"], "not-written");
        assert_eq!(document["lock"]["reason"], "programs");
        assert_eq!(fs::read(&selected_lock).unwrap(), lock_before);
        assert_eq!(run_status(&document), EXIT_YES);
        // The cells: every mutant ends record of the selection is the full run's, byte for byte,
        // and there is none of another program.
        let wanted = [digest(&full, "add"), digest(&full, "sub")];
        let of = |path: &Path| path.file_stem().unwrap().to_str().unwrap().to_owned();
        let full_ends = files(&whole, MUTANT_ENDS_DIRECTORY);
        let ends = files(&selected, MUTANT_ENDS_DIRECTORY);
        assert!(!ends.is_empty());
        for path in ends.keys() {
            assert!(wanted.contains(&of(path)), "{}", path.display());
        }
        let expected = full_ends
            .into_iter()
            .filter(|(path, _)| wanted.contains(&of(path)))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(ends, expected);
        // Every tier-1 record the selection wrote is the full run's, under the same key, and
        // each outcome file keeps the full run's compiled edit.
        let (full_records, full_witnesses) = records(&whole);
        let (records, witnesses) = records(&selected);
        let expected = full_records
            .into_iter()
            .filter(|((_, key), _)| wanted.iter().any(|digest| key.starts_with(digest.as_str())))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(records, expected);
        for (path, witness) in witnesses {
            assert_eq!(full_witnesses[&path], witness, "{}", path.display());
        }
    }

    /// The candidate list at `dir/candidates.toml`: each mutation id with its programs.
    fn candidates(dir: &Path, rows: &[(&str, &[&str])]) -> Candidates {
        let mut text = String::new();
        for (id, programs) in rows {
            let listed = programs
                .iter()
                .map(|program| format!("{program:?}"))
                .collect::<Vec<_>>()
                .join(", ");
            text.push_str(&format!(
                "[[mutation]]\nid = {id:?}\ncandidates = [{listed}]\n\n"
            ));
        }
        let path = dir.join("candidates.toml");
        fs::write(&path, text).unwrap();
        Candidates::read(&path).unwrap()
    }

    fn executed(row: &Value) -> Vec<&str> {
        row["executed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["program"].as_str().unwrap())
            .collect()
    }

    /// `run --full --candidates FILE --no-sweep` (the command line fills `only` with the list's
    /// ids; the library does too): a list giving every mutation the same programs is the
    /// selection of those programs, row for row; a list of each mutation's own programs runs
    /// each mutant on its list alone, in corpus order, so its killers are the full run's killers
    /// that its list holds, and a mutation none of them kills is not-killed-by-candidates (an
    /// empty list's for want of a program), never survived; the lock is read, never written.
    #[test]
    #[ignore = "kink"]
    fn candidates_run_each_mutation_on_its_own_list_alone() {
        let ids = [
            "add-becomes-sub",
            "sub-off-by-one",
            "mul-becomes-add",
            "no-mul",
            "add-swaps-operands",
        ];
        // A uniform list against the selection of its programs.
        let by_selection = run(
            &calc("candidates-selection"),
            RunOptions {
                programs: vec!["add".to_owned(), "sub".to_owned()],
                only: ids.iter().map(|id| (*id).to_owned()).collect(),
                ..RunOptions::default()
            },
        );
        let uniform = calc("candidates-uniform");
        let both: &[&str] = &["add", "sub"];
        let listed = candidates(&uniform, &ids.map(|id| (id, both)));
        let by_list = run(
            &uniform,
            RunOptions {
                candidates: Some(listed.clone()),
                ..RunOptions::default()
            },
        );
        assert_eq!(
            by_list[PROGRAMS_SELECTED]["candidates"],
            json!(listed.path.display().to_string())
        );
        // The same baselines (their walls aside).
        let baselines = |document: &Value| {
            document["programs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|program| (program["id"].clone(), program["digest"].clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(baselines(&by_list), baselines(&by_selection));
        assert_eq!(by_list["poll_floor"], by_selection["poll_floor"]);
        for id in ids {
            let (a, b) = (row(&by_list, id), row(&by_selection, id));
            let status = if b["status"] == NOT_KILLED_ON_SELECTION {
                json!(NOT_KILLED_BY_CANDIDATES)
            } else {
                b["status"].clone()
            };
            assert_eq!(a["status"], status, "{id}");
            assert_eq!(a["killed_by"], b["killed_by"], "{id}");
            assert_eq!(executed(a), executed(b), "{id}");
            assert_eq!(a["candidates"], json!(both), "{id}");
        }
        // Each mutation's own list, whose union is the corpus, so the floor is the full run's.
        let whole_dir = calc("candidates-full");
        let full = run(
            &whole_dir,
            RunOptions {
                lock: Some(whole_dir.join("kink.lock")),
                ..RunOptions::default()
            },
        );
        let own = calc("candidates-own");
        let lock = own.join("kink.lock");
        fs::copy(whole_dir.join("kink.lock"), &lock).unwrap();
        let lock_before = fs::read(&lock).unwrap();
        let lists: [(&str, &[&str]); 5] = [
            ("add-becomes-sub", &["sub", "add"]),
            ("sub-off-by-one", &["add"]),
            ("mul-becomes-add", &["nested"]),
            ("no-mul", &[]),
            ("add-swaps-operands", &["inline", "sub"]),
        ];
        let document = run(
            &own,
            RunOptions {
                candidates: Some(candidates(&own, &lists)),
                lock: Some(lock.clone()),
                ..RunOptions::default()
            },
        );
        assert_eq!(document["poll_floor"], full["poll_floor"]);
        let corpus = ["add", "nested", "sub", "inline"];
        for (id, list) in lists {
            let whole = row(&full, id);
            let row = row(&document, id);
            assert_eq!(executed(whole), corpus, "{whole:#}");
            let in_order = corpus
                .iter()
                .filter(|program| list.contains(program))
                .copied()
                .collect::<Vec<_>>();
            assert_eq!(executed(row), in_order, "{row:#}");
            let killers = whole["killed_by"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|killer| list.iter().any(|program| killer == program))
                .cloned()
                .collect::<Vec<_>>();
            // An empty list runs nothing, so its row lists no killer at all.
            let killed_by = if row["killed_by"].is_null() {
                json!([])
            } else {
                row["killed_by"].clone()
            };
            assert_eq!(killed_by, json!(killers), "{row:#}");
            let status = if killers.is_empty() {
                NOT_KILLED_BY_CANDIDATES
            } else {
                "killed"
            };
            assert_eq!(row["status"], status, "{row:#}");
            assert_eq!(row["candidates"], json!(list), "{row:#}");
            assert!(
                row["expectation"].is_null() || status == "killed",
                "{row:#}"
            );
        }
        assert_eq!(row(&document, "no-mul")["reason"], NO_SELECTED_PROGRAM);
        assert_eq!(
            row(&document, "sub-off-by-one")["status"],
            NOT_KILLED_BY_CANDIDATES
        );
        assert_eq!(document["counts"]["survived"], 0);
        assert!(document["counts"][NOT_KILLED_BY_CANDIDATES].as_u64() >= Some(2));
        assert_eq!(document["lock"]["status"], "not-written");
        assert_eq!(fs::read(&lock).unwrap(), lock_before);
        // Not killed by its candidates is no finding (its kill check is not run).
        assert_eq!(run_status(&document), EXIT_YES);
    }

    /// `--poll-floor corpus` takes a selection's floor over the corpus's counting programs, those
    /// it leaves out read from their stored result records: on a cache that holds none it refuses,
    /// naming them, and runs no baseline, the selection's own included; once a run of the corpus
    /// stored them its floor is that run's. `--poll-floor N` is N. Without it the floor is the
    /// selection's own, and the document says over what it was taken.
    #[test]
    #[ignore = "kink"]
    fn a_selection_takes_the_corpus_floor_from_the_stored_records_alone() {
        let dir = calc("poll-floor");
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
        let ids = manifest
            .programs
            .iter()
            .map(|program| program.id.clone())
            .collect::<Vec<_>>();
        let selection = |id: &str, poll_floor| RunOptions {
            programs: vec![id.to_owned()],
            poll_floor,
            ..RunOptions::default()
        };
        let (refused, ok) = run_with(
            &manifest,
            &list,
            &RunOptions {
                schedule: ScheduleMode::Full,
                compile_workers: Some(1),
                ..selection("sub", Some(PollFloor::Corpus))
            },
            RunMode::Search,
        );
        assert!(!ok, "{refused:#}");
        assert_eq!(refused["poll_floor"]["outcome"], "refused", "{refused:#}");
        assert_eq!(refused[PROGRAMS_SELECTED]["programs"], json!(["sub"]));
        let left_out = ids.iter().filter(|id| *id != "sub").collect::<Vec<_>>();
        assert_eq!(refused["poll_floor"]["absent"], json!(left_out), "{refused:#}");
        assert!(files(&dir, "results").is_empty(), "no baseline ran");
        // A run of the corpus stores every record; its floor is the corpus's.
        let full = run(&dir, RunOptions::default());
        assert_eq!(full["poll_floor_over"], "corpus");
        let polls = |document: &Value, id: &str| {
            document["programs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|program| program["id"] == id)
                .unwrap()["polls"]
                .as_u64()
        };
        // The counting program whose baseline is the cheapest, so its own floor is the lowest.
        let cheapest = ids
            .iter()
            .filter_map(|id| Some((polls(&full, id)?, id)))
            .min()
            .unwrap()
            .1;
        let own = run(&dir, selection(cheapest, None));
        assert_eq!(own["poll_floor_over"], "selection");
        assert_eq!(own["poll_floor"], json!(polls(&full, cheapest)));
        assert!(own["poll_floor"].as_u64() < full["poll_floor"].as_u64(), "{full:#}");
        let corpus = run(&dir, selection(cheapest, Some(PollFloor::Corpus)));
        assert_eq!(corpus["poll_floor_over"], "corpus");
        assert_eq!(corpus["poll_floor"], full["poll_floor"]);
        assert_eq!(corpus["programs"].as_array().unwrap().len(), 1, "{corpus:#}");
        let given = run(&dir, selection(cheapest, Some(PollFloor::Given(7))));
        assert_eq!(given["poll_floor_over"], "given");
        assert_eq!(given["poll_floor"], 7);
    }
}
