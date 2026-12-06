//! The command layer as a library for a front end (CF-40): parsing and dispatching a command,
//! mutations a front end refuses, the annotation of every rule a document names, next steps in
//! the front end's spelling, and the deterministic verdicts rendering. Every run is of the calc
//! fixture, in corpus order unless a test says otherwise.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_corpus::load_source;
use kink_flow::{
    CommandFiles, CommandSpelling, FlowCommand, FlowManifest, FrontEnd, InvalidMutation,
    InvalidReason, KinkFlowSpelling, MutationList, OutputFormat, RuleRef, Verb,
    admit::corpus_source,
    cli::{EXIT_UNASKED, EXIT_YES, FuzzJobRequest},
    dispatch,
    memo::resolution_path,
    outcomes::OUTCOMES_DIRECTORY,
    report::{action, action_spelled},
    verdicts::{refusal_details, verdicts},
    visit_rules,
};
use kink_patch::Sha256Digest;
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// A private copy of the calc fixture for one test.
fn calc(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-front-end-{}", std::process::id()))
        .join(test)
        .join("calc");
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow("calc"), &dir);
    dir
}

fn strings(options: &[&str]) -> Vec<String> {
    options.iter().map(|option| (*option).to_owned()).collect()
}

/// Parse `verb` with `files` and `options` and dispatch it on `dir`'s FLOW.toml for `front`.
fn command(
    dir: &Path,
    verb: &str,
    files: CommandFiles,
    options: &[&str],
    front: FrontEnd<'_>,
) -> (Value, u8) {
    let command = FlowCommand::parse(verb, files, &strings(options)).expect("the command parses");
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, front).expect("the command's thread does not panic")
}

fn mutations(dir: &Path) -> CommandFiles {
    CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        ..CommandFiles::default()
    }
}

/// A refusal by a front end's own check.
fn refusal() -> InvalidMutation {
    InvalidMutation {
        edit: Some(0),
        reason: InvalidReason::External {
            name: "generated-only",
            next: "edit the authored node instead",
        },
        detail: "the edit changes only a node the front end generated".into(),
    }
}

fn refusing(id: &str) -> FrontEnd<'static> {
    FrontEnd {
        refused: BTreeMap::from([(id.to_owned(), refusal())]),
        ..FrontEnd::default()
    }
}

fn row<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no row {id}: {document:#}"))
}

/// Every file under `dir`, relative to it.
fn files(dir: &Path) -> BTreeSet<PathBuf> {
    let mut found = BTreeSet::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(next) = stack.pop() {
        let Ok(entries) = fs::read_dir(&next) else {
            continue;
        };
        for entry in entries {
            let path = entry.unwrap().path();
            if path.is_dir() {
                stack.push(path);
            } else {
                found.insert(path.strip_prefix(dir).unwrap().to_path_buf());
            }
        }
    }
    found
}

#[test]
fn kink_flow_options_parse_with_the_front_end_files() {
    let dir = flow("calc");
    // run takes its list from the files, and checks `--only` against it.
    let parsed = FlowCommand::parse(
        "run",
        mutations(&dir),
        &strings(&["--only", "no-mul", "--output", "verdicts"]),
    )
    .unwrap();
    assert_eq!(parsed.verb(), Verb::Run);
    assert_eq!(parsed.output(), OutputFormat::Verdicts);
    let FlowCommand::Run { options, .. } = &parsed else {
        panic!("{parsed:?}");
    };
    assert_eq!(options.only, ["no-mul"]);
    // An id no mutation has is refused naming the list read and the ids it has.
    let refused =
        FlowCommand::parse("run", mutations(&dir), &strings(&["--only", "nope"])).unwrap_err();
    assert!(
        refused.starts_with(&format!(
            "--only nope: no mutation of {} has this id (it has ",
            dir.join("MUTATIONS.toml").display()
        )) && refused.contains("no-mul"),
        "{refused}"
    );
    // A kill job's id that the front end's default list does not hold names a condition flip the
    // front end derives, resolved when the command runs; one `--mutations` names is the list's,
    // and an id that list does not hold is refused naming the list read and the ids it has.
    let imp = flow("fuzz/imp");
    let FlowCommand::Fuzz { request, .. } = FlowCommand::parse(
        "fuzz",
        CommandFiles {
            mutations: Some(imp.join("MUTATIONS.toml")),
            templates: Some(imp.join("TEMPLATES.toml")),
            ..CommandFiles::default()
        },
        &strings(&["--template", "straight-holes", "--kill", "nope"]),
    )
    .unwrap() else {
        panic!("fuzz");
    };
    assert_eq!(
        request.job,
        FuzzJobRequest::Derived {
            mutation: "nope".into(),
            list: Some(imp.join("MUTATIONS.toml")),
        }
    );
    let refused = FlowCommand::parse(
        "fuzz",
        CommandFiles {
            templates: Some(imp.join("TEMPLATES.toml")),
            ..CommandFiles::default()
        },
        &strings(&[
            "--template",
            "straight-holes",
            "--kill",
            "nope",
            "--mutations",
            imp.join("MUTATIONS.toml").to_str().unwrap(),
        ]),
    )
    .unwrap_err();
    assert!(
        refused.starts_with(&format!(
            "--kill nope: no mutation of {} has this id (it has ",
            imp.join("MUTATIONS.toml").display()
        )) && refused.ends_with("); --mutations names the list to read"),
        "{refused}"
    );
    assert!(FlowCommand::parse("run", CommandFiles::default(), &[]).is_err());
    assert_eq!(
        FlowCommand::parse("run", mutations(&dir), &strings(&["--output", "text"])).unwrap_err(),
        "--output \"text\": expected json or verdicts"
    );
    // check takes the front end's list unless `--mutations` names one.
    let FlowCommand::Check(options) = FlowCommand::parse("check", mutations(&dir), &[]).unwrap()
    else {
        panic!("check");
    };
    assert_eq!(options.mutations, Some(dir.join("MUTATIONS.toml")));
    // coverage takes its tier and its three renderings; it reads no mutation list, and `results`,
    // the verb it replaced, is refused naming it.
    let FlowCommand::Coverage {
        options,
        output,
        progress,
    } = FlowCommand::parse(
        "coverage",
        mutations(&dir),
        &strings(&["--tier", "1", "--output", "text"]),
    )
    .unwrap()
    else {
        panic!("coverage");
    };
    assert!(!progress);
    assert_eq!(options.tier, kink_flow::coverage::Tier::One);
    assert_eq!(output, OutputFormat::Text);
    assert!(
        FlowCommand::parse("coverage", mutations(&dir), &strings(&["--mutations", "x"])).is_err()
    );
    assert!(
        FlowCommand::parse("results", mutations(&dir), &[])
            .unwrap_err()
            .contains("`coverage` replaced it")
    );
    // report takes `--output` as coverage and run do: it renders the stored run document.
    let parsed = FlowCommand::parse(
        "report",
        CommandFiles::default(),
        &strings(&["--output", "verdicts"]),
    )
    .unwrap();
    assert_eq!(
        (parsed.verb(), parsed.output()),
        (Verb::Report, OutputFormat::Verdicts)
    );
    // A fuzz kill job takes the front end's list when `--mutations` is not given (FLOW.toml
    // stands for the template list: one that does not decode is the command's refusal, so the
    // template id is not checked here).
    let templates = CommandFiles {
        templates: Some(dir.join("FLOW.toml")),
        ..mutations(&dir)
    };
    let FlowCommand::Fuzz { request, .. } = FlowCommand::parse(
        "fuzz",
        templates.clone(),
        &strings(&["--template", "t", "--kill", "no-mul"]),
    )
    .unwrap() else {
        panic!("fuzz");
    };
    assert!(matches!(
        request.job,
        FuzzJobRequest::Kill { ref mutations, .. } if *mutations == dir.join("MUTATIONS.toml")
    ));
    // The search ends after `--stack-stops N` cases in a row that stopped for lack of stack, 25
    // by default; 0 is refused, since no case would then run.
    assert_eq!(
        request.options.stack_stops,
        kink_flow::fuzz::DEFAULT_STACK_STOPS
    );
    let FlowCommand::Fuzz { request, .. } = FlowCommand::parse(
        "fuzz",
        templates.clone(),
        &strings(&["--template", "t", "--kill", "no-mul", "--stack-stops", "3"]),
    )
    .unwrap() else {
        panic!("fuzz");
    };
    assert_eq!(request.options.stack_stops, 3);
    let refused = FlowCommand::parse(
        "fuzz",
        templates.clone(),
        &strings(&["--template", "t", "--kill", "no-mul", "--stack-stops", "0"]),
    )
    .unwrap_err();
    assert!(refused.contains("--stack-stops 0"), "{refused}");
    // A rule job is named by the predicate it targets: `--matched RULE` a rule's `matched_by`,
    // `--fired RULE` its `fired_by`.
    let rule_job = |flag: &str| {
        FlowCommand::parse(
            "fuzz",
            templates.clone(),
            &strings(&["--template", "t", flag, "calc.k:3"]),
        )
        .map(|command| match command {
            FlowCommand::Fuzz { request, .. } => request.job,
            other => panic!("{other:?}"),
        })
    };
    for (flag, fired) in [("--matched", false), ("--fired", true)] {
        assert_eq!(
            rule_job(flag).unwrap(),
            FuzzJobRequest::Rule {
                rule: "calc.k:3".to_owned(),
                fired
            },
            "{flag}"
        );
    }
    assert_eq!(
        rule_job("--reach").unwrap_err(),
        "--reach RULE is --matched RULE, and --reach RULE --fired is --fired RULE: each names the \
         predicate its job targets"
    );
    for jobs in [
        ["--matched", "calc.k:3", "--fired", "calc.k:4"],
        ["--kill", "no-mul", "--fired", "calc.k:4"],
    ] {
        let mut options = vec!["--template", "t"];
        options.extend(jobs);
        assert_eq!(
            FlowCommand::parse("fuzz", templates.clone(), &strings(&options)).unwrap_err(),
            "give one job: --kill, --matched, --fired, --refuted, --cover or --pattern",
            "{jobs:?}"
        );
    }
    assert_eq!(
        FlowCommand::parse("nope", CommandFiles::default(), &[]).unwrap_err(),
        "unknown command \"nope\""
    );
}

#[test]
fn a_refused_mutation_runs_nothing_and_writes_nothing() {
    let dir = calc("refused-alone");
    let (document, status) = command(
        &dir,
        "run",
        mutations(&dir),
        &["--only", "sub-off-by-one"],
        refusing("sub-off-by-one"),
    );
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    let refused = row(&document, "sub-off-by-one");
    assert_eq!(refused["status"], "invalid-mutation", "{refused:#}");
    assert_eq!(refused["reason"], "generated-only");
    assert_eq!(refused["edit"], 0);
    assert_eq!(
        refused["detail"],
        "the edit changes only a node the front end generated"
    );
    assert_eq!(
        refused["action"],
        "fix the mutation: edit the authored node instead (reason, edit, detail)"
    );
    assert_eq!(refused["executed"], json!([]));
    assert_eq!(refused["calls"], json!([]));
    assert_eq!(refused["killer"], Value::Null);
    assert_eq!(refused["rules"], Value::Null);
    assert_eq!(document["counts"]["invalid-mutation"], 1, "{document:#}");
    // No outcome record: the only mutation selected was refused. `--only` resolves only its
    // selection, and a refused selection needs no resolution (its row is its refusal's), so no
    // mutation is resolved and no resolution memo is written. (This moved: every mutation of the
    // list was resolved for `untargeted_rules` before `--only` narrowed the resolution.)
    let cache = dir.join(".kink-flow");
    let written = files(&cache);
    assert!(
        !written
            .iter()
            .any(|path| path.starts_with(OUTCOMES_DIRECTORY)),
        "{written:?}"
    );
    let spec = Sha256Digest::parse(document["spec"]["digest"].as_str().unwrap()).unwrap();
    let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    for mutation in &list.mutations {
        let memo = resolution_path(&cache, spec, mutation);
        assert!(!memo.is_file(), "{}: {written:?}", mutation.id);
    }
    // So which rules no mutation targets is not known: null and not checked, never a list. That
    // a refused mutation still targets the rule its edit resolves to is a full run's
    // (`a_refused_mutation_resolved_on_the_jobs_writes_nothing`).
    assert_eq!(document["untargeted_rules"], Value::Null, "{document:#}");
    assert!(
        document["not_checked"]["untargeted_rules"].is_string(),
        "{document:#}"
    );
}

/// `run --only` resolves only the mutations it selects, since each resolution loads the edited
/// specification: one selected mutation of calc's five is resolved (one `run: resolved` line, one
/// resolution memo written), `untargeted_rules` is null with a `not_checked` entry, and the
/// selected row is the row a full run of a fresh copy gives it, wall times aside.
#[test]
fn only_resolves_only_its_selection() {
    let list = MutationList::read(&flow("calc").join("MUTATIONS.toml")).unwrap();
    // The full run exits 1: calc's `add-swaps-operands` is an unaccounted survivor.
    let run = |name: &str, options: &[&str], exit: u8| {
        let dir = calc(name);
        let lines = std::sync::Mutex::new(Vec::<String>::new());
        let progress = |line: &str| lines.lock().unwrap().push(line.to_owned());
        let front = FrontEnd {
            progress: Some(&progress),
            ..FrontEnd::default()
        };
        let (document, status) = command(&dir, "run", mutations(&dir), options, front);
        assert_eq!(status, exit, "{document:#}");
        let lines = lines.lock().unwrap().clone();
        (dir, document, lines)
    };
    let (dir, only, lines) = run("only-resolves", &["--only", "no-mul"], EXIT_YES);
    assert!(
        lines.contains(&format!(
            "run: resolving 1 of the list's {} mutations (--only)",
            list.mutations.len()
        )),
        "{lines:?}"
    );
    let resolved = lines
        .iter()
        .filter(|line| line.starts_with("run: resolved "))
        .collect::<Vec<_>>();
    assert_eq!(resolved, ["run: resolved 1 of 1"], "{lines:?}");
    let cache = dir.join(".kink-flow");
    let spec = Sha256Digest::parse(only["spec"]["digest"].as_str().unwrap()).unwrap();
    for mutation in &list.mutations {
        assert_eq!(
            resolution_path(&cache, spec, mutation).is_file(),
            mutation.id == "no-mul",
            "{}",
            mutation.id
        );
    }
    assert_eq!(only["mutations"].as_array().unwrap().len(), 1);
    assert_eq!(only["untargeted_rules"], Value::Null, "{only:#}");
    assert!(
        only["not_checked"]["untargeted_rules"].is_string(),
        "{only:#}"
    );
    // The stored report says the same from its first write on.
    let stored: Value =
        serde_json::from_slice(&fs::read(cache.join("report.json")).unwrap()).unwrap();
    assert_eq!(stored["untargeted_rules"], Value::Null);
    assert_eq!(stored["not_checked"], only["not_checked"]);

    let (_, full, lines) = run("only-full", &[], 1);
    assert!(
        lines.contains(&format!(
            "run: resolving the list's {} mutations",
            list.mutations.len()
        )),
        "{lines:?}"
    );
    assert!(full["untargeted_rules"].is_array(), "{full:#}");
    assert!(full.get("not_checked").is_none(), "{full:#}");
    assert_eq!(untimed(row(&only, "no-mul")), untimed(row(&full, "no-mul")));
}

/// `value` without its wall times, the only members that differ between equal runs.
fn untimed(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| {
                    !matches!(key.as_str(), "call_wall_ms" | "wall_ms" | "baseline_ms")
                })
                .map(|(key, value)| (key.clone(), untimed(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(untimed).collect()),
        other => other.clone(),
    }
}

/// RESOLVE: under `run --jobs 4` a refused mutation is resolved on the command's jobs beside
/// the others, once, for `untargeted_rules` alone: as in the serial run it gets its refusal's row,
/// no memo record and no call, every other mutation its memo record, and the rows, the
/// untargeted rules and the cache's files are the serial run's. The progress says `run: resolved
/// n of N` for each n from 1 to N, the live resolutions after those the memo settled.
#[test]
fn a_refused_mutation_resolved_on_the_jobs_writes_nothing() {
    let list = MutationList::read(&flow("calc").join("MUTATIONS.toml")).unwrap();
    let total = list.mutations.len();
    let outputs = ["1", "4"].map(|jobs| {
        let dir = calc(&format!("refused-jobs-{jobs}"));
        let lines = std::sync::Mutex::new(Vec::<String>::new());
        let progress = |line: &str| lines.lock().unwrap().push(line.to_owned());
        let mut runs = Vec::new();
        for round in ["cold", "warm"] {
            lines.lock().unwrap().clear();
            let front = FrontEnd {
                progress: Some(&progress),
                ..refusing("sub-off-by-one")
            };
            let (document, _) = command(&dir, "run", mutations(&dir), &["--jobs", jobs], front);
            let refused = row(&document, "sub-off-by-one");
            assert_eq!(refused["status"], "invalid-mutation", "{refused:#}");
            assert_eq!(refused["reason"], "generated-only");
            assert_eq!(refused["calls"], json!([]));
            let cache = dir.join(".kink-flow");
            let spec = Sha256Digest::parse(document["spec"]["digest"].as_str().unwrap()).unwrap();
            for mutation in &list.mutations {
                assert_eq!(
                    resolution_path(&cache, spec, mutation).is_file(),
                    mutation.id != "sub-off-by-one",
                    "--jobs {jobs} {round}: {}",
                    mutation.id
                );
            }
            let untargeted = document["untargeted_rules"].clone();
            assert!(
                !untargeted
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|rule| rule["start_line"] == 23),
                "{untargeted:#?}"
            );
            let lines = lines.lock().unwrap().clone();
            let from_memo = lines
                .iter()
                .find_map(|line| {
                    line.strip_prefix("run: ")?
                        .strip_suffix(&format!(
                            " of {total} mutations settled from the resolution memo"
                        ))?
                        .parse::<usize>()
                        .ok()
                })
                .unwrap_or(0);
            let live = total - from_memo;
            let resolved = lines
                .iter()
                .filter_map(|line| line.strip_prefix("run: resolved "))
                .map(|counted| {
                    let (n, of) = counted.split_once(" of ").expect("n of N");
                    assert_eq!(of, live.to_string(), "--jobs {jobs} {round}: {lines:?}");
                    n.parse::<usize>().unwrap()
                })
                .collect::<Vec<_>>();
            assert_eq!(
                resolved,
                (1..=live).collect::<Vec<_>>(),
                "--jobs {jobs} {round}: {lines:?}"
            );
            // The live resolutions load the edited specification through the process's
            // bubble-parse cache, on the jobs' threads as on the calling one, so each takes the
            // bubbles its edit leaves alone from an earlier load. The counts are the process's,
            // which this binary's other tests share, so only that some bubble hit is checked.
            let bubbles = lines
                .iter()
                .filter_map(|line| line.strip_prefix("run: bubble parses while resolving: "))
                .collect::<Vec<_>>();
            assert_eq!(bubbles.len(), usize::from(live > 0), "{lines:?}");
            if let Some(bubbles) = bubbles.first() {
                let hits = bubbles
                    .split_once(" hit,")
                    .and_then(|(hits, _)| hits.parse::<u64>().ok());
                assert!(
                    hits.is_some_and(|hits| hits > 0),
                    "--jobs {jobs}: {bubbles}"
                );
            }
            let rows = document["mutations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| {
                    (
                        row["id"].clone(),
                        row["status"].clone(),
                        row["reason"].clone(),
                        row["killer"].clone(),
                    )
                })
                .collect::<Vec<_>>();
            runs.push((rows, untargeted, files(&cache)));
        }
        runs
    });
    assert_eq!(outputs[1], outputs[0]);
}

/// A fuzz kill job of a mutation the front end refused is refused before anything runs, with the
/// front end's next step.
#[test]
fn a_fuzz_kill_job_of_a_refused_mutation_is_refused() {
    let dir = calc("refused-fuzz");
    let templates = dir.join("TEMPLATES.toml");
    fs::write(
        &templates,
        "[[template]]\nid = \"inline-holes\"\nprogram = \"inline\"\n\n  [[template.hole]]\n  \
         name = \"A\"\n  sort = \"Int\"\n  find = \"2 *\"\n  literal = \"2\"\n  range = { \
         min = 0, max = 3 }\n",
    )
    .unwrap();
    let files = CommandFiles {
        templates: Some(templates),
        ..mutations(&dir)
    };
    let (document, status) = command(
        &dir,
        "fuzz",
        files,
        &[
            "--template",
            "inline-holes",
            "--kill",
            "sub-off-by-one",
            "--no-confirm",
        ],
        refusing("sub-off-by-one"),
    );
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(document["job"]["outcome"], "refused", "{document:#}");
    assert_eq!(document["job"]["reason"], "generated-only", "{document:#}");
    // The run it names judges the job's own list.
    let action = document["action"].as_str().unwrap();
    assert!(
        action.starts_with(
            "fix the mutation: edit the authored node instead (kink-flow run FLOW.toml "
        ) && action.ends_with("/MUTATIONS.toml gives the same status)"),
        "{action}"
    );
}

/// Every object of `document` with a string `module` and an unsigned `index`, by its JSON
/// pointer.
fn rule_objects(value: &Value, pointer: &str, into: &mut BTreeSet<String>) {
    match value {
        Value::Object(object) => {
            if object.get("module").is_some_and(Value::is_string)
                && object.get("index").is_some_and(Value::is_u64)
            {
                into.insert(pointer.to_owned());
            }
            for (key, value) in object {
                rule_objects(value, &format!("{pointer}/{key}"), into);
            }
        }
        Value::Array(values) => {
            for (index, value) in values.iter().enumerate() {
                rule_objects(value, &format!("{pointer}/{index}"), into);
            }
        }
        _ => {}
    }
}

/// Mark every visited object with a unique `visit` number and return the visits.
fn visited(document: &mut Value) -> Vec<RuleRef> {
    let mut visits = Vec::new();
    visit_rules(document, &mut |rule, object: &mut Map<String, Value>| {
        assert!(!object.contains_key("visit"), "visited twice: {object:?}");
        object.insert("visit".into(), json!(visits.len()));
        visits.push(rule.clone());
    });
    visits
}

fn scfetch_k() -> &'static str {
    kink_patch::repo::repo_text("kink/testdata/k/r0c/scfetch.k")
}

/// A private flow over kink-native's fixture `r0c/scfetch.k`, whose short-circuit analysis flags
/// the rules `fetch` and `fetch-halt-bug`: every document's `spec.short_circuit` names them and
/// the equation of `decode` through which each depends on the reading.
fn scfetch(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-front-end-{}", std::process::id()))
        .join(test)
        .join("scfetch");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("scfetch.k"), scfetch_k()).unwrap();
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nentry = \"scfetch.k\"\nmain_module = \"SCFETCH\"\nsyntax_module = \
         \"SCFETCH-SYNTAX\"\n\n[[program]]\nid = \"fetch\"\ntext = \"# fetch\"\n",
    )
    .unwrap();
    dir
}

/// Every object of `documents` with a string `module` and an unsigned `index` is visited once,
/// and names a baseline sentence of `loaded` with that sentence's label.
fn assert_every_rule_visited_once(
    loaded: &kink_corpus::LoadedSource,
    documents: Vec<(&str, Value)>,
) -> Vec<(String, Value)> {
    let mut marked_documents = Vec::new();
    for (name, mut document) in documents {
        let mut expected = BTreeSet::new();
        rule_objects(&document, "", &mut expected);
        assert!(!expected.is_empty(), "{name}: no rule objects");
        let visits = visited(&mut document);
        let mut marked = BTreeSet::new();
        rule_objects(&document, "", &mut marked);
        assert_eq!(marked, expected, "{name}");
        assert_eq!(visits.len(), expected.len(), "{name}");
        for rule in &visits {
            // Each names a sentence of the baseline, with that sentence's label when it has one.
            let sentence = loaded
                .baseline
                .sentence(&rule.at)
                .unwrap_or_else(|| panic!("{name}: {:?} is no baseline sentence", rule.at));
            let label = sentence
                .attributes()
                .string(k_rust::definition::AttributeKey::Label);
            if let Some(given) = &rule.label {
                assert_eq!(Some(given.as_str()), label, "{name}: {:?}", rule.at);
            }
        }
        marked_documents.push((name.to_owned(), document));
    }
    marked_documents
}

/// An annotation as a front end writes it: the sentence's name in the front end's terms.
fn annotate(document: &mut Value) {
    visit_rules(document, &mut |rule, object| {
        object.insert(
            "krs".into(),
            json!({"item": format!("item-{}-{}", rule.at.module, rule.at.index)}),
        );
    });
}

#[test]
fn the_annotation_reaches_the_printed_and_the_stored_run_document() {
    let dir = calc("annotate");
    // The list's one survivor is a control, so the run's status is its verdicts' (0).
    flow_support::calc_control(&dir);
    let front = || FrontEnd {
        annotate: Some(&annotate),
        ..FrontEnd::default()
    };
    let (run, status) = command(&dir, "run", mutations(&dir), &[], front());
    assert_eq!(status, EXIT_YES, "{run:#}");
    let mut objects = BTreeSet::new();
    rule_objects(&run, "", &mut objects);
    let mut annotated = 0;
    visit_rules(&mut run.clone(), &mut |_, object| {
        assert!(object.contains_key("krs"), "{object:?}");
        annotated += 1;
    });
    assert_eq!(annotated, objects.len());
    // `report` prints what `run` printed.
    let (report, status) = command(&dir, "report", CommandFiles::default(), &[], front());
    assert_eq!(status, EXIT_YES);
    assert_eq!(report, run);
    // The coverage document names each rule by its front-end item, in its id too.
    let (coverage, _) = command(&dir, "coverage", CommandFiles::default(), &[], front());
    let ids = coverage["families"]["rules"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["id"].as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    assert!(
        !ids.is_empty() && ids.iter().all(|id| id.starts_with("rule:item-")),
        "{ids:?}"
    );
    let rendered = verdicts(&coverage).unwrap();
    // The header names the annotation's version exactly when the document carries one.
    assert!(!rendered.contains("krs_annotation"), "{rendered}");
    let mut versioned = coverage.clone();
    versioned["krs"] = json!({"version": 2});
    let rendered = verdicts(&versioned).unwrap();
    assert!(
        rendered.contains(&format!(
            "{}krs_annotation = 2\n",
            flow_support::solver_lines()
        )),
        "{rendered}"
    );
}

/// A front end's spelling: its program, then its selection of the corpus.
struct Krs;

impl CommandSpelling for Krs {
    fn command(&self, verb: Verb) -> String {
        format!("krs kink {} --definition main", verb.as_str())
    }
}

#[test]
fn next_steps_name_the_front_end_command() {
    let krs = Krs;
    assert_eq!(krs.command(Verb::Run), "krs kink run --definition main");
    assert_eq!(krs.verb(Verb::Run), "krs kink run --definition main");
    assert_eq!(
        KinkFlowSpelling.command(Verb::Run),
        "kink-flow run FLOW.toml MUTATIONS.toml"
    );
    assert_eq!(KinkFlowSpelling.verb(Verb::Coverage), "kink-flow coverage");
    let conflict = action_spelled("error", Some("outcome-conflict"), &krs).unwrap();
    assert!(
        conflict.ends_with("run `krs kink run --definition main --verify`"),
        "{conflict}"
    );
    let corpus = action_spelled("error", Some("baseline-mismatch:add"), &krs).unwrap();
    assert!(
        corpus.ends_with("run `krs kink coverage --definition main --verify`"),
        "{corpus}"
    );
    // Under kink-flow's own spelling every action is the one `action` gives.
    let reasons = [
        None,
        Some("baseline-findings"),
        Some("mutant-findings"),
        Some("inconsistent-mutant"),
        Some("consistency-open"),
        Some("host-stack-refused"),
        Some("outcome-conflict"),
        Some("baseline-mismatch:add"),
        Some("program-refused:add"),
        Some("no-comparable-program"),
        Some("resolution-mismatch"),
        Some("outcome-mismatch:add"),
        Some("campaign-refused"),
    ];
    for status in kink_flow::search::STATUSES {
        for reason in reasons {
            assert_eq!(
                action_spelled(status, reason, &KinkFlowSpelling).as_deref(),
                action(status, reason),
                "{status} {reason:?}"
            );
        }
    }
    // The missing report's next step, through `dispatch`.
    let dir = calc("spelling");
    let front = FrontEnd {
        spelling: &krs,
        ..FrontEnd::default()
    };
    let (missing, status) = command(&dir, "report", CommandFiles::default(), &[], front);
    assert_eq!(status, EXIT_UNASKED);
    let detail = missing["detail"].as_str().unwrap();
    assert!(
        detail.ends_with("run `krs kink run --definition main` first"),
        "{detail}"
    );
    // The check document's coverage detail, with no result records yet.
    let front = FrontEnd {
        spelling: &krs,
        ..FrontEnd::default()
    };
    let (checked, _) = command(&dir, "check", mutations(&dir), &[], front);
    let detail = checked["coverage"]["detail"].as_str().unwrap();
    assert!(
        detail.contains("(run `krs kink coverage --definition main`)"),
        "{detail}"
    );
}

/// Rewrite the manifest of `dir` with its programs in reverse order: the same programs, which
/// the search tries the other way round; a program's digest does not name its place, so every
/// result record stays in use.
fn reverse_programs(dir: &Path) {
    let manifest = dir.join("FLOW.toml");
    let mut value: toml::Table = fs::read_to_string(&manifest).unwrap().parse().unwrap();
    if let Some(toml::Value::Array(programs)) = value.get_mut("program") {
        programs.reverse();
    }
    fs::write(&manifest, toml::to_string(&value).unwrap()).unwrap();
}

/// Under the Z3 profile a document names the Z3 build its verdicts were decided on (`z3`, k-rust's
/// `z3_build`) and the rendering's header names it after `profile` (`z3_version`, and
/// `z3_library_sha256` when the build names its library); under the portable profile neither the
/// document nor the rendering names a Z3 build. The rendering names exactly what the document
/// holds: a build that could not name its library has no digest line.
#[test]
fn the_header_names_the_z3_build_under_the_z3_profile() {
    let dir = calc("z3-build");
    let (document, status) = command(
        &dir,
        "coverage",
        CommandFiles::default(),
        &[],
        FrontEnd::default(),
    );
    assert_eq!(status, EXIT_YES, "{document:#}");
    let rendered = verdicts(&document).unwrap();
    assert!(
        rendered.starts_with(&format!(
            "{}{}\n",
            flow_support::heading("coverage"),
            flow_support::solver_lines()
        )),
        "{rendered}"
    );
    if cfg!(feature = "z3") {
        let build = k_rust::backend::z3_build().unwrap();
        assert_eq!(
            document["z3"],
            json!({"version": build.version, "library_sha256": build.library_sha256})
        );
        assert!(rendered.contains("\nz3_version = "), "{rendered}");
    } else {
        assert_eq!(document.get("z3"), None, "{document:#}");
        assert!(!rendered.contains("z3_"), "{rendered}");
    }
    let unnamed = json!({
        "schema": "kink-flow-run",
        "profile": "z3",
        "z3": {"version": "5.3.3.0", "library_sha256": null},
        "spec": {"outcome": "admitted"},
        "mutations": [],
    });
    assert_eq!(
        verdicts(&unnamed).unwrap(),
        format!(
            "{}profile = \"z3\"\nz3_version = \"5.3.3.0\"\n\n[run.spec]\noutcome = \"admitted\"\n",
            flow_support::heading("run")
        )
    );
}

#[test]
fn the_command_line_prints_verdicts() {
    let dir = calc("command-line");
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .args(["coverage"])
        .arg(dir.join("FLOW.toml"))
        .args(["--output", "verdicts"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_YES)));
    let printed = String::from_utf8(output.stdout).unwrap();
    let (document, _) = command(
        &dir,
        "coverage",
        CommandFiles::default(),
        &[],
        FrontEnd::default(),
    );
    assert_eq!(printed, verdicts(&document).unwrap());
    // A mutation list that does not decode: the run document has no specification, and the
    // rendering says that the list was refused; its text goes to stderr.
    let bad = dir.join("bad.toml");
    fs::write(&bad, "this is not TOML [").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .arg("run")
        .arg(dir.join("FLOW.toml"))
        .arg(&bad)
        .args(["--output", "verdicts"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let printed = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        printed,
        format!(
            "{}{}\n[run.mutation_list]\noutcome = \"refused\"\n",
            flow_support::heading("run"),
            flow_support::solver_lines()
        )
    );
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.starts_with("kink-flow: mutation_list: refused: "),
        "{stderr}"
    );
    // A manifest that does not decode: the stage and the reason, and the key on stderr.
    let bad_flow = dir.join("BAD-FLOW.toml");
    fs::write(&bad_flow, "[spec]\nentry = 3\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .arg("coverage")
        .arg(&bad_flow)
        .args(["--output", "verdicts"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let printed = String::from_utf8(output.stdout).unwrap();
    assert!(
        printed.ends_with(
            "[coverage.spec]\noutcome = \"refused\"\nstage = \"manifest\"\nreason = \"invalid-manifest\"\n"
        ),
        "{printed}"
    );
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.starts_with("kink-flow: spec: manifest invalid-manifest: ")
            && stderr.contains("spec.entry"),
        "{stderr}"
    );
    // A stopped run renders where it stopped; the details name the stop and its text.
    let stopped = json!({
        "schema": "kink-flow-run",
        "spec": {"outcome": "admitted"},
        "mutations": [
            {"id": "a", "status": "killed"},
            {"id": "b", "status": "error", "reason": "baseline-mismatch:add", "detail": "drift"},
        ],
        "stopped": {"mutation": "b", "reason": "baseline-mismatch:add"},
    });
    assert!(
        verdicts(&stopped)
            .unwrap()
            .ends_with("\n[run.stopped]\nmutation = \"b\"\nreason = \"baseline-mismatch:add\"\n")
    );
    assert_eq!(
        refusal_details(&stopped),
        ["stopped at b: baseline-mismatch:add: drift"]
    );
    // A mutation its author must fix renders its reason, a function of the specification and
    // the mutation; its text is a detail. A verdict's reason is not rendered.
    let refused = json!({
        "schema": "kink-flow-run",
        "spec": {"outcome": "admitted"},
        "mutations": [
            {"id": "a", "status": "invalid-mutation", "reason": "unknown-label", "detail": "no rule"},
            {"id": "b", "status": "not-admitted", "reason": "inconsistent-mutant", "action": "fix"},
            {"id": "c", "status": "unknown", "reason": "stack-stop"},
        ],
    });
    let rendered = verdicts(&refused).unwrap();
    assert!(
        rendered.ends_with(
            "\n[[run.mutation]]\nid = \"a\"\nstatus = \"invalid-mutation\"\nreason = \
             \"unknown-label\"\n\n[[run.mutation]]\nid = \"b\"\nstatus = \"not-admitted\"\nreason = \
             \"inconsistent-mutant\"\n\n[[run.mutation]]\nid = \"c\"\nstatus = \"unknown\"\n"
        ),
        "{rendered}"
    );
    assert_eq!(
        refusal_details(&refused),
        [
            "mutation a: invalid-mutation unknown-label: no rule",
            "mutation b: not-admitted inconsistent-mutant: fix",
        ]
    );
    // A KRS corpus is refused by kink-flow, naming the command to use.
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nkrs = { package = \"plus\", definition = \"main\" }\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .arg("check")
        .arg(dir.join("FLOW.toml"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    let detail = document["spec"]["detail"].as_str().unwrap();
    assert!(
        detail.starts_with("spec.krs: a KRS corpus: run `krs kink"),
        "{detail}"
    );
}

mod kink_tier {
    use super::*;

    /// The rules of every document visited; in a flagged definition's documents, every compiled
    /// sentence a short-circuit cause names (the rule, each function link's equation) carries the
    /// baseline sentences it was compiled from, and each of them is visited.
    #[test]
    #[ignore = "kink"]
    fn every_rule_a_document_names_is_visited_once() {
        let dir = calc("names");
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let loaded = load_source(&corpus_source(&manifest)).unwrap();
        let (coverage, _) = command(
            &dir,
            "coverage",
            CommandFiles::default(),
            &[],
            FrontEnd::default(),
        );
        let (run, _) = command(&dir, "run", mutations(&dir), &[], FrontEnd::default());
        let (check, _) = command(&dir, "check", mutations(&dir), &[], FrontEnd::default());
        assert_every_rule_visited_once(
            &loaded,
            vec![("coverage", coverage), ("run", run), ("check", check)],
        );

        let dir = scfetch("names-exclusion");
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let loaded = load_source(&corpus_source(&manifest)).unwrap();
        let (check, status) = command(
            &dir,
            "check",
            CommandFiles::default(),
            &[],
            FrontEnd::default(),
        );
        // A flagged rule is no definition exclusion: each run is judged by its own readings, so
        // `check` makes no program `excluded` for it and passes.
        assert_eq!(status, EXIT_YES, "{check:#}");
        let (coverage, _) = command(
            &dir,
            "coverage",
            CommandFiles::default(),
            &[],
            FrontEnd::default(),
        );
        for (name, document) in
            assert_every_rule_visited_once(&loaded, vec![("check", check), ("coverage", coverage)])
        {
            assert!(document["spec"]["exclusion"].is_null(), "{name}");
            let exclusion = &document["spec"]["short_circuit"];
            let causes = exclusion["causes"].as_array().unwrap();
            assert_eq!(causes.len(), 2, "{name}: {exclusion:#}");
            for cause in causes {
                let equations = cause["links"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|link| link["link"] == "function")
                    .map(|link| &link["equation"]);
                for sentence in std::iter::once(&cause["rule"]).chain(equations) {
                    let authors = sentence["authors"].as_array().unwrap();
                    assert_eq!(authors.len(), 1, "{name}: {sentence:#}");
                    let author = &authors[0];
                    assert!(
                        author["visit"].is_u64(),
                        "{name}: not visited: {sentence:#}"
                    );
                    // The baseline sentence is the one the compiled sentence's position names.
                    assert_eq!(author["module"], sentence["module"], "{name}: {sentence:#}");
                    assert_eq!(
                        author["start_line"], sentence["location"]["start_line"],
                        "{name}: {sentence:#}"
                    );
                }
            }
        }
    }

    #[test]
    #[ignore = "kink"]
    fn verdicts_do_not_depend_on_the_cache_or_the_order() {
        let corpus = calc("verdicts-corpus");
        let reversed = calc("verdicts-reversed");
        let document = |dir: &Path, verb: &str, options: &[&str]| {
            let files = if verb == "run" {
                mutations(dir)
            } else {
                CommandFiles::default()
            };
            command(dir, verb, files, options, FrontEnd::default()).0
        };
        let render = |dir: &Path, verb: &str, options: &[&str]| {
            verdicts(&document(dir, verb, options)).unwrap()
        };
        let cold_coverage = render(&corpus, "coverage", &[]);
        let cold_document = document(&corpus, "run", &[]);
        let cold = verdicts(&cold_document).unwrap();
        let warm = render(&corpus, "run", &[]);
        let warm_coverage = render(&corpus, "coverage", &[]);
        // The programs in reverse order, on a cache with result records and no outcome record or
        // hint.
        document(&reversed, "coverage", &[]);
        reverse_programs(&reversed);
        let reversed_document = document(&reversed, "run", &[]);
        let executed = |document: &Value| {
            document["mutations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| {
                    row["executed"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .map(|entry| entry["program"].clone())
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        };
        assert_ne!(
            executed(&cold_document),
            executed(&reversed_document),
            "the reversed manifest ran the programs in another order"
        );
        let other_order = verdicts(&reversed_document).unwrap();
        assert_eq!(cold, warm);
        // The order of `FLOW.toml` is an input of the killer (the first killing program in the search's
        // order, with no lock), never of a status: the renderings differ in `killer` lines only.
        let without_killers = |text: &str| {
            text.lines()
                .filter(|line| !line.starts_with("killer = "))
                .collect::<Vec<_>>()
                .join("\n")
        };
        assert_eq!(without_killers(&cold), without_killers(&other_order));
        assert_ne!(
            cold, other_order,
            "the reversed manifest names other killers"
        );
        assert_eq!(cold_coverage, warm_coverage);
        // Version 6 names the solver profile, and no schedule; version 8 the Z3 build under Z3.
        assert!(
            cold.starts_with(&format!(
                "{}{}\n[run.spec]\noutcome = \"admitted\"\n",
                flow_support::heading("run"),
                flow_support::run_lines()
            )),
            "{cold}"
        );
        // A first-kill rendering writes each killed mutation's killer, a function of the inputs, and
        // no `killed_by`, which first-kill does not establish.
        assert!(!cold.contains("killed_by"), "{cold}");
        assert!(
            cold.contains(
                "\n[[run.mutation]]\nid = \"add-swaps-operands\"\nstatus = \"survived\"\n"
            ),
            "{cold}"
        );
        assert!(
        cold.contains(
            "\n[[run.mutation]]\nid = \"add-becomes-sub\"\nstatus = \"killed\"\nkiller = \"add\"\n"
        ),
        "{cold}"
    );
        // calc's authored rules all fire; its corpus never heats a right operand.
        assert!(
            cold_coverage.contains(
                "\n[coverage.rules]\nopen = [\n  \"rule:mul:heat:2\",\n  \"rule:add:heat:2\",\n  \
             \"rule:sub:heat:2\",\n]\n"
            ),
            "{cold_coverage}"
        );
        // A document that is neither is refused, naming what it is.
        assert!(
            verdicts(&json!({"schema": "kink-flow-check"}))
                .unwrap_err()
                .contains("kink-flow-check")
        );
    }

    #[test]
    #[ignore = "kink"]
    fn a_refused_mutation_leaves_the_other_rows_as_without_it() {
        let refused_dir = calc("refused-list");
        let plain_dir = calc("plain-list");
        // The list's one survivor is a control, so the plain run's status is its verdicts' (0).
        flow_support::calc_control(&refused_dir);
        flow_support::calc_control(&plain_dir);
        let options: [&str; 0] = [];
        let (with, status) = command(
            &refused_dir,
            "run",
            mutations(&refused_dir),
            &options,
            refusing("sub-off-by-one"),
        );
        assert_eq!(status, EXIT_UNASKED, "{with:#}");
        let (without, status) = command(
            &plain_dir,
            "run",
            mutations(&plain_dir),
            &options,
            FrontEnd::default(),
        );
        assert_eq!(status, EXIT_YES, "{without:#}");
        let key = |row: &Value| {
            (
                row["status"].clone(),
                row["reason"].clone(),
                row["killer"].clone(),
                row["executed"].as_array().map(|executed| {
                    executed
                        .iter()
                        .map(|e| e["program"].clone())
                        .collect::<Vec<_>>()
                }),
            )
        };
        for plain in without["mutations"].as_array().unwrap() {
            let id = plain["id"].as_str().unwrap();
            if id == "sub-off-by-one" {
                assert_eq!(plain["status"], "killed");
                assert_eq!(row(&with, id)["status"], "invalid-mutation");
                continue;
            }
            assert_eq!(key(row(&with, id)), key(plain), "{id}");
        }
        // `check --mutations` refuses it too, with the front end's reason and next step.
        let (checked, status) = command(
            &refused_dir,
            "check",
            mutations(&refused_dir),
            &[],
            refusing("sub-off-by-one"),
        );
        assert_eq!(status, EXIT_UNASKED, "{checked:#}");
        let checked_row = row(&checked, "sub-off-by-one");
        assert_eq!(checked_row["outcome"], "refused", "{checked_row:#}");
        assert_eq!(checked_row["refusals"][0]["reason"], "generated-only");
        assert_eq!(
            checked_row["refusals"][0]["next"],
            "edit the authored node instead"
        );
        assert_eq!(row(&checked, "add-becomes-sub")["outcome"], "ok");
        let (_, status) = command(
            &refused_dir,
            "check",
            mutations(&refused_dir),
            &[],
            FrontEnd::default(),
        );
        assert_eq!(status, EXIT_YES);
    }
}
