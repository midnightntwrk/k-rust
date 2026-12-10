//! fz26 KINK-BASELINE-FINDINGS (finding KINK-BASELINE-TRUST): kink counts no kill on a definition
//! whose full critical-pair check has a finding the author has not named as a premise.
//!
//! The fixtures `testdata/flow/findings/*` are the seven DATAEND-review repros that a kink mutation
//! can express (copied from `probe-kinkflow-review/flows` on fz26/kinkflow-review 790a695de, their
//! `run.json` left out). Each mutation edits only the rewrite rule `go`, writing one constant where
//! the baseline writes another, and in each the two constants are equal in every model of the
//! definition (r3-plainq: `q(_) => a` and `q(_) => bb`, so `a = bb`). Before this ticket kink-flow
//! killed all seven through the whole-term slot, with no diagnostic; the fuzz refused all seven as
//! not comparable (three genuine findings, four undecided).
//!
//! - Each is `unknown` with reason `baseline-findings`, its findings named with their verdicts,
//!   `results` marks the comparable program unable to kill, and a query `no` is `unknown` while
//!   a hit stays a hit.
//! - With every finding named in `[spec] assume_joined` (the names `results` prints, which are
//!   k-rust-fuzz's names byte for byte: `NAMES` is pinned here and in k-rust-fuzz's
//!   `tests/kink_names.rs`), each repro whose findings are all undecided is `killed` again; the
//!   names of a genuine finding refuse the specification (`decided`: the premise would be known
//!   to be false).
//! - A name that names no finding refuses the specification (stage `assume-joined`), as do a
//!   former position name and a side-prefixed name, each with its reason.
//! - A line inserted above the named equations moves no name: the specification is admitted and
//!   the execution digest is the same (KINK-FINDING-NAMES test 12).
//! - A tier-1 store that says `killed` (as a run before this ticket wrote it) decides nothing.
//! - `check` fails on each, with and without `--mutations`, naming each finding with what to do
//!   by its verdict, while its program stays `ok`; with every finding named it passes.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_corpus::Store;
use kink_corpus::cli::DEFINITION_STACK_BYTES;
use kink_flow::{
    FlowManifest, MutationList,
    admit::admit,
    cli::{CheckOptions, EXIT_NO, EXIT_YES, check, check_with},
    coverage::{CoverageOptions, coverage},
    digest::{execution_digest, mutation_identity, outcome_context},
    outcomes::{CachedOutcome, OutcomeRecord, OutcomeStore},
    pattern::PatternList,
    query::{QueryOptions, query},
    resolve,
    search::{RunOptions, run},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

/// The seven repros, each with the names of its findings (k-rust-backend
/// `data_term::names::finding_name`: kind, sentences and the digest of the compiled sentences)
/// and their verdicts. k-rust-fuzz's `tests/kink_names.rs` pins the same names from the fuzz's
/// `definition-findings` (test 10 of KINK-FINDING-NAMES: one name in both).
const NAMES: [(&str, &[(&str, &str)]); 7] = [
    (
        "diamond",
        &[
            (
                r##"root:overload:".List{\"_,__DIA-SYNTAX_Exps_Exp_Exps\"}_Exps":".List{\"_,__DIA-SYNTAX_Ids_Id2_Ids\"}_Ids",overload:".List{\"_,__DIA-SYNTAX_Exps_Exp_Exps\"}_Exps":".List{\"_,__DIA-SYNTAX_Vals_Val_Vals\"}_Vals"#e0e2d49e80ac098471b268e5d0957c07"##,
                "genuine",
            ),
            (
                r##"root:overload:"_,__DIA-SYNTAX_Exps_Exp_Exps":"_,__DIA-SYNTAX_Ids_Id2_Ids",overload:"_,__DIA-SYNTAX_Exps_Exp_Exps":"_,__DIA-SYNTAX_Vals_Val_Vals"#3e9c0240ea36b8bef33a0d64fb73f725"##,
                "genuine",
            ),
        ],
    ),
    (
        "r3-modov",
        &[
            (
                r"root:id:23200bd5eccd9cd22c483cd03cf594becd61d0f12c7f0578afe3cd9e504ca3c6,id:28f258802bbbd847568a200c6e03b9d18edb5f3a79ffccbc02cc1043ca09a985#d7d7536159f49b9f48840b2747c39672",
                "undecided",
            ),
            (
                r#"inner:id:28f258802bbbd847568a200c6e03b9d18edb5f3a79ffccbc02cc1043ca09a985,overload:"_,__MO-SYNTAX_Exps_Exp_Exps":"_,__MO-SYNTAX_Ids_Id_Ids"@0#01f98e20ebee3899deba9d044c071cd6"#,
                "undecided",
            ),
        ],
    ),
    (
        "r3-plainq",
        &[(
            r"root:id:6285b82dbb479e5dc14dcefd8e60504a09e6e2a190026465403c16d2b6bc23e2,id:7c934d95ccea860a412974582dd2e4a4228f3cb2b3efeede5193d257222a2ca0#332462016bfe1e2ce5c213c0766435bf",
            "genuine",
        )],
    ),
    (
        "r3-propagate",
        &[
            (
                r##"root:overload:".List{\"_,__PR-SYNTAX_Exps_Exp_Exps\"}_Exps":".List{\"_,__PR-SYNTAX_Ids_Id2_Ids\"}_Ids",overload:".List{\"_,__PR-SYNTAX_Exps_Exp_Exps\"}_Exps":".List{\"_,__PR-SYNTAX_Vals_Val_Vals\"}_Vals"#bc116ab82de2655772dca03fa265e355"##,
                "genuine",
            ),
            (
                r##"root:overload:"_,__PR-SYNTAX_Exps_Exp_Exps":"_,__PR-SYNTAX_Ids_Id2_Ids",overload:"_,__PR-SYNTAX_Exps_Exp_Exps":"_,__PR-SYNTAX_Vals_Val_Vals"#d3238c0eda36723efcbe22a232a8457b"##,
                "genuine",
            ),
        ],
    ),
    (
        "r4-empty",
        &[(
            r"root:id:29a09fc3eebc245937e7033fb61caacaddac13a5a6737e02b53341eec6034699,id:3e0249e570bb8f33a168bdf568d46fc3509c6c938da8acea24130992d34423f3#872a41f43fc7b49a500829846d0b7b24",
            "undecided",
        )],
    ),
    (
        "r4-hookite",
        &[(
            r"hook:id:9a2851fd5b11489fb8c0788cdfc6810987bc0dd0f05c1a432492c859bbb9dcf5#a497f10fae54cf8fda111d7fcce92f8a",
            "undecided",
        )],
    ),
    (
        "r4-partnorule",
        &[(
            r"root:id:29a09fc3eebc245937e7033fb61caacaddac13a5a6737e02b53341eec6034699,id:3e0249e570bb8f33a168bdf568d46fc3509c6c938da8acea24130992d34423f3#872a41f43fc7b49a500829846d0b7b24",
            "undecided",
        )],
    ),
];

/// r4-empty's one finding (undecided), which a premise can assume.
const R4_EMPTY: &str = NAMES[4].1[0].0;

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-findings-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A private copy of `findings/<name>`, with `assume_joined` added to its `[spec]` when given.
fn repro(name: &str, test: &str, assume_joined: Option<&[&str]>) -> PathBuf {
    let dir = scratch(test).join(name);
    copy_dir(&flow(&format!("findings/{name}")), &dir);
    if let Some(names) = assume_joined {
        let manifest = dir.join("FLOW.toml");
        let text = fs::read_to_string(&manifest).unwrap();
        let list = names
            .iter()
            .map(|name| format!("{name:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        let text = text.replacen(
            "[spec]\n",
            &format!("[spec]\nassume_joined = [{list}]\n"),
            1,
        );
        fs::write(&manifest, text).unwrap();
    }
    dir
}

fn search(dir: &Path) -> (Value, bool) {
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    run(
        &manifest,
        &list,
        &RunOptions {
            programs: Vec::new(),
            programs_from: None,
            try_killers: Vec::new(),
            poll_floor: None,
            candidates: None,
            jobs: None,
            memory_reserve_kib: None,
            only: Vec::new(),
            cache: None,
            compile_workers: None,
            memo: kink_flow::memo::MemoUse::On,
            prune: None,
            schedule: kink_campaign::ScheduleMode::FirstKill,
            lock: None,
            locked: false,
            from: Vec::new(),
        },
    )
}

fn row(document: &Value) -> &Value {
    let rows = document["mutations"].as_array().unwrap();
    assert_eq!(rows.len(), 1, "{document:#}");
    &rows[0]
}

/// `(name, verdict)` of each finding of a findings list, as written.
fn named(findings: &Value) -> Vec<(String, String)> {
    findings
        .as_array()
        .unwrap_or_else(|| panic!("{findings:#}"))
        .iter()
        .map(|finding| {
            (
                finding["name"].as_str().unwrap().to_owned(),
                finding["verdict"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

fn expected(names: &[(&str, &str)]) -> Vec<(String, String)> {
    names
        .iter()
        .map(|(name, verdict)| ((*name).to_owned(), (*verdict).to_owned()))
        .collect()
}

fn on_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(DEFINITION_STACK_BYTES)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

mod kink_tier {
    use super::*;

    /// Fail at base: all seven were `killed` by `one`.
    #[test]
    #[ignore = "kink"]
    fn the_seven_repros_are_unknown_until_their_findings_are_named() {
        on_stack(|| {
            for (name, names) in NAMES {
                let dir = repro(name, "gate", None);
                let (document, ok) = search(&dir);
                assert!(ok, "{name}: {document:#}");
                let mutation = row(&document);
                assert_eq!(mutation["status"], "unknown", "{name}: {mutation:#}");
                assert_eq!(mutation["reason"], "baseline-findings", "{name}");
                assert_eq!(mutation["killer"], Value::Null, "{name}");
                assert_eq!(mutation["calls"], json!([]), "{name}: no call is made");
                assert_eq!(named(&mutation["findings"]), expected(names), "{name}");
                assert!(
                    mutation["action"]
                        .as_str()
                        .unwrap()
                        .contains("assume_joined"),
                    "{name}"
                );
                assert_eq!(document["data"]["has_data"], false, "{name}");
                assert_eq!(document["data"]["assume_joined"], json!([]), "{name}");
                assert_eq!(named(&document["data"]["findings"]), expected(names));
                let program = &document["programs"][0];
                assert_eq!(program["class"], "comparable", "{name}: {program:#}");
                assert_eq!(program["unable_to_kill"], "baseline-findings", "{name}");

                // `results` lists the findings and marks the comparable row.
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                let (listed, ok) = coverage(&manifest, &CoverageOptions::default());
                assert!(ok, "{name}: {listed:#}");
                assert_eq!(named(&listed["data"]["findings"]), expected(names));
                assert_eq!(listed["programs"][0]["unable_to_kill"], "baseline-findings");

                // The names `results` prints, given back as premises, kill again, unless a
                // finding is genuine, whose name refuses the specification.
                let printed = named(&listed["data"]["findings"])
                    .into_iter()
                    .map(|(name, _)| name)
                    .collect::<Vec<_>>();
                let premises = printed.iter().map(String::as_str).collect::<Vec<_>>();
                let dir = repro(name, "named", Some(&premises));
                if names.iter().any(|(_, verdict)| *verdict == "genuine") {
                    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                    let (refused, ok) = coverage(&manifest, &CoverageOptions::default());
                    assert!(!ok, "{name}");
                    assert_eq!(refused["spec"]["reason"], "decided", "{name}: {refused:#}");
                    continue;
                }
                let (document, ok) = search(&dir);
                assert!(ok, "{name}: {document:#}");
                let mutation = row(&document);
                assert_eq!(mutation["status"], "killed", "{name}: {mutation:#}");
                assert_eq!(mutation["killer"], "one", "{name}");
                assert_eq!(document["data"]["has_data"], true, "{name}");
                // The manifest keeps the names sorted.
                let mut sorted = printed.clone();
                sorted.sort_unstable();
                assert_eq!(document["data"]["assume_joined"], json!(sorted));
                assert!(
                    document["data"]["findings"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|finding| finding["assumed"] == true),
                    "{name}"
                );
                assert_eq!(document["programs"][0].get("unable_to_kill"), None);
            }
        });
    }

    /// The runner's own gate (kink-campaign, for every caller: kink-corpus's campaigns as well as
    /// kink-flow, which decides before it calls): every mutant of a baseline with a finding left
    /// is `BaselineFindings`, unknown, before it compiles; with the finding named through the
    /// session, the same mutant is killed.
    #[test]
    #[ignore = "kink"]
    fn the_runner_refuses_every_mutant_of_a_baseline_with_findings() {
        use kink_campaign::{
            BaselineSession, Campaign, CampaignOptions, MutantScopeFailure, MutantStatus,
            RunOptions, ScheduleMode, SelectionPolicy, TestCase, run_campaign_multi_with,
        };
        on_stack(|| {
            let dir = repro("r4-empty", "runner", None);
            let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
            let admission = admit(&manifest);
            let spec = admission.spec.as_ref().unwrap();
            let test = admission.programs[0].outcome.clone().unwrap();
            let tests = [TestCase {
                start_readings: Vec::new(),
                oracles: kink_flow::results::fixed_oracles(),
                ..test
            }];
            let module = k_rust::kast::identifier::encode(&manifest.spec.main_module);
            let campaign = Campaign {
                validator: &spec.validator,
                module: &module,
                observation: &[],
                classify: &kink_corpus::runner::all_normal,
                tickets: None,
                tests: &tests,
                budget: kink_flow::results::execution_budget(manifest.budget),
            };
            let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
            let resolved = resolve(&manifest, &spec.loaded, &list.mutations[0]).unwrap();
            let generation = resolved.generation(spec.validator.baseline()).unwrap();
            let options = CampaignOptions {
                schedule: ScheduleMode::FirstKill,
                selection: SelectionPolicy::None,
                share_evidence: false,
                run: RunOptions::default(),
                compile_workers: 1,
            };
            for (names, status, failure) in [
                (
                    Vec::new(),
                    MutantStatus::Unknown,
                    Some(MutantScopeFailure::BaselineFindings),
                ),
                (vec![R4_EMPTY.to_owned()], MutantStatus::Killed, None),
            ] {
                let mut session = BaselineSession::new(&spec.validator).assuming(names);
                let run = run_campaign_multi_with(
                    &campaign,
                    std::slice::from_ref(&generation),
                    &options,
                    &mut session,
                )
                .unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant");
                };
                assert_eq!(mutant.report.status, status);
                assert_eq!(mutant.plan.mutant_failure, failure);
                assert_eq!(
                    session.baseline_data().map(|data| data.has_data()),
                    Some(failure.is_none())
                );
            }
        });
    }

    /// A name that names no finding, a side-prefixed name (kink's list is about both
    /// definitions), a former position name and a name without its digest refuse the
    /// specification at stage `assume-joined`, each with its reason, and the last two with the
    /// name of the finding they read as now; a text of neither grammar is refused at decode.
    #[test]
    #[ignore = "kink"]
    fn a_name_that_names_no_finding_refuses_the_specification() {
        on_stack(|| {
            let readable = R4_EMPTY.rsplit_once('#').unwrap().0.to_owned();
            for (premise, reason, why) in [
                (
                    "root:x,y#0123456789abcdef0123456789abcdef".to_owned(),
                    "no-finding",
                    "names no finding".to_owned(),
                ),
                (
                    format!("baseline:{R4_EMPTY}"),
                    "no-finding",
                    "without a side prefix".to_owned(),
                ),
                (
                    "spec.k:9:3,spec.k:10:3@root".to_owned(),
                    "position-name",
                    format!("`{R4_EMPTY}`"),
                ),
                (readable, "no-digest", format!("`{R4_EMPTY}`")),
            ] {
                let dir = repro("r4-empty", "unmatched", Some(&[premise.as_str()]));
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                let (document, ok) = coverage(&manifest, &CoverageOptions::default());
                assert!(!ok);
                assert_eq!(document["spec"]["outcome"], "refused", "{document:#}");
                assert_eq!(document["spec"]["stage"], "assume-joined");
                assert_eq!(document["spec"]["reason"], reason, "{document:#}");
                let detail = document["spec"]["detail"].as_str().unwrap();
                assert!(detail.contains(&why), "{premise}: {detail}");
                assert!(
                    detail.contains(&format!("`{premise}` ({reason})")),
                    "{detail}"
                );
            }
            let dir = repro("r4-empty", "malformed", Some(&["root:a b"]));
            let error = FlowManifest::read(&dir.join("FLOW.toml")).unwrap_err();
            assert!(
                error.to_string().contains("spec.assume_joined[0]")
                    && error.to_string().contains("malformed"),
                "{error}"
            );
        });
    }

    /// KINK-FINDING-NAMES tests 1 and 12: the result key names which findings are assumed, and a
    /// name holds no source position, so a line inserted above the named equations leaves the
    /// premise applying: the specification is admitted with the same name, the specification
    /// digest moves with the file while the execution digest is the original's, and every record
    /// is reused. Without the premise the digest differs, since the premise decides which ends
    /// are data.
    #[test]
    #[ignore = "kink"]
    fn the_key_names_what_is_assumed_not_how_it_is_named() {
        on_stack(|| {
            let dir = repro("r4-empty", "renamed", Some(&[R4_EMPTY]));
            let manifest_path = dir.join("FLOW.toml");
            let manifest = FlowManifest::read(&manifest_path).unwrap();
            let (first, ok) = coverage(&manifest, &CoverageOptions::default());
            assert!(ok, "{first:#}");
            assert_eq!(first["programs"][0]["cached"], false);
            let spec = dir.join("spec.k");
            let text = fs::read_to_string(&spec).unwrap();
            fs::write(
                &spec,
                format!("// a line above the named equations\n\n{text}"),
            )
            .unwrap();
            let (moved, ok) = coverage(&manifest, &CoverageOptions::default());
            assert!(ok, "{moved:#}");
            assert_eq!(
                named(&moved["data"]["findings"]),
                [(R4_EMPTY.to_owned(), "undecided".to_owned())]
            );
            assert_ne!(moved["spec"]["digest"], first["spec"]["digest"]);
            assert_eq!(
                moved["spec"]["execution_digest"],
                first["spec"]["execution_digest"]
            );
            assert_eq!(moved["programs"][0]["cached"], true, "{moved:#}");
            assert_eq!(moved["programs"][0]["class"], first["programs"][0]["class"]);
            // Without the premise, another key.
            let flow = fs::read_to_string(&manifest_path).unwrap();
            fs::write(
                &manifest_path,
                flow.replace(&format!("assume_joined = [{R4_EMPTY:?}]\n"), ""),
            )
            .unwrap();
            let manifest = FlowManifest::read(&manifest_path).unwrap();
            assert!(manifest.spec.assume_joined.is_empty());
            let (bare, ok) = coverage(&manifest, &CoverageOptions::default());
            assert!(ok, "{bare:#}");
            assert_ne!(
                bare["spec"]["execution_digest"],
                first["spec"]["execution_digest"]
            );
            assert_eq!(bare["programs"][0]["cached"], false);
        });
    }

    /// R2-B1's warm cache: a tier-1 record that says `killed`, under exactly the current context
    /// (as a run before this ticket, with the same build, wrote it), decides nothing on a
    /// baseline with findings left. Fail at base: the record decided `killed` with no call.
    #[test]
    #[ignore = "kink"]
    fn a_cached_kill_decides_nothing_on_a_baseline_with_findings() {
        on_stack(|| {
            let dir = repro("r3-plainq", "warm", None);
            let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
            let (listed, ok) = coverage(&manifest, &CoverageOptions::default());
            assert!(ok, "{listed:#}");
            let program = &listed["programs"][0];
            let cache = dir.join(kink_flow::results::CACHE_DIRECTORY);
            let admission = admit(&manifest);
            let spec = admission.spec.unwrap();
            let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
            let resolved = resolve(&manifest, &spec.loaded, &list.mutations[0]).unwrap();
            let identity = mutation_identity(&spec.loaded.baseline, &resolved.patch).unwrap();
            let Ok(build) = kink_flow::evaluation::evaluation_identity() else {
                return;
            };
            let store = OutcomeStore::new(
                &cache,
                outcome_context(
                    build,
                    execution_digest(&manifest, &spec),
                    manifest.budget,
                    &spec.result,
                    None,
                    None,
                    None,
                ),
            );
            let record = OutcomeRecord {
                program_id: "one".into(),
                baseline_run_sha256: program_run_sha256(&cache, program),
                outcome: CachedOutcome::Killed,
                slots: vec![
                    kink_campaign::OracleOutcome::Agree,
                    kink_campaign::OracleOutcome::Distinguish,
                ],
                mutant_run_sha256: "0".repeat(64),
                difference: serde_json::Value::Null,
                cause: None,
                open_application: false,
                ticket: false,
                owed: serde_json::Value::Null,
                smt_unknowns: 0,
                decider_smt_unknowns: 0,
                allowance_bytes: None,
                observation: serde_json::Value::Null,
                polls: kink_flow::outcomes::RunPolls {
                    count: 0,
                    bound: 0,
                    cut: false,
                },
                extent: kink_campaign::Extent::Complete,
                request: None,
                stops: None,
                pruned: false,
            };
            store
                .write(
                    &Store::new(&cache),
                    identity,
                    "store-changed",
                    &Value::Null,
                    &Value::Null,
                    &[(program["digest"].as_str().unwrap().to_owned(), record)],
                )
                .unwrap();
            let (document, ok) = search(&dir);
            assert!(ok, "{document:#}");
            let mutation = row(&document);
            assert_eq!(mutation["status"], "unknown", "{mutation:#}");
            assert_eq!(mutation["reason"], "baseline-findings");
            assert_eq!(document["outcome_cache"]["mutations_from_cache"], 0);
        });
    }

    /// A query `no` is `unknown` while a finding is left (matching is syntactic, the theory
    /// identifies terms); a hit stays a hit. With the finding named, the `no` is given, in both
    /// profiles: the search receives no undecided solver answer.
    #[test]
    #[ignore = "kink"]
    fn a_query_no_is_unknown_on_a_baseline_with_findings_and_a_hit_stands() {
        on_stack(|| {
            for (premises, no) in [(None, "unknown"), (Some(&[R4_EMPTY][..]), "no")] {
                let dir = repro("r4-empty", "query", premises);
                fs::write(
                    dir.join("PATTERNS.toml"),
                    "[[pattern]]\nid = \"stores-a\"\npattern = \"<s> a </s>\"\n\n\
                     [[pattern]]\nid = \"stores-bb\"\npattern = \"<s> bb </s>\"\n",
                )
                .unwrap();
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                let patterns = PatternList::read(&dir.join("PATTERNS.toml")).unwrap();
                let (document, ok) = query(&manifest, &patterns, &QueryOptions::default());
                assert!(ok, "{document:#}");
                let answer = |pattern: &str| {
                    document["rows"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|row| row["pattern"] == pattern)
                        .unwrap()
                        .clone()
                };
                assert_eq!(answer("stores-a")["answer"], "hit", "{document:#}");
                let bb = answer("stores-bb");
                assert_eq!(bb["answer"], no, "{premises:?}: {bb:#}");
                if premises.is_none() {
                    assert!(
                        bb["cause"].as_str().unwrap().contains("baseline-findings"),
                        "{bb:#}"
                    );
                }
            }
        });
    }

    /// `check` is the loop's compile step: it fails when a fact known before any mutant runs makes a
    /// verdict impossible, and an unassumed finding makes every mutation `unknown`. Each repro's
    /// program is still judged (`ok`); `spec.baseline_findings` names each finding with its next step
    /// by verdict, `data` is the run document's. Fail at base: `check` exited 0 on all seven.
    #[test]
    #[ignore = "kink"]
    fn check_fails_on_each_repro_until_its_findings_are_named() {
        on_stack(|| {
            for (name, names) in NAMES {
                let dir = repro(name, "check", None);
                let (document, status) = check(&dir.join("FLOW.toml"));
                assert_eq!(status, EXIT_NO, "{name}: {document:#}");
                assert_eq!(document["spec"]["outcome"], "admitted", "{name}");
                assert_eq!(document["programs"][0]["outcome"], "ok", "{name}");
                assert_eq!(document["data"]["has_data"], false, "{name}");
                assert_eq!(named(&document["data"]["findings"]), expected(names));
                let blocking = &document["spec"]["baseline_findings"];
                assert_eq!(named(&blocking["findings"]), expected(names), "{name}");
                assert!(blocking["incomplete"].is_null(), "{name}: {blocking:#}");
                let detail = blocking["detail"].as_str().unwrap();
                assert!(detail.contains("baseline-findings"), "{name}: {detail}");
                for (finding, (written, verdict)) in blocking["findings"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .zip(names.iter())
                {
                    assert!(detail.contains(&format!("`{written}`")), "{name}: {detail}");
                    let next = finding["next"].as_str().unwrap();
                    assert!(
                        !finding["description"].as_str().unwrap().is_empty(),
                        "{name}"
                    );
                    match *verdict {
                        "genuine" => assert!(
                            next.starts_with("fix the definition: a ground input of this pair"),
                            "{name}: {next}"
                        ),
                        "undecided" => assert!(
                            next.starts_with("review it:")
                                && next
                                    .contains(&format!("name `{written}` in [spec] assume_joined"))
                                && next.ends_with("otherwise fix the definition"),
                            "{name}: {next}"
                        ),
                        other => panic!("{name}: no repro has a {other} finding"),
                    }
                }

                // With a mutation list too: the list resolves and no mutation is refused, and check
                // still fails.
                let options = CheckOptions {
                    mutations: Some(dir.join("MUTATIONS.toml")),
                    cache: None,
                    ..CheckOptions::default()
                };
                let (listed, status) = check_with(&dir.join("FLOW.toml"), &options);
                assert_eq!(status, EXIT_NO, "{name}: {listed:#}");
                assert_eq!(listed["mutation_list"]["outcome"], "ok", "{name}");
                assert_eq!(
                    listed["mutations"][0]["outcome"], "ok",
                    "{name}: {listed:#}"
                );
                assert_eq!(listed["spec"]["baseline_findings"], *blocking, "{name}");

                // Every finding named: the baseline has data and check passes, unless a finding is
                // genuine, whose name is refused.
                let premises = names.iter().map(|(name, _)| *name).collect::<Vec<_>>();
                let dir = repro(name, "check-named", Some(&premises));
                let (document, status) = check(&dir.join("FLOW.toml"));
                if names.iter().any(|(_, verdict)| *verdict == "genuine") {
                    assert_ne!(status, EXIT_YES, "{name}: {document:#}");
                    assert_eq!(document["spec"]["outcome"], "refused", "{name}");
                    assert_eq!(document["spec"]["stage"], "assume-joined", "{name}");
                    assert_eq!(
                        document["spec"]["reason"], "decided",
                        "{name}: {document:#}"
                    );
                    continue;
                }
                assert_eq!(status, EXIT_YES, "{name}: {document:#}");
                assert!(document["spec"]["baseline_findings"].is_null(), "{name}");
                assert_eq!(document["data"]["has_data"], true, "{name}");
                // The manifest keeps the names sorted.
                let mut sorted = premises.clone();
                sorted.sort_unstable();
                assert_eq!(document["data"]["assume_joined"], json!(sorted), "{name}");
                assert!(
                    document["data"]["findings"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|finding| finding["assumed"] == true),
                    "{name}"
                );
                let (listed, status) = check_with(
                    &dir.join("FLOW.toml"),
                    &CheckOptions {
                        mutations: Some(dir.join("MUTATIONS.toml")),
                        cache: None,
                        ..CheckOptions::default()
                    },
                );
                assert_eq!(status, EXIT_YES, "{name}: {listed:#}");
            }
        });
    }
}

/// The `run_sha256` of a program's result record (the document's row names its digest).
fn program_run_sha256(cache: &Path, program: &Value) -> String {
    let digest = program["digest"].as_str().unwrap();
    let results = cache.join("results");
    for spec in fs::read_dir(&results).unwrap() {
        let path = spec.unwrap().path().join(format!("{digest}.json"));
        if let Ok(text) = fs::read_to_string(&path) {
            let record: Value = serde_json::from_str(&text).unwrap();
            return record["run_sha256"].as_str().unwrap().to_owned();
        }
    }
    panic!("no result record for {digest}")
}
