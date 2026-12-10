//! `compare --explain` (KN-COMPARE; README, "Explaining a difference") on the fixture
//! `testdata/flow/compare-explain`: a leg that answers <out> 7 on every program, against
//! `print I ;`, which leaves I, and two mutants, `adds-four` (I + 4) and `doubles` (2 I).
//! Each document is also summarized (`compare --summary`), and the summary's counts reconcile
//! with the document's own `summary` and `explanations`.

use crate::flow_support;

mod kink_tier {
    use super::flow_support::{copy_dir, flow};
    use kink_flow::{
        FlowManifest, FrontEnd,
        cli::{CommandFiles, FlowCommand, dispatch},
        compare::summary::{SUMMARY_SCHEMA, discrepancies, summary, text},
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    fn command(dir: &Path, verb: &str, files: CommandFiles, args: &[&str]) -> (Value, u8) {
        let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
        let command = FlowCommand::parse(verb, files, &args).unwrap();
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        dispatch(manifest, command, FrontEnd::default())
            .expect("the command's thread does not panic")
    }

    /// The `out` view entry of the leg on `program`.
    fn entry<'d>(document: &'d Value, program: &str) -> &'d Value {
        document["rows"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .find(|row| row["program"] == program)
            .map(|row| &row["views"][0])
            .unwrap_or_else(|| panic!("{program}: {document:#}"))
    }

    /// The summary of `document`, which reconciles with the document's own counts.
    fn reconciled(document: &Value) -> Value {
        let summary = summary(document).unwrap_or_else(|error| panic!("{error}: {document:#}"));
        assert_eq!(
            discrepancies(&summary, document),
            Vec::<String>::new(),
            "{summary:#}\n{document:#}"
        );
        summary
    }

    /// After `run --full` has recorded every mutant's ends, one difference is explained by the
    /// mutant whose end matches the answer and the other, matched by none, is unexplained; with
    /// a cache that holds no mutant ends, both are open, never unexplained. Without `--explain`
    /// no entry has an explanation.
    #[test]
    #[ignore = "kink"]
    fn a_difference_is_explained_by_the_mutants_whose_end_matches_the_answer() {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("kink-flow-compare-explain-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        copy_dir(&flow("compare-explain"), &dir);
        let mutations = dir.join("MUTATIONS.toml");
        let list = mutations.to_str().unwrap();
        let files = || CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        };

        // Nothing recorded yet: every difference is open.
        let (cold, _) = command(
            &dir,
            "compare",
            CommandFiles::default(),
            &["--explain", "--mutations", list],
        );
        assert!(cold["refusal"].is_null(), "{cold:#}");
        assert_eq!(cold["explanations"]["records_read"], 0, "{cold:#}");
        assert_eq!(
            entry(&cold, "three")["explain"]["outcome"],
            "open",
            "{cold:#}"
        );
        assert_eq!(
            entry(&cold, "five")["explain"]["outcome"],
            "open",
            "{cold:#}"
        );
        let summary_of_cold = reconciled(&cold);
        let open = summary_of_cold["differences"]["open"].as_array().unwrap();
        assert_eq!(
            open.iter()
                .map(|group| &group["program"])
                .collect::<Vec<_>>(),
            ["three", "five"],
            "by program, in corpus order: {summary_of_cold:#}"
        );
        for group in open {
            let unread = group["unread_reasons"]
                .as_array()
                .unwrap()
                .iter()
                .map(|reason| reason["count"].as_u64().unwrap())
                .sum::<u64>();
            assert_eq!(unread, 2, "both mutants unread: {summary_of_cold:#}");
        }

        let (run, _) = command(&dir, "run", files(), &["--full"]);
        assert!(run["refusal"].is_null(), "{run:#}");

        let (plain, plain_status) = command(&dir, "compare", CommandFiles::default(), &[]);
        assert!(plain.get("explanations").is_none(), "{plain:#}");
        assert!(entry(&plain, "three").get("explain").is_none(), "{plain:#}");
        let summary_of_plain = reconciled(&plain);
        assert_eq!(summary_of_plain["explain"], false, "{summary_of_plain:#}");
        assert!(summary_of_plain.get("differences").is_none());
        let leg = &summary_of_plain["legs"][0];
        assert_eq!(leg["implementation"], "seven");
        assert_eq!(leg["agree"]["total"], 1, "{summary_of_plain:#}");
        assert_eq!(leg["different"]["total"], 2, "{summary_of_plain:#}");
        assert_eq!(leg["different"]["required"], 2, "{summary_of_plain:#}");
        assert_eq!(leg["non_comparable"]["total"], 0, "{summary_of_plain:#}");

        let (document, status) = command(
            &dir,
            "compare",
            CommandFiles::default(),
            &["--explain", "--mutations", list],
        );
        assert_eq!(status, plain_status, "an explanation changes no status");
        assert_eq!(
            entry(&document, "three")["verdict"],
            "different",
            "{document:#}"
        );
        assert_eq!(
            entry(&document, "three")["explain"],
            json!({"outcome": "explained", "matching": ["adds-four"], "unread": [], "readings": []}),
            "{document:#}"
        );
        assert_eq!(
            entry(&document, "five")["explain"],
            json!({"outcome": "unexplained", "matching": [], "unread": [], "readings": []}),
            "{document:#}"
        );
        assert_eq!(
            entry(&document, "seven")["verdict"],
            "equal",
            "{document:#}"
        );
        assert!(
            entry(&document, "seven").get("explain").is_none(),
            "{document:#}"
        );
        let explanations = &document["explanations"];
        assert_eq!(explanations["mutation_count"], 2, "{document:#}");
        assert_eq!(
            explanations["records_read"], 4,
            "two mutants on two differences: {document:#}"
        );
        assert_eq!(explanations["summary"]["explained"], 1, "{document:#}");
        assert_eq!(explanations["summary"]["unexplained"], 1, "{document:#}");

        // The summary of the saved document, through the command line's `--summary`.
        let saved = dir.join("compare.json");
        fs::write(&saved, document.to_string()).unwrap();
        let (summarized, summary_status) = command(
            &dir,
            "compare",
            CommandFiles::default(),
            &["--summary", saved.to_str().unwrap()],
        );
        assert_eq!(summary_status, 0, "{summarized:#}");
        assert_eq!(summarized["schema"], SUMMARY_SCHEMA, "{summarized:#}");
        assert_eq!(summarized, reconciled(&document));
        assert_eq!(
            summarized["differences"]["explained"],
            json!([{"implementation": "seven", "program": "three", "view": "out",
                    "required": true, "matching": ["adds-four"]}]),
            "{summarized:#}"
        );
        assert_eq!(
            summarized["differences"]["unexplained"],
            json!([{"program": "five", "differences": [
                {"implementation": "seven", "view": "out", "required": true}]}]),
            "{summarized:#}"
        );
        assert_eq!(
            summarized["differences"]["open"],
            json!([]),
            "{summarized:#}"
        );
        // And through the binary, whose lines of a compare document find none in a summary.
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_kink-flow"))
            .arg("compare")
            .arg(dir.join("FLOW.toml"))
            .args(["--summary", saved.to_str().unwrap(), "--output", "text"])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(0), "{stderr}");
        assert!(stderr.is_empty(), "{stderr}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            text(&summarized).unwrap()
        );

        // Another cache holds none of `run`'s records: open again.
        let elsewhere = dir.join("elsewhere");
        let (other, _) = command(
            &dir,
            "compare",
            CommandFiles::default(),
            &[
                "--explain",
                "--mutations",
                list,
                "--cache",
                elsewhere.to_str().unwrap(),
            ],
        );
        assert_eq!(other["explanations"]["records_read"], 0, "{other:#}");
        assert_eq!(
            entry(&other, "five")["explain"]["outcome"],
            "open",
            "{other:#}"
        );

        // `--explain` with no list, on a flow that names none, is refused.
        let (refused, _) = command(&dir, "compare", CommandFiles::default(), &["--explain"]);
        assert_eq!(refused["refusal"]["reason"], "no-mutations", "{refused:#}");

        // The same leg answering with picks: each `different` entry carries them as `registry`,
        // an annotation only. Its verdict, status, detail and explanation, every other entry,
        // the lock's rows and the summary's other counts are the picks-less leg's.
        fs::write(
            dir.join("leg.sh"),
            "cat > /dev/null\nprintf '%s\\n' '{\"end\": \"final\", \"readings\": [], \
             \"picks\": [{\"row\": \"find-negative-index\", \"pick\": \"from-start\"}], \
             \"cells\": {\"out\": \"7\"}}'\n",
        )
        .unwrap();
        let (picked, picked_status) = command(
            &dir,
            "compare",
            CommandFiles::default(),
            &["--explain", "--mutations", list],
        );
        assert!(picked["refusal"].is_null(), "{picked:#}");
        assert_eq!(picked_status, status, "a pick changes no status");
        let registry = json!([{"row": "find-negative-index", "pick": "from-start"}]);
        for program in ["three", "five"] {
            let mut expected = entry(&document, program).clone();
            expected["registry"] = registry.clone();
            assert_eq!(entry(&picked, program), &expected, "{picked:#}");
        }
        assert_eq!(entry(&picked, "seven"), entry(&document, "seven"));
        assert_eq!(
            kink_flow::compare::verdict_rows(&picked),
            kink_flow::compare::verdict_rows(&document),
            "no lock row records a pick"
        );
        let mut summary_of_picked = reconciled(&picked);
        assert_eq!(
            summary_of_picked["legs"][0]["registry"],
            json!({"different": 2}),
            "{summary_of_picked:#}"
        );
        summary_of_picked["legs"][0]
            .as_object_mut()
            .unwrap()
            .remove("registry");
        assert_eq!(summary_of_picked, summarized);
    }

    /// A cell agreement pruning decided keeps no ends record, since no mutant run was made: the
    /// mutant runs the baseline's own trace on the program, so its ends are the specification's.
    /// `compare --explain` judges a difference against them with no record read, and gives the
    /// explanation a `--prune off` run, which records the mutant's ends, gives: unexplained, on a
    /// core program and on a `scope = "compare"` one alike.
    #[test]
    #[ignore = "kink"]
    fn a_pruned_cell_is_judged_by_the_specifications_ends() {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "kink-flow-compare-explain-pruned-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        copy_dir(&flow("compare-explain-pruned"), &dir);
        let mutations = dir.join("MUTATIONS.toml");
        let list = mutations.to_str().unwrap();
        let files = || CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        };
        let explain = |dir: &Path| {
            let (document, _) = command(
                dir,
                "compare",
                CommandFiles::default(),
                &["--explain", "--mutations", list],
            );
            reconciled(&document);
            document
        };
        let unexplained =
            json!({"outcome": "unexplained", "matching": [], "unread": [], "readings": []});
        let pruned = |run: &Value| {
            run["mutations"][0]["executed"]
                .as_array()
                .unwrap_or_else(|| panic!("{run:#}"))
                .iter()
                .filter(|cell| cell["pruned"] == true)
                .count()
        };

        let (run, _) = command(&dir, "run", files(), &["--full"]);
        assert!(run["refusal"].is_null(), "{run:#}");
        assert_eq!(pruned(&run), 1, "{run:#}");
        let (run, _) = command(&dir, "run", files(), &["--full", "--program", "five"]);
        assert!(run["refusal"].is_null(), "{run:#}");
        assert_eq!(pruned(&run), 1, "{run:#}");
        let document = explain(&dir);
        for program in ["three", "five"] {
            assert_eq!(
                entry(&document, program)["explain"],
                unexplained,
                "{document:#}"
            );
        }
        assert_eq!(document["explanations"]["records_read"], 0, "{document:#}");

        let (live, _) = command(&dir, "run", files(), &["--full", "--prune", "off"]);
        assert!(live["refusal"].is_null(), "{live:#}");
        assert_eq!(pruned(&live), 0, "{live:#}");
        let (live, _) = command(
            &dir,
            "run",
            files(),
            &["--full", "--program", "five", "--prune", "off"],
        );
        assert!(live["refusal"].is_null(), "{live:#}");
        assert_eq!(pruned(&live), 0, "{live:#}");
        let document = explain(&dir);
        for program in ["three", "five"] {
            assert_eq!(
                entry(&document, program)["explain"],
                unexplained,
                "{document:#}"
            );
        }
        assert_eq!(document["explanations"]["records_read"], 2, "{document:#}");
        let _ = fs::remove_dir_all(&dir);
    }
}
