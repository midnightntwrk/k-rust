//! `compare --explain` (KN-COMPARE; README, "Explaining a difference") on the fixture
//! `testdata/flow/compare-explain`: a leg that answers <out> 7 on every program, against
//! `print I ;`, which leaves I, and two mutants, `adds-four` (I + 4) and `doubles` (2 I).

mod flow_support;

mod kink_tier {
    use super::flow_support::{copy_dir, flow};
    use kink_flow::{
        FlowManifest, FrontEnd,
        cli::{CommandFiles, FlowCommand, dispatch},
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

        let (run, _) = command(&dir, "run", files(), &["--full"]);
        assert!(run["refusal"].is_null(), "{run:#}");

        let (plain, plain_status) = command(&dir, "compare", CommandFiles::default(), &[]);
        assert!(plain.get("explanations").is_none(), "{plain:#}");
        assert!(entry(&plain, "three").get("explain").is_none(), "{plain:#}");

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
    }
}
