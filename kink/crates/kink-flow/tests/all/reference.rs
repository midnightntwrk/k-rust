//! kink-flow's `reference/manifests.toml` is the table of every input-file table and the keys it
//! takes. Each entry's `probe` writes the key `zz_unknown` in its table: the reader refuses it at
//! `refused_at`, and its detail lists exactly the entry's `keys`, in order. Every `known_keys`
//! call of the readers' source has an entry with its key list, so a table added, or a key added,
//! removed or renamed, fails here until the reference says so.

use kink_flow::{FlowManifest, mutation::MutationList, pattern::PatternList};
use std::{collections::BTreeMap, path::Path};

const REFERENCE: &str = include_str!("../../reference/manifests.toml");

#[derive(Debug)]
struct Table {
    file: String,
    path: String,
    keys: Vec<String>,
    refused_at: String,
    probe: String,
}

fn tables() -> Vec<Table> {
    let reference: toml::Table = REFERENCE.parse().expect("the reference is TOML");
    let string = |table: &toml::Value, key: &str| {
        table[key]
            .as_str()
            .unwrap_or_else(|| panic!("{key} of {table}"))
            .to_owned()
    };
    reference["table"]
        .as_array()
        .expect("[[table]]")
        .iter()
        .map(|table| Table {
            file: string(table, "file"),
            path: string(table, "path"),
            keys: table["keys"]
                .as_array()
                .expect("keys")
                .iter()
                .map(|key| key.as_str().expect("a key").to_owned())
                .collect(),
            refused_at: string(table, "refused_at"),
            probe: string(table, "probe"),
        })
        .collect()
}

/// The detail of a refused unknown key that lists `keys` (`manifest::unknown_key`).
fn detail(keys: &[String]) -> String {
    let listed = keys
        .iter()
        .map(|key| format!("`{key}`"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("unknown key; the table takes {listed}")
}

#[test]
fn every_table_refuses_an_unknown_key_listing_its_keys() {
    let tables = tables();
    let mut seen = BTreeMap::new();
    let mut wrong = Vec::new();
    for table in &tables {
        let name = format!("{} {:?}", table.file, table.path);
        assert!(seen.insert(name.clone(), ()).is_none(), "{name} twice");
        let error = match table.file.as_str() {
            "FLOW.toml" => FlowManifest::decode(&table.probe, Path::new("corpus")).err(),
            "MUTATIONS.toml" => MutationList::decode(&table.probe).err(),
            "PATTERNS.toml" => PatternList::decode(&table.probe).err(),
            other => panic!("{name}: no reader of {other}"),
        }
        .unwrap_or_else(|| panic!("{name}: the probe decodes"));
        if (error.key.as_str(), error.message.as_str())
            != (table.refused_at.as_str(), detail(&table.keys).as_str())
        {
            wrong.push(format!(
                "{name}: refused at {:?}: {}",
                error.key, error.message
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A file of each input that writes a key of `[renamed]`, by file and the key's path: each row
/// needs one, so a row added without its probe fails [`every_renamed_key_is_refused_with_its_row`].
const RENAMED_PROBES: &[(&str, &str, &str, &str)] = &[
    (
        "FLOW.toml",
        "implementation.protocol",
        "implementation[0].protocol",
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n[[implementation]]\nprotocol = \
         \"kink-implementation/6\"\n",
    ),
    (
        "FLOW.toml",
        "implementation.difference",
        "implementation[0].difference",
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n[[implementation]]\n\
         [[implementation.difference]]\nprogram = \"p\"\n",
    ),
    (
        "FLOW.toml",
        "coverage.argued",
        "coverage.argued",
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n[[coverage.argued]]\nitem = \"rule:r\"\n",
    ),
    (
        "FLOW.toml",
        "spec.gap",
        "spec.gap",
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n[[spec.gap]]\nprogram = \"p\"\n",
    ),
    (
        "FLOW.toml",
        "implementation.agrees_with",
        "implementation[0].agrees_with",
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n[[implementation]]\nname = \
         \"a\"\nagrees_with = \"b\"\n",
    ),
];

/// Each row of `[renamed]` is what the reader of its file says of the key, at the key, in place
/// of the unknown-key detail; and every row has a probe.
#[test]
fn every_renamed_key_is_refused_with_its_row() {
    let reference: toml::Table = REFERENCE.parse().expect("the reference is TOML");
    let mut rows = Vec::new();
    for (file, entries) in reference["renamed"].as_table().expect("[renamed]") {
        for (path, text) in entries.as_table().expect("a file's rows") {
            rows.push((
                file.clone(),
                path.clone(),
                text.as_str().expect("a row").to_owned(),
            ));
        }
    }
    assert!(!rows.is_empty());
    for (file, path, text) in rows {
        let (_, _, at, probe) = RENAMED_PROBES
            .iter()
            .find(|(f, p, _, _)| *f == file && *p == path)
            .unwrap_or_else(|| panic!("no probe of {file} {path}"));
        let error = match file.as_str() {
            "FLOW.toml" => FlowManifest::decode(probe, Path::new("corpus")).err(),
            "MUTATIONS.toml" => MutationList::decode(probe).err(),
            "PATTERNS.toml" => PatternList::decode(probe).err(),
            other => panic!("no reader of {other}"),
        }
        .unwrap_or_else(|| panic!("{file} {path}: the probe decodes"));
        assert_eq!(
            (error.key.as_str(), error.message.as_str()),
            (*at, text.as_str())
        );
    }
}

/// The key lists of every `known_keys(table, prefix, &[..])` call in the readers' source.
fn source_key_lists() -> Vec<Vec<String>> {
    let src = kink_patch::repo::kink_crate("kink-flow").join("src");
    let mut lists = Vec::new();
    let mut files = vec![src];
    while let Some(path) = files.pop() {
        if path.is_dir() {
            files.extend(std::fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
            continue;
        }
        if path.extension().is_none_or(|e| e != "rs") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        for (at, _) in text.match_indices("known_keys(") {
            if text[..at].ends_with("fn ") {
                continue;
            }
            let rest = &text[at..];
            let open = rest.find("&[").expect("a key list") + 2;
            let close = open + rest[open..].find(']').expect("a closed list");
            lists.push(
                rest[open..close]
                    .split(',')
                    .map(|key| key.trim().trim_matches('"').to_owned())
                    .filter(|key| !key.is_empty())
                    .collect(),
            );
        }
    }
    lists.sort();
    lists
}

#[test]
fn every_reader_table_is_in_the_reference() {
    let mut reference = tables().into_iter().map(|t| t.keys).collect::<Vec<_>>();
    reference.sort();
    assert_eq!(source_key_lists(), reference);
}

/// `reference/checks.toml` lists every word the code gives a check it derives a status from, as
/// a determination or a not-run word; and every command a stake names answers checks. A word
/// added to the code without a row here, or a result class added, fails this test (the class's
/// match is exhaustive), so the table stays the one statement of what each word means.
#[test]
fn every_word_a_status_reads_is_in_the_checks_table() {
    use kink_flow::determination::checks;
    use kink_flow::results::ResultClass;
    let checks = checks();
    let listed = |check: &str, word: &str| {
        let row = checks
            .get(check)
            .unwrap_or_else(|| panic!("checks.toml has no check {check}"));
        assert!(
            row.words.contains_key(word) || row.not_run.contains_key(word),
            "checks.toml's check {check} does not list the word {word}"
        );
    };
    for status in kink_flow::search::STATUSES {
        listed("kill", status);
    }
    listed("kill", kink_flow::search::NOT_KILLED_ON_SELECTION);
    listed("kill", kink_flow::search::UNDECIDED_ON_SELECTION);
    for word in [
        kink_flow::flips::DISTINGUISHED,
        kink_flow::flips::UNDISTINGUISHED,
        kink_flow::flips::UNREACHED,
        kink_flow::flips::UNKNOWN,
        kink_flow::flips::REFUSED,
        kink_flow::flips::EQUIVALENT,
    ] {
        listed("flip", word);
    }
    let class = |class: ResultClass| match class {
        ResultClass::Comparable
        | ResultClass::ComparablePrefix
        | ResultClass::Timeout
        | ResultClass::Unknown
        | ResultClass::Refused
        | ResultClass::Rejected
        | ResultClass::Accepted
        | ResultClass::Error => class.as_str(),
    };
    for each in [
        ResultClass::Comparable,
        ResultClass::ComparablePrefix,
        ResultClass::Timeout,
        ResultClass::Unknown,
        ResultClass::Refused,
        ResultClass::Rejected,
        ResultClass::Accepted,
        ResultClass::Error,
    ] {
        listed("baseline", class(each));
    }
    for word in [
        kink_flow::expect::UNDECLARED_END,
        kink_flow::expect::END_UNDECIDED,
        kink_flow::expect::END_CLASSES_OVERLAP,
        kink_flow::expect::UNTICKETED_END,
    ] {
        listed("declared-end", word);
    }
    // A view's verdicts (`compare/rows.rs` `row_statuses`; `not-compared` and `agree-up-to`
    // state their status in the row): the words of a view on which a side ends at an
    // incomplete end among them (`compare/silence.rs`).
    for word in [
        "equal",
        "different",
        "could-not-apply",
        "pending",
        "improved",
        "stayed",
        "regressed",
        "measured",
        kink_flow::compare::AGREE_INCOMPLETE,
        kink_flow::compare::INCOMPLETE_VERDICT,
    ] {
        listed("view", word);
    }
    for check in ["expectation", "mutation-expectation", "pattern-expectation"] {
        for word in ["holds", "does-not-hold", "inconclusive"] {
            listed(check, word);
        }
    }
    listed("expectation", kink_flow::expect::WAIVED);
    listed("mutation-expectation", kink_flow::report::PENDING);
    listed("obligation", kink_flow::coverage::WAIVED);
    listed("flip", kink_flow::coverage::WAIVED);
    for word in ["hit", "no", "unknown", "invalid-pattern", "error"] {
        listed("pattern", word);
    }
    for word in ["holds", "does-not-hold", "inconclusive"] {
        listed("claim", word);
    }
    for word in ["unchanged", "written", "stale", "undecided", "not-written"] {
        listed("lock", word);
    }
    for word in kink_flow::compare::claims::CHECK_VERDICTS {
        listed("subjects-equal", word);
    }
    for (name, row) in checks {
        assert!(!row.words.is_empty(), "check {name} has no words");
        for command in row.stakes.keys() {
            assert!(
                [
                    "coverage",
                    "run",
                    "baselines-only",
                    "query",
                    "check",
                    "compare",
                    "admit"
                ]
                .contains(&command.as_str()),
                "check {name}: {command} is no command"
            );
        }
    }
}
