//! ENDCHECK step 2b: krust's own answers against the engine. The input is e1's krust sweep at
//! main 6ed10e7752 (`/artifacts/kcore-jobs/endcheck-krust-6ed10e7752.{tsv,jsonl,md}`): one row per
//! control and reading mode, with krust's answer kind, its finals, and the readings it recorded.
//! Each row whose status is `ok` gets one verdict:
//!
//! - `finals`: krust's finals (the JSONL's structured KORE JSON, decoded by k-rust-kore; the TSV's
//!   compact text, split on the `.md`'s ` ;; ` separator and parsed, must give the same patterns)
//!   are the end. FALSIFIED where a model at the bound gives another end.
//! - `nomodel`: FALSIFIED where a model exists at the bound; VACUOUS (no model up to the bound)
//!   agrees with krust, and is no proof.
//! - Default mode: the decided defaults ([`Reading::DECIDED`]) with krust's recorded readings
//!   (`ids`, and the JSONL's `picks`) applied. An id whose entry the engine has a field for sets
//!   it (two different picks of one decided policy keep the policy); an id the engine has no field
//!   for makes the row NOT CHECKABLE (unmapped-reading). Where such an id is the entry's decided
//!   value, the engine's fixed treatment of the entry is that value, and the detail says what the
//!   engine answers there; the verdict stays NOT CHECKABLE.
//! - Strict mode: every combination of the values of the points that bear on the text
//!   ([`Text::bears`]), the decided defaults first, then the one-point variations, then two-point
//!   and so on; the first falsifying combination stops the row. Combinations whose encoded theory
//!   and query are structurally equal are searched once ([`super::sweep::Cache`]). A row that
//!   runs out of its budget (`ENDCHECK_MAX_COMBOS`, `ENDCHECK_ROW_SECS`) unfalsified is PARTIAL.
//! - `open`, `refused`, `ticket`, `unsupported`: krust claims no end. The engine classifies the
//!   control under the decided defaults: MODEL (a model of the theory exists at the bound),
//!   VACUOUS, NOT CHECKABLE or UNKNOWN; once per control.
//!
//! Output: `$CARGO_TARGET_DIR/endcheck-krust.tsv` (control, mode, kind, verdict, detail), the
//! models of FALSIFIED rows in `endcheck-krust.models.txt`, and the summary on stdout and in
//! `endcheck-krust.summary.txt`.
//!
//! Run: `with-z3-static-5.3.3 cargo test -p k-rust-backend --no-default-features --features z3
//! --test counterex -- --ignored --nocapture sweep_krust`. `ENDCHECK_KRUST_INPUT` (the TSV; the
//! JSONL is its sibling), `ENDCHECK_FILTER` (a substring of the control),
//! `ENDCHECK_DEADLINE_SECS` (default 4800), `ENDCHECK_MAX_COMBOS` (default 8192) and
//! `ENDCHECK_ROW_SECS` (default 600) narrow or bound a run.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};

use z3::ast::Bool;

use super::engine::{Answer, Budget, Reading, Text, Theory, Verdict};
use super::sweep::{
    BOUND, Cache, POINTS, Point, Registry, carriers, category, check, root, tsv, workers,
};
use k_rust_kore::kore::{
    ast::Pattern,
    json,
    parser::{parse_definition, parse_pattern},
};

const INPUT: &str = "/artifacts/kcore-jobs/endcheck-krust-6ed10e7752.tsv";

fn env_num(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

/// One row of the krust sweep's TSV, with its JSONL record.
#[derive(Clone)]
struct KRow {
    control: String,
    mode: String,
    kind: String,
    finals: String,
    ids: Vec<String>,
    reason: String,
    record: Option<serde_json::Value>,
}

fn read_input(path: &std::path::Path) -> Vec<KRow> {
    let source = std::fs::read_to_string(path).expect("krust sweep TSV");
    let jsonl = std::fs::read_to_string(path.with_extension("jsonl")).expect("krust sweep JSONL");
    let mut records: BTreeMap<(String, String), serde_json::Value> = BTreeMap::new();
    for line in jsonl.lines().filter(|l| !l.trim().is_empty()) {
        let v: serde_json::Value = serde_json::from_str(line).expect("JSONL line");
        let key = (
            v["control"].as_str().unwrap_or_default().to_string(),
            v["mode"].as_str().unwrap_or_default().to_string(),
        );
        records.insert(key, v);
    }
    let mut rows = vec![];
    for line in source.lines().skip(1) {
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 8 || c[6] != "ok" {
            continue;
        }
        let key = (c[0].to_string(), c[1].to_string());
        rows.push(KRow {
            control: c[0].into(),
            mode: c[1].into(),
            kind: c[2].into(),
            finals: c[3].into(),
            ids: c[4]
                .split(',')
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect(),
            reason: c[5].into(),
            record: records.get(&key).map(|v| v["record"].clone()),
        });
    }
    rows
}

/// krust's finals: the JSONL's KORE JSON decoded; the TSV's text, split on ` ;; ` and parsed,
/// compared as patterns. Returns the patterns and a note where the two disagree.
fn finals_of(row: &KRow) -> Result<(Vec<Pattern>, Option<String>), String> {
    let record = row.record.as_ref().ok_or("parse: no JSONL record")?;
    let json_finals: Vec<Pattern> = record["finals"]
        .as_array()
        .map(|a| a.as_slice())
        .unwrap_or_default()
        .iter()
        .map(|v| {
            json::from_str(v.as_str().unwrap_or_default())
                .map_err(|e| format!("parse: JSONL final: {e:?}"))
        })
        .collect::<Result<_, _>>()?;
    let tsv_finals: Result<Vec<Pattern>, String> = if row.finals.is_empty() {
        Ok(vec![])
    } else {
        row.finals
            .split(" ;; ")
            .map(|p| parse_pattern(p).map_err(|e| format!("{e:?}")))
            .collect()
    };
    let note = match tsv_finals {
        Ok(t) if t == json_finals => None,
        Ok(t) => Some(format!(
            "TSV split gives {} patterns unlike the JSONL's {}; the JSONL's taken",
            t.len(),
            json_finals.len()
        )),
        Err(e) => Some(format!("TSV split does not parse ({e}); the JSONL's taken")),
    };
    Ok((json_finals, note))
}

/// krust's readings mapped onto the engine's fields.
struct Mapped {
    reading: Result<Reading, String>,
    /// Points the ids fix.
    fixed: BTreeSet<Point>,
    /// Ids (or picks) the engine has no field for, at their entry's decided value.
    at_decided: Vec<String>,
    /// Ids (or picks) the engine has no field for, at another value.
    hard: Vec<String>,
    notes: Vec<String>,
}

fn map_readings(registry: &Registry, ids: &[String], picks: &[(String, String)]) -> Mapped {
    let mut out = Mapped {
        reading: Ok(Reading::DECIDED),
        fixed: BTreeSet::new(),
        at_decided: vec![],
        hard: vec![],
        notes: vec![],
    };
    // (point, key) -> the values recorded.
    let mut by_point: BTreeMap<Point, (String, BTreeSet<String>)> = BTreeMap::new();
    for id in ids {
        let (key, value) = id.split_once('#').unwrap_or((id, ""));
        match Point::of_entry(key) {
            Some(p) => {
                by_point
                    .entry(p)
                    .or_insert_with(|| (key.to_string(), BTreeSet::new()))
                    .1
                    .insert(value.to_string());
            }
            None if registry
                .decided
                .get(key)
                .is_some_and(|d| d.iter().any(|x| x == value)) =>
            {
                out.at_decided.push(id.clone())
            }
            None => out.hard.push(id.clone()),
        }
    }
    for (row, pick) in picks {
        let Some((entry, _, decided)) = registry.rows.get(row) else {
            out.hard
                .push(format!("pick {row}={pick} (no registry row)"));
            continue;
        };
        match Point::of_entry(entry) {
            Some(p) => {
                by_point
                    .entry(p)
                    .or_insert_with(|| (entry.clone(), BTreeSet::new()))
                    .1
                    .insert(pick.clone());
            }
            None if decided.iter().any(|d| d == pick) => {
                let s = format!("pick {row}={pick}");
                if !out.at_decided.contains(&s) {
                    out.at_decided.push(s)
                }
            }
            None => out.hard.push(format!("pick {row}={pick}")),
        }
    }
    let mut r = Reading::DECIDED;
    for (p, (key, values)) in &by_point {
        out.fixed.insert(*p);
        if values.len() == 1 {
            let v = values.iter().next().unwrap();
            if !p.apply(&mut r, v) {
                out.reading = Err(format!("reading not encoded: {key}#{v}"));
                return out;
            }
            continue;
        }
        // Several values of one point: the picks of the decided policy, which DECIDED encodes.
        let decided = registry.decided.get(key).cloned().unwrap_or_default();
        let policy = decided.first().cloned().unwrap_or_default();
        let mut policy_reading = Reading::DECIDED;
        let policy_is_decided = p.apply(&mut policy_reading, &policy)
            && policy_reading == Reading::DECIDED
            && decided.len() > 1;
        if policy_is_decided && values.iter().all(|v| decided.contains(v)) {
            p.apply(&mut r, &policy);
            out.notes.push(format!(
                "{key}: picks {values:?} of policy {policy}, the policy taken"
            ));
        } else {
            out.reading = Err(format!(
                "unmapped-reading: conflicting values {values:?} of {key}"
            ));
            return out;
        }
    }
    out.reading = Ok(r);
    out
}

/// The points that bear on the text and are not fixed, each with its distinct values from
/// `base`, `base`'s own value first (the empty name).
fn axes(text: &Text, base: &Reading, fixed: &BTreeSet<Point>) -> Vec<(Point, Vec<&'static str>)> {
    POINTS
        .iter()
        .filter(|p| !fixed.contains(p) && text.bears(p.tag()))
        .map(|&p| {
            let mut seen = vec![*base];
            let mut values = vec![""];
            for n in p.names() {
                let mut r = *base;
                if p.apply(&mut r, n) && !seen.contains(&r) {
                    seen.push(r);
                    values.push(n);
                }
            }
            (p, values)
        })
        .collect()
}

/// The combinations of `axes` from `base`, each with the number of points moved off `base`, in
/// that number's order, at most `cap`; and the product's size.
fn combinations(
    base: Reading,
    axes: &[(Point, Vec<&'static str>)],
    cap: usize,
) -> (Vec<(Reading, usize)>, u128) {
    fn rec(
        axes: &[(Point, Vec<&'static str>)],
        from: usize,
        left: usize,
        r: Reading,
        out: &mut Vec<(Reading, usize)>,
        cap: usize,
        w: usize,
    ) -> bool {
        if left == 0 {
            out.push((r, w));
            return out.len() >= cap;
        }
        for j in from..axes.len() {
            if axes.len() - j < left {
                break;
            }
            for n in &axes[j].1[1..] {
                let mut r2 = r;
                axes[j].0.apply(&mut r2, n);
                if rec(axes, j + 1, left - 1, r2, out, cap, w) {
                    return true;
                }
            }
        }
        false
    }
    let total: u128 = axes.iter().map(|(_, v)| v.len() as u128).product();
    let mut out = vec![];
    for w in 0..=axes.len() {
        if rec(axes, 0, w, base, &mut out, cap, w) {
            break;
        }
    }
    (out, total)
}

struct Case {
    text: Text,
    start: Pattern,
}

/// The control's text, module and start as its case document (kore-k.toml) gives krust.
fn load_case(dir: &str) -> Result<Case, String> {
    let base = root().join("krs/semantics/kore/native/controls").join(dir);
    let case = std::fs::read_to_string(base.join("kore-k.toml"))
        .map_err(|_| "other: no kore-k.toml".to_string())?;
    let case: toml::Table = case
        .parse()
        .map_err(|e| format!("other: kore-k.toml: {e}"))?;
    let inputs = case
        .get("inputs")
        .and_then(|v| v.as_table())
        .ok_or("other: kore-k.toml: no [inputs]")?;
    let file = |k: &str| {
        inputs
            .get(k)
            .and_then(|v| v.get("$file"))
            .and_then(|v| v.as_str())
            .map(String::from)
            .ok_or(format!("other: kore-k.toml: no {k} file"))
    };
    let module = inputs
        .get("MODULE")
        .and_then(|v| v.as_str())
        .ok_or("other: kore-k.toml: no MODULE")?;
    let source = std::fs::read_to_string(base.join(file("DEF")?))
        .map_err(|e| format!("other: read text: {e}"))?;
    let definition = parse_definition(&source).map_err(|e| format!("parse: {e:?}"))?;
    let text = Text::load(&definition, module)?;
    let start = std::fs::read_to_string(base.join(file("PGM")?))
        .map_err(|e| format!("other: read start: {e}"))?;
    let start = parse_pattern(start.trim()).map_err(|e| format!("parse: start: {e:?}"))?;
    Ok(Case { text, start })
}

#[derive(Clone)]
struct Out {
    control: String,
    mode: String,
    kind: String,
    reason_word: String,
    verdict: &'static str,
    detail: String,
    /// The assignment of a FALSIFIED row, and its model.
    model: Option<(String, String)>,
    /// For a row NOT CHECKABLE by an unmapped id at its decided value: the engine's verdict
    /// under that value.
    engine_at_decided: Option<&'static str>,
    at_decided: Vec<String>,
    hard: Vec<String>,
    combos: Option<(usize, u128, usize)>,
    /// A Default finals row recording t397 or t400: the verdict with t400 at-least-one and t397
    /// stated-laws-only jointly (no at-most part), and its detail.
    countrec: Option<(&'static str, String)>,
    ms: u128,
}

fn is_claim(kind: &str) -> bool {
    matches!(kind, "finals" | "nomodel")
}

/// The engine's classification of a control krust gives no end for, under the decided defaults.
fn classify(case: &Case) -> (&'static str, String) {
    let theory = match Theory::new(&case.text, Reading::DECIDED, BOUND, &[&case.start]) {
        Ok(t) => t,
        Err(e) => return ("NOT CHECKABLE", e),
    };
    match theory.search(&Bool::from_bool(true), Budget::sweep()) {
        Verdict::Model(m) => ("MODEL", carriers(&m)),
        Verdict::NoModelUpTo(n) => ("VACUOUS", format!("no model up to {n}")),
        Verdict::Unknown(w) => ("UNKNOWN", format!("vacuity: {w}")),
    }
}

/// A Default finals row recording t397 or t400 (KCore's count-recording question).
fn counts_recorded(row: &KRow) -> bool {
    row.mode == "default"
        && row.kind == "finals"
        && row.ids.iter().any(|i| {
            matches!(
                Point::of_entry(i),
                Some(Point::Functional | Point::ValueCount)
            )
        })
}

fn run_control(dir: &str, rows: &[KRow], registry: &Registry) -> Vec<Out> {
    let mut outs = run_rows(dir, rows, registry);
    // A count-recording row the engine could not run is NOT CHECKABLE there too.
    for (out, row) in outs.iter_mut().zip(rows) {
        if counts_recorded(row) && out.countrec.is_none() {
            out.countrec = Some(("NOT CHECKABLE", out.detail.clone()));
        }
    }
    outs
}

fn run_rows(dir: &str, rows: &[KRow], registry: &Registry) -> Vec<Out> {
    let max_combos = env_num("ENDCHECK_MAX_COMBOS", 8192) as usize;
    let row_budget = Duration::from_secs(env_num("ENDCHECK_ROW_SECS", 600));
    let blank = |row: &KRow| Out {
        control: dir.to_string(),
        mode: row.mode.clone(),
        kind: row.kind.clone(),
        reason_word: row.reason.split(' ').next().unwrap_or_default().to_string(),
        verdict: "NOT CHECKABLE",
        detail: String::new(),
        model: None,
        engine_at_decided: None,
        at_decided: vec![],
        hard: vec![],
        combos: None,
        countrec: None,
        ms: 0,
    };
    let case = match load_case(dir) {
        Ok(c) => c,
        Err(e) => {
            return rows
                .iter()
                .map(|r| Out {
                    detail: format!("load: {e}"),
                    ..blank(r)
                })
                .collect();
        }
    };
    let mut cache = Cache::new();
    let mut classified: Option<(&'static str, String)> = None;
    let mut outs = vec![];
    for row in rows {
        let t0 = Instant::now();
        let mut out = blank(row);
        if !is_claim(&row.kind) {
            let (v, d) = classified.get_or_insert_with(|| classify(&case)).clone();
            out.verdict = v;
            out.detail = d;
            out.ms = t0.elapsed().as_millis();
            outs.push(out);
            continue;
        }
        let (answer, finals_note) = if row.kind == "nomodel" {
            (Answer::NoModel, None)
        } else {
            match finals_of(row) {
                Ok((f, note)) => (Answer::Finals(f), note),
                Err(e) => {
                    out.detail = format!("finals-form: {e}");
                    outs.push(out);
                    continue;
                }
            }
        };
        let picks: Vec<(String, String)> = row
            .record
            .as_ref()
            .and_then(|r| r["picks"].as_array())
            .map(|a| {
                a.iter()
                    .map(|p| {
                        (
                            p["row"].as_str().unwrap_or_default().to_string(),
                            p["pick"].as_str().unwrap_or_default().to_string(),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mapped = map_readings(registry, &row.ids, &picks);
        out.at_decided = mapped.at_decided.clone();
        out.hard = mapped.hard.clone();
        let mut notes: Vec<String> = mapped.notes.clone();
        notes.extend(finals_note);
        let base = match mapped.reading {
            Ok(b) => b,
            Err(e) => {
                out.detail = e;
                outs.push(out);
                continue;
            }
        };
        if !mapped.hard.is_empty() {
            out.detail = format!("unmapped-reading: {}", mapped.hard.join(","));
            outs.push(out);
            continue;
        }
        if row.mode == "default" {
            // KCore's count-recording question: is the at-most part krust recorded needed?
            if counts_recorded(row) {
                let mut weak = base;
                Point::ValueCount.apply(&mut weak, "at-least-one");
                Point::Functional.apply(&mut weak, "stated-laws-only");
                let c = check(&case.text, &case.start, &answer, weak, Some(&mut cache));
                let v = match c.0 {
                    "QUIET" => "OVER-RECORDED",
                    "FALSIFIED" => "CORRECT",
                    other => other,
                };
                out.countrec = Some((v, format!("[{}] {}", weak.label(), c.1)));
            }
            let r = check(&case.text, &case.start, &answer, base, Some(&mut cache));
            if mapped.at_decided.is_empty() {
                out.verdict = r.0;
                out.detail = format!("[{}] {}", base.label(), r.1);
                out.model = r.2.map(|m| (base.label(), m));
            } else {
                // Rule: an id the engine has no field for leaves the row NOT CHECKABLE; the
                // engine's answer at the entry's decided value is information.
                out.engine_at_decided = Some(r.0);
                out.detail = format!(
                    "unmapped-reading: {} (at the decided value; engine there [{}]: {} {})",
                    mapped.at_decided.join(","),
                    base.label(),
                    r.0,
                    r.1
                );
                if r.0 == "FALSIFIED" {
                    out.model = r.2.map(|m| (base.label(), m));
                }
            }
        } else {
            let axes = axes(&case.text, &base, &mapped.fixed);
            let (combos, total) = combinations(base, &axes, max_combos);
            let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();
            let mut nc: BTreeMap<String, usize> = BTreeMap::new();
            let mut falsified: Option<(usize, String, String, Option<String>)> = None;
            let mut decided_verdict = "";
            let mut done = 0usize;
            let mut first_quiet = String::new();
            for (i, (r, _)) in combos.iter().enumerate() {
                if t0.elapsed() > row_budget {
                    break;
                }
                let c = check(&case.text, &case.start, &answer, *r, Some(&mut cache));
                done += 1;
                if i == 0 {
                    decided_verdict = c.0;
                }
                *counts.entry(c.0).or_default() += 1;
                match c.0 {
                    "NOT CHECKABLE" => *nc.entry(category(&c.1)).or_default() += 1,
                    "QUIET" if first_quiet.is_empty() => first_quiet = c.1.clone(),
                    "FALSIFIED" => {
                        falsified = Some((i, r.label(), c.1.clone(), c.2.clone()));
                        break;
                    }
                    _ => {}
                }
            }
            let distinct = cache.len();
            out.combos = Some((done, total, distinct));
            // Every combination moving at most this many points was checked.
            let through = if (done as u128) == total {
                axes.len()
            } else {
                // The first combination not checked, or past the cap the last one listed, is of
                // a level not complete.
                combos
                    .get(done)
                    .or(combos.last())
                    .map_or(0, |c| c.1.saturating_sub(1))
            };
            let tally = format!(
                "{done}/{total} combinations (complete through {through}-point moves; {} points: {}), {distinct} distinct searches; {counts:?}; NOT CHECKABLE {nc:?}",
                axes.len(),
                axes.iter()
                    .map(|(p, v)| format!("{}x{}", p.tag(), v.len()))
                    .collect::<Vec<_>>()
                    .join(",")
            );
            let get = |k: &str| counts.get(k).copied().unwrap_or(0);
            if let Some((i, label, carriers, model)) = falsified {
                out.verdict = "FALSIFIED";
                out.detail = format!(
                    "[{label}] {carriers} (combination {i}; decided defaults: {decided_verdict}); {tally}"
                );
                out.model = model.map(|m| (label, m));
            } else {
                out.verdict = if get("UNKNOWN") > 0 {
                    "UNKNOWN"
                } else if (done as u128) < total {
                    "PARTIAL"
                } else if get("NOT CHECKABLE") == done {
                    "NOT CHECKABLE"
                } else if get("QUIET") > 0 {
                    if get("NOT CHECKABLE") > 0 {
                        "QUIET-PART"
                    } else {
                        "QUIET"
                    }
                } else if get("NOT CHECKABLE") > 0 {
                    "VACUOUS-PART"
                } else {
                    "VACUOUS"
                };
                out.detail = if out.verdict == "NOT CHECKABLE" {
                    format!("{}; {tally}", nc.keys().next().cloned().unwrap_or_default())
                } else {
                    format!("{first_quiet} {tally}")
                };
            }
        }
        if !notes.is_empty() {
            out.detail
                .push_str(&format!(" | notes: {}", notes.join("; ")));
        }
        out.ms = t0.elapsed().as_millis();
        outs.push(out);
    }
    outs
}

#[test]
#[ignore = "research harness: ENDCHECK step 2b, krust's answers against the engine"]
fn sweep_krust() {
    let started = Instant::now();
    let deadline = Duration::from_secs(env_num("ENDCHECK_DEADLINE_SECS", 4800));
    let filter = std::env::var("ENDCHECK_FILTER").unwrap_or_default();
    let input =
        PathBuf::from(std::env::var("ENDCHECK_KRUST_INPUT").unwrap_or_else(|_| INPUT.to_string()));
    let target = PathBuf::from(
        std::env::var("CARGO_TARGET_DIR")
            .unwrap_or_else(|_| root().join("target").display().to_string()),
    );
    let out_path = target.join("endcheck-krust.tsv");
    let rows = read_input(&input);
    let mut by_control: BTreeMap<String, Vec<KRow>> = BTreeMap::new();
    for r in rows.into_iter().filter(|r| r.control.contains(&filter)) {
        by_control.entry(r.control.clone()).or_default().push(r);
    }
    // Controls with a strict claim (the long rows) first.
    let mut tasks: Vec<(String, Vec<KRow>)> = by_control.into_iter().collect();
    tasks.sort_by_key(|(_, rows)| !rows.iter().any(|r| r.mode == "strict" && is_claim(&r.kind)));
    let tasks = Arc::new(tasks);
    let registry = Arc::new(Registry::load());
    let n_workers = workers();
    eprintln!(
        "sweep_krust: {} controls, {} rows, {n_workers} workers, deadline {}s, out {}",
        tasks.len(),
        tasks.iter().map(|t| t.1.len()).sum::<usize>(),
        deadline.as_secs(),
        out_path.display()
    );
    let next = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<Vec<Out>>();
    for _ in 0..n_workers {
        let (tasks, next, stop, tx, registry) = (
            tasks.clone(),
            next.clone(),
            stop.clone(),
            tx.clone(),
            registry.clone(),
        );
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= tasks.len() || stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let (dir, rows) = &tasks[i];
                    // A Z3 context of the control's own ([`super::sweep`]'s workers): its
                    // searches' rlimit consumption does not depend on the scheduling.
                    let result = z3::with_z3_config(&z3::Config::new(), || {
                        catch_unwind(AssertUnwindSafe(|| run_control(dir, rows, &registry)))
                            .map_err(|e| {
                                e.downcast_ref::<String>()
                                    .cloned()
                                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                                    .unwrap_or_default()
                            })
                    })
                    .unwrap_or_else(|msg| {
                        rows.iter()
                            .map(|r| Out {
                                control: dir.clone(),
                                mode: r.mode.clone(),
                                kind: r.kind.clone(),
                                reason_word: r
                                    .reason
                                    .split(' ')
                                    .next()
                                    .unwrap_or_default()
                                    .into(),
                                verdict: "NOT CHECKABLE",
                                detail: format!("other: panic: {msg}"),
                                model: None,
                                engine_at_decided: None,
                                at_decided: vec![],
                                hard: vec![],
                                combos: None,
                                countrec: None,
                                ms: 0,
                            })
                            .collect()
                    });
                    if tx.send(result).is_err() {
                        break;
                    }
                }
            })
            .expect("worker");
    }
    drop(tx);
    std::fs::create_dir_all(&target).expect("target directory");
    let mut file = std::fs::File::create(&out_path).expect("TSV");
    writeln!(file, "control\tmode\tkind\tverdict\tdetail").unwrap();
    let mut outs: Vec<Out> = vec![];
    let mut partial = false;
    let mut done = 0usize;
    loop {
        let left = deadline.saturating_sub(started.elapsed());
        if left.is_zero() {
            partial = true;
            stop.store(true, Ordering::SeqCst);
            break;
        }
        match rx.recv_timeout(left) {
            Ok(rs) => {
                for o in &rs {
                    writeln!(
                        file,
                        "{}\t{}\t{}\t{}\t{}",
                        o.control,
                        o.mode,
                        o.kind,
                        o.verdict,
                        tsv(&o.detail)
                    )
                    .unwrap();
                }
                file.flush().unwrap();
                outs.extend(rs);
                done += 1;
                if done % 100 == 0 {
                    eprintln!(
                        "sweep_krust: {done}/{} controls, {}s",
                        tasks.len(),
                        started.elapsed().as_secs()
                    );
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                partial = true;
                stop.store(true, Ordering::SeqCst);
                break;
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    let mut countrec =
        std::fs::File::create(target.join("endcheck-krust-countrec.tsv")).expect("countrec TSV");
    writeln!(countrec, "control\tverdict").unwrap();
    let mut counted: BTreeMap<&str, usize> = BTreeMap::new();
    let mut sorted: Vec<&Out> = outs.iter().filter(|o| o.countrec.is_some()).collect();
    sorted.sort_by(|a, b| a.control.cmp(&b.control));
    for o in &sorted {
        let (v, _) = o.countrec.as_ref().unwrap();
        writeln!(countrec, "{}\t{v}", o.control).unwrap();
        *counted.entry(v).or_default() += 1;
    }
    let mut summary = summarize(&outs, tasks.len(), done, partial, &out_path, started);
    summary.push_str(&format!(
        "-- count recording (Default finals rows recording t397/t400; t400 at-least-one and t397 stated-laws-only jointly): {} rows, {counted:?}; target/endcheck-krust-countrec.tsv\n",
        sorted.len()
    ));
    for o in sorted.iter().filter(|o| {
        o.countrec
            .as_ref()
            .is_some_and(|c| !matches!(c.0, "OVER-RECORDED" | "CORRECT"))
    }) {
        let (v, d) = o.countrec.as_ref().unwrap();
        summary.push_str(&format!(
            "  {} | {v} | {}\n",
            o.control,
            d.chars().take(200).collect::<String>()
        ));
    }
    println!("{summary}");
    std::fs::write(out_path.with_extension("summary.txt"), &summary).expect("summary");
}

fn summarize(
    outs: &[Out],
    controls: usize,
    done: usize,
    partial: bool,
    out_path: &std::path::Path,
    started: Instant,
) -> String {
    let mut s = String::new();
    let mut p = |line: String| {
        s.push_str(&line);
        s.push('\n');
    };
    p(format!(
        "==== ENDCHECK krust sweep summary ({done}/{controls} controls, {} rows{}, {}s) ====",
        outs.len(),
        if partial { ", PARTIAL: deadline" } else { "" },
        started.elapsed().as_secs()
    ));
    p("FALSIFIED / QUIET / VACUOUS on a finals row: a model at the bound gives another end / every model at the bound gives krust's end / no model at the bound. On a nomodel row VACUOUS agrees with krust (no model up to the bound; no proof). Strict rows: every combination of the bearing points; -PART: some combinations NOT CHECKABLE; PARTIAL: budget hit unfalsified. MODEL (open, refused, ticket, unsupported): the theory has a model at the bound under the decided defaults.".into());
    for mode in ["default", "strict"] {
        let mut table: BTreeMap<(&str, &str), usize> = BTreeMap::new();
        for o in outs.iter().filter(|o| o.mode == mode) {
            *table.entry((o.kind.as_str(), o.verdict)).or_default() += 1;
        }
        p(format!("-- {mode}: kind x verdict"));
        let mut kind = "";
        for ((k, v), n) in &table {
            if *k != kind {
                kind = k;
                p(format!("  {k}:"));
            }
            p(format!("    {n:5}  {v}"));
        }
    }
    p("-- no-claim kinds by the reason's first word (mode, kind, word: verdicts)".into());
    let mut words: BTreeMap<(&str, &str, &str), BTreeMap<&str, usize>> = BTreeMap::new();
    for o in outs.iter().filter(|o| !is_claim(&o.kind)) {
        *words
            .entry((o.mode.as_str(), o.kind.as_str(), o.reason_word.as_str()))
            .or_default()
            .entry(o.verdict)
            .or_default() += 1;
    }
    for ((m, k, w), vs) in &words {
        p(format!("  {m:7} {k:11} {w}: {vs:?}"));
    }
    p("-- NOT CHECKABLE reasons (mode, kind, category)".into());
    let mut nc: BTreeMap<(&str, &str, String), usize> = BTreeMap::new();
    for o in outs.iter().filter(|o| o.verdict == "NOT CHECKABLE") {
        let d = o.detail.strip_prefix("load: ").unwrap_or(&o.detail);
        *nc.entry((o.mode.as_str(), o.kind.as_str(), category(d)))
            .or_default() += 1;
    }
    for ((m, k, c), n) in &nc {
        p(format!("  {n:5}  {m:7} {k:11} {c}"));
    }
    p(
        "-- ids the engine has no field for, at their decided value (rows NOT CHECKABLE; count)"
            .into(),
    );
    let mut at: BTreeMap<&str, usize> = BTreeMap::new();
    let mut hard: BTreeMap<&str, usize> = BTreeMap::new();
    for o in outs {
        for i in &o.at_decided {
            *at.entry(i).or_default() += 1;
        }
        for i in &o.hard {
            *hard.entry(i).or_default() += 1;
        }
    }
    for (i, n) in &at {
        p(format!("  {n:5}  {i}"));
    }
    p("-- ids the engine has no field for, at another value (rows NOT CHECKABLE, not run)".into());
    for (i, n) in &hard {
        p(format!("  {n:5}  {i}"));
    }
    let mut eng: BTreeMap<&str, usize> = BTreeMap::new();
    for o in outs {
        if let Some(v) = o.engine_at_decided {
            *eng.entry(v).or_default() += 1;
        }
    }
    p(format!(
        "-- engine's verdicts on those rows at the decided values (information): {eng:?}"
    ));
    let models_path = out_path.with_extension("models.txt");
    let mut models = std::fs::File::create(&models_path).expect("models file");
    p(format!(
        "-- FALSIFIED rows (models in {}):",
        models_path.display()
    ));
    for o in outs
        .iter()
        .filter(|o| o.verdict == "FALSIFIED" || o.engine_at_decided == Some("FALSIFIED"))
    {
        let tag = if o.verdict == "FALSIFIED" {
            "FALSIFIED"
        } else {
            "(unmapped id; engine FALSIFIED at the decided value)"
        };
        p(format!(
            "  {} | {} | {} | {tag} | {}",
            o.control, o.mode, o.kind, o.detail
        ));
        if let Some((label, m)) = &o.model {
            writeln!(
                models,
                "==== {} | {} | {} | {tag} | [{label}]\n{m}",
                o.control, o.mode, o.kind
            )
            .unwrap();
        }
    }
    for v in ["UNKNOWN", "PARTIAL"] {
        let rs: Vec<&Out> = outs.iter().filter(|o| o.verdict == v).collect();
        p(format!("-- {v} rows: {}", rs.len()));
        for o in rs.iter().take(30) {
            p(format!(
                "  {} | {} | {} | {}",
                o.control,
                o.mode,
                o.kind,
                o.detail.chars().take(300).collect::<String>()
            ));
        }
    }
    let combos: Vec<&Out> = outs.iter().filter(|o| o.combos.is_some()).collect();
    let checked: usize = combos.iter().map(|o| o.combos.unwrap().0).sum();
    let distinct: usize = combos.iter().map(|o| o.combos.unwrap().2).sum();
    let mut slow: Vec<&Out> = outs.iter().collect();
    slow.sort_by_key(|o| std::cmp::Reverse(o.ms));
    p(format!(
        "strict rows {}: {checked} combinations checked, {distinct} distinct searches; slowest rows: {}",
        combos.len(),
        slow.iter()
            .take(5)
            .map(|o| format!("{}/{} {}ms", o.control, o.mode, o.ms))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    p(format!("TSV: {}", out_path.display()));
    s
}
