//! `compare --summary DOCUMENT` (README, "Summarizing a compare document"): the triage summary
//! of a saved compare document, a pure function of the document. It runs no implementation,
//! judges nothing again and reads no cache: it counts and groups what the document states.
//!
//! **Comparisons.** One entry per leg (`legs`, an implementation against the specification, in
//! the document's `implementations` order) and one per `[[check]]` (`checks`, in
//! `check_declarations` order). Each counts its verdicts in three groups: `agree`, `different`
//! and `non_comparable`, each `{total, required, verdicts: [{verdict, total, required}]}`, the
//! verdicts in the document's own words.
//!
//! - A leg counts its view entries: `agree` holds `equal` and `agree-up-to`, `different` holds
//!   `different` (with `waived`, those a view waiver accepts), and `non_comparable` every other
//!   verdict (`not-compared`, with its `reasons`, `could-not-apply`, `pending`,
//!   `agree-incomplete`, `incomplete`, a metric's). A view outside its projection's domain is
//!   counted in none of them, as the document's `summary` counts it in none, but in
//!   `outside_domain`; `failures` counts the rows of a failed run, which have no verdict but those
//!   of a crash's acceptance views.
//! - A check counts its rows, one per program of its domain: `agree` holds `holds`, `different`
//!   `does-not-hold` and `waived` (with `specification_apart`), and `non_comparable`
//!   `inconclusive`, with its `reasons`. A check of N subjects is not split into its N(N-1)/2
//!   pairs: a row's classes state every pairwise fact once, and its explanations are of classes.
//!
//! **Picks.** A leg or check some of whose rows carry `registry` (an answer's picks where the
//! definition names no value, [`super::with_registry`]) has `registry`, those rows counted by
//! verdict; they are counted apart from the explanations' outcomes and stay in their verdicts'
//! counts. Where no row carries one the member is absent, so a document without picks is
//! summarized as before.
//!
//! **Differences.** Where the document was made with `--explain` (it has `explanations`), each
//! entry also counts its explanations by outcome (`explanations`: `explained`, `unexplained`,
//! `open`, `not-recorded`, `no-answer`, and `without-explain`, the differences the document gives
//! no explanation, a snapshot view's), and `differences` lists them: `explained`, each
//! difference with the ids of the mutants that match it, leg by leg and then check by check;
//! `unexplained` and `open` by program (a program every leg disagrees on points at the
//! specification or the case, not at a leg), an open program with its unread reasons counted;
//! and the counts of `not-recorded`, `no-answer` and `without-explain`. A leg's difference is
//! `{implementation, program, view, required}`; a check's `{check, program, projection, subjects,
//! required}`, `subjects` those of the class it explains.
//!
//! **Order.** Implementations in the document's (the manifest's) order, programs in its corpus
//! order, views in each implementation's declaration order, checks in declaration order, the
//! classes of a row in its order, and mutation ids and unread reasons in id order.

use super::claims::{CHECK_DECLARATIONS, CHECK_VERDICTS, CHECKS};
use super::explain::{EXPLAINED, EXPLANATIONS, NO_ANSWER, NOT_RECORDED, OPEN, UNEXPLAINED};
use super::*;

/// The schema of a summary document.
pub const SUMMARY_SCHEMA: &str = "kink-flow-compare-summary";
/// The version of its shape.
pub const SUMMARY_FORMAT: &str = "kink-compare-summary/1";
/// The member counting the differences the document gives no explanation.
pub const WITHOUT_EXPLAIN: &str = "without-explain";
/// The outcomes an entry counts, in the order the summary gives them.
pub const OUTCOMES: [&str; 6] = [
    EXPLAINED,
    UNEXPLAINED,
    OPEN,
    NOT_RECORDED,
    NO_ANSWER,
    WITHOUT_EXPLAIN,
];

/// A leg's verdicts that are an agreement.
const LEG_AGREE: [&str; 2] = ["equal", "agree-up-to"];
/// A check's.
const CHECK_AGREE: [&str; 1] = ["holds"];
const CHECK_DIFFERENT: [&str; 2] = ["does-not-hold", "waived"];

/// A count of everything and of what is required.
#[derive(Clone, Copy, Debug, Default)]
struct Count {
    total: u64,
    required: u64,
}

impl Count {
    fn add(&mut self, required: bool) {
        self.total += 1;
        self.required += u64::from(required);
    }

    fn value(self) -> Value {
        json!({"total": self.total, "required": self.required})
    }
}

/// The verdicts of one comparison, each with its count and, for the verdict whose reason the
/// document states, its reasons.
#[derive(Default)]
struct Tally {
    verdicts: BTreeMap<String, Count>,
    reasons: BTreeMap<String, Count>,
    outcomes: BTreeMap<String, u64>,
    /// The entries carrying `registry` (an answer's picks where the definition names no value,
    /// [`super::with_registry`]), by verdict: counted apart from every other count.
    registry: BTreeMap<String, u64>,
}

impl Tally {
    fn outcome(&mut self, outcome: &str) {
        *self.outcomes.entry(outcome.to_owned()).or_default() += 1;
    }

    /// Count `entry` (a view entry or a check row of verdict `verdict`) where it carries
    /// `registry`.
    fn registry(&mut self, entry: &Value, verdict: &str) {
        if entry
            .get(REGISTRY)
            .is_some_and(|registry| !registry.is_null())
        {
            *self.registry.entry(verdict.to_owned()).or_default() += 1;
        }
    }

    /// `{<verdict>: n}`, the entries carrying `registry` by verdict; `None` where none does, so
    /// that a document without picks is summarized as it was.
    fn registry_value(&self) -> Option<Value> {
        (!self.registry.is_empty()).then(|| json!(self.registry))
    }

    /// `{agree, different, non_comparable}`, the verdicts of `agree` and `different` in theirs
    /// and every other in `non_comparable`, each group's verdicts in `order` and then by name;
    /// `reasoned`'s with its reasons.
    fn groups(
        &self,
        order: &[&str],
        agree: &[&str],
        different: &[&str],
        reasoned: &str,
    ) -> [Value; 3] {
        let mut names = order
            .iter()
            .filter(|verdict| self.verdicts.contains_key(**verdict))
            .map(|verdict| (*verdict).to_owned())
            .collect::<Vec<_>>();
        names.extend(
            self.verdicts
                .keys()
                .filter(|verdict| !order.contains(&verdict.as_str()))
                .cloned(),
        );
        let group = |member: &dyn Fn(&str) -> bool| {
            let mut sum = Count::default();
            let verdicts = names
                .iter()
                .filter(|verdict| member(verdict.as_str()))
                .map(|verdict| {
                    let count = self.verdicts[verdict];
                    sum.total += count.total;
                    sum.required += count.required;
                    let mut entry = json!({"verdict": verdict, "total": count.total,
                        "required": count.required});
                    if verdict == reasoned {
                        entry["reasons"] = json!(
                            self.reasons
                                .iter()
                                .map(|(reason, count)| json!({"reason": reason,
                                    "total": count.total, "required": count.required}))
                                .collect::<Vec<_>>()
                        );
                    }
                    entry
                })
                .collect::<Vec<_>>();
            json!({"total": sum.total, "required": sum.required, "verdicts": verdicts})
        };
        [
            group(&|verdict| agree.contains(&verdict)),
            group(&|verdict| different.contains(&verdict)),
            group(&|verdict| !agree.contains(&verdict) && !different.contains(&verdict)),
        ]
    }

    /// The outcome counts, every one of [`OUTCOMES`] and any other the document names.
    fn outcomes(&self) -> Value {
        let mut counts = Map::new();
        for outcome in OUTCOMES {
            counts.insert(outcome.into(), json!(0));
        }
        for (outcome, count) in &self.outcomes {
            counts.insert(outcome.clone(), json!(count));
        }
        Value::Object(counts)
    }
}

/// One difference with an explanation, or none, as the summary lists it.
struct Difference {
    program: String,
    /// The difference: a leg's `{implementation, program, view, required}` or a check's
    /// `{check, program, projection, subjects, required}`.
    entry: Value,
    /// Its explanation's outcome, [`WITHOUT_EXPLAIN`] where it has none.
    outcome: String,
    explanation: Value,
}

/// The strings of `values`, in order, once each: the document's own order, then what else
/// `extra` names.
fn ordered<'d>(
    values: impl Iterator<Item = &'d str>,
    extra: impl Iterator<Item = &'d str>,
) -> Vec<&'d str> {
    let mut seen = BTreeSet::new();
    values
        .chain(extra)
        .filter(|value| seen.insert(*value))
        .collect()
}

fn array(value: &Value) -> &[Value] {
    value.as_array().map_or(&[][..], Vec::as_slice)
}

/// The summary of `document`, a compare document ([`SUMMARY_SCHEMA`], module documentation).
///
/// # Errors
///
/// When `document` is no compare document.
pub fn summary(document: &Value) -> Result<Value, String> {
    if document["schema"] != COMPARE_SCHEMA {
        return Err(format!(
            "the document is no compare document: its schema is {}, not {COMPARE_SCHEMA:?}",
            document["schema"]
        ));
    }
    let explain = document[EXPLANATIONS].is_object();
    let rows = array(&document["rows"]);
    let checked = array(&document[CHECKS]);
    let implementations = ordered(
        array(&document["implementations"])
            .iter()
            .filter_map(|declared| declared["name"].as_str()),
        rows.iter().filter_map(|row| row["implementation"].as_str()),
    );
    let programs = ordered(
        array(&document["programs"])
            .iter()
            .filter_map(|program| program["id"].as_str()),
        rows.iter()
            .chain(checked)
            .filter_map(|row| row["program"].as_str()),
    );
    // The rows of each (implementation, program) and of each (check, program), in the
    // document's order.
    let mut by_pair: BTreeMap<(&str, &str), Vec<&Value>> = BTreeMap::new();
    for row in rows {
        let key = |member: &str| row[member].as_str().unwrap_or_default();
        by_pair
            .entry((key("implementation"), key("program")))
            .or_default()
            .push(row);
    }
    let mut by_check: BTreeMap<(&str, &str), Vec<&Value>> = BTreeMap::new();
    for row in checked {
        let key = |member: &str| row[member].as_str().unwrap_or_default();
        by_check
            .entry((key("check"), key("program")))
            .or_default()
            .push(row);
    }
    let mut differences = Vec::new();

    let mut legs = Vec::new();
    for implementation in &implementations {
        let mut tally = Tally::default();
        let mut outside = Count::default();
        let mut waived = Count::default();
        let mut failures = 0u64;
        for program in &programs {
            for row in by_pair
                .get(&(*implementation, *program))
                .into_iter()
                .flatten()
            {
                if row["failure"].is_object() {
                    failures += 1;
                }
                for view in array(&row["views"]) {
                    let required = view["required"] == true;
                    // An entry with no verdict is counted in none, as the document's summary
                    // counts it in none.
                    let Some(verdict) = view["verdict"].as_str() else {
                        continue;
                    };
                    if view["reason"] == OUTSIDE_DOMAIN_REASON {
                        outside.add(required);
                        continue;
                    }
                    tally
                        .verdicts
                        .entry(verdict.to_owned())
                        .or_default()
                        .add(required);
                    if verdict == "not-compared"
                        && let Some(reason) = view["reason"].as_str()
                    {
                        tally
                            .reasons
                            .entry(reason.to_owned())
                            .or_default()
                            .add(required);
                    }
                    if verdict == "different" && view["waiver"]["outcome"] == "waived" {
                        waived.add(required);
                    }
                    tally.registry(view, verdict);
                    let explained = view["explain"].is_object();
                    if explain && (explained || verdict == "different") {
                        let outcome = if explained {
                            view["explain"]["outcome"].as_str().unwrap_or_default()
                        } else {
                            WITHOUT_EXPLAIN
                        };
                        tally.outcome(outcome);
                        differences.push(Difference {
                            program: (*program).to_owned(),
                            entry: json!({
                                "implementation": implementation,
                                "program": program,
                                "view": view["view"],
                                "required": required,
                            }),
                            outcome: outcome.to_owned(),
                            explanation: view["explain"].clone(),
                        });
                    }
                }
            }
        }
        let order = super::report::counted(true, true, true).collect::<Vec<_>>();
        let [agree, mut different, non_comparable] =
            tally.groups(&order, &LEG_AGREE, &["different"], "not-compared");
        different["waived"] = waived.value();
        let mut leg = json!({
            "implementation": implementation,
            "agree": agree,
            "different": different,
            "non_comparable": non_comparable,
            "outside_domain": outside.value(),
            "failures": failures,
        });
        if explain {
            leg[EXPLANATIONS] = tally.outcomes();
        }
        if let Some(registry) = tally.registry_value() {
            leg[REGISTRY] = registry;
        }
        legs.push(leg);
    }

    let declarations = array(&document[CHECK_DECLARATIONS]);
    let names = ordered(
        declarations
            .iter()
            .filter_map(|declared| declared["name"].as_str()),
        checked.iter().filter_map(|row| row["check"].as_str()),
    );
    let mut checks = Vec::new();
    for name in names {
        let declared = declarations
            .iter()
            .find(|declared| declared["name"] == name)
            .unwrap_or(&Value::Null);
        let mut tally = Tally::default();
        let mut apart = Count::default();
        for program in &programs {
            for row in by_check.get(&(name, *program)).into_iter().flatten() {
                let required = row["required"] == true;
                let Some(verdict) = row["verdict"].as_str() else {
                    continue;
                };
                tally
                    .verdicts
                    .entry(verdict.to_owned())
                    .or_default()
                    .add(required);
                if verdict == "inconclusive"
                    && let Some(reason) = row["reason"].as_str()
                {
                    tally
                        .reasons
                        .entry(reason.to_owned())
                        .or_default()
                        .add(required);
                }
                if row["specification_apart"] == true {
                    apart.add(required);
                }
                tally.registry(row, verdict);
                if !explain {
                    continue;
                }
                let entry = |subjects: &Value| {
                    json!({
                        "check": name,
                        "program": program,
                        "projection": row["projection"],
                        "subjects": subjects,
                        "required": required,
                    })
                };
                match row["explain"].as_array() {
                    Some(explanations) => {
                        for explanation in explanations {
                            let outcome = explanation["outcome"].as_str().unwrap_or_default();
                            tally.outcome(outcome);
                            differences.push(Difference {
                                program: (*program).to_owned(),
                                entry: entry(&explanation["subjects"]),
                                outcome: outcome.to_owned(),
                                explanation: explanation.clone(),
                            });
                        }
                    }
                    None if CHECK_DIFFERENT.contains(&verdict) => {
                        tally.outcome(WITHOUT_EXPLAIN);
                        differences.push(Difference {
                            program: (*program).to_owned(),
                            entry: entry(&Value::Null),
                            outcome: WITHOUT_EXPLAIN.to_owned(),
                            explanation: Value::Null,
                        });
                    }
                    None => {}
                }
            }
        }
        let [agree, mut different, non_comparable] = tally.groups(
            &CHECK_VERDICTS,
            &CHECK_AGREE,
            &CHECK_DIFFERENT,
            "inconclusive",
        );
        different["specification_apart"] = apart.value();
        let mut check = json!({
            "check": name,
            "projection": declared["projection"],
            "subjects": declared["subjects"],
            "required": declared["required"],
            "agree": agree,
            "different": different,
            "non_comparable": non_comparable,
        });
        if explain {
            check[EXPLANATIONS] = tally.outcomes();
        }
        if let Some(registry) = tally.registry_value() {
            check[REGISTRY] = registry;
        }
        checks.push(check);
    }

    let mut summary = json!({
        "schema": SUMMARY_SCHEMA,
        "format": SUMMARY_FORMAT,
        "explain": explain,
        "legs": legs,
    });
    if !document[CHECK_DECLARATIONS].is_null() || !checks.is_empty() {
        summary["checks"] = json!(checks);
    }
    if let Some(refusal) = document["refusal"].as_object() {
        summary["compare_refusal"] = json!(refusal);
    }
    if document["spec"]["outcome"] == "refused" {
        summary["specification_refused"] = document["spec"].clone();
    }
    if explain {
        let head = &document[EXPLANATIONS];
        summary[EXPLANATIONS] = json!({
            "mutations": head["mutations"],
            "mutation_count": head["mutation_count"],
            "records_read": head["records_read"],
            "store": head["store"],
        });
        summary["differences"] = listed(&programs, &differences);
    }
    Ok(summary)
}

/// The `differences` member: the explained differences in the order found (leg by leg, then
/// check by check), the unexplained and the open by program, and the other outcomes' counts.
fn listed(programs: &[&str], differences: &[Difference]) -> Value {
    let ids = |explanation: &Value, member: &str| {
        let mut ids = array(&explanation[member]).to_vec();
        ids.sort_by(|a, b| {
            let id = |value: &Value| {
                value
                    .as_str()
                    .or_else(|| value["mutation"].as_str())
                    .unwrap_or_default()
                    .to_owned()
            };
            id(a).cmp(&id(b))
        });
        ids
    };
    let explained = differences
        .iter()
        .filter(|difference| difference.outcome == EXPLAINED)
        .map(|difference| {
            let mut entry = difference.entry.clone();
            entry["matching"] = json!(ids(&difference.explanation, "matching"));
            entry
        })
        .collect::<Vec<_>>();
    let by_program = |outcome: &str| {
        let mut of: BTreeMap<&str, Vec<&Difference>> = BTreeMap::new();
        for difference in differences
            .iter()
            .filter(|difference| difference.outcome == outcome)
        {
            of.entry(difference.program.as_str())
                .or_default()
                .push(difference);
        }
        programs
            .iter()
            .filter_map(|program| {
                let found = of.get(program)?;
                let mut reasons: BTreeMap<&str, u64> = BTreeMap::new();
                let listed = found
                    .iter()
                    .map(|difference| {
                        let mut entry = difference.entry.clone();
                        if let Some(object) = entry.as_object_mut() {
                            object.remove("program");
                        }
                        if outcome == OPEN {
                            let unread = ids(&difference.explanation, "unread");
                            for read in array(&difference.explanation["unread"]) {
                                *reasons
                                    .entry(read["reason"].as_str().unwrap_or_default())
                                    .or_default() += 1;
                            }
                            entry["unread"] = json!(unread);
                        }
                        entry
                    })
                    .collect::<Vec<_>>();
                let mut group = json!({"program": program, "differences": listed});
                if outcome == OPEN {
                    group["unread_reasons"] = json!(
                        reasons
                            .iter()
                            .map(|(reason, count)| json!({"reason": reason, "count": count}))
                            .collect::<Vec<_>>()
                    );
                }
                Some(group)
            })
            .collect::<Vec<_>>()
    };
    let count = |outcome: &str| {
        differences
            .iter()
            .filter(|difference| difference.outcome == outcome)
            .count()
    };
    json!({
        EXPLAINED: explained,
        UNEXPLAINED: by_program(UNEXPLAINED),
        OPEN: by_program(OPEN),
        NOT_RECORDED: count(NOT_RECORDED),
        NO_ANSWER: count(NO_ANSWER),
        WITHOUT_EXPLAIN: count(WITHOUT_EXPLAIN),
    })
}

/// Where `summary`, the summary of `document`, does not reconcile with the document's own
/// counts, what does not: the verdicts of the legs with `summary.verdicts` and
/// `summary.required`, their failures with `summary.failures`, the checks' verdicts with
/// `summary.checks`, the entries' outcomes with `explanations.summary`, and the differences
/// listed with the outcomes counted. Empty where everything does.
#[must_use]
pub fn discrepancies(summary: &Value, document: &Value) -> Vec<String> {
    let mut found = Vec::new();
    let mut agree = |what: String, ours: u64, theirs: &Value| {
        if theirs.as_u64() != Some(ours) {
            found.push(format!(
                "{what}: the summary counts {ours}, the document {theirs}"
            ));
        }
    };
    let groups = |entry: &Value| {
        ["agree", "different", "non_comparable"]
            .into_iter()
            .flat_map(|group| array(&entry[group]["verdicts"]).to_vec())
            .collect::<Vec<_>>()
    };
    let legs = array(&summary["legs"]);
    let counted = &document["summary"];
    for (member, key) in [("verdicts", "total"), ("required", "required")] {
        for (verdict, theirs) in counted[member].as_object().into_iter().flatten() {
            let ours = legs
                .iter()
                .flat_map(groups)
                .filter(|entry| entry["verdict"] == verdict.as_str())
                .filter_map(|entry| entry[key].as_u64())
                .sum();
            agree(format!("summary.{member}.{verdict}"), ours, theirs);
        }
        // Every entry the summary counts is one the document counts: no verdict the document's
        // summary has no key for.
        let theirs = counted[member]
            .as_object()
            .into_iter()
            .flatten()
            .filter_map(|(_, count)| count.as_u64())
            .sum::<u64>();
        let ours = legs
            .iter()
            .flat_map(|leg| ["agree", "different", "non_comparable"].map(|group| &leg[group]))
            .filter_map(|group| group[key].as_u64())
            .sum();
        agree(
            format!("summary.{member}, every verdict"),
            ours,
            &json!(theirs),
        );
    }
    let failures = legs.iter().filter_map(|leg| leg["failures"].as_u64()).sum();
    agree(
        "summary.failures".to_owned(),
        failures,
        &counted["failures"],
    );
    let checks = array(&summary["checks"]);
    if let Some(theirs) = counted[CHECKS].as_object() {
        for (verdict, theirs) in theirs {
            let ours = if verdict == "specification_apart" {
                checks
                    .iter()
                    .filter_map(|check| check["different"]["specification_apart"]["total"].as_u64())
                    .sum()
            } else {
                checks
                    .iter()
                    .flat_map(groups)
                    .filter(|entry| entry["verdict"] == verdict.as_str())
                    .filter_map(|entry| entry["total"].as_u64())
                    .sum()
            };
            agree(format!("summary.checks.{verdict}"), ours, theirs);
        }
        let theirs = theirs
            .iter()
            .filter(|(verdict, _)| verdict.as_str() != "specification_apart")
            .filter_map(|(_, count)| count.as_u64())
            .sum::<u64>();
        let ours = checks
            .iter()
            .flat_map(|check| ["agree", "different", "non_comparable"].map(|group| &check[group]))
            .filter_map(|group| group["total"].as_u64())
            .sum();
        agree(
            "summary.checks, every verdict".to_owned(),
            ours,
            &json!(theirs),
        );
    }
    if let Some(theirs) = document[EXPLANATIONS]["summary"].as_object() {
        let differences = &summary["differences"];
        for (outcome, theirs) in theirs {
            let ours = legs
                .iter()
                .chain(checks)
                .filter_map(|entry| entry[EXPLANATIONS][outcome.as_str()].as_u64())
                .sum();
            agree(format!("explanations.summary.{outcome}"), ours, theirs);
            let listed = match outcome.as_str() {
                EXPLAINED => array(&differences[EXPLAINED]).len(),
                UNEXPLAINED | OPEN => array(&differences[outcome.as_str()])
                    .iter()
                    .map(|group| array(&group["differences"]).len())
                    .sum(),
                _ => usize::try_from(differences[outcome.as_str()].as_u64().unwrap_or(0))
                    .unwrap_or(usize::MAX),
            };
            agree(
                format!("differences.{outcome}"),
                u64::try_from(listed).unwrap_or(u64::MAX),
                &json!(ours),
            );
        }
        // Every difference of a leg has an outcome, or is counted without one.
        for leg in legs {
            let outcomes = OUTCOMES
                .iter()
                .filter_map(|outcome| leg[EXPLANATIONS][*outcome].as_u64())
                .sum::<u64>();
            agree(
                format!(
                    "the differences of {}",
                    leg["implementation"].as_str().unwrap_or("?")
                ),
                outcomes,
                &leg["different"]["total"],
            );
        }
    }
    found
}

/// What `compare --summary DOCUMENT` answers: the summary of the document the file holds, exit
/// 0; where the file is unreadable, or holds no compare document, a document whose `refusal`
/// says so, exit 2.
#[must_use]
pub fn command(path: &Path) -> (Value, u8) {
    let read = std::fs::read_to_string(path)
        .map_err(|error| ("unreadable", format!("{}: {error}", path.display())))
        .and_then(|text| {
            serde_json::from_str::<Value>(&text)
                .map_err(|error| ("not-json", format!("{}: {error}", path.display())))
        })
        .and_then(|document| {
            summary(&document)
                .map_err(|error| ("not-compare", format!("{}: {error}", path.display())))
        });
    match read {
        Ok(summary) => (summary, EXIT_YES),
        Err((reason, detail)) => (
            json!({
                "schema": SUMMARY_SCHEMA,
                "format": SUMMARY_FORMAT,
                "refusal": {"stage": "summary", "reason": reason, "detail": detail},
            }),
            EXIT_UNASKED,
        ),
    }
}

/// The programs a saved summary document at `path` names under its unexplained and open
/// differences (`differences.unexplained[].program`, then `differences.open[].program`), each
/// once: the programs whose cells `compare --explain` lacks, which `run --full --programs-from`
/// runs the mutants on. A program with only explained differences, or none, is not named.
///
/// # Errors
///
/// The refusal's detail where the file is unreadable or not JSON, holds no summary document of
/// [`SUMMARY_FORMAT`], holds a summary's refusal, or holds a summary of a compare document made
/// without `--explain` (it has no `differences`, so no difference is unexplained or open).
pub fn selected_programs(path: &Path) -> Result<Vec<String>, String> {
    let shown = path.display();
    let text = std::fs::read_to_string(path)
        .map_err(|error| format!("--programs-from {shown}: cannot read it: {error}"))?;
    selected_programs_str(path, text.trim_start_matches('\u{feff}'))
}

fn selected_programs_str(path: &Path, text: &str) -> Result<Vec<String>, String> {
    let shown = path.display();
    let summary = serde_json::from_str::<Value>(text)
        .map_err(|error| format!("--programs-from {shown}: not JSON: {error}"))?;
    if summary["schema"] != SUMMARY_SCHEMA || summary["format"] != SUMMARY_FORMAT {
        return Err(format!(
            "--programs-from {shown}: no compare summary: its schema is {} and its format {}, \
             not {SUMMARY_SCHEMA:?} and {SUMMARY_FORMAT:?} (write one with compare --summary)",
            summary["schema"], summary["format"]
        ));
    }
    if !summary["refusal"].is_null() {
        return Err(format!(
            "--programs-from {shown}: the summary is a refusal: {}",
            summary["refusal"]["detail"]
        ));
    }
    let differences = &summary["differences"];
    if !differences.is_object() {
        return Err(format!(
            "--programs-from {shown}: the summary lists no differences: its compare document was \
             made without --explain, so no difference is unexplained or open"
        ));
    }
    let mut programs = Vec::new();
    for outcome in [UNEXPLAINED, OPEN] {
        for group in array(&differences[outcome]) {
            let program = group["program"].as_str().ok_or_else(|| {
                format!(
                    "--programs-from {shown}: an entry of differences.{outcome} names no program"
                )
            })?;
            if !programs.iter().any(|known| known == program) {
                programs.push(program.to_owned());
            }
        }
    }
    Ok(programs)
}

/// The programs named by `path` for `compare --programs-from FILE`: when the trimmed content
/// starts with `{`, a saved `compare --summary` JSON document ([`selected_programs`]); otherwise
/// a plain-text file with one program id per line (trimmed, ignoring blank lines and `#`
/// comments), each id once in file order.
///
/// # Errors
///
/// The refusal's detail where the file cannot be read, or starts with `{` and is no valid
/// compare summary with `--explain` differences.
pub fn programs_from_file(path: &Path) -> Result<Vec<String>, String> {
    let shown = path.display();
    let text = std::fs::read_to_string(path)
        .map_err(|error| format!("--programs-from {shown}: cannot read it: {error}"))?;
    let trimmed = text.trim_start_matches('\u{feff}').trim_start();
    if trimmed.starts_with('{') {
        return selected_programs_str(path, trimmed);
    }
    let mut programs = Vec::new();
    for line in trimmed.lines() {
        let id = line.trim();
        if id.is_empty() || id.starts_with('#') {
            continue;
        }
        if !programs.iter().any(|known| known == id) {
            programs.push(id.to_owned());
        }
    }
    Ok(programs)
}

/// The `--output text` rendering of a summary document.
///
/// # Errors
///
/// When `summary` is no summary document.
pub fn text(summary: &Value) -> Result<String, String> {
    if summary["schema"] != SUMMARY_SCHEMA {
        return Err("--summary renders a summary document only".to_owned());
    }
    let mut text = String::new();
    let refused = |refusal: &Value, text: &mut String, what: &str| {
        text.push_str(&format!(
            "{what} at {} ({}): {}\n",
            refusal["stage"].as_str().unwrap_or("?"),
            refusal["reason"].as_str().unwrap_or("?"),
            refusal["detail"].as_str().unwrap_or("")
        ));
    };
    if summary["refusal"].is_object() {
        refused(&summary["refusal"], &mut text, "refused");
        return Ok(text);
    }
    if summary["compare_refusal"].is_object() {
        refused(&summary["compare_refusal"], &mut text, "compare refused");
    }
    if summary["specification_refused"].is_object() {
        refused(
            &summary["specification_refused"],
            &mut text,
            "specification refused",
        );
    }
    let explain = summary["explain"] == true;
    if !explain {
        text.push_str(
            "the document was made without --explain: the summary gives its verdicts only\n",
        );
    }
    let count = |value: &Value| {
        format!(
            "{} ({} required)",
            value["total"].as_u64().unwrap_or(0),
            value["required"].as_u64().unwrap_or(0)
        )
    };
    let verdicts = |group: &Value| {
        array(&group["verdicts"])
            .iter()
            .map(|entry| {
                let mut line = format!(
                    "{} {}",
                    count(entry),
                    entry["verdict"].as_str().unwrap_or("?")
                );
                let reasons = array(&entry["reasons"])
                    .iter()
                    .map(|reason| {
                        format!(
                            "{} {}",
                            count(reason),
                            reason["reason"].as_str().unwrap_or("?")
                        )
                    })
                    .collect::<Vec<_>>();
                if !reasons.is_empty() {
                    line.push_str(&format!(" [{}]", reasons.join(", ")));
                }
                line
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let groups = |entry: &Value, text: &mut String| {
        text.push_str(&format!(
            ": {} agree, {} different, {} non-comparable\n",
            count(&entry["agree"]),
            count(&entry["different"]),
            count(&entry["non_comparable"])
        ));
        for (group, name) in [
            ("agree", "agree"),
            ("different", "different"),
            ("non_comparable", "non-comparable"),
        ] {
            if !array(&entry[group]["verdicts"]).is_empty() {
                text.push_str(&format!("  {name}: {}\n", verdicts(&entry[group])));
            }
        }
        if let Some(registry) = entry[REGISTRY].as_object() {
            text.push_str(&format!(
                "  picks where the definition names no value (counted apart): {}\n",
                registry
                    .iter()
                    .map(|(verdict, count)| format!("{count} {verdict}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if explain {
            text.push_str(&format!(
                "  explanations: {}\n",
                OUTCOMES
                    .iter()
                    .map(|outcome| format!("{} {outcome}", entry[EXPLANATIONS][*outcome]))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    };
    for leg in array(&summary["legs"]) {
        text.push_str(&format!(
            "{} against the specification",
            leg["implementation"].as_str().unwrap_or("?")
        ));
        groups(leg, &mut text);
        let waived = &leg["different"]["waived"];
        let outside = &leg["outside_domain"];
        if waived["total"].as_u64().unwrap_or(0) > 0
            || outside["total"].as_u64().unwrap_or(0) > 0
            || leg["failures"].as_u64().unwrap_or(0) > 0
        {
            text.push_str(&format!(
                "  waived differences: {}; outside-domain (counted in none): {}; failed runs: {}\n",
                count(waived),
                count(outside),
                leg["failures"]
            ));
        }
    }
    for check in array(&summary["checks"]) {
        text.push_str(&format!(
            "check {} ({}: {})",
            check["check"].as_str().unwrap_or("?"),
            check["projection"].as_str().unwrap_or("?"),
            subjects(&check["subjects"])
        ));
        groups(check, &mut text);
        let apart = &check["different"]["specification_apart"];
        if apart["total"].as_u64().unwrap_or(0) > 0 {
            text.push_str(&format!("  specification apart: {}\n", count(apart)));
        }
    }
    if explain {
        let differences = &summary["differences"];
        let head = &summary[EXPLANATIONS];
        text.push_str(&format!(
            "explanations: {} mutations, {} ends records read{}\n",
            head["mutation_count"],
            head["records_read"],
            head["store"]
                .as_str()
                .map(|store| format!("; the store is unreadable: {store}"))
                .unwrap_or_default()
        ));
        let explained = array(&differences[EXPLAINED]);
        if !explained.is_empty() {
            text.push_str("explained differences:\n");
            for entry in explained {
                text.push_str(&format!(
                    "  {} {}: {}\n",
                    entry["program"].as_str().unwrap_or("?"),
                    difference(entry),
                    array(&entry["matching"])
                        .iter()
                        .filter_map(Value::as_str)
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
        }
        for (outcome, title) in [
            (UNEXPLAINED, "unexplained differences, by program:"),
            (OPEN, "open differences, by program:"),
        ] {
            let groups = array(&differences[outcome]);
            if groups.is_empty() {
                continue;
            }
            text.push_str(title);
            text.push('\n');
            for group in groups {
                text.push_str(&format!(
                    "  {}: {}\n",
                    group["program"].as_str().unwrap_or("?"),
                    array(&group["differences"])
                        .iter()
                        .map(|entry| {
                            let unread = array(&entry["unread"]).len();
                            if outcome == OPEN {
                                format!("{} ({unread} not read)", difference(entry))
                            } else {
                                difference(entry)
                            }
                        })
                        .collect::<Vec<_>>()
                        .join("; ")
                ));
                for reason in array(&group["unread_reasons"]) {
                    text.push_str(&format!(
                        "    not read {}: {}\n",
                        reason["count"],
                        reason["reason"].as_str().unwrap_or("?")
                    ));
                }
            }
        }
        text.push_str(&format!(
            "{} {NOT_RECORDED}, {} {NO_ANSWER}, {} {WITHOUT_EXPLAIN}\n",
            differences[NOT_RECORDED], differences[NO_ANSWER], differences[WITHOUT_EXPLAIN]
        ));
    }
    Ok(text)
}

/// A list of subjects as a line names them.
fn subjects(subjects: &Value) -> String {
    format!(
        "{{{}}}",
        array(subjects)
            .iter()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// A difference as a line names it: a leg's `IMPLEMENTATION VIEW`, a check's `check NAME
/// {SUBJECTS}`, with `(required)` or `(reported)`.
fn difference(entry: &Value) -> String {
    let required = if entry["required"] == true {
        "required"
    } else {
        "reported"
    };
    match entry["check"].as_str() {
        Some(check) => format!(
            "check {check} {} ({required})",
            subjects(&entry["subjects"])
        ),
        None => format!(
            "{} {} ({required})",
            entry["implementation"].as_str().unwrap_or("?"),
            entry["view"].as_str().unwrap_or("?")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn view(name: &str, verdict: &str, required: bool) -> Value {
        json!({"view": name, "verdict": verdict, "required": required})
    }

    fn explained(matching: &[&str]) -> Value {
        json!({"outcome": EXPLAINED, "matching": matching, "unread": [], "readings": []})
    }

    fn unread(ids: &[(&str, &str)]) -> Value {
        json!({"outcome": OPEN, "matching": [], "readings": [],
            "unread": ids.iter().map(|(id, reason)| json!({"mutation": id, "reason": reason}))
                .collect::<Vec<_>>()})
    }

    /// Two legs, `a` and `b`, on four programs, and one check of the specification and both
    /// legs: every verdict of a view and of a check row, and every outcome of an explanation.
    fn document(explain: bool) -> Value {
        let different = |outcome: Value| {
            let mut entry = view("out", "different", true);
            if explain {
                entry["explain"] = outcome;
            }
            entry
        };
        let rows = json!([
            {"implementation": "a", "program": "p1", "views": [
                different(explained(&["m2", "m1"])),
                view("trace", "different", false),
                {"view": "acc", "verdict": "not-compared", "reason": "no-finished-end",
                 "required": true},
                view("size", "improved", false),
            ]},
            {"implementation": "b", "program": "p1", "views": [
                different(json!({"outcome": UNEXPLAINED, "matching": [], "unread": []})),
                {"view": "snap", "verdict": "different", "required": false},
                view("cost", "regressed", false),
            ]},
            {"implementation": "a", "program": "p2", "views": [
                different(unread(&[("m2", "no ends record"), ("m1", "no ends record")])),
                {"view": "trace", "verdict": "agree-up-to", "required": false,
                 "horizon": {"out": {"limited_by": "definition"}}},
                view("acc", "could-not-apply", true),
                view("size", "stayed", false),
            ]},
            {"implementation": "b", "program": "p2", "failure": {"kind": "crash"}, "views": [
                different(json!({"outcome": NO_ANSWER})),
            ]},
            {"implementation": "a", "program": "p3", "views": [
                view("out", "equal", true),
                view("trace", "agree-incomplete", false),
                {"view": "acc", "verdict": "not-compared", "reason": OUTSIDE_DOMAIN_REASON,
                 "required": true},
                view("size", "measured", false),
            ]},
            {"implementation": "b", "program": "p3", "views": [
                {"view": "out", "verdict": "different", "required": true,
                 "waiver": {"outcome": "waived"}},
                view("snap", "pending", false),
                view("cost", "incomplete", false),
            ]},
            {"implementation": "b", "program": "p4", "failure": {"kind": "timeout"},
             "views": []},
        ]);
        let mut rows = rows;
        // The view of `a` on p1 named `trace` is a trace view: not-recorded.
        if explain {
            rows[0]["views"][1]["explain"] = json!({"outcome": NOT_RECORDED});
            rows[5]["views"][0]["explain"] = unexplained();
        }
        let check = |program: &str, verdict: &str| {
            json!({"check": "same", "program": program, "projection": "answer",
                "required": true, "verdict": verdict, "specification_apart": false,
                "classes": [], "beside": []})
        };
        let mut checks = vec![
            check("p1", "does-not-hold"),
            check("p2", "holds"),
            check("p3", "inconclusive"),
            check("p4", "waived"),
        ];
        checks[0]["specification_apart"] = json!(true);
        checks[2]["reason"] = json!("too-few-answers");
        if explain {
            checks[0]["explain"] = json!([
                {"outcome": OPEN, "matching": [], "readings": [], "subjects": ["a", "b"],
                 "unread": [{"mutation": "m1", "reason": "no tier-1 identity"}]}
            ]);
            checks[3]["explain"] = json!([
                {"outcome": EXPLAINED, "matching": ["m1"], "unread": [], "subjects": ["b"]}
            ]);
        }
        let mut document = json!({
            "schema": COMPARE_SCHEMA,
            "implementations": [
                {"name": "a", "views": [{"name": "out"}, {"name": "trace"}, {"name": "acc"},
                    {"name": "size"}]},
                {"name": "b", "views": [{"name": "out"}, {"name": "snap"}, {"name": "cost"}]},
            ],
            "programs": [{"id": "p1"}, {"id": "p2"}, {"id": "p3"}, {"id": "p4"}],
            "check_declarations": [{"name": "same", "projection": "answer",
                "subjects": ["specification", "a", "b"], "relation": "equal", "required": true}],
            "checks": checks,
            "rows": rows,
            "summary": {
                "verdicts": {"equal": 1, "agree-up-to": 1, "agree-incomplete": 1,
                    "incomplete": 1, "different": 7, "regressed": 1, "could-not-apply": 1,
                    "pending": 1, "not-compared": 1, "improved": 1, "stayed": 1,
                    "measured": 1},
                "required": {"equal": 1, "agree-up-to": 0, "agree-incomplete": 0,
                    "incomplete": 0, "different": 5, "regressed": 0, "could-not-apply": 1,
                    "pending": 0, "not-compared": 1, "improved": 0, "stayed": 0,
                    "measured": 0},
                "failures": 2,
                "checks": {"holds": 1, "does-not-hold": 1, "inconclusive": 1, "waived": 1,
                    "specification_apart": 1},
            },
        });
        if explain {
            document[EXPLANATIONS] = json!({
                "mutations": ["MUTATIONS.toml"], "mutation_count": 2, "store": null,
                "records_read": 3,
                "summary": {EXPLAINED: 2, UNEXPLAINED: 2, OPEN: 2, NOT_RECORDED: 1,
                    NO_ANSWER: 1},
            });
        }
        document
    }

    fn unexplained() -> Value {
        json!({"outcome": UNEXPLAINED, "matching": [], "unread": []})
    }

    fn group<'s>(entry: &'s Value, group: &str, verdict: &str) -> &'s Value {
        array(&entry[group]["verdicts"])
            .iter()
            .find(|entry| entry["verdict"] == verdict)
            .unwrap_or_else(|| panic!("{group} {verdict}: {entry:#}"))
    }

    #[test]
    fn a_summary_counts_each_comparisons_verdicts_and_reconciles_with_the_document() {
        let document = document(true);
        let summary = summary(&document).unwrap();
        assert_eq!(summary["schema"], SUMMARY_SCHEMA);
        assert_eq!(summary["format"], SUMMARY_FORMAT);
        assert_eq!(summary["explain"], true);
        assert_eq!(discrepancies(&summary, &document), Vec::<String>::new());
        let [a, b] = [&summary["legs"][0], &summary["legs"][1]];
        assert_eq!(a["implementation"], "a");
        assert_eq!(b["implementation"], "b");
        // a: equal and agree-up-to agree; two differences; could-not-apply, agree-incomplete
        // and not-compared are not comparable; the outside-domain view is counted apart.
        assert_eq!(a["agree"]["total"], 2, "{a:#}");
        assert_eq!(a["agree"]["required"], 1, "{a:#}");
        assert_eq!(group(a, "agree", "agree-up-to")["total"], 1);
        assert_eq!(a["different"]["total"], 3, "{a:#}");
        assert_eq!(a["different"]["required"], 2, "{a:#}");
        assert_eq!(a["non_comparable"]["total"], 6, "{a:#}");
        assert_eq!(a["non_comparable"]["required"], 2, "{a:#}");
        let not_compared = group(a, "non_comparable", "not-compared");
        assert_eq!(
            not_compared["reasons"],
            json!([{"reason": "no-finished-end", "total": 1, "required": 1}])
        );
        assert_eq!(group(a, "non_comparable", "could-not-apply")["required"], 1);
        assert_eq!(group(a, "non_comparable", "agree-incomplete")["total"], 1);
        assert_eq!(a["outside_domain"], json!({"total": 1, "required": 1}));
        assert_eq!(a["failures"], 0);
        // The verdicts within a group are in the document's summary order.
        let names = |entry: &Value, member: &str| {
            array(&entry[member]["verdicts"])
                .iter()
                .map(|entry| entry["verdict"].as_str().unwrap().to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(a, "agree"), ["equal", "agree-up-to"]);
        assert_eq!(
            names(a, "non_comparable"),
            [
                "agree-incomplete",
                "improved",
                "stayed",
                "measured",
                "could-not-apply",
                "not-compared"
            ]
        );
        assert_eq!(
            names(b, "non_comparable"),
            ["incomplete", "regressed", "pending"]
        );
        assert_eq!(b["different"]["total"], 4, "{b:#}");
        assert_eq!(b["different"]["waived"], json!({"total": 1, "required": 1}));
        assert_eq!(b["failures"], 2);
        assert_eq!(
            a[EXPLANATIONS],
            json!({EXPLAINED: 1, UNEXPLAINED: 0, OPEN: 1, NOT_RECORDED: 1, NO_ANSWER: 0,
                WITHOUT_EXPLAIN: 0})
        );
        assert_eq!(
            b[EXPLANATIONS],
            json!({EXPLAINED: 0, UNEXPLAINED: 2, OPEN: 0, NOT_RECORDED: 0, NO_ANSWER: 1,
                WITHOUT_EXPLAIN: 1}),
            "the snapshot's difference has no explanation"
        );
        let check = &summary["checks"][0];
        assert_eq!(check["check"], "same");
        assert_eq!(check["agree"]["total"], 1);
        assert_eq!(check["different"]["total"], 2);
        assert_eq!(names(check, "different"), ["does-not-hold", "waived"]);
        assert_eq!(
            check["different"]["specification_apart"],
            json!({"total": 1, "required": 1})
        );
        assert_eq!(
            group(check, "non_comparable", "inconclusive")["reasons"],
            json!([{"reason": "too-few-answers", "total": 1, "required": 1}])
        );
        assert_eq!(check[EXPLANATIONS][EXPLAINED], 1);
        assert_eq!(check[EXPLANATIONS][OPEN], 1);
    }

    #[test]
    fn a_summary_lists_the_explained_and_groups_the_rest_by_program() {
        let summary = summary(&document(true)).unwrap();
        let differences = &summary["differences"];
        assert_eq!(
            differences[EXPLAINED],
            json!([
                {"implementation": "a", "program": "p1", "view": "out", "required": true,
                 "matching": ["m1", "m2"]},
                {"check": "same", "program": "p4", "projection": "answer", "subjects": ["b"],
                 "required": true, "matching": ["m1"]},
            ]),
            "leg by leg, then check by check; the ids in id order"
        );
        assert_eq!(
            differences[UNEXPLAINED],
            json!([
                {"program": "p1", "differences": [
                    {"implementation": "b", "view": "out", "required": true}]},
                {"program": "p3", "differences": [
                    {"implementation": "b", "view": "out", "required": true}]},
            ])
        );
        assert_eq!(
            differences[OPEN],
            json!([
                {"program": "p1", "differences": [
                    {"check": "same", "projection": "answer", "subjects": ["a", "b"],
                     "required": true,
                     "unread": [{"mutation": "m1", "reason": "no tier-1 identity"}]}],
                 "unread_reasons": [{"reason": "no tier-1 identity", "count": 1}]},
                {"program": "p2", "differences": [
                    {"implementation": "a", "view": "out", "required": true,
                     "unread": [{"mutation": "m1", "reason": "no ends record"},
                                {"mutation": "m2", "reason": "no ends record"}]}],
                 "unread_reasons": [{"reason": "no ends record", "count": 2}]},
            ])
        );
        assert_eq!(differences[NOT_RECORDED], 1);
        assert_eq!(differences[NO_ANSWER], 1);
        assert_eq!(differences[WITHOUT_EXPLAIN], 1);
        let text = text(&summary).unwrap();
        for line in [
            "a against the specification: 2 (1 required) agree, 3 (2 required) different, 6 (2 \
             required) non-comparable\n",
            "  non-comparable: 1 (0 required) agree-incomplete, 1 (0 required) improved, 1 (0 \
             required) stayed, 1 (0 required) measured, 1 (1 required) could-not-apply, 1 (1 \
             required) not-compared [1 (1 required) no-finished-end]\n",
            "  explanations: 1 explained, 0 unexplained, 1 open, 1 not-recorded, 0 no-answer, 0 \
             without-explain\n",
            "check same (answer: {specification, a, b}): 1 (1 required) agree",
            "  specification apart: 1 (1 required)\n",
            "explained differences:\n  p1 a out (required): m1, m2\n  p4 check same {b} \
             (required): m1\n",
            "unexplained differences, by program:\n  p1: b out (required)\n  p3: b out \
             (required)\n",
            "  p2: a out (required) (2 not read)\n    not read 2: no ends record\n",
            "1 not-recorded, 1 no-answer, 1 without-explain\n",
        ] {
            assert!(text.contains(line), "{line:?} in\n{text}");
        }
        assert!(!text.contains("without --explain"), "{text}");
        assert_eq!(
            crate::cli::text(&summary).as_deref(),
            Ok(text.as_str()),
            "--output text renders a summary document"
        );
    }

    /// Rows carrying `registry` (an answer's picks where the definition names no value) are
    /// counted apart, by verdict, for each leg and check where some does: every other count, the
    /// explanations' included, is the one the same document without them gives, and the counts
    /// still reconcile. A leg or check none of whose rows carries one has no `registry`.
    #[test]
    fn a_summary_counts_the_rows_that_carry_picks_apart() {
        let plain = document(true);
        let mut picked = plain.clone();
        let registry = json!([{"row": "find-negative-index", "pick": "from-start"}]);
        // `b` on p3, `cost`: a gap the definition leaves; `b` on p1, `out`: a difference.
        picked["rows"][5]["views"][2]["registry"] = registry.clone();
        picked["rows"][1]["views"][0]["registry"] = registry.clone();
        picked["checks"][0]["registry"] = json!({"b": registry});
        let summary = summary(&picked).unwrap();
        assert_eq!(discrepancies(&summary, &picked), Vec::<String>::new());
        assert_eq!(
            summary["legs"][1][REGISTRY],
            json!({"different": 1, "incomplete": 1})
        );
        assert!(summary["legs"][0].get(REGISTRY).is_none(), "{summary:#}");
        assert_eq!(summary["checks"][0][REGISTRY], json!({"does-not-hold": 1}));
        let mut without = summary.clone();
        without["legs"][1].as_object_mut().unwrap().remove(REGISTRY);
        without["checks"][0]
            .as_object_mut()
            .unwrap()
            .remove(REGISTRY);
        assert_eq!(without, super::summary(&plain).unwrap());
        let text = text(&summary).unwrap();
        assert!(
            text.contains(
                "  picks where the definition names no value (counted apart): 1 different, 1 \
                 incomplete\n"
            ),
            "{text}"
        );
    }

    #[test]
    fn a_document_made_without_explain_gives_its_verdicts_only() {
        let document = document(false);
        let summary = summary(&document).unwrap();
        assert_eq!(summary["explain"], false);
        assert!(summary.get("differences").is_none(), "{summary:#}");
        assert!(
            summary["legs"][0].get(EXPLANATIONS).is_none(),
            "{summary:#}"
        );
        assert!(
            summary["checks"][0].get(EXPLANATIONS).is_none(),
            "{summary:#}"
        );
        assert_eq!(discrepancies(&summary, &document), Vec::<String>::new());
        assert_eq!(summary["legs"][1]["different"]["total"], 4);
        let text = text(&summary).unwrap();
        assert_eq!(
            text.matches("without --explain").count(),
            1,
            "said once: {text}"
        );
        assert!(!text.contains("explanations:"), "{text}");
    }

    #[test]
    fn a_summary_that_does_not_reconcile_says_where() {
        let mut document = document(true);
        document["summary"]["verdicts"]["different"] = json!(8);
        document[EXPLANATIONS]["summary"][OPEN] = json!(3);
        let summary = summary(&document).unwrap();
        let found = discrepancies(&summary, &document);
        assert_eq!(found.len(), 3, "{found:#?}");
        assert!(
            found[0].starts_with("summary.verdicts.different"),
            "{found:#?}"
        );
    }

    #[test]
    fn only_a_compare_document_is_summarized() {
        assert!(summary(&json!({"schema": "kink-flow-coverage"})).is_err());
        let dir = std::env::temp_dir().join(format!("kink-flow-summary-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("not-compare.json");
        std::fs::write(&path, "{\"schema\": \"kink-flow-run\"}").unwrap();
        let (refused, status) = command(&path);
        assert_eq!(status, EXIT_UNASKED);
        assert_eq!(refused["refusal"]["reason"], "not-compare", "{refused:#}");
        assert!(
            text(&refused)
                .unwrap()
                .starts_with("refused at summary (not-compare)")
        );
        let path = dir.join("compare.json");
        std::fs::write(&path, document(true).to_string()).unwrap();
        let (summarized, status) = command(&path);
        assert_eq!(status, EXIT_YES);
        assert_eq!(summarized, summary(&document(true)).unwrap());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn programs_from_file_reads_summary_json_and_plain_text_lists() {
        let dir = std::env::temp_dir().join(format!(
            "kink-flow-programs-from-file-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let text_path = dir.join("ids.txt");
        std::fs::write(
            &text_path,
            "\u{feff}# header comment\n\n  p_b  \n# mid comment\np_a\np_b\n",
        )
        .unwrap();
        assert_eq!(
            programs_from_file(&text_path).unwrap(),
            vec!["p_b".to_owned(), "p_a".to_owned()]
        );

        let empty_path = dir.join("empty.txt");
        std::fs::write(&empty_path, "# only comments\n   \n").unwrap();
        assert!(programs_from_file(&empty_path).unwrap().is_empty());

        let summary_path = dir.join("summary.json");
        let summary_doc = summary(&document(true)).unwrap();
        std::fs::write(&summary_path, format!("\u{feff}{summary_doc}")).unwrap();
        assert_eq!(
            programs_from_file(&summary_path).unwrap(),
            selected_programs(&summary_path).unwrap()
        );

        let bad_json = dir.join("bad.json");
        std::fs::write(&bad_json, "{ not valid json").unwrap();
        assert!(programs_from_file(&bad_json).unwrap_err().contains("not JSON"));

        std::fs::remove_dir_all(&dir).unwrap();
    }
}
