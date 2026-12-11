//! The verdict rows, the kept answers, the counts and the document's text.

use super::*;

/// The verdict rows a compare document's `[compare]` section holds, as it writes them: one per
/// (implementation, program, view) that has a verdict, implementation by implementation in the
/// manifest's order, each implementation's programs in the corpus's order and each program's
/// views in the declaration's: `{id, implementation, program, view, required, verdict, reason,
/// difference, request_sha256, identity_sha256}`. `reason` is a `not-compared` verdict's reason
/// (never a `could-not-apply` verdict's, the implementation's words, nor a rejection's
/// `message`); `difference` is a `different` verdict's first difference as canonical JSON, a
/// text that is a function of the difference without its `readings` ([`without_readings`]), but
/// for a snapshot view's, which holds the snapshot's content and the observed value and is never
/// recorded (null); `identity_sha256` is null for an implementation that declares no `identity`. An `agree-up-to` verdict's row also has `horizon`, its horizon as
/// canonical JSON, and an entry whose rejections were compared and agree has `refused`, the
/// answer's refusal as canonical JSON; no other row has either key. Every row has `outcome`,
/// the implementation's own end on the program ([`outcome`]), and a row whose run failed has
/// `failure`, the failure's kind. A row whose answer states hypotheses has `assumes`, their
/// names sorted ([`read_assumes`]); a row whose answer states none, or that has no answer, has
/// no `assumes`, so absent and empty are one record. A row whose `could-not-apply` answer states
/// a class has `class`, the word ([`read_class`]); no other row has it. A metric view's row
/// holds its verdict alone (never its value, baseline or change), and a host-dependent metric's
/// view has no row. A row of a run that gave no answer has no verdict, so it has none here, but
/// for the acceptance views of a crash.
#[must_use]
pub fn verdict_rows(document: &Value) -> Vec<Value> {
    let rows = document["rows"].as_array().map_or(&[][..], Vec::as_slice);
    let metrics = metric_views(document);
    let mut verdicts = Vec::new();
    for implementation in document["implementations"].as_array().into_iter().flatten() {
        let name = implementation["name"].as_str().unwrap_or_default();
        let identity = &implementation["identity"]["sha256"];
        for row in rows.iter().filter(|row| row["implementation"] == name) {
            let program = row["program"].as_str().unwrap_or_default();
            for view in row["views"].as_array().into_iter().flatten() {
                // A host-dependent metric is the host's: reported, never recorded.
                if metrics.iter().any(|metric| {
                    metric.host_dependent
                        && metric.implementation == name
                        && view["view"] == metric.view.as_str()
                }) {
                    continue;
                }
                let verdict = view["verdict"].as_str().unwrap_or_default();
                // A `could-not-apply` reason is the implementation's own words, which may change
                // with no change of verdict, so it is reported and never recorded.
                let reason = match verdict {
                    "not-compared" => view["reason"].clone(),
                    _ => Value::Null,
                };
                // A snapshot's difference holds the accepted and the observed values, which are
                // inputs and answers, never in the record: its verdict alone is.
                let difference = if view["difference"].is_null()
                    || view["difference"]["format"] == SNAPSHOT_DIFFERENCE_FORMAT
                {
                    Value::Null
                } else {
                    json!(canonical_json(&without_readings(&view["difference"])))
                };
                let name_of_view = view["view"].as_str().unwrap_or_default();
                let mut verdict = json!({
                    "id": compare_row_id(name, program, name_of_view),
                    "implementation": name,
                    "program": program,
                    "view": name_of_view,
                    "required": view["required"] == true,
                    "verdict": verdict,
                    "reason": reason,
                    "difference": difference,
                    "request_sha256": row["request_sha256"],
                    "identity_sha256": identity,
                });
                if !view["horizon"].is_null() {
                    verdict["horizon"] = json!(canonical_json(&view["horizon"]));
                }
                if let Some(refused) = view.get("refused").filter(|refused| !refused.is_null()) {
                    verdict["refused"] = json!(canonical_json(refused));
                }
                let (outcome, failure) = outcome(row);
                verdict["outcome"] = json!(outcome);
                if let Some(failure) = failure {
                    verdict["failure"] = json!(failure);
                }
                // What kind of could-not-apply the answer is, beside its outcome: evidence, in no
                // verdict. A stable word, unlike the answer's `reason`, so the record keeps it.
                if let Some(class) = row[CLASS].as_str() {
                    verdict[CLASS] = json!(class);
                }
                // What the answer rests on, beside its outcome: evidence, in no verdict.
                if let Some(assumes) = stated_assumes(&row[ASSUMES]) {
                    verdict[ASSUMES] = assumes;
                }
                verdicts.push(verdict);
            }
        }
    }
    verdicts
}

/// The outcome of a row's run that the pair's rows were judged on, which the record writes as
/// each verdict row's `outcome`: the end the implementation's answer states (`stopped`, `final`,
/// `horizon`, `could-not-apply`, `rejected`: the protocol's word, [`Stated::word`]); [`FAILED`],
/// with the failure's kind (`spawn`, `exit`, `malformed`, `unavailable`, `exhausted`,
/// `timeout`), where its run gave no answer; [`NOT_ASKED`] where nothing asked it (the
/// definition has no end to compare with and no check asks, the program is rejected before it
/// runs and the implementation is given `start`, or the clock stopped a definition run the
/// request needs).
/// A verdict cannot stand in for it: `not-compared` and `incomplete` say nothing of whether the
/// implementation answered.
fn outcome(row: &Value) -> (&str, Option<&str>) {
    if let Some(end) = row["answer"]["end"].as_str() {
        (end, None)
    } else if row["failure"].is_object() {
        (
            FAILED,
            Some(row["failure"]["kind"].as_str().unwrap_or_default()),
        )
    } else {
        (NOT_ASKED, None)
    }
}

/// `value` as a row records hypotheses ([`ASSUMES`]): a nonempty array, as written; `None` for an
/// empty or absent one, which states none, so that a row without the member and a row with `[]`
/// are one record.
fn stated_assumes(value: &Value) -> Option<Value> {
    value
        .as_array()
        .filter(|names| !names.is_empty())
        .map(|names| Value::Array(names.clone()))
}

/// The `outcome` of a verdict row whose implementation's run gave no answer ([`outcome`]).
pub const FAILED: &str = "failed";

/// The `outcome` of a verdict row whose implementation nothing asked ([`outcome`]).
pub const NOT_ASKED: &str = "not-asked";

/// Whether the outcome of the implementation's run on a row is decided on this host: it gave an
/// answer, or crashed and its acceptance views judged the crash (the failure states `decided`,
/// README D1), so the crash is the run's end. Another failure (a crash no view judged, the
/// clock's cancellation, a host that does not have the implementation set up, a spent budget, a
/// malformed answer), and a run the clock left unasked, say nothing of what the implementation
/// answers ([`keep`]).
fn outcome_decided(row: &Value) -> bool {
    row["answer"].is_object() || row["failure"].get("decided").is_some()
}

/// A live row of a pair whose recorded rows [`keep`] keeps, written because its verdict is
/// decided (a crash's acceptance view, a view outside its domain, a view whose definition has no
/// end beside a check's failed run): its outcome rests on the implementation's run, so where that
/// run did not decide it (`decided`, [`outcome_decided`]) the row keeps the outcome of `recorded`,
/// the recorded row of its view, as written there (none in a lock written before outcomes), and
/// its `class` and `assumes` (none where it records none): what kind of could-not-apply an answer
/// is, and what it rests on, are the answer's, and the run gave none.
fn outcome_kept(live: &Value, recorded: Option<&Value>, decided: bool) -> Value {
    let mut live = live.clone();
    if let (false, Some(recorded), Value::Object(row)) = (decided, recorded, &mut live) {
        for key in ["outcome", "failure", CLASS, ASSUMES] {
            match recorded.get(key).filter(|value| !value.is_null()) {
                Some(value) => row.insert(key.into(), value.clone()),
                None => row.remove(key),
            };
        }
    }
    live
}

/// `difference`, a difference document, without the `readings` [`with_readings`] gives it: what a
/// lock records of a difference. The readings decide no verdict; they say what each side's answer
/// rests on. A record holds what the comparison decided, so an answer whose readings alone change
/// (an implementation that comes to list a reading it took all along) leaves its row, and the
/// section's bytes, as they were, and `--locked` passes. Readings in the record would make every
/// such change a stale lock with no verdict moved.
fn without_readings(difference: &Value) -> Value {
    let mut difference = difference.clone();
    if let Value::Object(object) = &mut difference {
        object.remove("readings");
    }
    difference
}

/// `document` with its `verdicts` ([`verdict_rows`]) as the `[compare]` section of `lock` is
/// compared with and written as, and what of it no run decided (the clock's rule, README "What
/// decides a verdict", applied to `compare`).
///
/// A row of (implementation, program) is decided on this host only when the runs it rests on
/// gave an answer: the implementation's run (a failure of it, the clock's cancellation included,
/// gives none) and the definition's baseline run and, for `given = "start"`, depth-0 run, which
/// the clock can stop. Where one gave none, the verdict of each view is what that run would have
/// given, which this host does not know, so the recorded rows of the pair are kept as they are
/// and the run's own rows are not written: `kept` names each recorded row a stopped definition
/// run gave another verdict on this host, `stopped` each run the clock stopped
/// (`{program, run: "baseline"}` once per program, `{implementation, program, run: "start" |
/// "implementation"}`), and `failed` each failed run of an implementation (`{implementation,
/// program, failure}`). A pair the lock records nothing for has its live rows, those of a run
/// that failed none. A view outside its projection's domain rests on no run, so its live row is
/// written in a pair that is kept too, as are a crash's acceptance views and the views of a
/// program the definition gives no end beside a failed run; such a row keeps its recorded
/// `outcome`, `class` and `assumes` where the run did not decide it ([`outcome_kept`]). Under
/// `--locked` a section that differs in nothing else is `undecided`.
#[must_use]
pub fn keep(lock: &Lock, document: &Value) -> Kept {
    let live = verdict_rows(document);
    // The recorded rows by (implementation, program), each with its id, in the file's order.
    let mut recorded: BTreeMap<(String, String), Vec<Value>> = BTreeMap::new();
    if let Some(table) = lock.recorded_table() {
        for row in table
            .get(LockKind::Compare.row())
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let Ok(mut value) = serde_json::to_value(row) else {
                continue;
            };
            let field = |key: &str| value[key].as_str().unwrap_or_default().to_owned();
            let (implementation, program) = (field("implementation"), field("program"));
            value["id"] = json!(compare_row_id(&implementation, &program, &field("view")));
            recorded
                .entry((implementation, program))
                .or_default()
                .push(value);
        }
    }
    let mut stopped = Vec::new();
    let mut failed = Vec::new();
    let mut undecided = BTreeSet::new();
    // A host-dependent metric's view and a `relation = "peers"` view have no verdict row in the
    // section ([`verdict_rows`]).
    let metrics = metric_views(document);
    let host = |implementation: &str, view: &str| {
        metrics.iter().any(|metric| {
            metric.host_dependent && metric.implementation == implementation && metric.view == view
        })
    };
    let peer_projections: BTreeSet<&str> = document["projections"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|projection| projection["relation"] == "peers")
        .filter_map(|projection| projection["name"].as_str())
        .collect();
    let has_peer_view = |implementation: &str| {
        document["implementations"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|declared| declared["name"] == implementation)
            .and_then(|declared| declared["views"].as_array())
            .is_some_and(|views| {
                views.iter().any(|view| {
                    view["projection"]
                        .as_str()
                        .is_some_and(|name| peer_projections.contains(name))
                })
            })
    };
    // The views of each implementation that the section holds rows of, in the declaration's
    // order.
    let declared = |implementation: &str| {
        document["implementations"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|declared| declared["name"] == implementation)
            .and_then(|declared| declared["views"].as_array())
            .map(|views| {
                views
                    .iter()
                    .filter(|view| {
                        !view["projection"]
                            .as_str()
                            .is_some_and(|name| peer_projections.contains(name))
                    })
                    .filter_map(|view| view["name"].as_str())
                    .filter(|view| !host(implementation, view))
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default()
    };
    for row in document["rows"].as_array().into_iter().flatten() {
        let (implementation, program) = (&row["implementation"], &row["program"]);
        let pair = (
            implementation.as_str().unwrap_or_default().to_owned(),
            program.as_str().unwrap_or_default().to_owned(),
        );
        match row["clock_stopped"].as_str() {
            Some("baseline") => {
                let entry = json!({"program": program, "run": "baseline"});
                if !stopped.contains(&entry) {
                    stopped.push(entry);
                }
            }
            Some(run) => stopped.push(json!({
                "implementation": implementation,
                "program": program,
                "run": run,
            })),
            // A crash its acceptance views judged decides them (README D1); the (implementation,
            // program) is undecided only where some other view has no verdict. Only such a row
            // states `decided`: a run asked only for a check on a program the definition gives no
            // end keeps the definition's rows beside its failure, and its failure gave the check
            // no answer.
            None if row["failure"].is_object()
                && row["failure"].get("decided").is_some()
                && !has_peer_view(&pair.0)
                && row["views"].as_array().is_some_and(|views| {
                    !views.is_empty() && views.len() >= declared(&pair.0).len()
                }) =>
            {
                continue;
            }
            None if row["failure"].is_object() => failed.push(json!({
                "implementation": implementation,
                "program": program,
                "failure": row["failure"]["kind"],
            })),
            None => continue,
        }
        undecided.insert(pair);
    }
    // What a lock compares of a row: a horizon only where the row has one, so a row without
    // one is compared, and reported, as it was before a verdict had a horizon.
    let compared = |row: &Value| {
        let mut compared = json!({"verdict": row["verdict"], "reason": row["reason"],
               "difference": row["difference"]});
        if let Some(horizon) = row.get("horizon").filter(|horizon| !horizon.is_null()) {
            compared["horizon"] = horizon.clone();
        }
        if let Some(refused) = row.get("refused").filter(|refused| !refused.is_null()) {
            compared["refused"] = refused.clone();
        }
        for key in ["outcome", "failure", CLASS] {
            if let Some(value) = row.get(key).filter(|value| !value.is_null()) {
                compared[key] = value.clone();
            }
        }
        // Absent and empty both state no hypothesis, so neither is compared.
        if let Some(assumes) = stated_assumes(&row[ASSUMES]) {
            compared[ASSUMES] = assumes;
        }
        compared
    };
    let mut verdicts = Vec::new();
    let mut kept = Vec::new();
    let pairs = document["implementations"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|implementation| implementation["name"].as_str())
        .flat_map(|implementation| {
            document["programs"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|program| program["id"].as_str())
                .map(move |program| (implementation.to_owned(), program.to_owned()))
        });
    for pair in pairs {
        let own = live.iter().filter(|row| {
            row["implementation"] == pair.0.as_str() && row["program"] == pair.1.as_str()
        });
        match recorded.get(&pair).filter(|_| undecided.contains(&pair)) {
            Some(rows) => {
                // A crash's acceptance rows are decided (README D1): they are the live ones,
                // every other view keeps its recorded row, in the declaration's order.
                let failed = document["rows"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .any(|row| {
                        row["implementation"] == pair.0.as_str()
                            && row["program"] == pair.1.as_str()
                            && row["failure"].is_object()
                            && row["clock_stopped"].is_null()
                    });
                // Whether the implementation's run decided its outcome here: where it did not, a
                // live row keeps the recorded outcome, and a kept row is not named for its own.
                let decided = document["rows"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .find(|row| {
                        row["implementation"] == pair.0.as_str()
                            && row["program"] == pair.1.as_str()
                    })
                    .is_some_and(outcome_decided);
                let keep_row = |row: &Value, kept: &mut Vec<Value>| {
                    let now = own
                        .clone()
                        .find(|live| live["id"] == row["id"])
                        .map(|now| outcome_kept(now, Some(row), decided));
                    if let Some(now) = now.filter(|now| compared(now) != compared(row)) {
                        let mut entry =
                            LockKind::Compare.keyed(row["id"].as_str().unwrap_or_default());
                        entry.insert("recorded".into(), compared(row));
                        entry.insert("now".into(), compared(&now));
                        kept.push(Value::Object(entry));
                    }
                    row.clone()
                };
                // A view outside its projection's domain rests on no run: its live row is
                // decided whatever run gave no answer.
                let outside = own
                    .clone()
                    .any(|live| live["reason"] == OUTSIDE_DOMAIN_REASON);
                if (failed && own.clone().next().is_some()) || outside {
                    for view in declared(&pair.0) {
                        let id = json!(compare_row_id(&pair.0, &pair.1, &view));
                        let live = own
                            .clone()
                            .find(|live| live["id"] == id)
                            .filter(|live| failed || live["reason"] == OUTSIDE_DOMAIN_REASON);
                        if let Some(live) = live {
                            verdicts.push(outcome_kept(
                                live,
                                rows.iter().find(|row| row["id"] == id),
                                decided,
                            ));
                        } else if let Some(row) = rows.iter().find(|row| row["id"] == id) {
                            verdicts.push(keep_row(row, &mut kept));
                        }
                    }
                } else {
                    for row in rows {
                        verdicts.push(keep_row(row, &mut kept));
                    }
                }
            }
            None => verdicts.extend(own.cloned()),
        }
    }
    let mut document = document.clone();
    document["verdicts"] = json!(verdicts);
    if document[claims::CHECKS].is_array() {
        document["check_verdicts"] = json!(claims::kept_checks(
            lock.recorded_table().as_ref(),
            &document,
            &undecided
        ));
    }
    Kept {
        document,
        stopped,
        kept,
        failed,
    }
}

/// The lines `kink-flow` prints on stderr for a compare document's lock some row of which rests
/// on a run that gave no answer ([`keep`]): one per run the clock stopped and per failed run of
/// an implementation, then one per kept row (`lock.clock_stopped`, `lock.failed`, `lock.kept`).
#[must_use]
pub fn clock_lines(document: &Value) -> Vec<String> {
    let lock = &document["lock"];
    let path = lock["path"].as_str().unwrap_or(crate::lock::LOCK_FILE);
    let text = |value: &Value| value.as_str().unwrap_or("?").to_owned();
    let mut lines = Vec::new();
    for stop in lock["clock_stopped"].as_array().into_iter().flatten() {
        let program = text(&stop["program"]);
        let implementation = text(&stop["implementation"]);
        lines.push(match stop["run"].as_str() {
            Some("baseline") => format!(
                "{path}: the clock (budget.time_ms) stopped the baseline run of {program}: its \
                 compare rows are not decided on this host"
            ),
            Some("start") => format!(
                "{path}: {implementation} {program}: the clock (budget.time_ms) stopped the \
                 definition's depth-0 run, which gives the start: its rows are not decided on \
                 this host"
            ),
            Some("domain") => format!(
                "{path}: {implementation} {program}: the clock (budget.time_ms) stopped the run \
                 that decides whether a view's projection holds the program: its rows are not \
                 decided on this host"
            ),
            _ => format!(
                "{path}: {implementation} {program}: the clock (time_ms) cancelled the \
                 implementation's run: its rows are not decided on this host"
            ),
        });
    }
    for failure in lock["failed"].as_array().into_iter().flatten() {
        lines.push(format!(
            "{path}: {} {}: the implementation's run failed ({}) and gave no answer: its rows \
             are not decided on this host",
            text(&failure["implementation"]),
            text(&failure["program"]),
            text(&failure["failure"])
        ));
    }
    let verdict = |side: &Value| match side["reason"].as_str() {
        Some(reason) => format!("{} ({reason})", text(&side["verdict"])),
        None => text(&side["verdict"]),
    };
    for entry in lock["kept"].as_array().into_iter().flatten() {
        lines.push(format!(
            "{path}: {}: kept {} unverified: this host gives {}",
            LockKind::Compare.named(entry),
            verdict(&entry["recorded"]),
            verdict(&entry["now"])
        ));
    }
    lines
}

/// The verdicts a summary counts, in the order its line gives them; `pending` only in one with a
/// snapshot or a metric view (`snapshots`, `metrics`), since only those have that verdict, and `improved`, `regressed`,
/// `stayed` and `measured` only in one with a metric view; `agree-incomplete` and `incomplete`
/// only in one of a flow that declares an incomplete end (`incomplete`).
pub(super) fn counted(
    snapshots: bool,
    metrics: bool,
    incomplete: bool,
) -> impl Iterator<Item = &'static str> {
    [
        "equal",
        "agree-up-to",
        AGREE_INCOMPLETE,
        INCOMPLETE_VERDICT,
        "different",
        "improved",
        "regressed",
        "stayed",
        "measured",
        "could-not-apply",
        "pending",
        "not-compared",
    ]
    .into_iter()
    .filter(move |verdict| match *verdict {
        "pending" => snapshots || metrics,
        "improved" | "regressed" | "stayed" | "measured" => metrics,
        AGREE_INCOMPLETE | INCOMPLETE_VERDICT => incomplete,
        _ => true,
    })
}

/// The snapshot views of a compare document's selected implementations
/// (`implementations[].views[]` naming, by `projection`, an entry of `projections` whose
/// `relation` is `snapshot` and whose kind is not `metric`: those are [`metric_views`]), each
/// `(implementation, view)`, in the declarations' order. A view naming a projection has the
/// projection's name, so `view` names the projection too.
#[must_use]
pub fn snapshot_views(document: &Value) -> Vec<(String, String)> {
    let snapshot = |name: &str| {
        document["projections"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|projection| {
                projection["name"] == name
                    && projection["relation"] == "snapshot"
                    && projection["kind"] != "metric"
            })
    };
    let mut views = Vec::new();
    for implementation in document["implementations"].as_array().into_iter().flatten() {
        for view in implementation["views"].as_array().into_iter().flatten() {
            if view["projection"].as_str().is_some_and(snapshot)
                && let (Some(implementation), Some(view)) =
                    (implementation["name"].as_str(), view["name"].as_str())
            {
                views.push((implementation.to_owned(), view.to_owned()));
            }
        }
    }
    views
}

/// Per snapshot view of `views` ([`snapshot_views`]), in their order, the programs whose verdict
/// is `equal`, `different` and `pending` among `entries` (`(implementation, view, verdict)`):
/// `{projection, implementation, equal, different, pending}`. Every other verdict (a failed run,
/// `could-not-apply`, `not-compared`) is in none of the three.
#[must_use]
pub fn snapshot_counts<'a>(
    views: &[(String, String)],
    entries: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) -> Vec<Value> {
    let mut counts = vec![[0_u64; 3]; views.len()];
    for (implementation, view, verdict) in entries {
        let Some(index) = views
            .iter()
            .position(|(i, v)| i == implementation && v == view)
        else {
            continue;
        };
        if let Some(at) = ["equal", "different", "pending"]
            .iter()
            .position(|counted| *counted == verdict)
        {
            counts[index][at] += 1;
        }
    }
    views
        .iter()
        .zip(counts)
        .map(|((implementation, view), [equal, different, pending])| {
            json!({
                "projection": view,
                "implementation": implementation,
                "equal": equal,
                "different": different,
                "pending": pending,
            })
        })
        .collect()
}

/// One metric view of a compare document ([`metric_views`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetricView {
    pub implementation: String,
    /// The view's name, the metric projection's.
    pub view: String,
    /// The metric it measures (`metric`).
    pub metric: String,
    /// `direction`, as written.
    pub direction: String,
    pub host_dependent: bool,
}

/// The metric views of a compare document's selected implementations
/// (`implementations[].views[]` naming, by `projection`, an entry of `projections` of kind
/// `metric`), in the declarations' order.
#[must_use]
pub fn metric_views(document: &Value) -> Vec<MetricView> {
    let mut views = Vec::new();
    for implementation in document["implementations"].as_array().into_iter().flatten() {
        for view in implementation["views"].as_array().into_iter().flatten() {
            let Some(projection) = document["projections"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|projection| {
                    projection["kind"] == "metric"
                        && view["projection"].as_str().is_some()
                        && projection["name"] == view["projection"]
                })
            else {
                continue;
            };
            let text = |value: &Value| value.as_str().unwrap_or_default().to_owned();
            views.push(MetricView {
                implementation: text(&implementation["name"]),
                view: text(&view["name"]),
                metric: text(&projection["metric"]),
                direction: text(&projection["direction"]),
                host_dependent: projection["host_dependent"] == true,
            });
        }
    }
    views
}

/// Whether `(implementation, view)` is one of `metrics`.
fn is_metric(metrics: &[MetricView], implementation: &str, view: &str) -> bool {
    metrics
        .iter()
        .any(|metric| metric.implementation == implementation && metric.view == view)
}

/// Per metric view of `views` ([`metric_views`]), in their order, over `entries` (`(implementation,
/// view, verdict, value)`, `value` the measured count where the entry states it): `{projection,
/// implementation, metric, measured, total, improved, regressed, stayed, pending}`, `measured`
/// the entries whose verdict rests on a measured value (`improved`, `regressed`, `stayed`,
/// `pending`, `measured`; a lock row states no value, only its verdict) and `total` the sum of
/// the values stated (null where it exceeds 2^64 - 1, and 0 over lock rows, which state none).
#[must_use]
pub fn metric_counts<'a>(
    views: &[MetricView],
    entries: impl IntoIterator<Item = (&'a str, &'a str, &'a str, Option<u64>)>,
) -> Vec<Value> {
    // measured, improved, regressed, stayed, pending; and the total.
    let mut counts = vec![([0_u64; 5], 0_u128); views.len()];
    for (implementation, view, verdict, value) in entries {
        let Some(index) = views
            .iter()
            .position(|metric| metric.implementation == implementation && metric.view == view)
        else {
            continue;
        };
        let (counted, total) = &mut counts[index];
        if value.is_some()
            || matches!(
                verdict,
                "improved" | "regressed" | "stayed" | "pending" | "measured"
            )
        {
            counted[0] += 1;
        }
        if let Some(value) = value {
            *total += u128::from(value);
        }
        if let Some(at) = ["improved", "regressed", "stayed", "pending"]
            .iter()
            .position(|word| *word == verdict)
        {
            counted[at + 1] += 1;
        }
    }
    views
        .iter()
        .zip(counts)
        .map(
            |(metric, ([measured, improved, regressed, stayed, pending], total))| {
                json!({
                    "projection": metric.view,
                    "implementation": metric.implementation,
                    "metric": metric.metric,
                    "measured": measured,
                    "total": serde_json::Number::from_u128(total),
                    "improved": improved,
                    "regressed": regressed,
                    "stayed": stayed,
                    "pending": pending,
                })
            },
        )
        .collect()
}

/// The counts of the document's verdicts and failures: `{verdicts: {equal, different,
/// could-not-apply, not-compared}, required: {..the same, of required views}, failures}`, each
/// with `agree-up-to`, and `pending` where some snapshot view is among
/// `snapshots` ([`counted`]), `views`, each (implementation, view)'s agreement ([`view_counts`]),
/// and, where some snapshot view is, `snapshots`, each one's counts ([`snapshot_counts`]); where
/// some metric view is, the metric verdicts ([`counted`]) and `metrics`, each one's counts
/// ([`metric_counts`]) with its `direction`, `host_dependent` and `exceeded` (its regressions
/// beyond `max_regression`). A metric view is in no `views` count: it agrees with no definition.
/// A view outside its projection's domain is counted in none: the projection does not apply to
/// the program.
pub(super) fn summary(
    rows: &[Value],
    snapshots: &[(String, String)],
    metrics: &[MetricView],
    incomplete: bool,
) -> Value {
    let mut verdicts = Map::new();
    let mut required = Map::new();
    for verdict in counted(!snapshots.is_empty(), !metrics.is_empty(), incomplete) {
        let count = |only_required: bool| {
            rows.iter()
                .flat_map(|row| row["views"].as_array().into_iter().flatten())
                .filter(|view| {
                    view["verdict"] == verdict && view["reason"] != OUTSIDE_DOMAIN_REASON
                })
                .filter(|view| !only_required || view["required"] == true)
                .count()
        };
        verdicts.insert(verdict.into(), json!(count(false)));
        required.insert(verdict.into(), json!(count(true)));
    }
    let entries = rows
        .iter()
        .flat_map(|row| {
            row["views"]
                .as_array()
                .into_iter()
                .flatten()
                .map(move |view| ViewEntry {
                    implementation: row["implementation"].as_str().unwrap_or_default(),
                    view: view["view"].as_str().unwrap_or_default(),
                    required: view["required"] == true,
                    verdict: view["verdict"].as_str().unwrap_or_default(),
                    horizon: view["horizon"].clone(),
                })
        })
        .filter(|entry| !is_metric(metrics, entry.implementation, entry.view));
    let mut summary = json!({
        "verdicts": verdicts,
        "required": required,
        "failures": rows.iter().filter(|row| row["failure"].is_object()).count(),
        "views": view_counts(entries),
    });
    if !snapshots.is_empty() {
        summary["snapshots"] = json!(snapshot_counts(
            snapshots,
            rows.iter().flat_map(|row| {
                let implementation = row["implementation"].as_str().unwrap_or_default();
                row["views"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(move |view| {
                        (
                            implementation,
                            view["view"].as_str().unwrap_or_default(),
                            view["verdict"].as_str().unwrap_or_default(),
                        )
                    })
            })
        ));
    }
    if !metrics.is_empty() {
        let entries = || {
            rows.iter().flat_map(|row| {
                let implementation = row["implementation"].as_str().unwrap_or_default();
                row["views"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(move |view| (implementation, view))
            })
        };
        let mut counts = metric_counts(
            metrics,
            entries().map(|(implementation, view)| {
                (
                    implementation,
                    view["view"].as_str().unwrap_or_default(),
                    view["verdict"].as_str().unwrap_or_default(),
                    view["metric"]["value"].as_u64(),
                )
            }),
        );
        for (count, metric) in counts.iter_mut().zip(metrics) {
            count["direction"] = json!(metric.direction);
            count["host_dependent"] = json!(metric.host_dependent);
            count["exceeded"] = json!(
                entries()
                    .filter(|(implementation, view)| {
                        *implementation == metric.implementation
                            && view["view"] == metric.view.as_str()
                            && view["metric"]["exceeded"] == true
                    })
                    .count()
            );
        }
        summary["metrics"] = json!(counts);
    }
    summary
}

/// One verdict of one (implementation, view), as [`view_counts`] counts it: `horizon` is an
/// `agree-up-to` verdict's horizon object (or its canonical JSON text, as a lock row holds it).
pub struct ViewEntry<'a> {
    pub implementation: &'a str,
    pub view: &'a str,
    pub required: bool,
    pub verdict: &'a str,
    pub horizon: Value,
}

/// Whether a verdict is an agreement of the two sides over everything the definition states:
/// `equal`, or `agree-up-to` whose every horizon is the definition's (`limited_by:
/// "definition"`), whose status is 0 ([`judged_row`]).
fn agrees(verdict: &str, horizon: &Value) -> bool {
    match verdict {
        "equal" => true,
        "agree-up-to" => {
            let parsed;
            let horizon = match horizon {
                Value::String(text) => {
                    parsed = serde_json::from_str::<Value>(text).unwrap_or(Value::Null);
                    &parsed
                }
                other => other,
            };
            horizon.as_object().is_some_and(|channels| {
                !channels.is_empty()
                    && channels
                        .values()
                        .all(|channel| channel["limited_by"] == "definition")
            })
        }
        _ => false,
    }
}

/// The agreement of each (implementation, view) over the corpus's programs, in the order the
/// pairs first occur: `{implementation, view, required, compared, agreeing}`, `compared` the
/// programs whose verdict is not `not-compared` or `pending` and `agreeing` those of them that
/// agree ([`agrees`]). A run that gave no answer has no verdict and counts in neither, and
/// neither does a snapshot view with no accepted value (`pending`).
#[must_use]
pub fn view_counts<'a>(entries: impl IntoIterator<Item = ViewEntry<'a>>) -> Vec<Value> {
    let mut counts: Vec<(&str, &str, bool, u64, u64)> = Vec::new();
    for entry in entries {
        let index = match counts
            .iter()
            .position(|(i, v, ..)| *i == entry.implementation && *v == entry.view)
        {
            Some(index) => index,
            None => {
                counts.push((entry.implementation, entry.view, entry.required, 0, 0));
                counts.len() - 1
            }
        };
        // A view on which a side gives no value yet (`silence`) compares nothing either.
        if !matches!(
            entry.verdict,
            "not-compared" | "pending" | AGREE_INCOMPLETE | INCOMPLETE_VERDICT
        ) {
            counts[index].3 += 1;
            if agrees(entry.verdict, &entry.horizon) {
                counts[index].4 += 1;
            }
        }
    }
    counts
        .into_iter()
        .map(|(implementation, view, required, compared, agreeing)| {
            json!({
                "implementation": implementation,
                "view": view,
                "required": required,
                "compared": compared,
                "agreeing": agreeing,
            })
        })
        .collect()
}

/// The `--output text` rendering of a `compare` document: one line per (implementation,
/// program, view) verdict, per failure and per rejected answer with a `message` (its text on one
/// line, cut: [`quoted_line`]), then the summary.
///
/// # Errors
///
/// When `document` is no compare document.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] != COMPARE_SCHEMA {
        return Err("--output text renders a compare document only".to_owned());
    }
    let mut text = String::new();
    if let Some(refusal) = document["refusal"].as_object() {
        text.push_str(&format!(
            "refused at {} ({}): {}\n",
            refusal["stage"].as_str().unwrap_or("?"),
            refusal["reason"].as_str().unwrap_or("?"),
            refusal["detail"].as_str().unwrap_or("")
        ));
    }
    if let Some(names) = document[ADMITTED_ON_RESERVE].as_array() {
        let names = names
            .iter()
            .map(|name| format!("`{}`", name.as_str().unwrap_or("?")))
            .collect::<Vec<_>>();
        text.push_str(&format!(
            "warning: --jobs admits the runs of {} on the memory reserve alone: declare \
             `memory_mb`, the peak of one run in MiB\n",
            names.join(", ")
        ));
    }
    if document["spec"]["outcome"] == "refused" {
        text.push_str(&format!(
            "specification refused at {} ({}): {}\n",
            document["spec"]["stage"].as_str().unwrap_or("?"),
            document["spec"]["reason"].as_str().unwrap_or("?"),
            document["spec"]["detail"].as_str().unwrap_or("")
        ));
    }
    for row in document["rows"].as_array().into_iter().flatten() {
        let implementation = row["implementation"].as_str().unwrap_or("?");
        let name = format!(
            "{implementation} {}",
            row["program"].as_str().unwrap_or("?")
        );
        // A failed run has no verdict but those its acceptance views judge (a crash).
        if let Some(failure) = row["failure"].as_object() {
            let kind = failure["kind"].as_str().unwrap_or("?");
            let detail = failure["detail"].as_str().unwrap_or("");
            // An `unavailable` or `exhausted` answer's reason is the implementation's text. An
            // `exhausted` run is no failure of the implementation, only no answer within its own
            // budget.
            if kind == EXHAUSTED {
                text.push_str(&format!("{name}: exhausted: {}\n", quoted_line(detail)));
            } else {
                let detail = if kind == UNAVAILABLE {
                    quoted_line(detail)
                } else {
                    detail.to_owned()
                };
                text.push_str(&format!("{name}: failed ({kind}): {detail}\n"));
            }
        }
        // A rejection's diagnostic, which no verdict compares (D4).
        if row["answer"]["end"] == "rejected"
            && let Some(message) = row["answer"]["message"].as_str()
            && !message.trim().is_empty()
        {
            text.push_str(&format!("{name}: rejected: {}\n", quoted_line(message)));
        }
        for view in row["views"].as_array().into_iter().flatten() {
            let required = if view["required"] == true {
                "required"
            } else {
                "reported"
            };
            let verdict = view["verdict"].as_str().unwrap_or("?");
            let detail = match verdict {
                "different" if view["difference"]["format"] == TRACE_DIFFERENCE_FORMAT => {
                    format!(" at {}", trace_difference_text(&view["difference"]))
                }
                "different" if view["difference"]["format"] == ACCEPTS_DIFFERENCE_FORMAT => {
                    format!(
                        ": the definition {}, the implementation {}",
                        view["difference"]["definition"].as_str().unwrap_or("?"),
                        view["difference"]["implementation"].as_str().unwrap_or("?")
                    )
                }
                "different" if view["difference"]["format"] == SNAPSHOT_DIFFERENCE_FORMAT => {
                    let lines = view["difference"]["lines"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .map(|line| format!("\n    {}", line.as_str().unwrap_or_default()))
                        .collect::<String>();
                    format!(
                        " from the snapshot {}{lines}",
                        view["snapshot"].as_str().unwrap_or("?")
                    )
                }
                "different" => view["difference"]["at"]
                    .as_str()
                    .or_else(|| view["difference"]["path"].as_str())
                    .map(|at| format!(" at {at}"))
                    .unwrap_or_default(),
                "improved" | "regressed" | "stayed" | "measured" => metric_text(&view["metric"]),
                "pending" if view["metric"].is_object() => format!(
                    "{}: {}",
                    metric_text(&view["metric"]),
                    view["detail"].as_str().unwrap_or_default()
                ),
                "could-not-apply" | "not-compared" | "agree-up-to" | "pending"
                | AGREE_INCOMPLETE | INCOMPLETE_VERDICT => view["detail"]
                    .as_str()
                    .map(|detail| format!(": {detail}"))
                    .unwrap_or_default(),
                _ => String::new(),
            };
            // A trace view's line ends with what its verdict rests on.
            let testing = if view["correspondence"] == CORRESPONDENCE {
                format!(
                    " (testing: that element k is the definition's point k is \
                     {implementation}'s claim)"
                )
            } else {
                String::new()
            };
            // What the flow's view waiver declares of the verdict (`[[waiver]] check = "view"`).
            let waiver = &view["waiver"];
            let verdict = match waiver["outcome"].as_str() {
                Some(outcome) => format!("{verdict} ({outcome})"),
                None => verdict.to_owned(),
            };
            let reason = waiver["reason"]
                .as_str()
                .map(|reason| format!("; waiver: {}", quoted_line(reason)))
                .unwrap_or_default();
            // `--explain`: the mutants whose recorded end matches the answer (`explain`).
            let explained = super::explain::text(&view["explain"])
                .map(|line| format!("; {line}"))
                .unwrap_or_default();
            text.push_str(&format!(
                "{name} {} ({required}): {verdict}{detail}{testing}{reason}{explained}\n",
                view["view"].as_str().unwrap_or("?")
            ));
        }
    }
    for line in claims::waiver_lines(document)
        .into_iter()
        .chain(claims::check_lines(document))
    {
        text.push_str(&line);
        text.push('\n');
    }
    let summary = &document["summary"];
    if summary.is_object() {
        let counts = |member: &str| {
            counted(
                summary[member].get("pending").is_some(),
                summary[member].get("measured").is_some(),
                summary[member].get(AGREE_INCOMPLETE).is_some(),
            )
            .map(|verdict| format!("{} {verdict}", summary[member][verdict]))
            .collect::<Vec<_>>()
            .join(", ")
        };
        for view in summary["views"].as_array().into_iter().flatten() {
            text.push_str(&format!(
                "{} {} ({}): {} of {} programs compared agree\n",
                view["implementation"].as_str().unwrap_or("?"),
                view["view"].as_str().unwrap_or("?"),
                if view["required"] == true {
                    "required"
                } else {
                    "reported"
                },
                view["agreeing"],
                view["compared"]
            ));
        }
        for snapshot in summary["snapshots"].as_array().into_iter().flatten() {
            text.push_str(&format!(
                "{} {} (snapshot): {} equal, {} different, {} pending\n",
                snapshot["implementation"].as_str().unwrap_or("?"),
                snapshot["projection"].as_str().unwrap_or("?"),
                snapshot["equal"],
                snapshot["different"],
                snapshot["pending"]
            ));
        }
        for metric in summary["metrics"].as_array().into_iter().flatten() {
            let name = format!(
                "{} {} (metric `{}`",
                metric["implementation"].as_str().unwrap_or("?"),
                metric["projection"].as_str().unwrap_or("?"),
                metric["metric"].as_str().unwrap_or("?"),
            );
            text.push_str(&if metric["host_dependent"] == true {
                format!(
                    "{name}, host-dependent): total {} over {} programs measured\n",
                    metric["total"], metric["measured"]
                )
            } else {
                format!(
                    "{name}, {} is better): total {} over {} programs measured; {} improved, {} \
                     regressed ({} beyond max_regression), {} stayed, {} pending\n",
                    metric["direction"].as_str().unwrap_or("?"),
                    metric["total"],
                    metric["measured"],
                    metric["improved"],
                    metric["regressed"],
                    metric["exceeded"],
                    metric["stayed"],
                    metric["pending"]
                )
            });
        }
        // The checks' verdicts and the waivers' outcomes, where the document has them.
        let claimed = |member: &str, words: &[&str], name: &str| {
            summary[member]
                .as_object()
                .map(|counts| {
                    let counts = words
                        .iter()
                        .map(|word| format!("{} {word}", counts.get(*word).unwrap_or(&json!(0))))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("; {name}: {counts}")
                })
                .unwrap_or_default()
        };
        text.push_str(&format!(
            "verdicts: {}{}{}; required views: {}; failed runs: {}\n",
            counts("verdicts"),
            claimed(claims::CHECKS, &claims::CHECK_VERDICTS, "checks"),
            claimed("waivers", &claims::WAIVER_OUTCOMES, "waivers"),
            counts("required"),
            summary["failures"]
        ));
    }
    if let Some(records) = document["records"].as_object() {
        let count = |member: &str| {
            records
                .get(member)
                .and_then(Value::as_array)
                .map_or(0, Vec::len)
        };
        // Stale is known only where every program's request was built on the full corpus.
        let stale = if records.get("stale").is_some_and(Value::is_array) {
            format!("{} stale", count("stale"))
        } else if count("stale_undecided") == 0 {
            "stale undecided (program selection)".to_owned()
        } else {
            format!(
                "stale undecided ({} requests not built)",
                count("stale_undecided")
            )
        };
        text.push_str(&format!(
            "records: {} written, {} missing, {} unwritten, {} unreadable, {stale}\n",
            count("written"),
            count("missing"),
            count("unwritten"),
            count("unreadable"),
        ));
    }
    Ok(text)
}

/// Text an implementation wrote (a rejection's `message`, an `unavailable` answer's reason), of
/// any length and over any lines, as a text line quotes it: each run of whitespace one space, cut
/// after 160 characters ([`crate::declared_ends::cut`]). The document holds it whole.
pub(super) fn quoted_line(text: &str) -> String {
    crate::declared_ends::cut(&text.split_whitespace().collect::<Vec<_>>().join(" "))
}

/// A metric entry's `metric` member as a line says it: `: VALUE` and, against a baseline,
/// ` (baseline B, change C)`, with `beyond max_regression` where its gate is exceeded.
fn metric_text(metric: &Value) -> String {
    let mut text = format!(": {}", metric["value"]);
    if !metric["baseline"].is_null() {
        let change = metric["change"].as_i64().unwrap_or_default();
        text.push_str(&format!(
            " (baseline {}, change {}{change}{})",
            metric["baseline"],
            if change > 0 { "+" } else { "" },
            if metric["exceeded"] == true {
                ", beyond max_regression"
            } else {
                ""
            }
        ));
    }
    text
}

/// A trace view's first difference ([`TraceDifference::value`]) as a line says it: the channel,
/// the index and the place in the value, then each side there: the definition's element with the
/// point it was read at and the steps its run took to it, or its closure; the implementation's
/// element with its own count, or its closure.
fn trace_difference_text(difference: &Value) -> String {
    let index = &difference["index"];
    let place = difference["path"]
        .as_str()
        .map(|path| format!(" at `{path}`"))
        .unwrap_or_default();
    let stated = |side: &Value| match side["closed"].as_str() {
        Some(closure) => format!("closed ({closure})"),
        None => canonical_json(&side["element"]),
    };
    let definition = &difference["definition"];
    let read = match (definition["rule"].as_str(), definition["steps"].as_u64()) {
        (Some(rule), Some(steps)) => format!(
            " ({} `{rule}`, after {steps} steps)",
            definition["side"].as_str().unwrap_or("at")
        ),
        (Some(rule), None) => format!(
            " ({} `{rule}`)",
            definition["side"].as_str().unwrap_or("at")
        ),
        (None, Some(steps)) => format!(" (after {steps} steps)"),
        (None, None) => String::new(),
    };
    let implementation = &difference["implementation"];
    let count = match implementation["count"].as_u64() {
        Some(count) if implementation["closed"].is_null() => {
            format!(" (its element {index}, its count {count})")
        }
        _ => format!(" (its position {index})"),
    };
    format!(
        "`{}` element {index}{place}: definition {}{read}; implementation {}{count}",
        difference["channel"].as_str().unwrap_or("?"),
        stated(definition),
        stated(implementation),
    )
}
