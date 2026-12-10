//! The definition's side of a program and the rows of a comparison.

use super::*;

/// The definition's side of one program: its ends and their words, or why it has none.
pub(super) enum Definition {
    Ends {
        ends: BTreeSet<Pattern>,
        /// The observable ends (blanking only `unobservable` cells) used to judge declared ends
        /// and refusal reasons without losing non-compared observable cells.
        observable_ends: BTreeSet<Pattern>,
        /// The words of the ends, each once.
        words: BTreeSet<&'static str>,
        /// Whether every end is of a declared `refused` class (its summary's `declared`,
        /// `crate::evidence`, "Declared ends"), so the end views judge the answer by acceptance.
        refused: bool,
    },
    /// The program's baseline was cut by its bounds before it ended (`comparable-prefix`): it
    /// has no end, and its channels' elements up to their horizons, which a trace view compares.
    Prefix,
    /// The program's baseline has no end to compare: its class, its cause.
    None {
        class: String,
        cause: Option<String>,
    },
    /// The definition rejects the program before it runs, at the stage its entry states (class
    /// `rejected`; the `programs` entry's `cause` is the refusal): it has no start, no run and no
    /// end, and it rejects the program, which its acceptance views and its end views judge
    /// ([`acceptance_row`]).
    Rejected { stage: RejectedStage },
}

impl Definition {
    /// The stage at which the definition rejects the program before it runs, if it does.
    pub(super) const fn rejected_before_run(&self) -> Option<RejectedStage> {
        match self {
            Self::Rejected { stage } => Some(*stage),
            _ => None,
        }
    }
}

/// The definition's side of `row`, the program's baseline row, with the ends of its record:
/// this command's live run (`runner`, which ran it once), else the stored record.
pub(super) fn definition_side(
    manifest: &FlowManifest,
    runner: &BaselineRunner<'_>,
    execution: crate::digest::ExecutionDigest,
    program: &Program,
    row: &ProgramRow,
    cache: &Path,
) -> Definition {
    let class = row.row["class"].as_str().unwrap_or("error").to_owned();
    let none = |cause: Option<String>| Definition::None {
        class: class.clone(),
        cause,
    };
    if class == ResultClass::ComparablePrefix.as_str() {
        return Definition::Prefix;
    }
    // Admission rejected the program at the stage its entry states (`rejected`): the definition
    // rejects it. One admission admitted (`accepted`, an unmet statement) runs nothing, so the
    // whole pipeline's acceptance of it is not known, and it is `None` as every class with no end.
    if class == ResultClass::Rejected.as_str()
        && let Some(stage) = program.rejected
    {
        return Definition::Rejected { stage };
    }
    if class != ResultClass::Comparable.as_str() {
        return none(row.row["cause"].as_str().map(str::to_owned));
    }
    let (texts, observable_texts): (Option<Vec<String>>, Option<Vec<String>>) =
        match (&row.test, &row.inputs) {
            (Some(test), _) => {
                let result = runner.run(test.clone());
                let texts = result
                    .final_terms()
                    .map(|terms| terms.into_iter().map(str::to_owned).collect());
                let observable = result
                    .observable_terms()
                    .map(|terms| terms.into_iter().map(str::to_owned).collect());
                (texts, observable)
            }
            (None, Some(inputs)) => {
                match current_record(manifest, execution, program, inputs, cache) {
                    Some(record) => {
                        let texts = record_final_configuration(&record)
                            .map(|terms| terms.into_iter().map(str::to_owned).collect());
                        let observable = crate::results::record_observable_configuration(&record)
                            .map(|terms| terms.into_iter().map(str::to_owned).collect());
                        (texts, observable)
                    }
                    None => (None, None),
                }
            }
            (None, None) => (None, None),
        };
    let Some(texts) = texts else {
        return none(Some(
            "the baseline's record holds no ends this command can read".to_owned(),
        ));
    };
    let mut ends = BTreeSet::new();
    for text in &texts {
        match parse_pattern(text) {
            Ok(end) => {
                ends.insert(end);
            }
            Err(error) => return none(Some(format!("an end does not parse: {error}"))),
        }
    }
    let observable_ends = match observable_texts {
        Some(obs_texts) if obs_texts != texts => {
            let mut parsed = BTreeSet::new();
            for text in &obs_texts {
                match parse_pattern(text) {
                    Ok(end) => {
                        parsed.insert(end);
                    }
                    Err(error) => {
                        return none(Some(format!("an observable end does not parse: {error}")));
                    }
                }
            }
            parsed
        }
        _ => ends.clone(),
    };
    // Each end's halt, in the order of the record's ends: under `[stop]`, `stop` where some path
    // reached the end at its last stop; without it every end is the run's own.
    let words = if manifest.stop.is_none() {
        BTreeSet::from([EndWord::Final.as_str()])
    } else {
        row.row["ends"]
            .as_array()
            .map(|summaries| {
                summaries
                    .iter()
                    .map(|summary| match summary["halt"].as_str() {
                        Some("stop") => EndWord::Stopped.as_str(),
                        _ => EndWord::Final.as_str(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    };
    let refused = refused_everywhere(
        row.row["ends"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default(),
    );
    Definition::Ends {
        ends,
        observable_ends,
        words,
        refused,
    }
}

/// Whether the definition refuses a program whose baseline ends are `summaries` (a program row's
/// `ends`) at every end, each of a declared `refused` class (one refusal, or several:
/// `several-ends`): its end views then compare the
/// answer by acceptance ([`acceptance_row`]), since the definition states no end to compare an
/// answer's cells with, only that it rejects the program. Where it also states another end, an
/// answer is compared with the ends as before, since a refusal on one path does not answer for
/// another.
pub(super) fn refused_everywhere(summaries: &[Value]) -> bool {
    !summaries.is_empty()
        && summaries.iter().all(|summary| {
            matches!(
                summary["declared"].as_str(),
                Some("refused" | "several-ends")
            )
        })
}

/// Whether it is not decided that the definition does not refuse a program whose baseline ends
/// are `summaries` at every end, where [`refused_everywhere`] does not hold: no end is of a
/// declared class that is no refusal (`finished`, `none`), so every end is of a declared `refused`
/// class or of one not decided (`undecided`, `overlap`, none stated). Read only where the
/// definition's acceptance is not decided ([`NotCompared::Undecided`]): the end views are then
/// judged by acceptance under one class of the undecided ends and by the definition's ends under
/// another, and a verdict stands only where both readings give it ([`answered_rows`]).
pub(super) fn refused_everywhere_undecided(summaries: &[Value]) -> bool {
    !summaries.is_empty()
        && !refused_everywhere(summaries)
        && summaries
            .iter()
            .all(|summary| !matches!(summary["declared"].as_str(), Some("finished" | "none")))
}

/// The ids of the readings the definition's side of a program rests on: those its baseline's ends
/// state (`summaries`, the program row's `ends`, each end's `readings`, the readings of the leaves
/// that reached it, which a summary states only where there are some), each once. A view compares
/// an answer with the definition's ends as a set, never with one of them chosen, so its side
/// rests on the readings of every end; with one end they are that end's own. kink runs the
/// definition in default mode (kink-native `execution::READING_MODE`), so the set holds the
/// decided readings its ends' paths took; it is read from the record, so that a difference never
/// says the definition took none where its result says otherwise.
pub(super) fn definition_readings(summaries: &[Value]) -> BTreeSet<String> {
    summaries
        .iter()
        .filter_map(|summary| summary["readings"].as_array())
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect()
}

/// `views`, the rows of an answer judged against the definition's side, each `different` row's
/// difference with both sides' readings where they differ ([`with_readings`]): the definition's
/// (`definition`, [`definition_readings`]) and the answer's.
pub(super) fn with_definition_readings(
    views: &mut [Value],
    definition: &BTreeSet<String>,
    stated: &Stated,
) {
    for row in views.iter_mut().filter(|row| row["verdict"] == "different") {
        with_readings(
            &mut row["difference"],
            ["definition", "implementation"],
            [definition, &stated.readings],
        );
    }
}

/// The definition's observation record of one program, which its trace views are compared
/// against: the `observations` of its baseline row.
pub(super) enum Observed {
    Record(Value),
    /// The record is of a run with several paths.
    SeveralPaths,
    /// The baseline's record holds none this command can read: why.
    Unreadable(String),
}

/// The observation record of `row`'s baseline: this command's live run, else the stored record,
/// as [`definition_side`] reads the ends.
pub(super) fn observed_record(
    manifest: &FlowManifest,
    runner: &BaselineRunner<'_>,
    execution: crate::digest::ExecutionDigest,
    program: &Program,
    row: &ProgramRow,
    cache: &Path,
) -> Observed {
    let record = match (&row.test, &row.inputs) {
        (Some(test), _) => runner
            .run(test.clone())
            .baseline
            .and_then(|baseline| baseline.get("observations").cloned()),
        (None, Some(inputs)) => current_record(manifest, execution, program, inputs, cache)
            .and_then(|record| record.get("baseline")?.get("observations").cloned()),
        (None, None) => None,
    };
    match record.filter(Value::is_object) {
        None => Observed::Unreadable(
            "the baseline's record holds no observation record this command can read".to_owned(),
        ),
        Some(record) if record.get("paths").is_some_and(Value::is_object) => Observed::SeveralPaths,
        Some(record) => Observed::Record(record),
    }
}

/// The channels a request asks for, each with its `positions`, from the baseline's observation
/// `record` (kink-campaign `BaselineRecord::value`): a channel that holds N elements is asked
/// for N positions where it is open after them, the definition stating nothing at N, and for
/// N + 1 where it is closed after them by its end or by an undefined state, since the closure is
/// a position: an implementation that goes on shows its element there. A channel closed by a
/// cycle is read as open after its elements (kink-campaign `ChannelValues::ending`), so it is
/// asked for N.
///
/// # Errors
///
/// The record holds no channel of a name asked.
pub fn asked_channels(record: &Value, channels: &[String]) -> Result<Vec<AskedChannel>, String> {
    channels
        .iter()
        .map(|name| {
            let channel = record["channels"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|channel| channel["name"] == name.as_str())
                .ok_or_else(|| {
                    format!("the baseline's observation record holds no channel `{name}`")
                })?;
            let held = channel["elements"].as_array().map_or(0, Vec::len);
            let held = u64::try_from(held).unwrap_or(u64::MAX);
            let positions = match channel["closed"].as_str() {
                Some("end" | "undefined") => held.saturating_add(1),
                _ => held,
            };
            Ok(AskedChannel {
                name: name.clone(),
                positions,
            })
        })
        .collect()
}

/// The channels the trace views of `implementation` name, each once, in `[observe]`'s order.
pub(super) fn traced_channels(
    implementation: &ImplementationSection,
    observe: Option<&ObserveSection>,
) -> Vec<String> {
    let named = |name: &str| {
        implementation.trace_views().any(|view| {
            view.channels
                .iter()
                .flatten()
                .any(|channel| channel == name)
        })
    };
    observe
        .into_iter()
        .flat_map(ObserveSection::channel_names)
        .filter(|name| named(name))
        .map(str::to_owned)
        .collect()
}

/// The front end's shapes of `channels` ([`Vocabulary::observe_request`]), checked: one object
/// per channel, named as it is, without `positions`.
pub(super) fn channel_shapes(
    vocabulary: &dyn Vocabulary,
    channels: &[String],
) -> Result<Vec<Value>, String> {
    let shapes = vocabulary.observe_request(channels)?;
    let named = shapes.len() == channels.len()
        && shapes.iter().zip(channels).all(|(shape, channel)| {
            shape.is_object()
                && shape["name"] == channel.as_str()
                && shape.get("positions").is_none()
        });
    if named {
        Ok(shapes)
    } else {
        Err(format!(
            "the front end gave no shape for each of the channels {}",
            channels
                .iter()
                .map(|channel| format!("`{channel}`"))
                .collect::<Vec<_>>()
                .join(", ")
        ))
    }
}

/// A request's `observe`: `{channels}`, each channel its shape with the `positions` asked.
pub(super) fn observe_value(shapes: &[Value], asked: &[AskedChannel]) -> Value {
    let channels = shapes
        .iter()
        .zip(asked)
        .map(|(shape, asked)| {
            let mut channel = shape.clone();
            channel["positions"] = json!(asked.positions);
            channel
        })
        .collect::<Vec<_>>();
    json!({"channels": channels})
}

/// The verdict of one end view of one (implementation, program) whose definition has ends;
/// `acceptance` is the definition's acceptance of the program. Where its ends are of both
/// acceptance kinds (`several-ends`), an answer that accepts or rejects is among the definition's
/// outcomes, so a word that differs from the ends' is `not-compared` for that reason, never
/// `different`: the end view decides nothing the acceptance view cannot.
pub(super) fn end_view_row(
    vocabulary: &dyn Vocabulary,
    implementation: &ImplementationSection,
    view: &ViewSection,
    stated: &Stated,
    definition: (&BTreeSet<Pattern>, &BTreeSet<&'static str>),
    not_compared: &[String],
    acceptance: Option<&Acceptance>,
) -> Result<Value, String> {
    let (ends, words) = definition;
    let mut row = view_row(view);
    if words.is_empty() {
        not_compared_row(
            &mut row,
            &NotCompared::Unreadable(
                "the baseline's record names no end's halt, so its end's word is not known"
                    .to_owned(),
            ),
        );
    } else if words.len() > 1 {
        not_compared_row(
            &mut row,
            &NotCompared::SeveralEnds(
                "the definition's run ends both at the stop and on its own: one answer against \
                 several ends is a question of inclusion, which compare does not decide"
                    .to_owned(),
            ),
        );
    } else if let Some(Acceptance::NotCompared(reason @ NotCompared::SeveralEnds(_))) = acceptance
        .filter(|_| {
            matches!(stated.end, StatedEnd::Ended(_) | StatedEnd::Rejected { .. })
                && words.first().is_some_and(|word| *word != stated.word())
        })
    {
        // The definition's ends are of both acceptance kinds (`ends_acceptance_of`): an answer
        // that ends otherwise than its word, by accepting or rejecting, has its acceptance among
        // the definition's outcomes, so the words decide nothing the acceptance view does not,
        // and only a comparison of ends could, which is inclusion with several ends.
        not_compared_row(&mut row, reason);
    } else if let Some(Acceptance::NotCompared(reason @ NotCompared::Undecided(_))) =
        acceptance.filter(|_| matches!(stated.end, StatedEnd::Rejected { .. }))
    {
        // The class of an end of the definition's run is not decided, so the definition may
        // refuse the program there: a word says the run ended on its own, not that it accepts,
        // and a rejection is then among the definition's outcomes. Whether the answer's
        // rejection differs is the acceptance view's question, which is not decided either.
        not_compared_row(&mut row, reason);
    } else if let Some(word) = words.first().filter(|word| **word != stated.word()) {
        row["verdict"] = json!("different");
        row["difference"] = json!({
            "format": "kink-end/1",
            "at": "end",
            "definition": word,
            "implementation": stated.word(),
        });
        // The words decide the verdict; the cells, where the answer states them, are compared
        // for the distance alone, so a comparison that does not conclude (or fails), or one of
        // no cell, leaves the distance uncounted and decides nothing.
        let distance = stated.cells.as_ref().and_then(|cells| {
            compared_cells(vocabulary.compare(&Question {
                implementation,
                view,
                cells,
                ends,
                not_compared,
            }))
            .ok()?
            .distance()
        });
        row["distance"] = distance.map_or(UNCOUNTED, |distance| distance.value());
    } else {
        let cells = stated
            .cells
            .as_ref()
            .ok_or("an answer an end view compares states no `cells`")?;
        let judged = compared_cells(vocabulary.compare(&Question {
            implementation,
            view,
            cells,
            ends,
            not_compared,
        }))?;
        let distance = judged.distance();
        match judged {
            Judged::Equal { omitted, .. } => {
                row["verdict"] = json!("equal");
                row["omitted"] = json!(omitted);
            }
            Judged::Different {
                difference,
                omitted,
                ..
            } => {
                row["verdict"] = json!("different");
                row["difference"] = difference;
                row["omitted"] = json!(omitted);
            }
            Judged::NotCompared(reason) => not_compared_row(&mut row, &reason),
        }
        if let Some(distance) = distance {
            row["distance"] = distance.value();
        }
    }
    Ok(row)
}

/// The front end's comparison `judged` of an end view's cells, with an agreement on no cell
/// (`compared_cells` 0) read as no comparison ([`NotCompared::ComparedNothing`]): it would hold
/// of any answer whatever its cells. A difference the front end names stays one.
fn compared_cells(judged: Result<Judged, String>) -> Result<Judged, String> {
    Ok(match judged? {
        Judged::Equal {
            compared_cells: 0, ..
        } => Judged::NotCompared(NotCompared::ComparedNothing(
            "the view compares no cell: every cell the implementation states is one the corpus's \
             ends leave out (cells no projection compares, unobservable cells) or one it omits \
             (`omits`), so it would agree with any answer"
                .to_owned(),
        )),
        judged => judged,
    })
}

/// Why an end view of `implementation` is not compared on a program whose baseline its bounds
/// cut ([`NotCompared::NoEnd`]).
pub(super) fn no_end(implementation: &ImplementationSection) -> NotCompared {
    let carried = implementation.trace_views().any(|view| view.required);
    NotCompared::NoEnd {
        detail: format!(
            "the definition's run of the program is cut by its bounds before it ends \
             (`comparable-prefix`): it has no end to compare{}",
            if carried {
                "; the implementation's required trace view carries the program"
            } else {
                ""
            }
        ),
        carried,
    }
}

/// The trace side of one (implementation, program) with an answer.
pub(super) enum TraceSide<'a> {
    /// The implementation's trace views are not compared on the program: why.
    Not(&'a NotCompared),
    /// The front end's comparison of each trace view, in the declaration's order, with the
    /// channels asked and the definition's values.
    Judged {
        judged: Vec<TraceJudged>,
        asked: &'a [AskedChannel],
        definition: &'a [ChannelValues],
    },
}

/// The front end's comparison of each trace view of the question's implementation
/// ([`Vocabulary::judge_trace`]), one per trace view: `Ok(Err)` where the answer's
/// `observations` is malformed.
pub(super) fn judge_trace(
    vocabulary: &dyn Vocabulary,
    question: &TraceQuestion<'_>,
) -> Result<Result<Vec<TraceJudged>, String>, String> {
    match vocabulary.judge_trace(question)? {
        TraceAnswer::Malformed(detail) => Ok(Err(detail)),
        TraceAnswer::Judged(judged) => {
            let views = question.implementation.trace_views().count();
            if judged.len() == views {
                Ok(Ok(judged))
            } else {
                Err(format!(
                    "the front end compared {} trace views of the {views} the implementation \
                     declares",
                    judged.len()
                ))
            }
        }
    }
}

/// The verdicts of one (implementation, program) with the answer `stated`: the views' rows, in
/// the declaration's order. `ends` is the definition's ends and their words, `None` for a
/// program whose baseline has none (`comparable-prefix`), whose end views are then not compared
/// ([`no_end`]); `trace` is the trace views' side, `None` for an implementation without one.
pub(super) fn answered_rows(
    vocabulary: &dyn Vocabulary,
    implementation: &ImplementationSection,
    stated: &Stated,
    ends: Option<(&BTreeSet<Pattern>, &BTreeSet<&'static str>)>,
    not_compared: &[String],
    trace: Option<TraceSide<'_>>,
    acceptance: Option<&AcceptanceSide<'_>>,
) -> Result<Vec<Value>, String> {
    let (mut judged, not, asked, definition) = match trace {
        Some(TraceSide::Judged {
            judged,
            asked,
            definition,
        }) => (judged.into_iter(), None, asked, definition),
        Some(TraceSide::Not(reason)) => (Vec::new().into_iter(), Some(reason), &[][..], &[][..]),
        None => (Vec::new().into_iter(), None, &[][..], &[][..]),
    };
    let mut rows = Vec::new();
    for view in &implementation.views {
        if let StatedEnd::CouldNotApply(reason) = &stated.end {
            let mut row = view_row(view);
            row["verdict"] = json!("could-not-apply");
            row["detail"] = json!(reason);
            rows.push(row);
            continue;
        }
        rows.push(if view.is_trace() {
            match (not, judged.next()) {
                (Some(reason), _) => {
                    let mut row = view_row(view);
                    not_compared_row(&mut row, reason);
                    row
                }
                (None, Some(judged)) => judged_row(view, judged, asked, definition)?,
                (None, None) => {
                    return Err(format!("the trace view `{}` was not compared", view.name));
                }
            }
        } else if let Some(silence) = acceptance.and_then(|side| side.silence) {
            // A side ends at an incomplete end: it gives no value, so the view compares nothing
            // and states the gap, or the two silences, instead (`silence`).
            silence.row(view, &implementation.name)
        } else if view.accepts {
            match acceptance {
                Some(side) => acceptance_row(view, side.definition, stated, side.refusal),
                None => {
                    return Err(format!(
                        "the acceptance view `{}` was not judged",
                        view.name
                    ));
                }
            }
        } else if let Some(side) = acceptance.filter(|side| side.refused_everywhere) {
            // The definition rejects the program at every end, of a declared refused class: it
            // states no end whose cells an answer could match, so the end view asks whether the
            // answer rejects it too.
            acceptance_row(view, &Acceptance::Rejected, stated, side.refusal)
        } else if let Some(ends) = ends {
            let row = end_view_row(
                vocabulary,
                implementation,
                view,
                stated,
                ends,
                not_compared,
                acceptance.map(|side| side.definition),
            )?;
            match acceptance {
                // Whether the definition refuses the program at every end is not decided: were
                // it, the view would ask whether the answer rejects it, so an agreement of cells
                // with an end that may be a refusal is no agreement. A difference stands: an
                // answer that ends otherwise than an end it matches differs under both readings.
                Some(AcceptanceSide {
                    definition: Acceptance::NotCompared(reason @ NotCompared::Undecided(_)),
                    refusal_undecided: true,
                    ..
                }) if row["verdict"] == "equal" => {
                    let mut row = view_row(view);
                    not_compared_row(&mut row, reason);
                    row
                }
                _ => row,
            }
        } else {
            let mut row = view_row(view);
            not_compared_row(&mut row, &no_end(implementation));
            row
        });
    }
    Ok(rows)
}

/// Whether `view` of `manifest` names a `relation = "peers"` projection (compared between
/// implementations by `[[check]]`, with no specification side).
pub(super) fn is_peer_view(manifest: &FlowManifest, view: &ViewSection) -> bool {
    view.projection
        .as_deref()
        .and_then(|name| manifest.projection(name))
        .is_some_and(|projection| projection.is_peers())
}

/// The kind of value the snapshot projection `view` names observes ([`crate::snapshot`]): `None`
/// for a view that names no projection or one whose relation is not a snapshot.
pub(super) fn snapshot_kind(manifest: &FlowManifest, view: &ViewSection) -> Option<SnapshotKind> {
    let projection = manifest.projection(view.projection.as_deref()?)?;
    if projection.is_snapshot() {
        SnapshotKind::of(projection.kind)
    } else {
        None
    }
}

/// The metric `view` measures, where it names a `metric` projection ([`crate::metric`]).
pub(super) fn metric_of(manifest: &FlowManifest, view: &ViewSection) -> Option<MetricSection> {
    manifest.projection(view.projection.as_deref()?)?.metric
}

/// `implementation` as the front end sees it: without its metric views, which kink-flow judges
/// alone and which compare no cell ([`metric_rows`]); `None` where it has none.
pub(super) fn without_metric_views(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
) -> Option<ImplementationSection> {
    implementation
        .views
        .iter()
        .any(|view| metric_of(manifest, view).is_some())
        .then(|| ImplementationSection {
            views: implementation
                .views
                .iter()
                .filter(|view| metric_of(manifest, view).is_none())
                .cloned()
                .collect(),
            ..implementation.clone()
        })
}

/// Whether some view of `implementation` measures a host-dependent metric.
pub(super) fn measures_host(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
) -> bool {
    implementation
        .views
        .iter()
        .any(|view| metric_of(manifest, view).is_some_and(|metric| metric.host_dependent))
}

/// The row of the metric view `view` (measuring `metric`) of `program`: on an answer, the value
/// its `metrics` states (`not-compared`, `metric-unstated`, where it states none), reported
/// (`measured`) for a host-dependent metric, else judged against the baseline a user accepted
/// ([`crate::metric::baseline`], a snapshot beside the flow): `improved`, `regressed`, `stayed`
/// or `pending` (no baseline), with `metric: {name, direction, value, baseline, change,
/// exceeded}` (`exceeded` where the projection has `max_regression`, which makes a regression
/// beyond it status 1), and the value pushed on `observed_values` (what `accept` writes);
/// `could-not-apply` (README D6). A crash states no value: no row.
fn metric_rows(
    manifest: &FlowManifest,
    view: &ViewSection,
    metric: &MetricSection,
    program: &Program,
    observation: &Observation<'_>,
    observed_values: &mut Vec<SnapshotObserved>,
) -> Option<Value> {
    let Observation::Answer(stated) = observation else {
        return None;
    };
    let projection = view.projection.as_deref().unwrap_or(&view.name);
    let relative = snapshot::relative(projection, &program.id);
    let mut row = view_row(view);
    if !metric.host_dependent {
        row["snapshot"] = json!(relative);
    }
    if let StatedEnd::CouldNotApply(reason) = &stated.end {
        row["verdict"] = json!("could-not-apply");
        row["detail"] = json!(reason);
        return Some(row);
    }
    let Some(value) = crate::metric::stated(stated.metrics.as_ref(), &metric.name) else {
        not_compared_row(
            &mut row,
            &NotCompared::MetricUnstated(format!(
                "the answer states no value of the metric `{}` (`metrics`)",
                metric.name
            )),
        );
        return Some(row);
    };
    row["status"] = json!(EXIT_YES);
    if metric.host_dependent {
        row["verdict"] = json!("measured");
        row["metric"] = json!({"name": metric.name, "value": value, "host_dependent": true});
        return Some(row);
    }
    row["metric"] = json!({
        "name": metric.name,
        "direction": metric.direction.as_str(),
        "value": value,
        "baseline": null,
        "change": null,
        "exceeded": null,
    });
    observed_values.push(SnapshotObserved {
        program: program.id.clone(),
        projection: projection.to_owned(),
        value: crate::metric::baseline(&metric.name, value),
    });
    let file = snapshot::path(&manifest.directory, projection, &program.id);
    let baseline = match snapshot::read(&file) {
        snapshot::Reference::Missing => {
            row["verdict"] = json!("pending");
            row["detail"] = json!(format!(
                "no baseline is accepted for the program: {relative} does not exist"
            ));
            row["status"] = json!(EXIT_UNANSWERED);
            return Some(row);
        }
        snapshot::Reference::Unreadable(why) => Err(why),
        snapshot::Reference::Value(accepted) => crate::metric::baseline_of(&accepted, &metric.name),
    };
    match baseline {
        Err(why) => not_compared_row(
            &mut row,
            &NotCompared::SnapshotUnreadable(format!("the baseline {relative}: {why}")),
        ),
        Ok(baseline) => {
            let judged = crate::metric::judge(metric, value, baseline);
            row["verdict"] = json!(judged.verdict);
            row["metric"]["baseline"] = json!(baseline);
            row["metric"]["change"] = json!(judged.change);
            row["metric"]["exceeded"] = json!(judged.exceeded);
            if judged.exceeded == Some(true) {
                row["status"] = json!(EXIT_NO);
            }
        }
    }
    Some(row)
}

/// The value a snapshot view observed of one (implementation, program): what `accept` writes
/// ([`crate::accept`]), the value [`snapshot_rows`] judged.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct SnapshotObserved {
    /// The program's id.
    pub program: String,
    /// The snapshot projection the view names.
    pub projection: String,
    pub value: snapshot::SnapshotValue,
}

/// What a snapshot view of one (implementation, program) judges: the implementation's answer,
/// or its run that crashed (a failure of kind `exit`).
pub(super) enum Observation<'a> {
    Answer(&'a Stated),
    Crash(&'a Failure),
}

/// The rows of `implementation`'s snapshot views on `program`, in the declaration's order, `None`
/// for each other view. A snapshot view judges the value the implementation states
/// ([`snapshot::observed`]), or, under an `accepts` projection, the crash ([`snapshot::crashed`]),
/// against the file a user accepted for the program ([`snapshot::path`], beside the flow), and
/// reads no side of the definition: `equal`, `different` (`kink-snapshot/1`: both values and a
/// line diff), `pending` (no file: no answer, status 3), `not-compared` (`snapshot-unreadable`),
/// or `could-not-apply` (README D6). A crash gives an `end` snapshot view no row: it states no
/// end. Each row names its file (`snapshot`, relative to the flow's directory). Each value judged
/// is also pushed on `observed_values`. A metric view's row is [`metric_rows`]'s.
pub(super) fn snapshot_rows(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    program: &Program,
    observation: &Observation<'_>,
    observed_values: &mut Vec<SnapshotObserved>,
) -> Vec<Option<Value>> {
    implementation
        .views
        .iter()
        .map(|view| {
            if let Some(metric) = metric_of(manifest, view) {
                return metric_rows(
                    manifest,
                    view,
                    &metric,
                    program,
                    observation,
                    observed_values,
                );
            }
            let kind = snapshot_kind(manifest, view)?;
            let observed = match observation {
                Observation::Answer(stated) => snapshot::observed(kind, stated),
                Observation::Crash(failure) => match kind {
                    SnapshotKind::Acceptance => Some(snapshot::crashed(failure)),
                    SnapshotKind::End => return None,
                },
            };
            let projection = view.projection.as_deref().unwrap_or(&view.name);
            let relative = snapshot::relative(projection, &program.id);
            let mut row = view_row(view);
            row["snapshot"] = json!(relative);
            let Some(observed) = observed else {
                // `could-not-apply`, the one answer that states no value.
                if let Observation::Answer(Stated {
                    end: StatedEnd::CouldNotApply(reason),
                    ..
                }) = observation
                {
                    row["verdict"] = json!("could-not-apply");
                    row["detail"] = json!(reason);
                }
                return Some(row);
            };
            let file = snapshot::path(&manifest.directory, projection, &program.id);
            let judgement = snapshot::judge(&observed, &snapshot::read(&file));
            observed_values.push(SnapshotObserved {
                program: program.id.clone(),
                projection: projection.to_owned(),
                value: observed,
            });
            match judgement {
                Judgement::Equal => row["verdict"] = json!("equal"),
                Judgement::Different(difference) => {
                    row["verdict"] = json!("different");
                    row["difference"] = difference;
                }
                Judgement::Pending => {
                    row["verdict"] = json!("pending");
                    row["detail"] = json!(format!(
                        "no value is accepted for the program: {relative} does not exist"
                    ));
                    row["status"] = json!(EXIT_UNANSWERED);
                }
                Judgement::Unreadable(why) => not_compared_row(
                    &mut row,
                    &NotCompared::SnapshotUnreadable(format!("the snapshot {relative}: {why}")),
                ),
            }
            Some(row)
        })
        .collect()
}

/// `implementation` without its snapshot views (those `snapshots` has a row of) or its
/// `relation = "peers"` views, leaving only the views the definition's side judges; `None` where
/// it has neither.
pub(super) fn without_snapshot_or_peer_views(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    snapshots: &[Option<Value>],
) -> Option<ImplementationSection> {
    implementation
        .views
        .iter()
        .zip(snapshots)
        .any(|(view, row)| row.is_some() || is_peer_view(manifest, view))
        .then(|| ImplementationSection {
            views: implementation
                .views
                .iter()
                .zip(snapshots)
                .filter(|(view, row)| row.is_none() && !is_peer_view(manifest, view))
                .map(|(view, _)| view.clone())
                .collect(),
            ..implementation.clone()
        })
}

/// `implementation` without its `relation = "peers"` views, keeping every view that can emit a
/// row in `rows[*]["views"]` (definition, snapshot, and metric views).
pub(super) fn non_peer_views(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
) -> ImplementationSection {
    ImplementationSection {
        views: implementation
            .views
            .iter()
            .filter(|view| !is_peer_view(manifest, view))
            .cloned()
            .collect(),
        ..implementation.clone()
    }
}

/// The rows of every non-peer view in the declaration's order: each snapshot view's of
/// `snapshots`, and each other non-peer view's of `judged`, in their order; `relation = "peers"`
/// views emit no spec-vs-impl verdict rows.
pub(super) fn with_snapshot_rows(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    snapshots: Vec<Option<Value>>,
    judged: Vec<Value>,
) -> Vec<Value> {
    let mut judged = judged.into_iter();
    implementation
        .views
        .iter()
        .zip(snapshots)
        .filter_map(|(view, row)| {
            if is_peer_view(manifest, view) {
                None
            } else {
                row.or_else(|| judged.next())
            }
        })
        .collect()
}

/// What the views judged by acceptance read of one (implementation, program) with an answer:
/// the definition's acceptance, whether it refuses the program at every end (so its end views
/// are judged by acceptance too), and, where the answer is `rejected` with a `refused` and the
/// definition rejects the program, its canonical document and the front end's comparison; and
/// the sides that end at an end the flow declares incomplete, whose verdict every acceptance and
/// end view takes (`silence`). `refusal_undecided`: whether it is not decided that the
/// definition does not refuse the program at every end (`refused_everywhere_undecided`).
pub struct AcceptanceSide<'a> {
    pub definition: &'a Acceptance,
    pub refused_everywhere: bool,
    pub refusal_undecided: bool,
    pub refusal: Option<&'a (Value, RefusalJudged)>,
    pub silence: Option<&'a Silence>,
}

/// `count` elements, as a line says it.
fn elements_agree(count: u64) -> String {
    if count == 1 {
        "1 element agrees".to_owned()
    } else {
        format!("{count} elements agree")
    }
}

/// The row of one trace view from the front end's comparison of it (`judged`), `asked` being the
/// channels the request asked for and `definition` the definition's values (both found by name).
///
/// The verdict is decided here, from how far each channel of the view agrees:
///
/// - `equal`: every channel is compared to both sides' closure. The definition's channel must
///   be closed after exactly the elements that agree; a front end that says so of a channel the
///   definition leaves open is refused, so agreement up to a horizon is never spelled `equal`.
/// - `agree-up-to`: nothing differs and some channel is bounded: after the elements that agree,
///   a side states nothing further. `horizon` names each bounded channel: `{elements,
///   limited_by, definition, implementation}`. It is `limited_by` the `definition` where the
///   definition's channel is open there (`definition`: its opening's name): the answer agrees
///   with everything the definition states. Otherwise the definition states a position the
///   answer does not (`limited_by: "implementation"`, `implementation`: its reason): the
///   question is left open, and the row's status is [`EXIT_UNANSWERED`], so an answer of fewer
///   positions than asked never passes a required view.
/// - `not-compared` (`observed-nothing`): every channel is bounded with no element compared. No
///   position was compared, so nothing agrees.
/// - `different`: the first difference ([`TraceDifference::value`]).
/// - `not-compared` (`undecided`): an element before any difference is not decided.
///
/// # Errors
///
/// The front end's comparison is none of this view against these values: it names another
/// channel, more elements than the definition holds, a closure the definition's channel does not
/// have, or a bound neither side has.
pub fn judged_row(
    view: &ViewSection,
    judged: TraceJudged,
    asked: &[AskedChannel],
    definition: &[ChannelValues],
) -> Result<Value, String> {
    let mut row = view_row(view);
    let names = view.channels.as_deref().unwrap_or_default();
    let agreed = match judged {
        TraceJudged::Undecided(detail) => {
            not_compared_row(&mut row, &NotCompared::Undecided(detail));
            return Ok(row);
        }
        TraceJudged::Different(difference) => {
            if !names.contains(&difference.channel) {
                return Err(format!(
                    "the front end's difference is at `{}`, no channel of the view `{}`",
                    difference.channel, view.name
                ));
            }
            row["verdict"] = json!("different");
            row["distance"] = json!({"first_difference": {
                "channel": difference.channel,
                "index": difference.index,
            }});
            row["difference"] = difference.value();
            return Ok(row);
        }
        TraceJudged::Agree(agreed) => agreed,
    };
    if agreed.len() != names.len()
        || agreed
            .iter()
            .zip(names)
            .any(|(agreed, name)| agreed.channel != *name)
    {
        return Err(format!(
            "the front end's agreement is not one per channel of the view `{}`, in its order",
            view.name
        ));
    }
    let mut horizon = Map::new();
    // The elements that agree on each channel, the trace view's `distance` where nothing differs.
    let mut agreeing = Map::new();
    let mut bounds = Vec::new();
    let mut short = false;
    // Whether some position was compared: an element, or a closure of both sides.
    let mut compared = false;
    for ChannelAgreed {
        channel,
        elements,
        reach,
    } in agreed
    {
        let missing = || format!("the channel `{channel}` was not asked for");
        let values = definition
            .iter()
            .find(|values| values.name == channel)
            .ok_or_else(missing)?;
        let positions = asked
            .iter()
            .find(|asked| asked.name == channel)
            .ok_or_else(missing)?
            .positions;
        let held = u64::try_from(values.elements.len()).unwrap_or(u64::MAX);
        let ending = values.ending();
        agreeing.insert(channel.clone(), json!(elements));
        match reach {
            TraceReach::Closed => {
                if !matches!(ending, ValuesEnd::End | ValuesEnd::Undefined) || elements != held {
                    return Err(format!(
                        "the front end says `{channel}` agrees to both sides' closure after \
                         {elements} elements, and the definition's channel is not closed there \
                         (it holds {held})"
                    ));
                }
                compared = true;
            }
            TraceReach::Bounded { implementation } => {
                if elements > held {
                    return Err(format!(
                        "the front end says {elements} elements of `{channel}` agree, and the \
                         definition's channel holds {held}"
                    ));
                }
                let opening = match &ending {
                    ValuesEnd::Open { index, opening, .. }
                        if u64::try_from(*index).ok() == Some(elements) =>
                    {
                        Some(opening.name())
                    }
                    _ => None,
                };
                let limited_by = match (opening, &implementation) {
                    (Some(_), _) => "definition",
                    (None, Some(_)) => "implementation",
                    (None, None) => {
                        return Err(format!(
                            "the front end says `{channel}` is bounded after {elements} \
                             elements, where neither side's channel is open"
                        ));
                    }
                };
                compared |= elements > 0;
                short |= limited_by == "implementation";
                bounds.push(match (opening, &implementation) {
                    (Some("bound"), _) => format!(
                        "`{channel}` {}, then the definition's run is cut (bound)",
                        elements_agree(elements)
                    ),
                    (Some(opening), _) => format!(
                        "`{channel}` {}, then the definition's channel is open ({opening})",
                        elements_agree(elements)
                    ),
                    (None, reason) => format!(
                        "`{channel}` {}, then the implementation's channel is open ({}) before \
                         the {positions} positions asked",
                        elements_agree(elements),
                        reason.as_deref().unwrap_or_default()
                    ),
                });
                horizon.insert(
                    channel,
                    json!({
                        "elements": elements,
                        "limited_by": limited_by,
                        "definition": opening,
                        "implementation": implementation,
                    }),
                );
            }
        }
    }
    if horizon.is_empty() {
        row["verdict"] = json!("equal");
        row["distance"] = json!({"agreeing_elements": agreeing});
    } else if !compared {
        not_compared_row(
            &mut row,
            &NotCompared::ObservedNothing(format!(
                "no element of {} was compared: {}",
                names
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", "),
                bounds.join("; ")
            )),
        );
    } else {
        row["verdict"] = json!("agree-up-to");
        row["distance"] = json!({"agreeing_elements": agreeing});
        row["horizon"] = Value::Object(horizon);
        row["detail"] = json!(format!(
            "{}; nothing past it is compared",
            bounds.join("; ")
        ));
        row["status"] = json!(if short { EXIT_UNANSWERED } else { EXIT_YES });
    }
    Ok(row)
}

/// A view's row before its verdict. A trace view's also has `horizon` and says what its verdict
/// rests on ([`CORRESPONDENCE`]); an end view's row has neither key.
pub(super) fn view_row(view: &ViewSection) -> Value {
    let mut row = json!({
        "view": view.name,
        "required": view.required,
        "verdict": null,
        "difference": null,
        "reason": null,
        "detail": null,
        "omitted": [],
        "status": null,
        "distance": null,
    });
    if view.is_trace() {
        row["horizon"] = Value::Null;
        row["correspondence"] = json!(CORRESPONDENCE);
    }
    row
}

/// Every view of `implementation` not compared for `reason`.
pub(super) fn not_compared_rows(
    implementation: &ImplementationSection,
    reason: &NotCompared,
) -> Vec<Value> {
    implementation
        .views
        .iter()
        .map(|view| {
            let mut row = view_row(view);
            not_compared_row(&mut row, reason);
            row
        })
        .collect()
}

pub(super) fn not_compared_row(row: &mut Value, reason: &NotCompared) {
    row["verdict"] = json!("not-compared");
    row["reason"] = json!(reason.reason());
    row["detail"] = json!(reason.detail());
    row["status"] = json!(reason.status());
}

/// The rows of every view of `implementation` not compared because the definition's side of
/// the program has no end (`class`, `cause`).
pub(super) fn definition_rows(
    implementation: &ImplementationSection,
    class: &str,
    cause: Option<&str>,
) -> Vec<Value> {
    let status = match class {
        "timeout" | "unknown" | "comparable-prefix" => EXIT_UNANSWERED,
        _ => EXIT_UNASKED,
    };
    implementation
        .views
        .iter()
        .map(|view| {
            let mut row = view_row(view);
            row["verdict"] = json!("not-compared");
            row["reason"] = json!("definition");
            row["detail"] = json!(match cause {
                // An unmet statement: admission admitted the program, which by its statement runs
                // nothing.
                Some(cause) if class == ResultClass::Accepted.as_str() => format!(
                    "the program's entry states that the definition rejects it before it runs, \
                     and admission admits it ({cause}): it runs nothing, so the definition states \
                     neither an end nor whether its pipeline accepts the program"
                ),
                Some(cause) => format!(
                    "the definition's run of the program is `{class}` ({cause}): it has no end \
                     to compare"
                ),
                None => {
                    format!(
                        "the definition's run of the program is `{class}`: it has no end to compare"
                    )
                }
            });
            row["status"] = json!(status);
            row
        })
        .collect()
}

/// The status of one (implementation, program) row: the join of its required views' verdicts
/// (`equal` [`EXIT_YES`]; `different` and `could-not-apply` [`EXIT_NO`], the implementation
/// stating that it does not apply a program being a disagreement with a reason; `not-compared`
/// its reason's status; a metric view's `improved`, `regressed`, `stayed` and `measured` its own
/// ([`EXIT_NO`] for a regression beyond the projection's `max_regression`, else [`EXIT_YES`]);
/// `agree-up-to` its own: [`EXIT_YES`] where the definition limits every
/// horizon, [`EXIT_UNANSWERED`] where the implementation's answer limits one), and of its
/// failure where some required view has no verdict (`failure.decided` false: a crash its
/// acceptance views judged decides only them). A view that is not required decides nothing.
#[must_use]
pub fn row_status(row: &Value) -> u8 {
    row_statuses(row, EXIT_UNANSWERED)
        .into_iter()
        .fold(EXIT_YES, exit_join)
}

/// The statuses [`row_status`] joins: one per part of `row` that decides one, a required view's
/// `pending` (no value or baseline is accepted for the program) being `pending`.
fn row_statuses(row: &Value, pending: u8) -> Vec<u8> {
    let required = row["views"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|view| view["required"] == true);
    let mut statuses = Vec::new();
    // A view waiver's own outcome (`claims`): a waiver that outlives its difference has lapsed,
    // a finding whether or not its view is required.
    for view in row["views"].as_array().into_iter().flatten() {
        if claims::waiver_status(view) == Some(EXIT_NO) {
            statuses.push(EXIT_NO);
        }
    }
    for view in required {
        statuses.push(match view["verdict"].as_str() {
            // A `different` the flow waives (`[[waiver]] check = "view"`).
            Some("different") if claims::waiver_status(view) == Some(EXIT_YES) => EXIT_YES,
            Some("equal") => EXIT_YES,
            // A side gives no value yet (`silence`): open, neither a finding nor a run to retry.
            Some(AGREE_INCOMPLETE | INCOMPLETE_VERDICT) => EXIT_YES,
            Some("different" | "could-not-apply") => EXIT_NO,
            Some("pending") => pending,
            // A metric's verdict states its own status: 1 for a regression beyond its
            // projection's `max_regression`, else 0.
            Some(
                "not-compared" | "agree-up-to" | "improved" | "regressed" | "stayed" | "measured",
            ) => view["status"]
                .as_u64()
                .and_then(|status| u8::try_from(status).ok())
                .unwrap_or(EXIT_UNASKED),
            _ => EXIT_UNASKED,
        });
    }
    if row["failure"].is_object() && row["required"] == true && row["failure"]["decided"] != true {
        statuses.push(
            if row["failure"]["kind"] == "timeout" || row["failure"]["kind"] == EXHAUSTED {
                EXIT_UNANSWERED
            } else {
                EXIT_UNASKED
            },
        );
    }
    statuses
}

/// The status of `part`, what a compare run says of one program that is no corpus case
/// ([`program_part`], `admit --compare`): each part of its rows that decides a status
/// ([`row_status`]) and each check row's, a finding ([`EXIT_NO`]: a `different` or
/// `could-not-apply` verdict, a check that does not hold) read as [`EXIT_YES`], joined. A disagreement on
/// such a program is the answer asked of it; a verdict that could not be asked or was not decided
/// keeps its status. A required view's `pending` is [`EXIT_YES`]: it says that no value or
/// baseline is accepted for the program (its snapshot file does not exist), and a program that is
/// no corpus case has no accepted past, so the view asks nothing of it. A snapshot that cannot be
/// read, or a metric not measured, is `not-compared` and keeps its status.
#[must_use]
pub(crate) fn answered_status(part: &Value) -> u8 {
    let answered = |status: u8| if status == EXIT_NO { EXIT_YES } else { status };
    let rows = part["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|row| row_statuses(row, EXIT_YES));
    // A split between subjects is an answer about the candidate, asked as its view verdicts are.
    let checks = part[claims::CHECKS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            row["status"]
                .as_u64()
                .and_then(|status| u8::try_from(status).ok())
                .unwrap_or(EXIT_UNASKED)
        });
    rows.chain(checks).map(answered).fold(EXIT_YES, exit_join)
}

/// The status of a `compare` document: [`EXIT_UNASKED`] for a refused one (its lock included),
/// else the join of its rows' statuses ([`row_status`]) and its lock's (`stale` [`EXIT_NO`],
/// `undecided` [`EXIT_UNANSWERED`], a failed write [`EXIT_UNASKED`]), as `run`'s and
/// `coverage`'s join theirs.
#[must_use]
pub fn compare_status(document: &Value) -> u8 {
    if document["refusal"].is_object()
        || document["spec"]["outcome"] == "refused"
        || document["cache_error"] == true
        || document["lock"]["outcome"] == "refused"
    {
        return EXIT_UNASKED;
    }
    // A check row decides its own status (`claims`), gated by the check's `required`.
    let checks = document[claims::CHECKS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            row["status"]
                .as_u64()
                .and_then(|status| u8::try_from(status).ok())
                .unwrap_or(EXIT_UNASKED)
        });
    document["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .map(row_status)
        .chain(checks)
        .fold(
            exit_join(
                crate::cli::lock_status(document),
                crate::answer_records::status(document),
            ),
            exit_join,
        )
}

/// The document's head: its schema, the builds and the specification's admission.
pub(super) fn head(record: &AdmissionRecord, digest: Option<String>) -> Value {
    let refusal = record.refusal.as_ref();
    crate::with_z3_build(json!({
        "schema": COMPARE_SCHEMA,
        "evidence": EVIDENCE,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": kink_campaign::kink_build().map_or(Value::Null, |b| json!(b.to_string())),
        "spec": {
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest,
        },
        "refusal": null,
        "implementations": [],
        "programs": [],
        "rows": [],
        "summary": null,
    }))
}

/// A document refusing the comparison before any run: stage `implementation`.
pub(super) fn refused(manifest: &FlowManifest, reason: &str, detail: String) -> Value {
    refused_at(manifest, "implementation", reason, detail)
}

/// A document refusing the comparison before any run, at `stage` (`implementation`, or `check`
/// for a declared check the front end cannot compare).
pub(super) fn refused_at(
    manifest: &FlowManifest,
    stage: &str,
    reason: &str,
    detail: String,
) -> Value {
    let mut document = head(&AdmissionRecord::new(&manifest.spec.entry), None);
    // Refused before the specification is admitted: it was not asked.
    document["spec"] = Value::Null;
    document["refusal"] = json!({"stage": stage, "reason": reason, "detail": detail});
    document
}
