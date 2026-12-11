use super::*;
use crate::manifest::ManifestFile;

#[test]
fn the_definition_refuses_a_program_only_where_every_end_is_refused() {
    let refused = json!({"declared": "refused", "declared_by": "crate::trap", "reason_text": "7"});
    let finished = json!({"declared": "finished", "declared_by": "crate::halt"});
    let normal = json!({"class": "normal"});
    assert!(refused_everywhere(std::slice::from_ref(&refused)));
    assert!(refused_everywhere(&[refused.clone(), refused.clone()]));
    // Several refusals at one end refuse there as one does.
    let several = json!({"declared": "several-ends", "declared_ends": []});
    assert!(refused_everywhere(&[refused.clone(), several]));
    // A refusal on one path does not answer for another the definition also states.
    assert!(!refused_everywhere(&[refused.clone(), finished]));
    // A definition that declares no end has no `declared`.
    assert!(!refused_everywhere(&[normal]));
    assert!(!refused_everywhere(&[]));
}

/// The definition's acceptance of a program, from its ends: an end at the stop or of a
/// declared `finished` class accepts, one of a `refused` class or of none (a gap) rejects;
/// both kinds is inclusion, and an undecided class decides nothing.
#[test]
fn the_definition_accepts_by_its_declared_ends_and_its_stop() {
    let end = |declared: &str| json!({"declared": declared});
    let stop = json!({"halt": "stop"});
    let ends_acceptance = |summaries: &[Value]| ends_acceptance(summaries, true);
    assert_eq!(ends_acceptance(&[end("finished")]), Acceptance::Accepted);
    assert_eq!(
        ends_acceptance(std::slice::from_ref(&stop)),
        Acceptance::Accepted
    );
    assert_eq!(
        ends_acceptance(&[stop, end("finished")]),
        Acceptance::Accepted
    );
    assert_eq!(ends_acceptance(&[end("refused")]), Acceptance::Rejected);
    assert_eq!(
        ends_acceptance(&[end("none"), end("refused")]),
        Acceptance::Rejected
    );
    let reason = |acceptance: Acceptance| match acceptance {
        Acceptance::NotCompared(reason) => reason.reason(),
        other => panic!("{other:?}"),
    };
    assert_eq!(
        reason(ends_acceptance(&[end("finished"), end("refused")])),
        "several-ends"
    );
    assert_eq!(reason(ends_acceptance(&[end("undecided")])), "undecided");
    assert_eq!(reason(ends_acceptance(&[end("overlap")])), "undecided");
    assert_eq!(reason(ends_acceptance(&[json!({})])), "undecided");
    // An end of several refusals rejects: every end that holds there is refused.
    assert_eq!(
        ends_acceptance(&[end("several-ends")]),
        Acceptance::Rejected
    );
    assert_eq!(
        reason(ends_acceptance(&[end("finished"), end("several-ends")])),
        "several-ends"
    );
}

/// RTB-1: without a declared `finished` end, each end is still read by what decides it: an
/// end at the stop accepts and one of a declared `refused` class rejects, but an end off the
/// stop of no declared class (`none`, or no class at all where the definition declares no
/// end) is not told from one the run completed at, so it decides nothing (`no-finished-end`),
/// unless the other ends are already of both kinds (inclusion, whatever it is).
#[test]
fn without_a_finished_end_only_the_stop_and_declared_refusals_decide() {
    let end = |declared: &str| json!({"declared": declared});
    let stop = json!({"halt": "stop"});
    let own = json!({"halt": "own"});
    let acceptance = |summaries: &[Value]| ends_acceptance(summaries, false);
    let reason = |acceptance: Acceptance| match acceptance {
        Acceptance::NotCompared(reason) => reason.reason(),
        other => panic!("{other:?}"),
    };
    assert_eq!(
        acceptance(std::slice::from_ref(&stop)),
        Acceptance::Accepted
    );
    assert_eq!(acceptance(&[end("refused")]), Acceptance::Rejected);
    assert_eq!(
        acceptance(&[end("refused"), end("refused")]),
        Acceptance::Rejected
    );
    for open in [
        vec![end("none")],
        vec![json!({})],
        vec![own.clone()],
        vec![end("none"), end("refused")],
        vec![stop.clone(), end("none")],
        vec![stop.clone(), own],
    ] {
        assert_eq!(
            reason(acceptance(&open)),
            NO_FINISHED_END_REASON,
            "{open:?}"
        );
    }
    assert_eq!(
        reason(acceptance(&[stop.clone(), end("refused"), end("none")])),
        "several-ends"
    );
    assert_eq!(reason(acceptance(&[end("undecided")])), "undecided");
    // The same rule reads a mutant's ends (`crate::projected::mutant_acceptance`).
    assert_eq!(
        ends_acceptance_of(&[stop], "the mutant's run", "", false),
        Some(Acceptance::Accepted)
    );
    // The reason is a code a document names, and the definition must say more (2).
    let no_finished = match acceptance(&[end("none")]) {
        Acceptance::NotCompared(reason) => reason,
        other => panic!("{other:?}"),
    };
    assert_eq!(no_finished.status(), EXIT_UNASKED);
}

const HEAD: &str = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n";

fn decoded(implementations: &str) -> Result<FlowManifest, crate::ManifestError> {
    FlowManifest::decode(&format!("{HEAD}{implementations}"), Path::new("."))
}

fn error(implementations: &str) -> String {
    decoded(implementations).unwrap_err().to_string()
}

const ONE: &str = "[[implementation]]\nname = \"cpu\"\ncommand = [\"bin/cpu\", \
                       \"--kink\"]\ngiven = \"start\"\nomits = [\"k\"]\nidentity = { file = \
                       \"bin/cpu\" }\ntime_ms = 5\nviews = [{ name = \"writes\", views = { bus = \
                       \"WritesView\" }, observer = \"p:views\", required = true }, { name = \
                       \"all\" }]\n";

#[test]
fn an_implementation_decodes_with_its_views() {
    let manifest = decoded(ONE).unwrap();
    let [implementation] = manifest.implementations.as_slice() else {
        panic!("{:?}", manifest.implementations);
    };
    assert_eq!(implementation.name, "cpu");
    assert_eq!(implementation.command, ["bin/cpu", "--kink"]);
    assert_eq!(implementation.given, Given::Start);
    assert_eq!(implementation.omits, ["k"]);
    assert_eq!(
        implementation.identity,
        Some(IdentitySection {
            files: IdentityFiles::File("bin/cpu".to_owned()),
            env: Vec::new(),
        })
    );
    assert_eq!(implementation.time_ms, Some(5));
    assert!(implementation.has_required_view());
    assert_eq!(
        implementation.views[0].value(),
        json!({"name": "writes", "required": true, "views": {"bus": "WritesView"}, "observer": "p:views"})
    );
    assert_eq!(
        implementation.views[1].value(),
        json!({"name": "all", "required": false})
    );
    // An implementation is no input of a run: a manifest without one decodes as before.
    assert!(
        ManifestFile::decode(HEAD, Path::new("."))
            .unwrap()
            .implementations
            .is_empty()
    );
}

#[test]
fn a_declaration_is_refused_naming_its_key() {
    let base = "[[implementation]]\nname = \"x\"\ncommand = [\"x\"]\ngiven = \"inputs\"\n";
    for (text, expected) in [
        (
            format!("{base}views = []\n"),
            "implementation[0].views: names no view",
        ),
        (
            "[[implementation]]\nname = \"x\"\ngiven = \"inputs\"\nviews = [{ name = \"a\" }]\n"
                .to_owned(),
            "implementation[0].command: missing required key",
        ),
        (
            "[[implementation]]\nname = \"x\"\ncommand = []\ngiven = \"inputs\"\nviews = [{ \
                 name = \"a\" }]\n"
                .to_owned(),
            "implementation[0].command: expected a nonempty array",
        ),
        (
            "[[implementation]]\nname = \"x\"\ncommand = [\"x\"]\ngiven = \"both\"\nviews = [{ \
                 name = \"a\" }]\n"
                .to_owned(),
            "implementation[0].given: `both` is no given",
        ),
        (
            format!("{base}views = [{{ name = \"a\" }}, {{ name = \"a\" }}]\n"),
            "implementation[0].views[1].name: `a` is declared twice",
        ),
        (
            format!("{base}views = [{{ name = \"a\", required = \"yes\" }}]\n"),
            "implementation[0].views[0].required: expected a boolean",
        ),
        (
            format!("{base}views = [{{ name = \"a\", compare = [] }}]\n"),
            "implementation[0].views[0].compare: names no cell",
        ),
        (
            format!("{base}views = [{{ name = \"a\", bus = \"WritesView\" }}]\n"),
            "implementation[0].views[0].bus: unknown key",
        ),
        (
            format!("{base}views = [{{ name = \"a\" }}]\nfiles = 1\n"),
            "implementation[0].files: unknown key",
        ),
        (
            format!("{base}views = [{{ name = \"a\" }}]\n\n{base}views = [{{ name = \"a\" }}]\n"),
            "implementation[1].name: `x` is declared twice",
        ),
    ] {
        let error = error(&text);
        assert!(error.starts_with(expected), "{text}\n{error}");
    }
}

#[test]
fn kink_flow_refuses_compare_without_a_vocabulary() {
    let manifest = decoded(ONE).unwrap();
    let document = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(document["schema"], COMPARE_SCHEMA);
    assert_eq!(document["refusal"]["reason"], "unsupported-front-end");
    assert_eq!(compare_status(&document), EXIT_UNASKED);
}

#[test]
fn an_answer_is_read_by_the_protocol() {
    let ended = Asked {
        observe: false,
        end_view: true,
    };
    let answer = |end: StatedEnd, cells: Option<Value>| Stated {
        end,
        cells,
        observations: None,
        metrics: None,
        readings: Default::default(),
        picks: Default::default(),
        assumes: Default::default(),
        class: None,
    };
    assert_eq!(
        read_answer(
            br#"{"end": "stopped", "readings": [], "cells": {"pc": 1}}"#,
            ended
        ),
        Ok(answer(
            StatedEnd::Ended(EndWord::Stopped),
            Some(json!({"pc": 1}))
        ))
    );
    assert_eq!(
        read_answer(
            b" {\"end\": \"final\", \"readings\": [], \"cells\": {}}\n",
            ended
        ),
        Ok(answer(StatedEnd::Ended(EndWord::Final), Some(json!({}))))
    );
    assert_eq!(
        read_answer(
            br#"{"end": "could-not-apply", "readings": [], "reason": "late request"}"#,
            ended
        ),
        Ok(answer(
            StatedEnd::CouldNotApply("late request".into()),
            None
        ))
    );
    for (bytes, expected) in [
        (&b"not json"[..], "stdout is not one JSON document"),
        (b"[]", "the answer is not a JSON object"),
        (
            b"{\"end\": \"final\", \"readings\": []}",
            "a `final` answer states its end's `cells`",
        ),
        (
            b"{\"end\": \"final\", \"readings\": [], \"cells\": {}, \"rule\": \"x\"}",
            "the answer has the key `rule`",
        ),
        (
            b"{\"end\": \"stopped\", \"readings\": [], \"cells\": {}, \"reason\": \"x\"}",
            "a `stopped` answer gives no `reason`",
        ),
        (
            b"{\"end\": \"could-not-apply\", \"readings\": []}",
            "a `could-not-apply` answer gives its",
        ),
        (
            b"{\"end\": \"could-not-apply\", \"readings\": [], \"reason\": \"x\", \"cells\": {}}",
            "a `could-not-apply` answer states no `cells`",
        ),
        (
            b"{\"end\": \"stuck\", \"readings\": [], \"cells\": {}}",
            "`end` is `stuck`",
        ),
        (
            b"{\"end\": \"final\", \"readings\": [], \"cells\": 1}",
            "`cells` is not a JSON object",
        ),
    ] {
        let failure = read_answer(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
}

#[test]
fn only_a_required_view_decides_the_status() {
    let view = |required: bool, verdict: &str, status: Value| json!({"required": required, "verdict": verdict, "status": status});
    let row = |views: Vec<Value>, failure: Value, required: bool| json!({"views": views, "failure": failure, "required": required});
    for (row, status) in [
        (
            row(vec![view(true, "equal", Value::Null)], Value::Null, true),
            EXIT_YES,
        ),
        (
            row(
                vec![
                    view(true, "equal", Value::Null),
                    view(false, "different", Value::Null),
                ],
                Value::Null,
                true,
            ),
            EXIT_YES,
        ),
        (
            row(
                vec![view(true, "different", Value::Null)],
                Value::Null,
                true,
            ),
            EXIT_NO,
        ),
        // Projections D6: an implementation that does not apply a program disagrees on it.
        (
            row(
                vec![view(true, "could-not-apply", Value::Null)],
                Value::Null,
                true,
            ),
            EXIT_NO,
        ),
        // Projections D1: a crash its acceptance views judge decides them; its failure counts
        // only where some required view has no verdict.
        (
            row(
                vec![view(true, "different", Value::Null)],
                json!({"kind": "exit", "decided": true}),
                true,
            ),
            EXIT_NO,
        ),
        (
            row(
                vec![view(true, "different", Value::Null)],
                json!({"kind": "exit", "decided": false}),
                true,
            ),
            EXIT_UNASKED,
        ),
        (
            row(
                vec![view(true, "not-compared", json!(3))],
                Value::Null,
                true,
            ),
            EXIT_UNANSWERED,
        ),
        (
            row(
                vec![view(true, "not-compared", json!(2))],
                Value::Null,
                true,
            ),
            EXIT_UNASKED,
        ),
        (
            row(
                vec![view(false, "not-compared", json!(2))],
                Value::Null,
                false,
            ),
            EXIT_YES,
        ),
        (row(vec![], json!({"kind": "exit"}), true), EXIT_UNASKED),
        (
            row(vec![], json!({"kind": "timeout"}), true),
            EXIT_UNANSWERED,
        ),
        (row(vec![], json!({"kind": "exit"}), false), EXIT_YES),
    ] {
        assert_eq!(row_status(&row), status, "{row}");
    }
}

// ---- trace views ----

const OBSERVE: &str = "[[observe.point]]\nname = \"ticks\"\nbefore = [\"CALC.tick\"]\nstutter \
                           = \"count\"\ncells = [\"n\"]\n\n[[observe.log]]\nname = \
                           \"writes\"\ncell = \"bus\"\nat = [\"ticks\"]\n\n";

/// An implementation `fake` with the views `views`.
fn second(views: &str) -> ImplementationSection {
    decoded(&format!(
        "{OBSERVE}[[implementation]]\nname = \"fake\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
             [{views}]\n"
    ))
    .unwrap()
    .implementations
    .remove(0)
}

const TICKS: &str = "{ name = \"ticks\", channels = [\"ticks\"], required = true }";
const BOTH: &str = "{ name = \"both\", channels = [\"writes\", \"ticks\"], required = true }";
const END: &str = "{ name = \"end\", required = true }";

/// A front end whose every answer is given: the shapes it asks, its comparison of an end
/// view and its comparison of the trace views.
struct Mock {
    shapes: Result<Vec<Value>, String>,
    end: Judged,
    trace: Result<TraceAnswer, String>,
}

impl Mock {
    fn judging(judged: Vec<TraceJudged>) -> Self {
        Self {
            shapes: Ok(Vec::new()),
            end: Judged::Equal {
                omitted: Vec::new(),
                compared_cells: 2,
            },
            trace: Ok(TraceAnswer::Judged(judged)),
        }
    }
}

impl Vocabulary for Mock {
    fn check(&self, _: &ImplementationSection) -> Result<(), String> {
        Ok(())
    }
    fn start(&self, _: &Pattern) -> Result<Value, String> {
        unreachable!("no start is asked")
    }
    fn inputs(&self, _: &Program, _: &mut dyn crate::admit::InputFiles) -> Result<Value, String> {
        unreachable!("no inputs are asked")
    }
    fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
        Ok(())
    }
    fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
        Ok(self.end.clone())
    }
    fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
        self.shapes.clone()
    }
    fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
        self.trace.clone()
    }
}

/// The definition's values of the channel `name`: `elements` elements, ended by `end`.
fn channel(name: &str, elements: u64, end: ChannelEnd) -> ChannelValues {
    ChannelValues {
        name: name.to_owned(),
        elements: (0..elements)
            .map(|index| ValueElement {
                element: Element::Evaluated(json!({"n": index})),
                depth: index,
                point: None,
            })
            .collect(),
        end,
    }
}

fn open(opening: Opening) -> ChannelEnd {
    ChannelEnd::Open(Opened {
        opening,
        reason: "the path was cut by a bound".to_owned(),
    })
}

const CLOSED: ChannelEnd = ChannelEnd::Closed(Closure::End);

fn asked(channels: &[(&str, u64)]) -> Vec<AskedChannel> {
    channels
        .iter()
        .map(|(name, positions)| AskedChannel {
            name: (*name).to_owned(),
            positions: *positions,
        })
        .collect()
}

fn agreed(channel: &str, elements: u64, reach: TraceReach) -> ChannelAgreed {
    ChannelAgreed {
        channel: channel.to_owned(),
        elements,
        reach,
    }
}

fn bounded(implementation: Option<&str>) -> TraceReach {
    TraceReach::Bounded {
        implementation: implementation.map(str::to_owned),
    }
}

/// The row of the trace view `ticks` for the front end's `agreement` of its one channel,
/// against a definition that holds `held` elements ended by `end`, and the status it gives
/// its (implementation, program) row as a required view.
fn ticks_row(
    held: u64,
    end: ChannelEnd,
    positions: u64,
    judged: TraceJudged,
) -> Result<(Value, u8), String> {
    let implementation = second(TICKS);
    let row = judged_row(
        &implementation.views[0],
        judged,
        &asked(&[("ticks", positions)]),
        &[channel("ticks", held, end)],
    )?;
    let status = row_status(&json!({"views": [row], "failure": null, "required": true}));
    Ok((row, status))
}

fn difference() -> TraceDifference {
    TraceDifference {
        channel: "ticks".to_owned(),
        kind: "value".to_owned(),
        index: 3,
        path: Some("acc".to_owned()),
        definition: json!({"element": {"n": -1, "acc": 3}, "rule": "crate::spin",
                               "side": "before", "steps": 3}),
        implementation: json!({"element": {"n": -1, "acc": 5}, "count": 3}),
    }
}

/// The status table of a trace view: which verdict the front end's comparison gives, and
/// what a required view of it decides.
#[test]
fn a_trace_view_has_the_verdict_its_agreement_reaches() {
    // Both sides close after the same elements: `equal`.
    let (row, status) = ticks_row(
        6,
        CLOSED,
        7,
        TraceJudged::Agree(vec![agreed("ticks", 6, TraceReach::Closed)]),
    )
    .unwrap();
    assert_eq!((row["verdict"].as_str(), status), (Some("equal"), EXIT_YES));
    assert_eq!(row["horizon"], Value::Null);
    assert_eq!(row["correspondence"], "implementation-claim");
    // END against END with no element is a compared position: `equal`.
    let (row, status) = ticks_row(
        0,
        CLOSED,
        1,
        TraceJudged::Agree(vec![agreed("ticks", 0, TraceReach::Closed)]),
    )
    .unwrap();
    assert_eq!((row["verdict"].as_str(), status), (Some("equal"), EXIT_YES));

    // The definition's run is cut after 6 elements, and the answer agrees with all 6:
    // agreement up to the definition's horizon, which passes, and is not `equal`.
    for implementation in [Some("the requested positions"), None] {
        let (row, status) = ticks_row(
            6,
            open(Opening::Bound),
            6,
            TraceJudged::Agree(vec![agreed("ticks", 6, bounded(implementation))]),
        )
        .unwrap();
        assert_eq!(
            (row["verdict"].as_str(), status),
            (Some("agree-up-to"), EXIT_YES)
        );
        assert_eq!(
            row["horizon"],
            json!({"ticks": {"elements": 6, "limited_by": "definition",
                                 "definition": "bound", "implementation": implementation}})
        );
        assert_eq!(
            row["detail"],
            "`ticks` 6 elements agree, then the definition's run is cut (bound); nothing \
                 past it is compared"
        );
    }

    // The answer stops after 2 of the 6 positions asked: the question is left open, so a
    // required view is unanswered. An implementation that answers one element does not pass.
    let (row, status) = ticks_row(
        6,
        open(Opening::Bound),
        6,
        TraceJudged::Agree(vec![agreed("ticks", 2, bounded(Some("its own budget")))]),
    )
    .unwrap();
    assert_eq!(
        (row["verdict"].as_str(), status),
        (Some("agree-up-to"), EXIT_UNANSWERED)
    );
    assert_eq!(
        row["horizon"]["ticks"],
        json!({"elements": 2, "limited_by": "implementation", "definition": null,
                   "implementation": "its own budget"})
    );
    // The same of a definition that closes: the answer is open at the closure's position.
    let (row, status) = ticks_row(
        6,
        CLOSED,
        7,
        TraceJudged::Agree(vec![agreed("ticks", 6, bounded(Some("the positions")))]),
    )
    .unwrap();
    assert_eq!(
        (row["verdict"].as_str(), status),
        (Some("agree-up-to"), EXIT_UNANSWERED)
    );
    assert_eq!(row["horizon"]["ticks"]["limited_by"], "implementation");

    // No element compared and nothing closed: a comparison of nothing is no agreement.
    for (held, implementation) in [(0, None), (6, Some("it stated nothing"))] {
        let (row, status) = ticks_row(
            held,
            open(Opening::Bound),
            held,
            TraceJudged::Agree(vec![agreed("ticks", 0, bounded(implementation))]),
        )
        .unwrap();
        assert_eq!(
            (row["verdict"].as_str(), row["reason"].as_str(), status),
            (
                Some("not-compared"),
                Some("observed-nothing"),
                EXIT_UNANSWERED
            )
        );
        assert_eq!(row["horizon"], Value::Null);
    }

    // A difference: `different`, with the `kink-trace/1` document.
    let (row, status) = ticks_row(
        6,
        open(Opening::Bound),
        6,
        TraceJudged::Different(difference()),
    )
    .unwrap();
    assert_eq!(
        (row["verdict"].as_str(), status),
        (Some("different"), EXIT_NO)
    );
    assert_eq!(
        row["difference"],
        json!({"format": "kink-trace/1", "channel": "ticks", "kind": "value", "index": 3,
                   "path": "acc",
                   "definition": {"element": {"n": -1, "acc": 3}, "rule": "crate::spin",
                                  "side": "before", "steps": 3},
                   "implementation": {"element": {"n": -1, "acc": 5}, "count": 3},
                   "correspondence": "implementation-claim"})
    );

    // An element that is not decided: `not-compared` (`undecided`).
    let (row, status) = ticks_row(
        6,
        open(Opening::Bound),
        6,
        TraceJudged::Undecided("`ticks` element 2 of the definition is undecided".to_owned()),
    )
    .unwrap();
    assert_eq!(
        (row["verdict"].as_str(), row["reason"].as_str(), status),
        (Some("not-compared"), Some("undecided"), EXIT_UNANSWERED)
    );
}

/// Agreement up to a horizon is never spelled `equal`, whatever the front end says: a
/// closure the definition's channel does not have is refused, and so is every other
/// comparison that is none of the view against the definition's values.
#[test]
fn a_front_end_cannot_close_what_the_definition_leaves_open() {
    for (held, end, judged, expected) in [
        (
            6,
            open(Opening::Bound),
            TraceJudged::Agree(vec![agreed("ticks", 6, TraceReach::Closed)]),
            "the definition's channel is not closed there",
        ),
        // Closed by a cycle is read as open: no `equal` either.
        (
            6,
            ChannelEnd::Closed(Closure::Cycle),
            TraceJudged::Agree(vec![agreed("ticks", 6, TraceReach::Closed)]),
            "the definition's channel is not closed there",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Agree(vec![agreed("ticks", 5, TraceReach::Closed)]),
            "the definition's channel is not closed there",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Agree(vec![agreed("ticks", 7, bounded(Some("x")))]),
            "the definition's channel holds 6",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Agree(vec![agreed("ticks", 3, bounded(None))]),
            "neither side's channel is open",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Agree(vec![agreed("writes", 6, TraceReach::Closed)]),
            "not one per channel of the view",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Agree(Vec::new()),
            "not one per channel of the view",
        ),
        (
            6,
            CLOSED,
            TraceJudged::Different(TraceDifference {
                channel: "writes".to_owned(),
                ..difference()
            }),
            "no channel of the view",
        ),
    ] {
        let error = ticks_row(held, end, 7, judged).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
    // A channel closed by a cycle, compared through its elements, is a horizon of the
    // definition's.
    let (row, status) = ticks_row(
        6,
        ChannelEnd::Closed(Closure::Cycle),
        6,
        TraceJudged::Agree(vec![agreed("ticks", 6, bounded(None))]),
    )
    .unwrap();
    assert_eq!(
        (row["verdict"].as_str(), status),
        (Some("agree-up-to"), EXIT_YES)
    );
    assert_eq!(row["horizon"]["ticks"]["definition"], "cycle");
}

/// A view of several channels: `equal` only when each closes; one bounded channel makes it
/// `agree-up-to`, naming that channel alone; and it is compared when some channel was.
#[test]
fn a_view_of_several_channels_names_each_bounded_one() {
    let implementation = second(BOTH);
    let definition = [
        channel("ticks", 6, open(Opening::Bound)),
        channel("writes", 2, CLOSED),
    ];
    let asked = asked(&[("ticks", 6), ("writes", 3)]);
    let row = |judged| judged_row(&implementation.views[0], judged, &asked, &definition);
    let mixed = row(TraceJudged::Agree(vec![
        agreed("writes", 2, TraceReach::Closed),
        agreed("ticks", 6, bounded(None)),
    ]))
    .unwrap();
    assert_eq!(mixed["verdict"], "agree-up-to");
    assert_eq!(
        mixed["horizon"]
            .as_object()
            .unwrap()
            .keys()
            .collect::<Vec<_>>(),
        ["ticks"]
    );
    assert_eq!(mixed["status"], EXIT_YES);
    // One channel short of its positions leaves the view unanswered, the other reaching the
    // definition's horizon.
    let short = row(TraceJudged::Agree(vec![
        agreed("writes", 1, bounded(Some("budget"))),
        agreed("ticks", 6, bounded(None)),
    ]))
    .unwrap();
    assert_eq!(
        (short["verdict"].as_str(), short["status"].as_u64()),
        (Some("agree-up-to"), Some(u64::from(EXIT_UNANSWERED)))
    );
    assert_eq!(
        short["detail"],
        "`writes` 1 element agrees, then the implementation's channel is open (budget) \
             before the 3 positions asked; `ticks` 6 elements agree, then the definition's run \
             is cut (bound); nothing past it is compared"
    );
    // The agreement is in the view's order of channels.
    assert!(
        row(TraceJudged::Agree(vec![
            agreed("ticks", 6, bounded(None)),
            agreed("writes", 2, TraceReach::Closed),
        ]))
        .is_err()
    );
}

#[test]
fn positions_count_the_elements_and_a_closure() {
    let record = json!({"channels": [
            {"name": "ticks", "elements": ["00", "01", null], "closed": null,
             "open": {"index": 3, "opening": "bound", "reason": "cut"}},
            {"name": "writes", "elements": ["00", "01"], "closed": "end", "open": null},
            {"name": "halts", "elements": [], "closed": "undefined", "open": null},
            {"name": "loops", "elements": ["00"], "closed": "cycle", "open": null},
        ], "prefix": true, "crashed": false});
    let names = ["ticks", "writes", "halts", "loops"].map(str::to_owned);
    assert_eq!(
        asked_channels(&record, &names).unwrap(),
        asked(&[("ticks", 3), ("writes", 3), ("halts", 1), ("loops", 1)])
    );
    assert_eq!(
        asked_channels(&record, &["tocks".to_owned()]).unwrap_err(),
        "the baseline's observation record holds no channel `tocks`"
    );
}

/// A request's `observe` is the front end's shapes of the channels the implementation's
/// trace views name, in `[observe]`'s order, each with its positions.
#[test]
fn a_request_asks_for_the_channels_of_the_trace_views() {
    let implementation = second(&format!("{END}, {BOTH}, {TICKS}"));
    let manifest = decoded(OBSERVE).unwrap();
    let channels = traced_channels(&implementation, manifest.observe.as_ref());
    assert_eq!(channels, ["ticks", "writes"]);
    assert!(traced_channels(&second(END), manifest.observe.as_ref()).is_empty());
    let shapes = vec![
        json!({"name": "ticks", "kind": "point", "stutter": "count", "filtered": false,
                   "components": [{"name": "n", "type": "Int"}],
                   "points": {"before": ["CALC.tick"], "after": []}}),
        json!({"name": "writes", "kind": "log", "element": {"type": "Int"}, "at": ["ticks"]}),
    ];
    let mock = |shapes| Mock {
        shapes,
        ..Mock::judging(Vec::new())
    };
    assert_eq!(
        channel_shapes(&mock(Ok(shapes.clone())), &channels).unwrap(),
        shapes
    );
    assert_eq!(
        observe_value(&shapes, &asked(&[("ticks", 6), ("writes", 3)])),
        json!({"channels": [
            {"name": "ticks", "kind": "point", "stutter": "count", "filtered": false,
             "components": [{"name": "n", "type": "Int"}],
             "points": {"before": ["CALC.tick"], "after": []}, "positions": 6},
            {"name": "writes", "kind": "log", "element": {"type": "Int"}, "at": ["ticks"],
             "positions": 3},
        ]})
    );
    // The shapes are the channels asked, in order, and the positions are kink-flow's.
    for wrong in [
        Ok(vec![shapes[0].clone()]),
        Ok(vec![shapes[1].clone(), shapes[0].clone()]),
        Ok(vec![
            json!({"name": "ticks", "positions": 1}),
            shapes[1].clone(),
        ]),
        Err("no document form".to_owned()),
    ] {
        assert!(channel_shapes(&mock(wrong), &channels).is_err());
    }
}

const PROGRAM: &str = "[[program]]\nid = \"p\"\ntext = \"1 + 2\"\n\n";

/// A request names the protocol and holds `observe` where it asks for traces; it names no
/// program, since no answer may depend on the corpus's name for it. Its cached answer's record
/// names the protocol too.
#[test]
fn a_request_and_its_cache_record_name_the_protocol() {
    let manifest = decoded(&format!("{PROGRAM}{ONE}")).unwrap();
    let (program, implementation) = (&manifest.programs[0], &manifest.implementations[0]);
    let start = Ok(json!({"pc": 0}));
    let typed = json!({"n": 3});
    let request = |observe| {
        request(
            &manifest,
            program,
            implementation,
            &typed,
            Some(&start),
            observe,
            None,
        )
        .map(|request| canonical_json(&request))
    };
    assert_eq!(
        request(None).unwrap(),
        r#"{"inputs":{"n":3},"protocol":"kink-implementation/6","start":{"pc":0}}"#
    );
    assert_eq!(
        request(Some(json!({"channels": []}))).unwrap(),
        r#"{"inputs":{"n":3},"observe":{"channels":[]},"protocol":"kink-implementation/6","start":{"pc":0}}"#
    );
    let key = AnswerKey::new(implementation, "aa", "bb");
    assert_eq!(
        canonical_json(&key.record),
        r#"{"command":["bin/cpu","--kink"],"identity_sha256":"aa","protocol":"kink-implementation/6","request_sha256":"bb","version":"kink-flow/implementation-answer/v1"}"#
    );
    assert_eq!(key.name, digest(canonical_json(&key.record).as_bytes()));
}

/// An answer may say that the run spent the implementation's own budget (`exhausted`, with its
/// reason and nothing else): a failure of kind `exhausted`, status 3, never an answer compared.
#[test]
fn an_answer_may_say_the_budget_is_exhausted() {
    let ended = Asked {
        observe: false,
        end_view: false,
    };
    let failure = read_answer(
        br#"{"end": "exhausted", "readings": [], "reason": "out of fuel after 1000 steps"}"#,
        ended,
    )
    .unwrap_err();
    assert_eq!(
        (failure.kind, failure.detail.as_str()),
        (EXHAUSTED, "out of fuel after 1000 steps")
    );
    assert_eq!(failure.status(), EXIT_UNANSWERED);
    for (bytes, expected) in [
        (
            &br#"{"end": "exhausted", "readings": []}"#[..],
            "an `exhausted` answer gives its `reason`",
        ),
        (
            br#"{"end": "exhausted", "readings": [], "reason": "x", "metrics": {}}"#,
            "an `exhausted` answer states no `metrics`",
        ),
        (
            br#"{"end": "exhausted", "readings": [], "reason": "x", "refused": {"end": "e"}}"#,
            "an `exhausted` answer states no `refused`",
        ),
    ] {
        let failure = read_answer(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
    // A required view of a pair whose run is exhausted is undecided, never a finding.
    let row = json!({"required": true, "views": [],
                         "failure": {"kind": "exhausted", "detail": "x"}});
    assert_eq!(row_status(&row), EXIT_UNANSWERED);
}

/// An answer may be `rejected`, with its own `message` and the definition's refusal it names
/// (`refused`), and states no `cells`; `message` and `refused` belong to a `rejected` answer
/// alone.
#[test]
fn an_answer_may_reject_the_program() {
    let ended = Asked {
        observe: false,
        end_view: true,
    };
    let stated = read_answer(
        br#"{"end": "rejected", "readings": [], "message": "bad", "refused": {"end": "crate::trap", "reason": 1}}"#,
        ended,
    )
    .unwrap();
    assert_eq!(
        stated.end,
        StatedEnd::Rejected {
            message: Some("bad".to_owned()),
            refused: Some(json!({"end": "crate::trap", "reason": 1})),
        }
    );
    assert_eq!(stated.word(), "rejected");
    assert_eq!(
        stated.value(),
        json!({"end": "rejected", "reason": null, "message": "bad",
                   "refused": {"end": "crate::trap", "reason": 1}})
    );
    assert_eq!(
        read_answer(br#"{"end": "rejected", "readings": []}"#, ended)
            .unwrap()
            .end,
        StatedEnd::Rejected {
            message: None,
            refused: None
        }
    );
    for (bytes, expected) in [
        (
            &br#"{"end": "rejected", "readings": [], "cells": {}}"#[..],
            "a `rejected` answer states no `cells`",
        ),
        (
            br#"{"end": "final", "readings": [], "cells": {}, "message": "x"}"#,
            "a `final` answer states no `message`",
        ),
        (
            br#"{"end": "rejected", "readings": [], "refused": {"reason": 1}}"#,
            "`refused` names its `end`",
        ),
        (
            br#"{"end": "rejected", "readings": [], "refused": {"end": "e", "why": 1}}"#,
            "`refused` has the key `why`",
        ),
        (
            br#"{"end": "rejected", "readings": [], "message": 3}"#,
            "`message` is not a string",
        ),
    ] {
        let failure = read_answer(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
}

/// An answer may state counts of its run (`metrics`, projections PJ-21), on any end but
/// `could-not-apply`; its row's answer reports them.
#[test]
fn an_answer_may_state_metrics() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    let stated = read_answer(
        br#"{"end": "final", "readings": [], "metrics": {"bytes": 12}}"#,
        asked,
    )
    .unwrap();
    assert_eq!(
        stated.metrics,
        Some(json!({"bytes": 12}).as_object().unwrap().clone())
    );
    assert_eq!(
        stated.value(),
        json!({"end": "final", "reason": null, "metrics": {"bytes": 12}})
    );
    let rejected = read_answer(
        br#"{"end": "rejected", "readings": [], "metrics": {"bytes": 0}}"#,
        asked,
    )
    .unwrap();
    assert_eq!(rejected.metrics.unwrap()["bytes"], 0);
    // No `metrics`: the row's answer is what it was.
    let plain = read_answer(br#"{"end": "final", "readings": []}"#, asked).unwrap();
    assert_eq!(plain.metrics, None);
    assert_eq!(plain.value(), json!({"end": "final", "reason": null}));
    for (bytes, expected) in [
        (
            &br#"{"end": "could-not-apply", "readings": [], "reason": "no", "metrics": {}}"#[..],
            "a `could-not-apply` answer states no `metrics`",
        ),
        (
            br#"{"end": "final", "readings": [], "metrics": {"bytes": 1.5}}"#,
            "`metrics.bytes` is 1.5, not a metric's value",
        ),
        (
            br#"{"end": "final", "readings": [], "metrics": []}"#,
            "`metrics` is not a JSON object",
        ),
    ] {
        let failure = read_answer(bytes, asked).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
}

/// An answer may say that the implementation is not set up on the host (`unavailable`, with
/// its reason and nothing else): a failure of kind `unavailable`, never an answer.
#[test]
fn an_answer_may_say_the_implementation_is_unavailable() {
    let traced = Asked {
        observe: true,
        end_view: true,
    };
    let failure = read_answer(
        br#"{"end": "unavailable", "readings": [], "reason": "no cc on PATH"}"#,
        traced,
    )
    .unwrap_err();
    assert_eq!(
        (failure.kind, failure.detail.as_str()),
        (UNAVAILABLE, "no cc on PATH")
    );
    assert_eq!(failure.status(), EXIT_UNASKED);
    assert_eq!(
        failure.value(),
        json!({"kind": "unavailable", "detail": "no cc on PATH", "exit_code": null,
                   "stderr": null})
    );
    let ended = Asked {
        observe: false,
        end_view: false,
    };
    for (bytes, expected) in [
        (
            &br#"{"end": "unavailable", "readings": []}"#[..],
            "an `unavailable` answer gives its `reason`",
        ),
        (
            br#"{"end": "unavailable", "readings": [], "reason": " "}"#,
            "an `unavailable` answer gives its `reason`",
        ),
        (
            br#"{"end": "unavailable", "readings": [], "reason": "x", "cells": {}}"#,
            "an `unavailable` answer states no `cells`",
        ),
        (
            br#"{"end": "unavailable", "readings": [], "reason": "x", "metrics": {}}"#,
            "an `unavailable` answer states no `metrics`",
        ),
        (
            br#"{"end": "unavailable", "readings": [], "reason": "x", "message": "m"}"#,
            "an `unavailable` answer states no `message`",
        ),
        (
            br#"{"end": "unavailable", "readings": [], "reason": "x", "why": 1}"#,
            "the answer has the key `why`",
        ),
    ] {
        let failure = read_answer(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
}

/// A view judged by acceptance: equal where both sides accept, or both reject and agree on
/// the parts of the refusal both state; different otherwise, naming both sides; a crash
/// differs where the definition states its acceptance, and has no verdict where it does not.
#[test]
fn a_view_judged_by_acceptance_compares_accept_and_reject() {
    let implementation = second("{ name = \"accepts\", kind = \"accepts\", required = true }");
    let view = &implementation.views[0];
    let ended = stated(StatedEnd::Ended(EndWord::Final), true, false);
    let rejected = |refused: Option<Value>| Stated {
        end: StatedEnd::Rejected {
            message: Some("why".to_owned()),
            refused,
        },
        cells: None,
        observations: None,
        metrics: None,
        readings: Default::default(),
        picks: Default::default(),
        assumes: Default::default(),
        class: None,
    };
    let verdict = |row: &Value| {
        (
            row["verdict"].as_str().unwrap().to_owned(),
            row["difference"].clone(),
        )
    };
    let accepts = |definition: &str, implementation: &str| {
        json!({"format": ACCEPTS_DIFFERENCE_FORMAT, "definition": definition,
                   "implementation": implementation})
    };
    let row = acceptance_row(view, &Acceptance::Accepted, &ended, None);
    assert_eq!(verdict(&row), ("equal".to_owned(), Value::Null));
    assert!(row["distance"].is_null());
    let row = acceptance_row(view, &Acceptance::Accepted, &rejected(None), None);
    assert_eq!(
        verdict(&row),
        ("different".to_owned(), accepts("accepts", "rejects"))
    );
    let row = acceptance_row(view, &Acceptance::Rejected, &ended, None);
    assert_eq!(
        verdict(&row),
        ("different".to_owned(), accepts("rejects", "accepts"))
    );
    let horizon = stated(StatedEnd::Horizon, false, true);
    let row = acceptance_row(view, &Acceptance::Accepted, &horizon, None);
    assert_eq!(
        verdict(&row),
        ("different".to_owned(), accepts("accepts", "horizon"))
    );
    let row = acceptance_row(view, &Acceptance::Rejected, &rejected(None), None);
    assert_eq!(verdict(&row), ("equal".to_owned(), Value::Null));
    // A refusal both state: recorded where it agrees.
    let named = json!({"end": "crate::trap", "reason": 1});
    let agree = (named.clone(), RefusalJudged::Agree);
    let row = acceptance_row(
        view,
        &Acceptance::Rejected,
        &rejected(Some(named.clone())),
        Some(&agree),
    );
    assert_eq!(row["verdict"], "equal");
    assert_eq!(row["refused"], named);
    let differ = (
        named.clone(),
        RefusalJudged::Different(json!({"format": "krs-difference/3", "at": "class"})),
    );
    let row = acceptance_row(
        view,
        &Acceptance::Rejected,
        &rejected(Some(named.clone())),
        Some(&differ),
    );
    assert_eq!(row["verdict"], "different");
    assert_eq!(row["difference"]["at"], "class");
    assert!(row.get("refused").is_none());
    let several = (named.clone(), RefusalJudged::SeveralEnds("some".to_owned()));
    let row = acceptance_row(
        view,
        &Acceptance::Rejected,
        &rejected(Some(named)),
        Some(&several),
    );
    assert_eq!(row["reason"], "several-ends");
    // The definition's acceptance is not known: not compared, for its reason.
    let row = acceptance_row(
        view,
        &Acceptance::NotCompared(NotCompared::Undecided("u".to_owned())),
        &ended,
        None,
    );
    assert_eq!(row["reason"], "undecided");
    // A crash.
    assert_eq!(
        crashed_row(view, &Acceptance::Rejected).map(|row| verdict(&row)),
        Some(("different".to_owned(), accepts("rejects", "crashed")))
    );
    assert!(
        crashed_row(
            view,
            &Acceptance::NotCompared(NotCompared::Undecided("u".to_owned()))
        )
        .is_none()
    );
    // Through answered_rows: an end view of a program the definition refuses at every end is
    // judged so too, and `could-not-apply` keeps its verdict on every view.
    let mixed = second(&format!(
        "{END}, {{ name = \"accepts\", kind = \"accepts\" }}"
    ));
    let mock = Mock::judging(Vec::new());
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["final"]);
    let side = AcceptanceSide {
        silence: None,
        definition: &Acceptance::Rejected,
        refused_everywhere: true,
        refusal_undecided: false,
        refusal: None,
    };
    let rows = answered_rows(
        &mock,
        &mixed,
        &rejected(None),
        Some((&ends, &words)),
        &[],
        None,
        Some(&side),
    )
    .unwrap();
    assert!(
        rows.iter().all(|row| row["verdict"] == "equal"),
        "{rows:#?}"
    );
    let rows = answered_rows(
        &mock,
        &mixed,
        &ended,
        Some((&ends, &words)),
        &[],
        None,
        Some(&side),
    )
    .unwrap();
    assert!(
        rows.iter()
            .all(|row| row["difference"] == accepts("rejects", "accepts")),
        "{rows:#?}"
    );
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::CouldNotApply("no".to_owned()), false, false),
        Some((&ends, &words)),
        &[],
        None,
        Some(&side),
    )
    .unwrap();
    assert!(rows.iter().all(|row| row["verdict"] == "could-not-apply"));
    // Its reason is reported and never recorded.
    let document = json!({"implementations": [{"name": "fake"}],
                              "rows": [{"implementation": "fake", "program": "p",
                                        "request_sha256": "r", "views": rows}]});
    assert!(
        verdict_rows(&document)
            .iter()
            .all(|row| row["reason"].is_null())
    );
}

/// A program the definition rejects before it runs (projections PJ-32) is rejected on the
/// definition's side: its acceptance views and end views are judged by acceptance, a
/// `rejected` answer's `refused` is compared with nothing (the definition states no declared
/// class), and a view left without what it compares (a trace, the start of an
/// implementation given `start`, inputs rejected at `input` with no document) is
/// `not-compared` for `rejected-before-run`, status 0. An unmet statement's views are
/// `definition`, status 2, and say that the program runs nothing.
#[test]
fn a_program_rejected_before_it_runs_is_rejected_on_the_definition_side() {
    let definition = Definition::Rejected {
        stage: RejectedStage::Parse,
    };
    assert_eq!(definition.rejected_before_run(), Some(RejectedStage::Parse));
    assert_eq!(
        definition_acceptance(&definition, &json!({}), true),
        Acceptance::Rejected
    );
    let implementation = second(&format!(
        "{END}, {{ name = \"accepts\", kind = \"accepts\", required = true }}, {TICKS}"
    ));
    let no_trace = NotCompared::RejectedBeforeRun("no run".to_owned());
    let side = AcceptanceSide {
        silence: None,
        definition: &Acceptance::Rejected,
        refused_everywhere: true,
        refusal_undecided: false,
        refusal: None,
    };
    let mock = Mock::judging(Vec::new());
    let verdicts = |stated: &Stated, side: &AcceptanceSide<'_>| {
        answered_rows(
            &mock,
            &implementation,
            stated,
            None,
            &[],
            Some(TraceSide::Not(&no_trace)),
            Some(side),
        )
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["verdict"].as_str().unwrap().to_owned(),
                row["reason"].clone(),
                row["status"].clone(),
            )
        })
        .collect::<Vec<_>>()
    };
    let not_compared = || {
        (
            "not-compared".to_owned(),
            json!("rejected-before-run"),
            json!(0),
        )
    };
    let rejected = |refused: Option<Value>| Stated {
        end: StatedEnd::Rejected {
            message: Some("syntax error".to_owned()),
            refused,
        },
        cells: None,
        observations: None,
        metrics: None,
        readings: Default::default(),
        picks: Default::default(),
        assumes: Default::default(),
        class: None,
    };
    let equal = || ("equal".to_owned(), Value::Null, Value::Null);
    let different = || ("different".to_owned(), Value::Null, Value::Null);
    assert_eq!(
        verdicts(&rejected(None), &side),
        [equal(), equal(), not_compared()]
    );
    assert_eq!(
        verdicts(
            &stated(StatedEnd::Ended(EndWord::Final), true, false),
            &side
        ),
        [different(), different(), not_compared()]
    );
    // An answer naming a declared refused end: the definition states no declared class, so
    // the refusal is compared with nothing, and the row records none.
    let named = json!({"end": "crate::trap", "reason": null});
    assert_eq!(
        verdicts(&rejected(Some(named)), &side),
        [equal(), equal(), not_compared()]
    );
    // A crash disagrees with the definition's rejection (README D1).
    assert_eq!(
        crashed_row(&implementation.views[1], &Acceptance::Rejected).unwrap()["difference"],
        acceptance_difference("rejects", "crashed")
    );
    // No start: an implementation given `start` is not asked, and its required views decide
    // nothing.
    let manifest = decoded(&format!("{PROGRAM}{ONE}")).unwrap();
    let start = Err(no_start(RejectedStage::Parse));
    let reason = request(
        &manifest,
        &manifest.programs[0],
        &manifest.implementations[0],
        &json!({}),
        Some(&start),
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(
        (reason.reason(), reason.status()),
        ("rejected-before-run", EXIT_YES)
    );
    assert!(reason.detail().contains("no start"), "{}", reason.detail());
    let row = json!({"views": not_compared_rows(&manifest.implementations[0], &reason),
                         "failure": null, "required": true});
    assert_eq!(row_status(&row), EXIT_YES);
    // Inputs with no document: the definition's own rejection at `input`, else the front
    // end's fault as before.
    assert_eq!(
        no_inputs(Some(RejectedStage::Input), "bad value").reason(),
        "rejected-before-run"
    );
    for rejected in [Some(RejectedStage::Parse), None] {
        let reason = no_inputs(rejected, "bad value");
        assert_eq!(
            (reason.reason(), reason.status()),
            ("unreadable", EXIT_UNASKED)
        );
    }
    // An unmet statement: nothing is asked, and the corpus or the grammar must change.
    let rows = definition_rows(
        &manifest.implementations[0],
        ResultClass::Accepted.as_str(),
        Some("admission admits it"),
    );
    assert!(
        rows.iter().all(|row| row["reason"] == "definition"
            && row["status"] == EXIT_UNASKED
            && row["detail"].as_str().unwrap().contains("it runs nothing")),
        "{rows:#?}"
    );
}

/// FX1 (PJ-02), re-pinned by kink R1-UNDEF-REVERT: an undefined step's pre-step configuration is
/// one of the run's ends, so a program row's `ends` list it and `undefined_steps` is a fact of
/// the run that no acceptance reads. A definition whose listed ends are all `finished` accepts
/// the program, an undefined step or not, and an acceptance view calls a `rejected` answer
/// `different`; one that rejects at every listed end rejects. Under kink27 R1-UNDEF the step was
/// no end, missing from `ends`, and the definition was not known to accept.
#[test]
fn a_definition_reads_its_acceptance_from_its_ends_alone_beside_an_undefined_step() {
    let definition = Definition::Ends {
        ends: BTreeSet::new(),
        observable_ends: BTreeSet::new(),
        words: BTreeSet::from([EndWord::Final.as_str()]),
        refused: false,
    };
    let row = |declared: &str, undefined: bool| {
        let mut row = json!({"class": "comparable", "ends": [{"declared": declared}]});
        if undefined {
            row["undefined_steps"] = json!(true);
        }
        row
    };
    assert_eq!(
        definition_acceptance(&definition, &row("finished", false), true),
        Acceptance::Accepted
    );
    let accepted = definition_acceptance(&definition, &row("finished", true), true);
    assert_eq!(accepted, Acceptance::Accepted);
    assert_eq!(
        definition_acceptance(&definition, &row("refused", true), true),
        Acceptance::Rejected
    );
    // The acceptance view: a `rejected` answer against it is a difference.
    let implementation = second(&format!(
        "{END}, {{ name = \"accepts\", kind = \"accepts\", required = true }}, {TICKS}"
    ));
    let side = AcceptanceSide {
        silence: None,
        definition: &accepted,
        refused_everywhere: false,
        refusal_undecided: false,
        refusal: None,
    };
    let rejected = Stated {
        end: StatedEnd::Rejected {
            message: Some("syntax error".to_owned()),
            refused: None,
        },
        cells: None,
        observations: None,
        metrics: None,
        readings: Default::default(),
        picks: Default::default(),
        assumes: Default::default(),
        class: None,
    };
    let no_trace = NotCompared::RejectedBeforeRun("no run".to_owned());
    let rows = answered_rows(
        &Mock::judging(Vec::new()),
        &implementation,
        &rejected,
        None,
        &[],
        Some(TraceSide::Not(&no_trace)),
        Some(&side),
    )
    .unwrap();
    assert_eq!(rows[1]["verdict"], json!("different"), "{rows:#?}");
}

#[test]
fn an_answer_is_read_by_what_its_request_asked() {
    let traced = Asked {
        observe: true,
        end_view: false,
    };
    let both = Asked {
        observe: true,
        end_view: true,
    };
    let ended = Asked {
        observe: false,
        end_view: true,
    };
    let observations = json!({"schema": "krs-observations/1", "channels": []});
    assert_eq!(
            read_answer(
                br#"{"end": "horizon", "readings": [], "observations": {"schema": "krs-observations/1", "channels": []}}"#,
                traced
            ),
            Ok(Stated {
                end: StatedEnd::Horizon,
                cells: None,
                observations: Some(observations.clone()),
                metrics: None,
                readings: Default::default(),
                picks: Default::default(),
                assumes: Default::default(),
                class: None,
            })
        );
    assert_eq!(
            read_answer(
                br#"{"end": "final", "readings": [], "cells": {"pc": 1}, "observations": {"schema": "krs-observations/1", "channels": []}}"#,
                both
            ),
            Ok(Stated {
                end: StatedEnd::Ended(EndWord::Final),
                cells: Some(json!({"pc": 1})),
                observations: Some(observations),
                metrics: None,
                readings: Default::default(),
                picks: Default::default(),
                assumes: Default::default(),
                class: None,
            })
        );
    // Without an end view the end's cells may be left out.
    assert!(
        read_answer(
            br#"{"end": "stopped", "readings": [], "observations": {}}"#,
            traced
        )
        .is_ok_and(|stated| stated.cells.is_none())
    );
    // A request without `observe` is answered without `observations`.
    assert_eq!(
        read_answer(br#"{"end": "stopped", "readings": [], "cells": {}}"#, ended),
        Ok(Stated {
            end: StatedEnd::Ended(EndWord::Stopped),
            cells: Some(json!({})),
            observations: None,
            metrics: None,
            readings: Default::default(),
            picks: Default::default(),
            assumes: Default::default(),
            class: None,
        })
    );
    assert_eq!(
        read_answer(
            br#"{"end": "could-not-apply", "readings": [], "reason": "late"}"#,
            both
        ),
        Ok(Stated {
            end: StatedEnd::CouldNotApply("late".to_owned()),
            cells: None,
            observations: None,
            metrics: None,
            readings: Default::default(),
            picks: Default::default(),
            assumes: Default::default(),
            class: None,
        })
    );
    for (bytes, asked, expected) in [
        (
            &br#"{"end": "final", "readings": [], "cells": {}}"#[..],
            both,
            "a `final` answer to a request with `observe` states its `observations`",
        ),
        (
            br#"{"end": "horizon", "readings": []}"#,
            traced,
            "a `horizon` answer to a request with `observe` states its `observations`",
        ),
        (
            br#"{"end": "final", "readings": [], "observations": {}}"#,
            both,
            "a `final` answer states its end's `cells`",
        ),
        (
            br#"{"end": "horizon", "readings": [], "cells": {}, "observations": {}}"#,
            both,
            "a `horizon` answer states no `cells`",
        ),
        (
            br#"{"end": "final", "readings": [], "cells": {}, "observations": {}}"#,
            ended,
            "the answer states `observations`, and the request has no `observe`",
        ),
        (
            br#"{"end": "horizon", "readings": []}"#,
            ended,
            "`end` is `horizon`, and the request has no `observe`",
        ),
        (
            br#"{"end": "final", "readings": [], "cells": {}, "observations": []}"#,
            both,
            "`observations` is not a JSON object",
        ),
        (
            br#"{"end": "could-not-apply", "readings": [], "reason": "x", "observations": {}}"#,
            both,
            "a `could-not-apply` answer states no `observations`",
        ),
        (
            br#"{"end": "final", "readings": [], "cells": {}, "observations": {}, "rule": 1}"#,
            both,
            "the answer has the key `rule`",
        ),
        (
            br#"{"end": "stuck", "readings": [], "observations": {}}"#,
            traced,
            "`end` is `stuck`",
        ),
    ] {
        let failure = read_answer(bytes, asked).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
}

/// An answer that leaves a requested channel out is malformed: it is never a comparison of
/// the channels it does state.
#[test]
fn a_missing_requested_channel_is_malformed() {
    let asked = asked(&[("ticks", 6), ("writes", 3)]);
    let named = |names: &[&str]| json!({"channels": names.iter().map(|name| json!({"name": name})).collect::<Vec<_>>()});
    assert_eq!(
        stated_channels(&named(&["writes", "ticks"]), &asked),
        Ok(())
    );
    for (observations, expected) in [
        (
            named(&["ticks"]),
            "no channel `writes`, which the request asked for",
        ),
        (
            named(&[]),
            "no channel `ticks`, which the request asked for",
        ),
        (
            named(&["ticks", "writes", "tocks"]),
            "`channels[2]` is `tocks`, a channel the request did not ask for",
        ),
        (
            named(&["ticks", "ticks", "writes"]),
            "`channels[1]`: `ticks` is stated twice",
        ),
        (json!({}), "`channels` is not an array"),
        (
            json!({"channels": [{"kind": "point"}]}),
            "`channels[0]` is no object with a `name` string",
        ),
    ] {
        assert_eq!(
            stated_channels(&observations, &asked).unwrap_err(),
            expected
        );
    }
    // What the front end finds malformed in the record is the run's failure too, and a
    // front end that compares another number of views than declared fails the command.
    let implementation = second(TICKS);
    let definition = [channel("ticks", 6, CLOSED)];
    let observations = named(&["ticks"]);
    let question = TraceQuestion {
        implementation: &implementation,
        channels: &asked[..1],
        observations: &observations,
        definition: &definition,
    };
    let mock = |trace| Mock {
        trace,
        ..Mock::judging(Vec::new())
    };
    assert_eq!(
        judge_trace(
            &mock(Ok(TraceAnswer::Malformed(
                "channels[0].elements[1].value.n: expected an Int".to_owned()
            ))),
            &question
        ),
        Ok(Err(
            "channels[0].elements[1].value.n: expected an Int".to_owned()
        ))
    );
    assert!(judge_trace(&mock(Ok(TraceAnswer::Judged(Vec::new()))), &question).is_err());
    assert!(judge_trace(&mock(Err("no definition".to_owned())), &question).is_err());
}

fn stated(end: StatedEnd, cells: bool, observations: bool) -> Stated {
    Stated {
        end,
        cells: cells.then(|| json!({"pc": 1})),
        observations: observations.then(|| json!({"channels": [{"name": "ticks"}]})),
        metrics: None,
        readings: Default::default(),
        picks: Default::default(),
        assumes: Default::default(),
        class: None,
    }
}

/// The rows of an answer, view by view: a trace view by the front
/// end's comparison, an end view by the definition's ends, or `no-end` on a program whose
/// baseline has none, where a required trace view carries the requirement (status 0) and
/// nothing else does (status 3).
#[test]
fn an_answer_has_one_row_per_view_of_either_kind() {
    let mock = Mock::judging(Vec::new());
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["final"]);
    let definition = [channel("ticks", 6, open(Opening::Bound))];
    let asked = asked(&[("ticks", 6)]);
    let side = || {
        Some(TraceSide::Judged {
            judged: vec![TraceJudged::Agree(vec![agreed("ticks", 6, bounded(None))])],
            asked: &asked,
            definition: &definition,
        })
    };
    let verdicts = |rows: &[Value]| {
        rows.iter()
            .map(|row| {
                (
                    row["verdict"].as_str().unwrap().to_owned(),
                    row["reason"].as_str().map(str::to_owned),
                    row["status"].as_u64(),
                )
            })
            .collect::<Vec<_>>()
    };
    let status =
        |rows: &[Value]| row_status(&json!({"views": rows, "failure": null, "required": true}));

    // A program that never ends: the end view has no end, the trace view carries it.
    let mixed = second(&format!("{END}, {TICKS}"));
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::Horizon, false, true),
        None,
        &[],
        side(),
        None,
    )
    .unwrap();
    assert_eq!(
        verdicts(&rows),
        [
            (
                "not-compared".to_owned(),
                Some("no-end".to_owned()),
                Some(0)
            ),
            ("agree-up-to".to_owned(), None, Some(0)),
        ]
    );
    assert_eq!(status(&rows), EXIT_YES);
    assert!(rows[0].get("correspondence").is_none() && rows[0].get("horizon").is_none());

    // The same where the trace view is only reported: nothing required carries the program.
    let reported = second(&format!(
        "{END}, {{ name = \"ticks\", channels = [\"ticks\"] }}"
    ));
    let rows = answered_rows(
        &mock,
        &reported,
        &stated(StatedEnd::Horizon, false, true),
        None,
        &[],
        side(),
        None,
    )
    .unwrap();
    assert_eq!(rows[0]["reason"], "no-end");
    assert_eq!(status(&rows), EXIT_UNANSWERED);
    assert_eq!(
        status(&not_compared_rows(&second(END), &no_end(&second(END)))),
        EXIT_UNANSWERED
    );

    // A program that ends, answered with `horizon`: the end view differs in its end's word.
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::Horizon, false, true),
        Some((&ends, &words)),
        &[],
        side(),
        None,
    )
    .unwrap();
    assert_eq!(
        rows[0]["difference"],
        json!({"format": "kink-end/1", "at": "end", "definition": "final",
                   "implementation": "horizon"})
    );
    assert_eq!(status(&rows), EXIT_NO);

    // It ends as the definition does: the end view is the front end's, the trace view too.
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::Ended(EndWord::Final), true, true),
        Some((&ends, &words)),
        &[],
        side(),
        None,
    )
    .unwrap();
    assert_eq!(
        verdicts(&rows),
        [
            ("equal".to_owned(), None, None),
            ("agree-up-to".to_owned(), None, Some(0)),
        ]
    );

    // The baseline has several paths: the trace view is not compared, the end view is.
    let several = NotCompared::SeveralPaths(SEVERAL_PATHS.to_owned());
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::Ended(EndWord::Final), true, false),
        Some((&ends, &words)),
        &[],
        Some(TraceSide::Not(&several)),
        None,
    )
    .unwrap();
    assert_eq!(
        verdicts(&rows),
        [
            ("equal".to_owned(), None, None),
            (
                "not-compared".to_owned(),
                Some("several-paths".to_owned()),
                Some(3)
            ),
        ]
    );
    assert_eq!(rows[1]["correspondence"], "implementation-claim");
    assert_eq!(status(&rows), EXIT_UNANSWERED);

    // It declined the program: every view says so, in its words.
    let rows = answered_rows(
        &mock,
        &mixed,
        &stated(StatedEnd::CouldNotApply("late".to_owned()), false, false),
        None,
        &[],
        None,
        None,
    )
    .unwrap();
    assert!(
        rows.iter()
            .all(|row| row["verdict"] == "could-not-apply" && row["detail"] == "late")
    );
    // Projections D6: a disagreement with a reason.
    assert_eq!(status(&rows), EXIT_NO);

    // A trace view the front end did not compare fails the command.
    assert!(
        answered_rows(
            &mock,
            &mixed,
            &stated(StatedEnd::Horizon, false, true),
            None,
            &[],
            None,
            None
        )
        .is_err()
    );
}

/// An end view whose comparison compares no cell is `not-compared` (`compared-nothing`,
/// status 2), under any front end, never an agreement on nothing; a difference the front end
/// names on no cell stays one, and a word difference stays one with its distance uncounted.
#[test]
fn an_end_view_that_compares_no_cell_is_not_compared() {
    let implementation = second(END);
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["final"]);
    let end_row = |end: Judged, stated: &Stated| {
        let mock = Mock {
            end,
            ..Mock::judging(Vec::new())
        };
        end_view_row(
            &mock,
            &implementation,
            &implementation.views[0],
            stated,
            (&ends, &words),
            &[],
            None,
        )
        .unwrap()
    };
    let nothing = Judged::Equal {
        omitted: Vec::new(),
        compared_cells: 0,
    };
    let ended = stated(StatedEnd::Ended(EndWord::Final), true, false);
    let row = end_row(nothing.clone(), &ended);
    assert_eq!(row["verdict"], "not-compared", "{row:#}");
    assert_eq!(row["reason"], "compared-nothing", "{row:#}");
    assert_eq!(row["status"], EXIT_UNASKED, "{row:#}");
    assert!(row["distance"].is_null(), "{row:#}");
    assert!(
        row["detail"]
            .as_str()
            .is_some_and(|detail| detail.starts_with("the view compares no cell")),
        "{row:#}"
    );
    assert_eq!(
        NotCompared::ComparedNothing(String::new()).status(),
        EXIT_UNASKED
    );
    let named = Judged::Different {
        difference: json!({"format": "krs-difference/3"}),
        omitted: Vec::new(),
        distance: Distance {
            differing_cells: 0,
            compared_cells: 0,
        },
    };
    assert_eq!(end_row(named, &ended)["verdict"], "different");
    let stopped = stated(StatedEnd::Ended(EndWord::Stopped), true, false);
    let row = end_row(nothing.clone(), &stopped);
    assert_eq!(row["verdict"], "different", "{row:#}");
    assert_eq!(row["difference"]["format"], "kink-end/1", "{row:#}");
    assert!(row["distance"].is_null(), "{row:#}");

    // Ends of both acceptance kinds: an answer that accepts or rejects in another word is
    // among the definition's outcomes, `not-compared` for the acceptance view's reason;
    // where every end agrees on acceptance, the word still differs.
    let mock = Mock {
        end: nothing,
        ..Mock::judging(Vec::new())
    };
    let judged = |acceptance: &Acceptance, stated: &Stated| {
        end_view_row(
            &mock,
            &implementation,
            &implementation.views[0],
            stated,
            (&ends, &words),
            &[],
            Some(acceptance),
        )
        .unwrap()
    };
    let mixed = Acceptance::NotCompared(NotCompared::SeveralEnds("both".to_owned()));
    let rejected = stated(
        StatedEnd::Rejected {
            message: None,
            refused: None,
        },
        false,
        false,
    );
    for answer in [&stopped, &rejected] {
        let row = judged(&mixed, answer);
        assert_eq!(
            json!([row["verdict"], row["reason"]]),
            json!(["not-compared", "several-ends"]),
            "{row:#}"
        );
    }
    assert_eq!(
        judged(&Acceptance::Accepted, &rejected)["verdict"],
        "different"
    );
    let horizon = stated(StatedEnd::Horizon, false, true);
    assert_eq!(judged(&mixed, &horizon)["verdict"], "different");
}

/// Where the class of an end of the definition's run is not decided, an end view decides only
/// what holds under every class it may have: refused at every end, the view asks whether the
/// answer rejects; otherwise it compares the answer with the ends. A rejection is then among the
/// definition's outcomes (`not-compared`, for the acceptance view's reason, never a word
/// difference), and an agreement of cells with an end that may be a refusal is none, while a
/// difference of cells, or a run that did not end, differs under both. Where some end is decided
/// to be no refusal, the cells' agreement stands. An implementation silent at an incomplete end
/// gives no value whatever the definition's side: `incomplete` on every view.
#[test]
fn an_end_view_beside_an_undecided_class_decides_what_every_class_gives() {
    let implementation = second(&format!(
        "{END}, {{ name = \"accepts\", kind = \"accepts\" }}"
    ));
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["final"]);
    let undecided = Acceptance::NotCompared(NotCompared::Undecided("why".to_owned()));
    let equal = Judged::Equal {
        omitted: Vec::new(),
        compared_cells: 4,
    };
    let different = Judged::Different {
        difference: json!({"format": "krs-difference/3", "cell": "acc"}),
        omitted: Vec::new(),
        distance: Distance {
            differing_cells: 1,
            compared_cells: 4,
        },
    };
    let rows =
        |end: Judged, stated: &Stated, refusal_undecided: bool, silence: Option<&Silence>| {
            let mock = Mock {
                end,
                ..Mock::judging(Vec::new())
            };
            answered_rows(
                &mock,
                &implementation,
                stated,
                Some((&ends, &words)),
                &[],
                None,
                Some(&AcceptanceSide {
                    definition: &undecided,
                    refused_everywhere: false,
                    refusal_undecided,
                    refusal: None,
                    silence,
                }),
            )
            .unwrap()
        };
    let verdicts = |rows: &[Value]| {
        rows.iter()
            .map(|row| json!([row["verdict"], row["reason"]]))
            .collect::<Vec<_>>()
    };
    let not_compared = json!(["not-compared", "undecided"]);
    let ended = stated(StatedEnd::Ended(EndWord::Final), true, false);
    let rejected = stated(
        StatedEnd::Rejected {
            message: None,
            refused: None,
        },
        false,
        false,
    );
    let horizon = stated(StatedEnd::Horizon, false, true);
    for refusal_undecided in [true, false] {
        // A rejection never differs by its word from an end whose class is undecided.
        assert_eq!(
            verdicts(&rows(equal.clone(), &rejected, refusal_undecided, None)),
            [not_compared.clone(), not_compared.clone()]
        );
        // A difference of cells, or no end, differs whatever the class.
        assert_eq!(
            verdicts(&rows(different.clone(), &ended, refusal_undecided, None)),
            [json!(["different", null]), not_compared.clone()]
        );
        assert_eq!(
            verdicts(&rows(equal.clone(), &horizon, refusal_undecided, None))[0],
            json!(["different", null])
        );
    }
    // An agreement of cells stands only where some end is decided to be no refusal.
    assert_eq!(
        verdicts(&rows(equal.clone(), &ended, true, None)),
        [not_compared.clone(), not_compared.clone()]
    );
    assert_eq!(
        verdicts(&rows(equal.clone(), &ended, false, None)),
        [json!(["equal", null]), not_compared]
    );
    // A silent implementation is a gap on every view, whatever the definition's side.
    let silence = Silence {
        definition: None,
        implementation: Some(json!("\"KK-9\"")),
        undecided: Some("why".to_owned()),
    };
    assert_eq!(
        verdicts(&rows(equal, &rejected, true, Some(&silence))),
        [
            json!([INCOMPLETE_VERDICT, null]),
            json!([INCOMPLETE_VERDICT, null])
        ]
    );

    // Which summaries leave it undecided whether the definition refuses at every end.
    let summary = |declared: &str| json!({"declared": declared});
    assert!(refused_everywhere_undecided(&[
        summary("refused"),
        summary("undecided")
    ]));
    assert!(refused_everywhere_undecided(&[summary("overlap")]));
    assert!(!refused_everywhere_undecided(&[
        summary("finished"),
        summary("undecided")
    ]));
    assert!(!refused_everywhere_undecided(&[
        summary("none"),
        summary("undecided")
    ]));
    assert!(!refused_everywhere_undecided(&[summary("refused")]));
    assert!(!refused_everywhere_undecided(&[]));
}

/// Every entry says how far apart the two sides are (README "Verdicts", `distance`), and the
/// summary, the text and the lock count each (implementation, view)'s agreement; neither
/// changes a verdict or a status.
#[test]
fn an_entry_reports_its_distance_and_each_view_its_agreement() {
    let implementation = second(&format!("{END}, {TICKS}"));
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["final"]);
    let end_row = |end: Judged, stated: &Stated| {
        let mock = Mock {
            end,
            ..Mock::judging(Vec::new())
        };
        end_view_row(
            &mock,
            &implementation,
            &implementation.views[0],
            stated,
            (&ends, &words),
            &[],
            None,
        )
        .unwrap()
    };
    let ended = stated(StatedEnd::Ended(EndWord::Final), true, false);
    let equal = Judged::Equal {
        omitted: Vec::new(),
        compared_cells: 4,
    };
    let different = Judged::Different {
        difference: json!({"format": "krs-difference/3", "cell": "acc"}),
        omitted: Vec::new(),
        distance: Distance {
            differing_cells: 3,
            compared_cells: 4,
        },
    };
    let row = end_row(equal.clone(), &ended);
    assert_eq!(row["verdict"], "equal");
    assert_eq!(
        row["distance"],
        json!({"differing_cells": 0, "compared_cells": 4})
    );
    let row = end_row(different.clone(), &ended);
    assert_eq!(row["verdict"], "different");
    assert_eq!(
        row["distance"],
        json!({"differing_cells": 3, "compared_cells": 4})
    );
    // The words differ: the verdict is the word difference, the distance the cells'.
    let stopped = stated(StatedEnd::Ended(EndWord::Stopped), true, false);
    let row = end_row(different, &stopped);
    assert_eq!(row["difference"]["format"], "kink-end/1");
    assert_eq!(
        row["distance"],
        json!({"differing_cells": 3, "compared_cells": 4})
    );
    let row = end_row(equal.clone(), &stopped);
    assert_eq!(row["difference"]["format"], "kink-end/1");
    assert_eq!(
        row["distance"],
        json!({"differing_cells": 0, "compared_cells": 4})
    );
    // No cells to count (a `horizon` answer), or a comparison of them that does not
    // conclude: the distance is uncounted, the verdict the same.
    let row = end_row(equal, &stated(StatedEnd::Horizon, false, true));
    assert_eq!(row["verdict"], "different");
    assert!(row["distance"].is_null());
    let undecided = Judged::NotCompared(NotCompared::Undecided("stopped".to_owned()));
    let row = end_row(undecided.clone(), &stopped);
    assert_eq!(row["verdict"], "different");
    assert!(row["distance"].is_null());
    let row = end_row(undecided, &ended);
    assert_eq!(row["verdict"], "not-compared");
    assert!(row["distance"].is_null());

    // A trace view: the agreeing elements per channel, or where it first differs.
    let (closed, _) = ticks_row(
        4,
        CLOSED,
        5,
        TraceJudged::Agree(vec![agreed("ticks", 4, TraceReach::Closed)]),
    )
    .unwrap();
    assert_eq!(closed["verdict"], "equal");
    assert_eq!(
        closed["distance"],
        json!({"agreeing_elements": {"ticks": 4}})
    );
    let (up_to, _) = ticks_row(
        6,
        open(Opening::Bound),
        6,
        TraceJudged::Agree(vec![agreed("ticks", 6, bounded(None))]),
    )
    .unwrap();
    assert_eq!(up_to["verdict"], "agree-up-to");
    assert_eq!(
        up_to["distance"],
        json!({"agreeing_elements": {"ticks": 6}})
    );
    let (short, _) = ticks_row(
        6,
        open(Opening::Bound),
        6,
        TraceJudged::Agree(vec![agreed("ticks", 2, bounded(Some("nothing")))]),
    )
    .unwrap();
    assert_eq!(short["status"], EXIT_UNANSWERED);
    let (differs, _) = ticks_row(6, CLOSED, 7, TraceJudged::Different(difference())).unwrap();
    assert_eq!(
        differs["distance"],
        json!({"first_difference": {"channel": "ticks", "index": 3}})
    );

    // Per (implementation, view): the programs compared, and those that agree: `equal`, and
    // `agree-up-to` only where every horizon is the definition's.
    let mut not = view_row(&implementation.views[1]);
    not_compared_row(
        &mut not,
        &NotCompared::SeveralPaths(SEVERAL_PATHS.to_owned()),
    );
    let end = |verdict: &str| json!({"view": "end", "required": true, "verdict": verdict});
    let rows = [
        (end("equal"), closed),
        (end("different"), up_to),
        (end("could-not-apply"), short),
        (end("not-compared"), not),
    ]
    .into_iter()
    .enumerate()
    .map(|(index, (end, trace))| {
        json!({"implementation": "fake", "program": format!("p{index}"), "required": true,
                   "request_sha256": "rr", "failure": null, "views": [end, trace]})
    })
    .chain([
        json!({"implementation": "fake", "program": "p4", "required": true,
                       "failure": {"kind": "exit", "detail": "exit 101"}, "views": []}),
    ])
    .collect::<Vec<_>>();
    let counts = json!([
        {"implementation": "fake", "view": "end", "required": true, "compared": 3, "agreeing": 1},
        {"implementation": "fake", "view": "ticks", "required": true, "compared": 3, "agreeing": 2},
    ]);
    let summary = summary(&rows, &[], &[], false);
    assert_eq!(summary["views"], counts);
    let document = json!({"schema": COMPARE_SCHEMA, "rows": rows, "summary": summary,
                              "implementations": [{"name": "fake"}]});
    let text = text(&document).unwrap();
    assert!(
        text.contains("fake end (required): 1 of 3 programs compared agree\n")
            && text.contains("fake ticks (required): 2 of 3 programs compared agree\n"),
        "{text}"
    );
    // A lock row holds a horizon as text, and is counted as the summary counts it.
    let locked = verdict_rows(&document);
    assert!(locked.iter().any(|row| row["horizon"].is_string()));
    let from_lock = view_counts(locked.iter().map(|row| ViewEntry {
        implementation: row["implementation"].as_str().unwrap(),
        view: row["view"].as_str().unwrap(),
        required: row["required"] == true,
        verdict: row["verdict"].as_str().unwrap(),
        horizon: row["horizon"].clone(),
    }));
    assert_eq!(json!(from_lock), counts);
}

/// D4 (kc2): the text prints a rejected answer's `message`, which the document holds whole, on
/// one line of its row and cut, as it prints an `unavailable` answer's reason; a rejection
/// without a message, or with a blank one, adds no line.
#[test]
fn the_text_prints_a_rejection_s_message_on_one_line() {
    let long = format!("unexpected `buy`\r\n  at line 1:\t{}", "x".repeat(200));
    let accepts = json!([{"view": "accepts", "required": true, "verdict": "equal"}]);
    let row = |program: &str, answer: Value, failure: Value| {
        json!({"implementation": "sh", "program": program, "required": true,
                   "answer": answer, "failure": failure, "views": accepts})
    };
    let rows = [
        row(
            "p0",
            json!({"end": "rejected", "reason": null, "message": long, "refused": null}),
            Value::Null,
        ),
        row(
            "p1",
            json!({"end": "rejected", "reason": null, "message": null, "refused": null}),
            Value::Null,
        ),
        row(
            "p2",
            json!({"end": "rejected", "reason": null, "message": " ", "refused": null}),
            Value::Null,
        ),
        row(
            "p3",
            Value::Null,
            json!({"kind": "unavailable", "detail": "no awk\non PATH"}),
        ),
    ];
    let document = json!({"schema": COMPARE_SCHEMA, "rows": rows});
    let text = text(&document).unwrap();
    let shown = format!("unexpected `buy` at line 1: {}", "x".repeat(200));
    let cut = format!("{}...", shown.chars().take(160).collect::<String>());
    assert_eq!(
        text.lines().collect::<Vec<_>>(),
        [
            format!("sh p0: rejected: {cut}"),
            "sh p0 accepts (required): equal".to_owned(),
            "sh p1 accepts (required): equal".to_owned(),
            "sh p2 accepts (required): equal".to_owned(),
            "sh p3: failed (unavailable): no awk on PATH".to_owned(),
            "sh p3 accepts (required): equal".to_owned(),
        ],
        "{text}"
    );
    assert_eq!(document["rows"][0]["answer"]["message"], json!(long));
}

/// The rows and the text of an implementation of end views alone hold no key and no word of a
/// trace but each entry's `distance` and each view's agreement (version 5); its summary counts
/// `agree-up-to`, as every summary does, and its document says what its verdicts are.
#[test]
fn an_end_view_row_summary_and_text_hold_no_trace() {
    let manifest = decoded(ONE).unwrap();
    let implementation = &manifest.implementations[0];
    let ends = BTreeSet::new();
    let words = BTreeSet::from(["stopped"]);
    let mock = Mock {
        end: Judged::Different {
            difference: json!({"format": "krs-difference/3", "path": "acc"}),
            omitted: vec!["k".to_owned()],
            distance: Distance {
                differing_cells: 1,
                compared_cells: 2,
            },
        },
        ..Mock::judging(Vec::new())
    };
    let ended = Asked {
        observe: false,
        end_view: true,
    };
    let answer = read_answer(
        br#"{"end": "stopped", "readings": [], "cells": {"pc": 1}}"#,
        ended,
    )
    .unwrap();
    let rows = answered_rows(
        &mock,
        implementation,
        &answer,
        Some((&ends, &words)),
        &[],
        None,
        None,
    )
    .unwrap();
    assert_eq!(
        serde_json::to_string(&rows).unwrap(),
        r#"[{"detail":null,"difference":{"format":"krs-difference/3","path":"acc"},"distance":{"compared_cells":2,"differing_cells":1},"omitted":["k"],"reason":null,"required":true,"status":null,"verdict":"different","view":"writes"},{"detail":null,"difference":{"format":"krs-difference/3","path":"acc"},"distance":{"compared_cells":2,"differing_cells":1},"omitted":["k"],"reason":null,"required":false,"status":null,"verdict":"different","view":"all"}]"#
    );
    assert_eq!(
        answer.value().to_string(),
        r#"{"end":"stopped","reason":null}"#
    );
    // A program its bounds cut has no end to compare, no trace view carries it, and nothing is
    // asked.
    assert_eq!(
        serde_json::to_string(&not_compared_rows(implementation, &no_end(implementation))).unwrap(),
        r#"[{"detail":"the definition's run of the program is cut by its bounds before it ends (`comparable-prefix`): it has no end to compare","difference":null,"distance":null,"omitted":[],"reason":"no-end","required":true,"status":3,"verdict":"not-compared","view":"writes"},{"detail":"the definition's run of the program is cut by its bounds before it ends (`comparable-prefix`): it has no end to compare","difference":null,"distance":null,"omitted":[],"reason":"no-end","required":false,"status":3,"verdict":"not-compared","view":"all"}]"#
    );
    let rows = vec![
        json!({"implementation": "cpu", "program": "p", "required": true,
                               "failure": null, "views": rows}),
    ];
    let summary = summary(&rows, &[], &[], false);
    assert_eq!(
        summary.to_string(),
        r#"{"failures":0,"required":{"agree-up-to":0,"could-not-apply":0,"different":1,"equal":0,"not-compared":0},"verdicts":{"agree-up-to":0,"could-not-apply":0,"different":2,"equal":0,"not-compared":0},"views":[{"agreeing":0,"compared":1,"implementation":"cpu","required":true,"view":"writes"},{"agreeing":0,"compared":1,"implementation":"cpu","required":false,"view":"all"}]}"#
    );
    let document = json!({"schema": COMPARE_SCHEMA, "rows": rows, "summary": summary});
    assert_eq!(
        text(&document).unwrap(),
        "cpu p writes (required): different at acc\ncpu p all (reported): different at \
             acc\ncpu writes (required): 0 of 1 programs compared agree\ncpu all (reported): 0 \
             of 1 programs compared agree\nverdicts: 0 equal, 0 agree-up-to, 2 different, 0 \
             could-not-apply, 0 not-compared; required views: 0 equal, 0 agree-up-to, 1 \
             different, 0 could-not-apply, 0 not-compared; failed runs: 0\n"
    );
    assert!(
        verdict_rows(&json!({"implementations": [{"name": "cpu"}], "rows": document["rows"]}))
            .iter()
            .all(|row| row.get("horizon").is_none())
    );
    // The document says what its verdicts are, and names no protocol.
    let refused = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(refused["evidence"], "testing");
    assert!(refused.get("protocol").is_none() && refused.get("protocols").is_none());
}

/// A compare document says what its verdicts are: tests. Each trace line ends with what its verdict rests on, the summary
/// counts `agree-up-to` apart from `equal`, a lock row holds the horizon, and no key or line
/// relates two definitions.
#[test]
fn a_trace_document_is_labelled_as_testing() {
    let implementation = second(&format!("{END}, {TICKS}"));
    let definition = [channel("ticks", 6, open(Opening::Bound))];
    let asked = asked(&[("ticks", 6)]);
    let view = &implementation.views[1];
    let row = |judged| judged_row(view, judged, &asked, &definition).unwrap();
    let mut none = view_row(view);
    not_compared_row(
        &mut none,
        &NotCompared::SeveralPaths(SEVERAL_PATHS.to_owned()),
    );
    let views = vec![
        row(TraceJudged::Agree(vec![agreed("ticks", 6, bounded(None))])),
        row(TraceJudged::Different(difference())),
        row(TraceJudged::Different(TraceDifference {
            kind: "closure".to_owned(),
            index: 6,
            path: None,
            definition: json!({"element": {"n": 0}, "rule": null, "side": null, "steps": 9}),
            implementation: json!({"closed": "end"}),
            ..difference()
        })),
        row(TraceJudged::Agree(vec![agreed(
            "ticks",
            0,
            bounded(Some("nothing")),
        )])),
        none,
    ];
    let rows = views
        .into_iter()
        .enumerate()
        .map(|(index, view)| {
            json!({"implementation": "fake", "program": format!("p{index}"),
                       "required": true, "request_sha256": "rr", "failure": null,
                       "views": [view]})
        })
        .collect::<Vec<_>>();
    let summary = summary(&rows, &[], &[], false);
    assert_eq!(
        summary["required"],
        json!({"equal": 0, "agree-up-to": 1, "different": 2, "could-not-apply": 0,
                   "not-compared": 2})
    );
    let document = json!({
        "schema": COMPARE_SCHEMA,
        "implementations": [{"name": "fake", "identity": null}],
        "rows": rows,
        "summary": summary,
    });
    let testing = " (testing: that element k is the definition's point k is fake's claim)";
    let text = text(&document).unwrap();
    let lines = text.lines().collect::<Vec<_>>();
    assert_eq!(
        lines,
        [
            format!(
                "fake p0 ticks (required): agree-up-to: `ticks` 6 elements agree, then the \
                     definition's run is cut (bound); nothing past it is compared{testing}"
            ),
            format!(
                "fake p1 ticks (required): different at `ticks` element 3 at `acc`: \
                     definition {{\"acc\":3,\"n\":-1}} (before `crate::spin`, after 3 steps); \
                     implementation {{\"acc\":5,\"n\":-1}} (its element 3, its count 3){testing}"
            ),
            format!(
                "fake p2 ticks (required): different at `ticks` element 6: definition \
                     {{\"n\":0}} (after 9 steps); implementation closed (end) (its position \
                     6){testing}"
            ),
            format!(
                "fake p3 ticks (required): not-compared: no element of `ticks` was \
                     compared: `ticks` 0 elements agree, then the implementation's channel is \
                     open (nothing) before the 6 positions asked{testing}"
            ),
            format!("fake p4 ticks (required): not-compared: {SEVERAL_PATHS}{testing}"),
            "fake ticks (required): 1 of 3 programs compared agree".to_owned(),
            "verdicts: 0 equal, 1 agree-up-to, 2 different, 0 could-not-apply, 2 \
                 not-compared; required views: 0 equal, 1 agree-up-to, 2 different, 0 \
                 could-not-apply, 2 not-compared; failed runs: 0"
                .to_owned(),
        ]
    );
    // A lock row of a horizon holds it, as canonical JSON; no other row has the key.
    let verdicts = verdict_rows(&document);
    assert_eq!(
        verdicts[0]["horizon"],
        r#"{"ticks":{"definition":"bound","elements":6,"implementation":null,"limited_by":"definition"}}"#
    );
    assert_eq!(verdicts[0]["verdict"], "agree-up-to");
    assert!(verdicts[1..].iter().all(|row| row.get("horizon").is_none()));

    // The document says what its verdicts are, and names no protocol.
    let manifest = decoded(&format!(
        "{OBSERVE}{ONE}\n[[implementation]]\nname = \"fake\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
             [{TICKS}]\n"
    ))
    .unwrap();
    let refused = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(refused["evidence"], "testing");
    assert!(refused.get("protocol").is_none() && refused.get("protocols").is_none());
    // Selecting an implementation of end views alone says the same.
    let only = CompareOptions {
        only: vec!["cpu".to_owned()],
        ..CompareOptions::default()
    };
    let refused = command(&manifest, &only, None);
    assert_eq!(refused["evidence"], "testing");
    assert!(refused.get("protocol").is_none() && refused.get("protocols").is_none());

    // Nothing relates two definitions: no key and no line names a standing, a relation or
    // a transfer.
    let all = format!(
        "{document}{verdicts:?}{text}{}",
        NotCompared::reason(&no_end(&implementation))
    );
    for word in ["standing", "relation", "transfer"] {
        assert!(!all.contains(word), "{word}");
    }
}

/// A front end that asks no trace refuses the declaration before any run, so a trace view
/// is never run as an end view.
#[test]
fn a_front_end_without_traces_refuses_a_trace_view() {
    let manifest = decoded(&format!(
        "{OBSERVE}[[implementation]]\nname = \"fake\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
             [{TICKS}]\n"
    ))
    .unwrap();
    let mock = Mock {
        shapes: Err("this front end compares no trace yet".to_owned()),
        ..Mock::judging(Vec::new())
    };
    let document = command(&manifest, &CompareOptions::default(), Some(&mock));
    assert_eq!(
        document["refusal"],
        json!({"stage": "implementation", "reason": "declaration",
                   "detail": "implementation `fake`: this front end compares no trace yet"})
    );
    assert_eq!(compare_status(&document), EXIT_UNASKED);
}

// ---- The definition trace cache ----

/// The observation record of a run with two channels: `ticks`, two elements, the second
/// undecided, closed by its end; `writes`, one element, open at a bound.
fn recorded() -> Value {
    json!({
        "channels": [
            {"name": "ticks", "elements": ["0011223344556677", null], "closed": "end", "open": null},
            {
                "name": "writes",
                "elements": ["8899aabbccddeeff"],
                "closed": null,
                "open": {"index": 1, "opening": "bound", "reason": "the path was cut by a bound"},
            },
        ],
        "prefix": true,
        "crashed": false,
    })
}

/// The values of [`recorded`]'s channels named `names`, as a front end documents them.
fn recorded_values(names: &[&str]) -> Vec<ChannelValues> {
    names
        .iter()
        .map(|name| match *name {
            "ticks" => ChannelValues {
                name: "ticks".to_owned(),
                elements: vec![
                    ValueElement {
                        element: Element::Evaluated(json!({"n": 2, "nothing": null})),
                        depth: 0,
                        point: Some((Arc::from("CALC.tick"), StopSide::Before)),
                    },
                    ValueElement {
                        element: Element::Undecided,
                        depth: 3,
                        point: Some((Arc::from("CALC.spin"), StopSide::After)),
                    },
                ],
                end: CLOSED,
            },
            _ => ChannelValues {
                name: "writes".to_owned(),
                elements: vec![ValueElement {
                    // A document that is JSON null is a value, not an undecided element.
                    element: Element::Evaluated(Value::Null),
                    depth: 4,
                    point: None,
                }],
                end: open(Opening::Bound),
            },
        })
        .collect()
}

/// The result key of a program under the execution digest of `definition`, with `stop` and
/// `observe`.
fn result_of(definition: &str, stop: Option<Value>, observe: Option<Value>) -> Value {
    result_key(
        crate::digest::ExecutionDigest {
            kind: "test",
            digest: sha256(definition.as_bytes()),
        },
        sha256(b"program"),
        crate::manifest::Budget::default(),
        Some(sha256(b"build")),
        stop,
        None,
        observe,
    )
}

/// A cache directory of its own for the test `name`, empty.
fn trace_cache(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("kink-flow-traces-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    directory
}

/// A runner of value runs that counts the runs it makes: `values` of [`cached_values`]
/// under `key` for the record `recorded`, each run giving `given`.
struct Counting {
    store: Store,
    runs: std::cell::Cell<u32>,
}

impl Counting {
    fn new(cache: &Path) -> Self {
        Self {
            store: Store::new(cache),
            runs: std::cell::Cell::new(0),
        }
    }

    fn values(
        &self,
        key: Option<&TraceKey>,
        recorded: &Value,
        given: &Result<Vec<ChannelValues>, ValuesRefusal>,
    ) -> Result<Vec<ChannelValues>, ValuesRefusal> {
        cached_values(key, &self.store, recorded, || {
            self.runs.set(self.runs.get() + 1);
            given.clone()
        })
    }
}

#[test]
fn a_second_read_of_a_definition_trace_makes_no_value_run() {
    let cache = trace_cache("warm");
    let runner = Counting::new(&cache);
    let (stop, observe) = (json!({"count": 3}), json!({"points": ["ticks"]}));
    let both = ["ticks".to_owned(), "writes".to_owned()];
    let key = TraceKey::new(
        &cache,
        &result_of("definition", Some(stop.clone()), Some(observe.clone())),
        &both,
    );
    let given = Ok(recorded_values(&["ticks", "writes"]));
    let cold = runner.values(Some(&key), &recorded(), &given);
    assert_eq!(runner.runs.get(), 1);
    // Warm: no run, and the values are the run's, element for element: a value, an
    // undecided element, a null document, each point, each end.
    let warm = runner.values(Some(&key), &recorded(), &given);
    assert_eq!(runner.runs.get(), 1);
    assert_eq!(warm, cold);
    assert_eq!(warm, given);
    assert!(key.path.starts_with(cache.join("definition-traces")));
    let stored = std::fs::read(&key.path).unwrap();

    // Another definition, `[observe]`, `[stop]` or channel set is another key: each misses
    // and runs, and none replaces the entry.
    let ticks = ["ticks".to_owned()];
    let others = [
        (
            result_of("edited", Some(stop.clone()), Some(observe.clone())),
            &both[..],
        ),
        (
            result_of(
                "definition",
                Some(stop.clone()),
                Some(json!({"points": ["ticks", "more"]})),
            ),
            &both[..],
        ),
        (
            result_of(
                "definition",
                Some(json!({"count": 4})),
                Some(observe.clone()),
            ),
            &both[..],
        ),
        (
            result_of("definition", None, Some(observe.clone())),
            &both[..],
        ),
        (
            result_of("definition", Some(stop.clone()), Some(observe.clone())),
            &ticks[..],
        ),
    ];
    for (at, (result, channels)) in others.iter().enumerate() {
        let other = TraceKey::new(&cache, result, channels);
        assert_ne!(other.path, key.path, "{at}");
        let names = channels.iter().map(String::as_str).collect::<Vec<_>>();
        let given = Ok(recorded_values(&names));
        let before = runner.runs.get();
        assert_eq!(runner.values(Some(&other), &recorded(), &given), given);
        assert_eq!(runner.runs.get(), before + 1, "{at}");
        // The entry of another key at this key's path is never read for it.
        std::fs::copy(&key.path, &other.path).unwrap();
        assert_eq!(runner.values(Some(&other), &recorded(), &given), given);
        assert_eq!(runner.runs.get(), before + 2, "{at}");
        assert_eq!(runner.values(Some(&other), &recorded(), &given), given);
        assert_eq!(runner.runs.get(), before + 2, "{at}");
    }
    assert_eq!(std::fs::read(&key.path).unwrap(), stored);

    // The same key for another record (another run): a miss, whose values replace the entry.
    let mut moved = recorded();
    moved["channels"][0]["elements"][0] = json!("ffffffffffffffff");
    let before = runner.runs.get();
    assert_eq!(runner.values(Some(&key), &moved, &given), given);
    assert_eq!(runner.runs.get(), before + 1);
    assert_ne!(std::fs::read(&key.path).unwrap(), stored);
    assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
    assert_eq!(runner.runs.get(), before + 2);
    assert_eq!(std::fs::read(&key.path).unwrap(), stored);

    // Without a key every read runs.
    assert_eq!(runner.values(None, &recorded(), &given), given);
    assert_eq!(runner.runs.get(), before + 3);
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
fn a_damaged_definition_trace_misses_and_is_rewritten() {
    let cache = trace_cache("damaged");
    let runner = Counting::new(&cache);
    let both = ["ticks".to_owned(), "writes".to_owned()];
    let key = TraceKey::new(&cache, &result_of("definition", None, None), &both);
    let given = Ok(recorded_values(&["ticks", "writes"]));
    runner.values(Some(&key), &recorded(), &given).unwrap();
    let stored = std::fs::read_to_string(&key.path).unwrap();
    let mut runs = 1;
    // Cut short; a value changed under the record's own digest; no JSON at all.
    let changed = stored.replace("\"n\":2", "\"n\":7");
    assert_ne!(changed, stored);
    for damaged in [&stored[..stored.len() / 2], &changed, ""] {
        std::fs::write(&key.path, damaged).unwrap();
        assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
        runs += 1;
        assert_eq!(runner.runs.get(), runs);
        assert_eq!(std::fs::read_to_string(&key.path).unwrap(), stored);
        assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
        assert_eq!(runner.runs.get(), runs);
    }

    // An entry that carries its own digest and is not of the record: each part of it that
    // the record decides (the end, the number of elements, which of them have a value, the
    // channels) makes it a miss.
    let entry = values_entry(&recorded(), given.as_ref().unwrap()).unwrap();
    let names = key.key["channels"].as_array().unwrap().clone();
    assert_eq!(
        stored_values(&entry, &recorded(), &names).as_ref(),
        given.as_ref().ok()
    );
    let edits: [fn(&mut Value); 8] = [
        |entry| entry["recorded_sha256"] = json!("0"),
        |entry| entry["channels"][0]["closed"] = json!("undefined"),
        |entry| entry["channels"][1]["open"]["opening"] = json!("branch"),
        |entry| {
            entry["channels"][0]["elements"]
                .as_array_mut()
                .unwrap()
                .pop();
        },
        |entry| entry["channels"][0]["elements"][1]["value"] = json!(1),
        |entry| {
            entry["channels"][0]["elements"][0]
                .as_object_mut()
                .unwrap()
                .remove("value");
        },
        |entry| entry["channels"][0]["elements"][0]["point"]["side"] = json!("beside"),
        |entry| entry["channels"].as_array_mut().unwrap().swap(0, 1),
    ];
    for (at, edit) in edits.iter().enumerate() {
        let mut edited = entry.clone();
        edit(&mut edited);
        assert_eq!(stored_values(&edited, &recorded(), &names), None, "{at}");
    }
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
fn only_a_completed_value_run_with_a_text_form_is_stored() {
    let cache = trace_cache("unstored");
    let runner = Counting::new(&cache);
    let ticks = ["ticks".to_owned()];
    let key = TraceKey::new(&cache, &result_of("definition", None, None), &ticks);
    // A value run that gave no values: a refusal, or a run that is not the recorded one.
    for refusal in [
        ValuesRefusal::Capture("the value run's record is not the recorded one".to_owned()),
        ValuesRefusal::SeveralPaths,
    ] {
        let given = Err(refusal);
        assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
        assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
        assert!(!key.path.exists());
    }
    assert_eq!(runner.runs.get(), 4);
    // kink's own contents: KORE patterns, which the entry has no text form of.
    let mut contents = recorded_values(&["ticks"]);
    contents[0].elements[0].element = Element::Content(Vec::new());
    let given = Ok(contents);
    assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
    assert_eq!(runner.values(Some(&key), &recorded(), &given), given);
    assert_eq!(runner.runs.get(), 6);
    assert!(!key.path.exists());
    assert!(!cache.join(DEFINITION_TRACES_DIRECTORY).exists());
    let _ = std::fs::remove_dir_all(&cache);
}

fn sh(script: &str, limit: Duration) -> Result<Ran, Failure> {
    run_process(
        &["sh".into(), "-c".into(), script.into()],
        Path::new("."),
        b"{\"program\":\"p\"}".to_vec(),
        limit,
    )
}

#[test]
fn a_run_is_its_output_or_a_failure_of_the_implementation() {
    let echoed = sh("cat", Duration::from_secs(60)).unwrap();
    assert_eq!(echoed.stdout, b"{\"program\":\"p\"}");
    // An implementation may answer without reading its request.
    let unread = sh("echo answered", Duration::from_secs(60)).unwrap();
    assert_eq!(unread.stdout, b"answered\n");
    let exited = sh("echo oops >&2; exit 4", Duration::from_secs(60))
        .err()
        .unwrap();
    assert_eq!(
        (exited.kind, exited.exit_code, exited.stderr.as_deref()),
        ("exit", Some(4), Some("oops\n"))
    );
    let cancelled = sh("exec sleep 30", Duration::from_millis(200))
        .err()
        .unwrap();
    assert_eq!(cancelled.kind, "timeout");
    assert_eq!(cancelled.status(), EXIT_UNANSWERED);
    let missing = run_process(
        &["./no-such-implementation".into()],
        Path::new("."),
        Vec::new(),
        Duration::from_secs(60),
    )
    .err()
    .unwrap();
    assert_eq!(missing.kind, "spawn");
}

// ---- readings (kink-implementation/6) ----

/// The ids of `ids`, as a set.
fn readings(ids: &[&str]) -> BTreeSet<String> {
    ids.iter().map(|id| (*id).to_owned()).collect()
}

/// `readings` is read as a set of ids: `[]` is a run that took no reading, and the order an
/// answer writes them in says nothing.
#[test]
fn an_answer_lists_the_readings_its_run_took() {
    let ended = Asked {
        observe: false,
        end_view: false,
    };
    let none = read_answer(br#"{"end": "final", "readings": []}"#, ended).unwrap();
    assert!(none.readings.is_empty());
    let two = read_answer(
        br#"{"end": "final", "readings": ["kk:t440-hookless-token-dv#distinct-elements",
            "kk:t439-kompiled-start#start-counter", "kk:c3-x#a b"]}"#,
        ended,
    )
    .unwrap();
    assert_eq!(
        two.readings,
        readings(&[
            "kk:c3-x#a b",
            "kk:t439-kompiled-start#start-counter",
            "kk:t440-hookless-token-dv#distinct-elements",
        ])
    );
    // The row's `answer` shows no readings: no comparison or snapshot reads them.
    assert_eq!(two.value(), none.value());
    assert_eq!(two.value(), json!({"end": "final", "reason": null}));
}

/// Every shape of `readings` that is no list of distinct reading ids makes the answer
/// `malformed`, naming what is wrong, whatever its `end`.
#[test]
fn an_ill_shaped_readings_member_is_malformed() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    for (readings, expected) in [
        (r#""readings": {}"#, "`readings` is not a JSON array"),
        (
            r#""readings": "kk:t1-a#b""#,
            "`readings` is not a JSON array",
        ),
        (r#""readings": null"#, "`readings` is not a JSON array"),
        (r#""readings": [1]"#, "`readings[0]` is not a string"),
        (
            r#""readings": ["kk:t1-a#b", "kk:t440-hookless-token-dv"]"#,
            "`readings[1]` is `kk:t440-hookless-token-dv`, no reading's id",
        ),
        (
            r#""readings": ["t440-x#y"]"#,
            "`readings[0]` is `t440-x#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:t440-x#"]"#,
            "`readings[0]` is `kk:t440-x#`, no reading's id",
        ),
        (
            r#""readings": ["kk:t440-x#  "]"#,
            "`readings[0]` is `kk:t440-x#  `, no reading's id",
        ),
        (
            r#""readings": ["kk:t440-X#y"]"#,
            "`readings[0]` is `kk:t440-X#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:x440-a#y"]"#,
            "`readings[0]` is `kk:x440-a#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:t-a#y"]"#,
            "`readings[0]` is `kk:t-a#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:t1-a#b", "kk:t2-c#d", "kk:t1-a#b"]"#,
            "`readings[2]`: `kk:t1-a#b` is listed twice",
        ),
        (
            r#""readings": ["kk:t143-a/#y"]"#,
            "`readings[0]` is `kk:t143-a/#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:t143-a/Abs#y"]"#,
            "`readings[0]` is `kk:t143-a/Abs#y`, no reading's id",
        ),
        (
            r#""readings": ["kk:t143-a/kk:t1-b#y"]"#,
            "`readings[0]` is `kk:t143-a/kk:t1-b#y`, no reading's id",
        ),
    ] {
        for end in [
            r#""end": "final""#,
            r#""end": "rejected""#,
            r#""end": "could-not-apply", "reason": "x""#,
            r#""end": "exhausted", "reason": "x""#,
            r#""end": "unavailable", "reason": "x""#,
        ] {
            let bytes = format!("{{{end}, {readings}}}");
            let failure = read_answer(bytes.as_bytes(), asked).unwrap_err();
            assert_eq!(failure.kind, "malformed", "{bytes}: {}", failure.detail);
            assert!(
                failure.detail.starts_with(expected),
                "{bytes}: {}",
                failure.detail
            );
        }
    }
}

/// A reading of one point of an entry of several is `kk:<entry dir>/<point>#<reading>`, and is
/// read whole, beside a reading of an entry of one point.
#[test]
fn a_reading_id_may_name_a_point_of_its_entry() {
    let read = read_readings(Some(json!([
        "kk:t143-float-special-operands/abs-special#abs-positive-zero",
        "kk:t143-float-special-operands/neg-special#rest",
        "kk:t440-hookless-token-dv#distinct-elements",
    ])))
    .expect("well-formed ids");
    assert_eq!(read.len(), 3);
    assert!(read.contains("kk:t143-float-special-operands/abs-special#abs-positive-zero"));
}

/// An answer of `kink-implementation/5`, which has no `readings`, is `malformed` under every end
/// word, naming the protocol: an `unavailable` or `exhausted` one is no word of this protocol
/// either, so it is neither of those failures.
#[test]
fn an_answer_of_the_previous_protocol_is_malformed() {
    let asked = Asked {
        observe: false,
        end_view: true,
    };
    for bytes in [
        &br#"{"end": "stopped", "cells": {}}"#[..],
        br#"{"end": "final", "cells": {"pc": 1}}"#,
        br#"{"end": "rejected", "message": "no"}"#,
        br#"{"end": "could-not-apply", "reason": "late"}"#,
        br#"{"end": "unavailable", "reason": "no cc"}"#,
        br#"{"end": "exhausted", "reason": "out of fuel"}"#,
    ] {
        let failure = read_answer(bytes, asked).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert_eq!(
            failure.detail,
            format!(
                "the answer has no `readings`: under {PROTOCOL} every answer lists the ids of the \
                 readings its run took (`[]` for none)"
            )
        );
        assert_eq!(failure.status(), EXIT_UNASKED);
    }
    assert_eq!(PROTOCOL, "kink-implementation/6");
}

/// A view's verdict does not move with readings: an answer is judged the same whatever it lists,
/// and a `different` row carries both sides' lists only where they differ.
#[test]
fn a_view_ignores_readings_and_its_difference_carries_both_lists() {
    let implementation = second("{ name = \"accepts\", kind = \"accepts\", required = true }");
    let view = &implementation.views[0];
    let read = Stated {
        readings: readings(&["kk:t440-hookless-token-dv#distinct-elements"]),
        ..stated(StatedEnd::Ended(EndWord::Final), true, false)
    };
    let plain = stated(StatedEnd::Ended(EndWord::Final), true, false);
    for acceptance in [Acceptance::Accepted, Acceptance::Rejected] {
        assert_eq!(
            acceptance_row(view, &acceptance, &read, None),
            acceptance_row(view, &acceptance, &plain, None)
        );
    }
    let none = BTreeSet::new();
    let definition = readings(&["kk:t03-applied-rule-blocks#applied-blocks"]);
    // Agreement: nothing is added, whatever either side lists.
    let mut rows = vec![acceptance_row(view, &Acceptance::Accepted, &read, None)];
    with_definition_readings(&mut rows, &definition, &read);
    assert_eq!(rows[0]["verdict"], "equal");
    assert!(rows[0]["difference"].is_null(), "{:#}", rows[0]);
    // A difference whose sides' lists are equal: nothing is added.
    let mut rows = vec![acceptance_row(view, &Acceptance::Rejected, &plain, None)];
    let before = rows[0].clone();
    with_definition_readings(&mut rows, &none, &plain);
    assert_eq!(rows[0], before);
    // A difference whose sides' lists differ carries both, sorted, by the difference's names.
    let mut rows = vec![acceptance_row(view, &Acceptance::Rejected, &read, None)];
    with_definition_readings(&mut rows, &none, &read);
    assert_eq!(
        rows[0]["difference"],
        json!({"format": ACCEPTS_DIFFERENCE_FORMAT, "definition": "rejects",
               "implementation": "accepts",
               "readings": {"definition": [],
                            "implementation": ["kk:t440-hookless-token-dv#distinct-elements"]}})
    );
    let mut rows = vec![acceptance_row(view, &Acceptance::Rejected, &plain, None)];
    with_definition_readings(&mut rows, &definition, &plain);
    assert_eq!(
        rows[0]["difference"]["readings"],
        json!({"definition": ["kk:t03-applied-rule-blocks#applied-blocks"], "implementation": []})
    );
}

/// The definition's readings are those its record's ends state, every end's, each once; an end
/// that states none (a strict run's) adds none.
#[test]
fn the_definition_s_readings_are_its_ends_readings() {
    assert!(definition_readings(&[]).is_empty());
    assert!(definition_readings(&[json!({"halt": "own"}), json!({"class": "normal"})]).is_empty());
    assert_eq!(
        definition_readings(&[
            json!({"halt": "own", "readings": ["kk:t2-b#y"]}),
            json!({"halt": "stop"}),
            json!({"halt": "own", "readings": ["kk:t1-a#x", "kk:t2-b#y"]}),
        ]),
        readings(&["kk:t1-a#x", "kk:t2-b#y"])
    );
}

// ---- picks: where the definition names no value ----

/// The picks of `entries` (row, pick), as a set.
fn picks(entries: &[(&str, &str)]) -> BTreeSet<Pick> {
    entries
        .iter()
        .map(|(row, pick)| Pick {
            row: (*row).to_owned(),
            pick: (*pick).to_owned(),
        })
        .collect()
}

/// `picks` is read as a set of `{row, pick}`, in every answer whatever its end; absent or `[]`
/// it states none, and an answer without it reads exactly as before. The row's `answer` shows
/// no picks.
#[test]
fn an_answer_lists_the_picks_its_run_took() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    let plain = read_answer(br#"{"end": "final", "readings": []}"#, asked).unwrap();
    assert!(plain.picks.is_empty());
    assert_eq!(
        plain,
        Stated {
            end: StatedEnd::Ended(EndWord::Final),
            cells: None,
            observations: None,
            metrics: None,
            readings: BTreeSet::new(),
            picks: BTreeSet::new(),
            assumes: BTreeSet::new(),
            class: None,
        }
    );
    assert_eq!(
        read_answer(br#"{"end": "final", "readings": [], "picks": []}"#, asked).unwrap(),
        plain
    );
    let two = read_answer(
        br#"{"end": "final", "readings": [], "picks": [
            {"row": "find-negative-index", "pick": "from-start"},
            {"pick": "least-first", "row": "rangemap-choice-which-key"}]}"#,
        asked,
    )
    .unwrap();
    assert_eq!(
        two.picks,
        picks(&[
            ("find-negative-index", "from-start"),
            ("rangemap-choice-which-key", "least-first"),
        ])
    );
    assert_eq!(two.value(), plain.value());
    for end in [
        r#""end": "rejected""#,
        r#""end": "could-not-apply", "reason": "x""#,
    ] {
        let bytes = format!(
            r#"{{{end}, "readings": [], "picks": [{{"row": "find-negative-index", "pick": "from-start"}}]}}"#
        );
        let read = read_answer(bytes.as_bytes(), asked).unwrap();
        assert_eq!(read.picks, picks(&[("find-negative-index", "from-start")]));
    }
}

/// Every shape of `picks` that is no list of distinct `{row, pick}` of nonblank names makes the
/// answer `malformed`, naming what is wrong, whatever its `end`, as a malformed `readings` does.
#[test]
fn an_ill_shaped_picks_member_is_malformed() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    for (member, expected) in [
        (r#""picks": {}"#, "`picks` is not a JSON array"),
        (r#""picks": null"#, "`picks` is not a JSON array"),
        (
            r#""picks": ["find-negative-index"]"#,
            "`picks[0]` is not a JSON object",
        ),
        (
            r#""picks": [{"row": "find-negative-index", "pick": "from-start", "point": "x"}]"#,
            "`picks[0]` has the key `point`",
        ),
        (
            r#""picks": [{"pick": "from-start"}]"#,
            "`picks[0].row` is not a nonblank string",
        ),
        (
            r#""picks": [{"row": "find-negative-index", "pick": "  "}]"#,
            "`picks[0].pick` is not a nonblank string",
        ),
        (
            r#""picks": [{"row": 1, "pick": "from-start"}]"#,
            "`picks[0].row` is not a nonblank string",
        ),
        (
            r#""picks": [{"row": "find-negative-index", "pick": "from-start"},
                {"row": "rangemap-choice-which-key", "pick": "least-first"},
                {"row": "find-negative-index", "pick": "from-start"}]"#,
            "`picks[2]`: `from-start` at `find-negative-index` is listed twice",
        ),
    ] {
        for end in [
            r#""end": "final""#,
            r#""end": "rejected""#,
            r#""end": "could-not-apply", "reason": "x""#,
            r#""end": "exhausted", "reason": "x""#,
            r#""end": "unavailable", "reason": "x""#,
        ] {
            let bytes = format!(r#"{{{end}, "readings": [], {member}}}"#);
            let failure = read_answer(bytes.as_bytes(), asked).unwrap_err();
            assert_eq!(failure.kind, "malformed", "{bytes}: {}", failure.detail);
            assert!(
                failure.detail.starts_with(expected),
                "{bytes}: {}",
                failure.detail
            );
        }
    }
}

// ---- assumes: the hypotheses an adapter adopted ----

/// The names `names`, as a set.
fn names(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

/// `assumes` is read as a set of names, in every answer whatever its end; absent or `[]` it
/// states none, and an answer without it reads exactly as before. The row's `answer` shows none
/// of it; the document's row states it beside the answer, only where it is nonempty.
#[test]
fn an_answer_lists_the_hypotheses_its_adapter_adopted() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    let plain = read_answer(br#"{"end": "final", "readings": []}"#, asked).unwrap();
    assert!(plain.assumes.is_empty());
    assert_eq!(
        read_answer(br#"{"end": "final", "readings": [], "assumes": []}"#, asked).unwrap(),
        plain
    );
    let two = read_answer(
        br#"{"end": "final", "readings": [], "assumes": ["free-constructors", "a-later-one"]}"#,
        asked,
    )
    .unwrap();
    assert_eq!(two.assumes, names(&["a-later-one", "free-constructors"]));
    assert_eq!(two.value(), plain.value());
    let mut row = json!({"implementation": "cpu"});
    with_answer(&mut row, &plain);
    assert_eq!(
        row,
        json!({"implementation": "cpu", "answer": plain.value()})
    );
    with_answer(&mut row, &two);
    assert_eq!(row["assumes"], json!(["a-later-one", "free-constructors"]));
    for end in [
        r#""end": "stopped""#,
        r#""end": "rejected""#,
        r#""end": "could-not-apply", "reason": "x""#,
    ] {
        let bytes = format!(r#"{{{end}, "readings": [], "assumes": ["free-constructors"]}}"#);
        let read = read_answer(bytes.as_bytes(), asked).unwrap();
        assert_eq!(read.assumes, names(&["free-constructors"]), "{bytes}");
    }
}

/// A cached answer keeps its `assumes`: the answer cache stores the implementation's stdout as
/// written, and a cache hit is read by the protocol's own reading.
#[test]
fn a_cached_answer_keeps_its_assumptions() {
    let dir = std::env::temp_dir().join(format!("kink-flow-assumes-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let store = kink_corpus::Store::new(&dir);
    let implementation = second(END);
    let key = AnswerKey::new(&implementation, "aa", "bb");
    let stdout =
        br#"{"end": "could-not-apply", "reason": "x", "readings": [], "assumes": ["free-constructors"]}"#;
    key.write(&store, stdout);
    let cached = key.read(&store).expect("the answer is cached");
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    assert_eq!(
        read_answer(&cached, asked).unwrap().assumes,
        names(&["free-constructors"])
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Every shape of `assumes` that is no list of distinct nonblank names makes the answer
/// `malformed`, naming what is wrong, whatever its `end`, as a malformed `readings` does.
#[test]
fn an_ill_shaped_assumes_member_is_malformed() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    for (member, expected) in [
        (
            r#""assumes": "free-constructors""#,
            "`assumes` is not a JSON array",
        ),
        (r#""assumes": {}"#, "`assumes` is not a JSON array"),
        (r#""assumes": null"#, "`assumes` is not a JSON array"),
        (r#""assumes": [1]"#, "`assumes[0]` is not a string"),
        (r#""assumes": [""]"#, "`assumes[0]` is blank"),
        (
            r#""assumes": ["free-constructors", "  "]"#,
            "`assumes[1]` is blank",
        ),
        (
            r#""assumes": ["free-constructors", "free-constructors"]"#,
            "`assumes[1]`: `free-constructors` is listed twice",
        ),
    ] {
        for end in [
            r#""end": "final""#,
            r#""end": "rejected""#,
            r#""end": "could-not-apply", "reason": "x""#,
            r#""end": "exhausted", "reason": "x""#,
            r#""end": "unavailable", "reason": "x""#,
        ] {
            let bytes = format!(r#"{{{end}, "readings": [], {member}}}"#);
            let failure = read_answer(bytes.as_bytes(), asked).unwrap_err();
            assert_eq!(failure.kind, "malformed", "{bytes}: {}", failure.detail);
            assert!(
                failure.detail.starts_with(expected),
                "{bytes}: {}",
                failure.detail
            );
        }
    }
}

// ---- class: the kind of could-not-apply an adapter states ----

/// `class` is read on a `could-not-apply` answer as its one word; absent it states none, and an
/// answer without it reads exactly as before. The row's `answer` shows none of it; the
/// document's row states it beside the answer, only where the answer states one.
#[test]
fn a_could_not_apply_answer_states_its_class() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    let plain = read_answer(
        br#"{"end": "could-not-apply", "reason": "x", "readings": []}"#,
        asked,
    )
    .unwrap();
    assert_eq!(plain.class, None);
    let classed = read_answer(
        br#"{"end": "could-not-apply", "reason": "x", "readings": [], "class": "backend-refused"}"#,
        asked,
    )
    .unwrap();
    assert_eq!(classed.class.as_deref(), Some("backend-refused"));
    assert_eq!(classed.end, plain.end);
    assert_eq!(classed.value(), plain.value());
    let mut row = json!({"implementation": "cpu"});
    with_answer(&mut row, &plain);
    assert_eq!(
        row,
        json!({"implementation": "cpu", "answer": plain.value()})
    );
    with_answer(&mut row, &classed);
    assert_eq!(row["class"], json!("backend-refused"));
    assert_eq!(row["answer"], plain.value());
}

/// A cached `could-not-apply` answer keeps its `class`: the answer cache stores the
/// implementation's stdout as written, and a cache hit is read by the protocol's own reading.
#[test]
fn a_cached_answer_keeps_its_class() {
    let dir = std::env::temp_dir().join(format!("kink-flow-class-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let store = kink_corpus::Store::new(&dir);
    let implementation = second(END);
    let key = AnswerKey::new(&implementation, "aa", "bb");
    let stdout =
        br#"{"end": "could-not-apply", "reason": "x", "readings": [], "class": "adapter-refused"}"#;
    key.write(&store, stdout);
    let cached = key.read(&store).expect("the answer is cached");
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    assert_eq!(
        read_answer(&cached, asked).unwrap().class.as_deref(),
        Some("adapter-refused")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `class` that is no one word makes a `could-not-apply` answer `malformed`, naming what is
/// wrong; and a `class` beside any other end word makes the answer `malformed`, whatever its
/// shape, since the member means nothing there.
#[test]
fn an_ill_shaped_or_misplaced_class_is_malformed() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    for (member, expected) in [
        (r#""class": ["backend-refused"]"#, "`class` is not a string"),
        (r#""class": 1"#, "`class` is not a string"),
        (r#""class": null"#, "`class` is not a string"),
        (r#""class": """#, "`class` is blank"),
        (r#""class": "  ""#, "`class` is blank"),
        (
            r#""class": "backend refused""#,
            "`class` is `backend refused`, which holds whitespace",
        ),
        (
            r#""class": "backend-refused\n""#,
            "`class` is `backend-refused\n`, which holds whitespace",
        ),
    ] {
        let bytes =
            format!(r#"{{"end": "could-not-apply", "reason": "x", "readings": [], {member}}}"#);
        let failure = read_answer(bytes.as_bytes(), asked).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{bytes}: {}", failure.detail);
        assert!(
            failure.detail.starts_with(expected),
            "{bytes}: {}",
            failure.detail
        );
    }
    let observing = Asked {
        observe: true,
        end_view: false,
    };
    for (end, asked) in [
        (r#""end": "final""#, asked),
        (r#""end": "stopped""#, asked),
        (r#""end": "horizon", "observations": {}"#, observing),
        (r#""end": "rejected""#, asked),
        (r#""end": "unavailable", "reason": "x""#, asked),
        (r#""end": "exhausted", "reason": "x""#, asked),
    ] {
        let bytes = format!(r#"{{{end}, "readings": [], "class": "backend-refused"}}"#);
        let failure = read_answer(bytes.as_bytes(), asked).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{bytes}: {}", failure.detail);
        assert!(
            failure.detail.contains("states no `class`"),
            "{bytes}: {}",
            failure.detail
        );
        // The same answer without the member reads.
        let without = format!(r#"{{{end}, "readings": []}}"#);
        let read = read_answer(without.as_bytes(), asked);
        assert!(
            read.as_ref()
                .map_or_else(|failure| failure.kind != "malformed", |_| true),
            "{without}: {read:?}"
        );
    }
}

/// `compare --fill`'s text names each implementation's `could-not-apply` answers by class, those
/// without one apart, on a line of its own only where it has any.
#[test]
fn a_fill_counts_could_not_apply_answers_by_class() {
    let entry = |name: &str, classes: Value, unclassed: usize| {
        json!({"implementation": name,
               "counts": {"ran": 1, "present": 0, "refused": 0, "failed": 0},
               "could_not_apply": {"classes": classes, "unclassed": unclassed},
               "ran": [], "present": [], "refused": [], "failed": []})
    };
    let document = json!({
        "schema": fill::FILL_SCHEMA,
        "refusal": null,
        "records": null,
        "implementations": [
            entry("a", json!({"adapter-refused": 1, "backend-refused": 3}), 2),
            entry("b", json!({}), 0),
            entry("c", json!({}), 1),
        ],
    });
    assert_eq!(
        fill::text(&document).unwrap(),
        "a: 1 ran, 0 present, 0 refused, 0 failed\n  could-not-apply: adapter-refused 1, \
         backend-refused 3; 2 without a class\nb: 1 ran, 0 present, 0 refused, 0 failed\nc: 1 \
         ran, 0 present, 0 refused, 0 failed\n  could-not-apply: 1 without a class\n"
    );
}

/// A gap the definition leaves (`incomplete`, the definition silent and the answer answering)
/// carries the answer's picks as `registry`, sorted, and its detail names each; its verdict and
/// status are unchanged. Without picks, or where the implementation is the silent side, or both
/// are, nothing is added.
#[test]
fn a_gap_the_definition_leaves_names_the_answer_s_picks() {
    let implementation = second(END);
    let view = &implementation.views[0];
    let picked = Stated {
        picks: picks(&[
            ("rangemap-choice-which-key", "least-first"),
            ("find-negative-index", "from-start"),
        ]),
        ..stated(StatedEnd::Ended(EndWord::Final), true, false)
    };
    let plain = stated(StatedEnd::Ended(EndWord::Final), true, false);
    let definition_silent = Silence {
        definition: Some(json!("\"KK-7\"")),
        implementation: None,
        undecided: None,
    };
    let gap = definition_silent.row(view, "krust-direct");
    let mut rows = vec![gap.clone()];
    with_registry(&mut rows, &picked);
    assert_eq!(rows[0]["verdict"], INCOMPLETE_VERDICT);
    assert_eq!(rows[0]["status"], gap["status"]);
    assert_eq!(rows[0]["incomplete"], gap["incomplete"]);
    assert_eq!(
        rows[0]["registry"],
        json!([
            {"row": "find-negative-index", "pick": "from-start"},
            {"row": "rangemap-choice-which-key", "pick": "least-first"},
        ])
    );
    assert_eq!(
        rows[0]["detail"],
        json!(format!(
            "{}; the definition names no value; the answer picks from-start (find-negative-index); \
             the definition names no value; the answer picks least-first (rangemap-choice-which-key)",
            gap["detail"].as_str().unwrap()
        ))
    );
    // Without picks the gap is as it was.
    let mut rows = vec![gap.clone()];
    with_registry(&mut rows, &plain);
    assert_eq!(rows[0], gap);
    // The implementation's silence, and two silences, are no value of the answer to annotate.
    for silence in [
        Silence {
            definition: None,
            implementation: Some(json!("\"KK-9\"")),
            undecided: None,
        },
        Silence {
            definition: Some(json!("\"KK-7\"")),
            implementation: Some(json!("\"KK-9\"")),
            undecided: None,
        },
    ] {
        let row = silence.row(view, "krust-direct");
        let mut rows = vec![row.clone()];
        with_registry(&mut rows, &picked);
        assert_eq!(rows[0], row);
    }
}

/// A `different` row of an answer with picks carries them as `registry`, an annotation only:
/// its verdict, status, detail and difference are unchanged. An `equal` row carries nothing.
#[test]
fn a_difference_of_an_answer_with_picks_is_annotated_only() {
    let implementation = second("{ name = \"accepts\", kind = \"accepts\", required = true }");
    let view = &implementation.views[0];
    let picked = Stated {
        picks: picks(&[("find-negative-index", "from-start")]),
        ..stated(StatedEnd::Ended(EndWord::Final), true, false)
    };
    let different = acceptance_row(view, &Acceptance::Rejected, &picked, None);
    assert_eq!(different["verdict"], "different");
    let mut rows = vec![different.clone()];
    with_registry(&mut rows, &picked);
    let mut expected = different.clone();
    expected["registry"] = json!([{"row": "find-negative-index", "pick": "from-start"}]);
    assert_eq!(rows[0], expected);
    let equal = acceptance_row(view, &Acceptance::Accepted, &picked, None);
    assert_eq!(equal["verdict"], "equal");
    let mut rows = vec![equal.clone()];
    with_registry(&mut rows, &picked);
    assert_eq!(rows[0], equal);
}

/// A row's `registry` enters no lock row: the verdict rows and the check rows of a document are
/// the same with and without it, so an answer whose picks alone change moves no lock row.
#[test]
fn a_lock_records_no_registry() {
    let registry = json!([{"row": "find-negative-index", "pick": "from-start"}]);
    let document = |registry: Option<&Value>| {
        let mut gap = json!({"view": "answer", "required": true, "verdict": "incomplete",
            "difference": null, "reason": null, "detail": "a gap", "status": 0,
            "incomplete": {"definition": "\"KK-7\""}});
        let mut different = json!({"view": "kore-text", "required": true,
            "verdict": "different", "difference": {"format": "kink-end/1", "at": "end"},
            "reason": null, "detail": null, "status": 1});
        let mut check = json!({"check": "same", "program": "p", "verdict": "does-not-hold",
            "classes": [{"subjects": ["specification"]}, {"subjects": ["krust-direct"]}],
            "beside": [], "reason": null});
        if let Some(registry) = registry {
            gap["registry"] = registry.clone();
            different["registry"] = registry.clone();
            check["registry"] = json!({"krust-direct": registry});
        }
        json!({
            "implementations": [{"name": "krust-direct"}],
            "rows": [{"implementation": "krust-direct", "program": "p",
                      "request_sha256": "r", "views": [gap, different]}],
            "checks": [check],
        })
    };
    let (with, without) = (document(Some(&registry)), document(None));
    assert_eq!(verdict_rows(&with), verdict_rows(&without));
    assert_eq!(verdict_rows(&with).len(), 2);
    assert_eq!(claims::check_rows(&with), claims::check_rows(&without));
}

// ---- `--jobs N` ----

/// A front end for compare on testdata/flow/unobservable: a program's inputs are its text, and
/// every end view is `equal`.
struct Texts;

impl Vocabulary for Texts {
    fn check(&self, _: &ImplementationSection) -> Result<(), String> {
        Ok(())
    }
    fn start(&self, _: &Pattern) -> Result<Value, String> {
        Err("no start is asked".to_owned())
    }
    fn inputs(
        &self,
        program: &Program,
        _: &mut dyn crate::admit::InputFiles,
    ) -> Result<Value, String> {
        Ok(match &program.source {
            Some(kink_corpus::ProgramSource::Text(text)) => json!({"PGM": text}),
            _ => json!({}),
        })
    }
    fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
        Ok(())
    }
    fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
        Ok(Judged::Equal {
            omitted: Vec::new(),
            compared_cells: 1,
        })
    }
    fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
        Err("no channel is asked".to_owned())
    }
    fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
        Err("no channel is asked".to_owned())
    }
}

/// The answer every fake implementation gives.
const FAKE_ANSWER: &str = r#"echo '{"end": "final", "readings": [], "cells": {}}'"#;

/// A fresh copy of testdata/flow/unobservable named `name`, with `FLOW.toml` its `[spec]`, the
/// programs `programs` (id, text) and `implementations`, and each (file, text) of `scripts`
/// beside it; an empty `runs/`, where a fake writes one file per run.
fn jobs_flow(
    name: &str,
    programs: &[(&str, &str)],
    implementations: &str,
    scripts: &[(&str, String)],
) -> PathBuf {
    let flow = kink_patch::repo::kink_root().join("testdata/flow/unobservable");
    let dir = std::env::temp_dir().join(format!(
        "kink-flow-compare-jobs-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("runs")).unwrap();
    std::fs::create_dir_all(dir.join("started")).unwrap();
    for entry in std::fs::read_dir(&flow).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "k") {
            std::fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
        }
    }
    let mut manifest = "[spec]\nentry = \"unobs.k\"\nmain_module = \"UNOBS\"\nsyntax_module = \
                        \"UNOBS-SYNTAX\"\n"
        .to_owned();
    for (id, text) in programs {
        manifest.push_str(&format!(
            "\n[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n"
        ));
    }
    manifest.push_str(implementations);
    std::fs::write(dir.join("FLOW.toml"), manifest).unwrap();
    for (file, text) in scripts {
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

/// A fake implementation that sleeps `seconds` and answers, writing its run's start and end
/// (nanoseconds) to a file of its own under `runs/`.
fn sleeping(seconds: f64) -> String {
    format!(
        "start=$(date +%s%N)\ncat > /dev/null\nsleep {seconds}\nrun=$(mktemp runs/run.XXXXXX)\n\
         echo \"$start $(date +%s%N)\" > \"$run\"\n{FAKE_ANSWER}\n"
    )
}

/// A fake implementation that, once started, waits until `want` runs of the flow have started
/// (each marks `started/`), or 30 seconds have passed, then sleeps `seconds` and answers, writing
/// its start and end as [`sleeping`] does. Admission's lower bounds (that `want` runs do run at
/// once where the memory holds them) are then read from the runs themselves, whatever the
/// host's load: with a fixed sleep, a run could end before a peer it was admitted beside had
/// started, so a loaded host showed fewer at once than were admitted. Its upper bounds are
/// unchanged, since a run past `want` waits for no one and still overlaps those in flight.
fn meeting(want: usize, seconds: f64) -> String {
    format!(
        "start=$(date +%s%N)\ncat > /dev/null\nmktemp started/run.XXXXXX > /dev/null\ni=0\n\
         while [ \"$(ls started | wc -l)\" -lt {want} ] && [ $i -lt 600 ]; do sleep 0.05; \
         i=$((i + 1)); done\nsleep {seconds}\nrun=$(mktemp runs/run.XXXXXX)\n\
         echo \"$start $(date +%s%N)\" > \"$run\"\n{FAKE_ANSWER}\n"
    )
}

/// The most runs of `dir`'s fakes that were in flight at one instant.
fn most_at_once(dir: &Path) -> usize {
    let mut edges = Vec::new();
    for entry in std::fs::read_dir(dir.join("runs")).unwrap() {
        let text = std::fs::read_to_string(entry.unwrap().path()).unwrap();
        let (start, end) = text.trim().split_once(' ').unwrap();
        edges.push((start.parse::<u128>().unwrap(), 1_i64));
        edges.push((end.parse::<u128>().unwrap(), -1_i64));
    }
    // An end before a start at one instant: two runs that only touch do not overlap.
    edges.sort_unstable();
    let (mut now, mut most) = (0_i64, 0_i64);
    for (_, edge) in edges {
        now += edge;
        most = most.max(now);
    }
    usize::try_from(most).unwrap()
}

/// The document with each row's `wall_ms`, host time, its lock's path, the fixture's, and the
/// implementations admitted on the reserve alone, which only N above one names, left out.
fn without_wall_ms(mut document: Value) -> Value {
    for row in document["rows"].as_array_mut().unwrap() {
        row["wall_ms"] = Value::Null;
    }
    document["lock"]["path"] = Value::Null;
    document
        .as_object_mut()
        .unwrap()
        .remove(ADMITTED_ON_RESERVE);
    document
}

/// A host whose memory holds every run.
#[allow(clippy::unnecessary_wraps)]
const fn ample_memory() -> Option<jobs::Memory> {
    Some(jobs::Memory {
        available_kib: u64::MAX / 4,
        total_kib: 1 << 30,
    })
}

/// A host with no memory available.
#[allow(clippy::unnecessary_wraps)]
const fn no_memory() -> Option<jobs::Memory> {
    Some(jobs::Memory {
        available_kib: 0,
        total_kib: 1 << 30,
    })
}

/// A host with 2100 MiB available, of 16 GiB.
#[allow(clippy::unnecessary_wraps)]
const fn memory_for_two() -> Option<jobs::Memory> {
    Some(jobs::Memory {
        available_kib: 2100 * 1024,
        total_kib: 16 << 20,
    })
}

/// A host whose memory cannot be read.
const fn unknown_memory() -> Option<jobs::Memory> {
    None
}

/// Compare's pools built on this thread read `memory` for the host's.
fn with_memory(memory: jobs::MemoryReader) {
    jobs::TEST_MEMORY.with(|reader| reader.set(Some(memory)));
}

/// Admission is a function of the memory available, the reserve, the next run's peak, the
/// peaks and count of the runs in flight and the ceiling: with nothing in flight it admits
/// whatever the memory; else never at the ceiling; else where the memory holds the next peak
/// beside every peak in flight and the reserve; and where the memory is unknown, by the ceiling
/// alone.
#[test]
fn jobs_admission_counts_every_run_in_flight_at_its_peak() {
    use jobs::admits;
    // Nothing in flight: the run starts, even with no memory, a peak above it or ceiling one.
    assert!(admits(Some(0), 0, 0, 0, 0, 4));
    assert!(admits(Some(0), 1 << 20, 40 << 20, 0, 0, 1));
    assert!(admits(None, 0, u64::MAX, 0, 0, 2));
    // The sum rule: next + in flight + reserve against what is available.
    assert!(admits(Some(100), 10, 40, 50, 1, 4));
    assert!(!admits(Some(99), 10, 40, 50, 1, 4));
    assert!(!admits(Some(100), 11, 40, 50, 1, 4));
    assert!(!admits(Some(100), 10, 41, 50, 1, 4));
    assert!(!admits(Some(100), 10, 40, 51, 2, 4));
    // Runs that declare no peak are admitted on the reserve alone.
    assert!(admits(Some(10), 10, 0, 0, 3, 4));
    assert!(!admits(Some(9), 10, 0, 0, 3, 4));
    // No sum overflows into an admission.
    assert!(!admits(
        Some(u64::MAX - 1),
        u64::MAX,
        u64::MAX,
        u64::MAX,
        1,
        4
    ));
    // The ceiling, whatever the memory.
    assert!(!admits(Some(u64::MAX), 0, 0, 0, 4, 4));
    assert!(admits(Some(u64::MAX), 0, 0, 0, 3, 4));
    // No meminfo: the ceiling alone.
    assert!(admits(None, u64::MAX, u64::MAX, u64::MAX, 3, 4));
    assert!(!admits(None, 0, 0, 0, 4, 4));
    // The reserve: as given, else a tenth of the total.
    let memory = jobs::Memory {
        available_kib: 5,
        total_kib: 1000,
    };
    assert_eq!(jobs::reserve_of(None, memory), 100);
    assert_eq!(jobs::reserve_of(Some(7), memory), 7);
}

/// `/proc/meminfo` is read for `MemAvailable` and `MemTotal`, in kB; a text missing either
/// gives no memory, so admission falls back to the ceiling.
#[test]
fn jobs_meminfo_reads_available_and_total() {
    let text = "MemTotal:       65536000 kB\nMemFree:         1000 kB\nMemAvailable:   \
                32000000 kB\nBuffers:            8 kB\n";
    assert_eq!(
        jobs::meminfo(text),
        Some(jobs::Memory {
            available_kib: 32_000_000,
            total_kib: 65_536_000
        })
    );
    assert_eq!(jobs::meminfo("MemTotal: 10 kB\nMemFree: 5 kB\n"), None);
    assert_eq!(jobs::meminfo("MemAvailable: 10 kB\n"), None);
    assert_eq!(jobs::meminfo("MemTotal: x kB\nMemAvailable: 10 kB\n"), None);
    assert_eq!(jobs::meminfo(""), None);
}

/// The files under `dir`, by name, with their contents.
fn files_of(dir: &Path) -> BTreeMap<String, String> {
    std::fs::read_dir(dir).map_or_else(
        |_| BTreeMap::new(),
        |entries| {
            entries
                .map(|entry| {
                    let path = entry.unwrap().path();
                    (
                        path.file_name().unwrap().to_string_lossy().into_owned(),
                        std::fs::read_to_string(&path).unwrap(),
                    )
                })
                .collect()
        },
    )
}

/// `compare --jobs 3` gives the document, the lock, the committed answer records and the answer
/// cache `--jobs 1` gives, but for each row's `wall_ms`; its runs overlap, at most three at a
/// time, and each run's `wall_ms` is its own run's, not its wait. `again` asks what `one` asks,
/// so with one run after another it is answered from what `one`'s run stored, and so it is with
/// three.
#[test]
fn compare_jobs_overlaps_runs_and_changes_nothing_else() {
    // Overlap is asked of a host whose memory holds every run, not of this one.
    with_memory(ample_memory);
    let programs = [
        ("one", "emit(1)"),
        ("two", "emit(2)"),
        ("three", "emit(3)"),
        ("again", "emit(1)"),
    ];
    let implementations = "\n[[implementation]]\nname = \"a\"\ngiven = \"inputs\"\ncommand = \
                           [\"sh\", \"a.sh\"]\nidentity = { file = \"a.sh\" }\nanswers = \
                           \"answers-a\"\nmemory_mb = 64\nviews = [{ name = \"end\", required = \
                           true }]\n\n\
                           [[implementation]]\nname = \"b\"\ngiven = \"inputs\"\ncommand = \
                           [\"sh\", \"b.sh\"]\nviews = [{ name = \"end\", required = true }]\n";
    let compared = |jobs: usize| {
        let dir = jobs_flow(
            &format!("same-{jobs}"),
            &programs,
            implementations,
            &[("a.sh", sleeping(1.0)), ("b.sh", sleeping(1.0))],
        );
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let options = CompareOptions {
            lock: Some(dir.join("kink.lock")),
            jobs: std::num::NonZeroUsize::new(jobs),
            ..CompareOptions::default()
        };
        let document = command(&manifest, &options, Some(&Texts));
        assert!(document["refusal"].is_null(), "{document:#}");
        let cache = files_of(&dir.join(".kink-flow").join(ANSWERS_DIRECTORY));
        let stored = (
            std::fs::read_to_string(dir.join("kink.lock")).unwrap(),
            files_of(&dir.join("answers-a")),
            cache,
        );
        let most = most_at_once(&dir);
        std::fs::remove_dir_all(&dir).unwrap();
        (document, stored, most)
    };
    let (serial, serial_stored, serial_most) = compared(1);
    let (parallel, parallel_stored, parallel_most) = compared(3);
    // `b` declares no peak: N above one names it, N one names nothing.
    assert!(serial.get(ADMITTED_ON_RESERVE).is_none(), "{serial:#}");
    assert_eq!(parallel[ADMITTED_ON_RESERVE], json!(["b"]), "{parallel:#}");
    let sources = |document: &Value| {
        document["rows"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                format!(
                    "{} {} {}",
                    row["implementation"].as_str().unwrap(),
                    row["program"].as_str().unwrap(),
                    row["answer_source"].as_str().unwrap()
                )
            })
            .collect::<Vec<_>>()
    };
    // `again` is answered by what `one`'s run of `a` stored; `b`, which names no build, runs
    // on every program.
    let again = sources(&serial);
    assert!(again.contains(&"a one run".to_owned()), "{again:?}");
    assert!(
        !again.contains(&"a again run".to_owned()) && again.contains(&"b again run".to_owned()),
        "{again:?}"
    );
    assert_eq!(sources(&parallel), again);
    assert_eq!(
        without_wall_ms(parallel.clone()),
        without_wall_ms(serial.clone())
    );
    assert_eq!(parallel_stored, serial_stored);
    assert!(!serial_stored.1.is_empty() && !serial_stored.2.is_empty());
    assert_eq!(serial_most, 1);
    assert!((2..=3).contains(&parallel_most), "{parallel_most}");
    // Each run's `wall_ms` is its own: seven runs of a second, three at a time, wait up to two
    // seconds for a slot, and none is charged for it.
    for row in parallel["rows"].as_array().unwrap() {
        if let Some(wall_ms) = row["wall_ms"].as_u64() {
            assert!((1000..1800).contains(&wall_ms), "{row}");
        }
    }
}

/// The outcome of a compare at `--jobs jobs` (none for `None`) of `programs` under fakes that
/// sleep `seconds`, implementations `implementations`, on a host whose memory is `memory`:
/// the document, the lock and the most runs in flight at once.
fn compared_at(
    name: &str,
    programs: &[(&str, &str)],
    implementations: &str,
    seconds: f64,
    jobs: Option<usize>,
    reserve_kib: Option<u64>,
    memory: jobs::MemoryReader,
) -> (Value, String, usize) {
    compared_with(
        name,
        programs,
        implementations,
        &sleeping(seconds),
        jobs,
        reserve_kib,
        memory,
    )
}

/// [`compared_at`] with each fake run by `script` ([`sleeping`] or [`meeting`]).
fn compared_with(
    name: &str,
    programs: &[(&str, &str)],
    implementations: &str,
    script: &str,
    jobs: Option<usize>,
    reserve_kib: Option<u64>,
    memory: jobs::MemoryReader,
) -> (Value, String, usize) {
    with_memory(memory);
    let dir = jobs_flow(
        name,
        programs,
        implementations,
        &[("a.sh", script.to_owned()), ("b.sh", script.to_owned())],
    );
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let options = CompareOptions {
        lock: Some(dir.join("kink.lock")),
        jobs: jobs.and_then(std::num::NonZeroUsize::new),
        memory_reserve_kib: reserve_kib,
        ..CompareOptions::default()
    };
    let document = command(&manifest, &options, Some(&Texts));
    assert!(document["refusal"].is_null(), "{document:#}");
    let lock = std::fs::read_to_string(dir.join("kink.lock")).unwrap();
    let most = most_at_once(&dir);
    std::fs::remove_dir_all(&dir).unwrap();
    (document, lock, most)
}

const FOUR: [(&str, &str); 4] = [
    ("one", "emit(1)"),
    ("two", "emit(2)"),
    ("three", "emit(3)"),
    ("four", "emit(4)"),
];

/// `a`, which declares a peak of 1000 MiB, and `b`, which declares none.
const A_AND_B: &str = "\n[[implementation]]\nname = \"a\"\ngiven = \"inputs\"\ncommand = [\"sh\", \
                       \"a.sh\"]\nmemory_mb = 1000\nviews = [{ name = \"end\", required = true \
                       }]\n\n[[implementation]]\nname = \"b\"\ngiven = \"inputs\"\ncommand = \
                       [\"sh\", \"b.sh\"]\nviews = [{ name = \"end\", required = true }]\n";

/// `a` alone, declaring a peak of 1000 MiB.
const A_ALONE: &str = "\n[[implementation]]\nname = \"a\"\ngiven = \"inputs\"\ncommand = [\"sh\", \
                       \"a.sh\"]\nmemory_mb = 1000\nviews = [{ name = \"end\", required = true \
                       }]\n";

/// `--jobs auto` is a ceiling like any N: the document, but for `wall_ms` and the
/// implementations admitted on the reserve alone, and the lock are those of one run at a time.
#[test]
fn compare_jobs_auto_changes_nothing_but_the_host() {
    let auto = std::thread::available_parallelism().unwrap().get();
    let (serial, serial_lock, _) =
        compared_at("auto-1", &FOUR, A_AND_B, 0.2, None, None, ample_memory);
    let (parallel, parallel_lock, most) = compared_at(
        "auto-n",
        &FOUR,
        A_AND_B,
        0.2,
        Some(auto),
        None,
        ample_memory,
    );
    assert_eq!(without_wall_ms(parallel.clone()), without_wall_ms(serial));
    assert_eq!(parallel_lock, serial_lock);
    assert!(most <= auto, "{most} > {auto}");
    if auto > 1 {
        assert_eq!(parallel[ADMITTED_ON_RESERVE], json!(["b"]), "{parallel:#}");
    }
}

/// Admission follows the memory: with none available, runs are made one at a time whatever
/// the ceiling (a run starts whenever none is in flight); with room for two runs of 1000 MiB
/// beside a reserve of 50 MiB, at most two at once of a ceiling of four; with the memory
/// unknown, up to the ceiling. Every outcome is the one run at a time gives.
#[test]
fn compare_jobs_admits_runs_as_memory_holds_them() {
    let (serial, serial_lock, serial_most) =
        compared_at("memory-1", &FOUR, A_ALONE, 0.4, None, None, ample_memory);
    assert_eq!(serial_most, 1);
    let (none, none_lock, none_most) =
        compared_at("memory-0", &FOUR, A_ALONE, 0.4, Some(4), None, no_memory);
    assert_eq!(none_most, 1);
    let (two, two_lock, two_most) = compared_with(
        "memory-2",
        &FOUR,
        A_ALONE,
        &meeting(2, 0.2),
        Some(4),
        Some(50 * 1024),
        memory_for_two,
    );
    assert_eq!(two_most, 2);
    let (unknown, unknown_lock, unknown_most) = compared_with(
        "memory-unknown",
        &FOUR,
        A_ALONE,
        &meeting(3, 0.2),
        Some(4),
        None,
        unknown_memory,
    );
    assert!((3..=4).contains(&unknown_most), "{unknown_most}");
    for (document, lock) in [(none, none_lock), (two, two_lock), (unknown, unknown_lock)] {
        // `a` declares its peak: no implementation is admitted on the reserve alone.
        assert!(document.get(ADMITTED_ON_RESERVE).is_none(), "{document:#}");
        assert_eq!(without_wall_ms(document), without_wall_ms(serial.clone()));
        assert_eq!(lock, serial_lock);
    }
}

/// The implementations that declare no `memory_mb` are named only with a ceiling above one
/// (`--jobs 1` and no `--jobs` leave the document as it was), and `--output text` warns of them
/// once.
#[test]
fn compare_jobs_names_the_implementations_admitted_on_the_reserve_alone() {
    let programs = &FOUR[..1];
    let mut serial = None;
    for jobs in [None, Some(1)] {
        let (document, _, _) = compared_at(
            "reserve-1",
            programs,
            A_AND_B,
            0.0,
            jobs,
            None,
            ample_memory,
        );
        assert!(document.get(ADMITTED_ON_RESERVE).is_none(), "{document:#}");
        assert!(!text(&document).unwrap().contains("memory_mb"));
        serial = Some(document);
    }
    let (document, _, _) = compared_at(
        "reserve-2",
        programs,
        A_AND_B,
        0.0,
        Some(2),
        None,
        ample_memory,
    );
    assert_eq!(document[ADMITTED_ON_RESERVE], json!(["b"]), "{document:#}");
    // The verdicts rendering never reads it.
    assert_eq!(
        crate::verdicts::verdicts(&document),
        crate::verdicts::verdicts(&serial.unwrap())
    );
    let rendered = text(&document).unwrap();
    assert_eq!(
        rendered
            .lines()
            .filter(|line| line.starts_with("warning:"))
            .collect::<Vec<_>>(),
        [
            "warning: --jobs admits the runs of `b` on the memory reserve alone: declare \
          `memory_mb`, the peak of one run in MiB"
        ],
        "{rendered}"
    );
    // Where every implementation declares its peak, nothing is named.
    let (document, _, _) = compared_at(
        "reserve-a",
        programs,
        A_ALONE,
        0.0,
        Some(2),
        None,
        ample_memory,
    );
    assert!(document.get(ADMITTED_ON_RESERVE).is_none(), "{document:#}");
}

/// A run the clock cancels at `--jobs 2` is that row's `timeout` alone: the other rows of its
/// implementation, and the other implementation's, are answered as ever.
#[test]
fn compare_jobs_keeps_a_timeout_to_its_row() {
    let flaky = format!(
        "if mkdir first 2> /dev/null; then exec sleep 30; fi\ncat > /dev/null\n{FAKE_ANSWER}\n"
    );
    let dir = jobs_flow(
        "timeout",
        &[("one", "emit(1)"), ("two", "emit(2)"), ("three", "emit(3)")],
        "\n[[implementation]]\nname = \"flaky\"\ngiven = \"inputs\"\ncommand = [\"sh\", \
         \"flaky.sh\"]\ntime_ms = 1500\nviews = [{ name = \"end\", required = true }]\n\n\
         [[implementation]]\nname = \"steady\"\ngiven = \"inputs\"\ncommand = [\"sh\", \
         \"steady.sh\"]\nviews = [{ name = \"end\", required = true }]\n",
        &[("flaky.sh", flaky), ("steady.sh", sleeping(0.2))],
    );
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let options = CompareOptions {
        jobs: std::num::NonZeroUsize::new(2),
        ..CompareOptions::default()
    };
    let document = command(&manifest, &options, Some(&Texts));
    std::fs::remove_dir_all(&dir).unwrap();
    let rows = document["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 6, "{document:#}");
    let (stopped, answered): (Vec<_>, Vec<_>) =
        rows.iter().partition(|row| row["failure"].is_object());
    assert_eq!(stopped.len(), 1, "{document:#}");
    let stopped = stopped[0];
    assert_eq!(stopped["implementation"], "flaky");
    assert_eq!(stopped["failure"]["kind"], "timeout");
    assert_eq!(stopped["clock_stopped"], "implementation");
    assert!(stopped["wall_ms"].is_null());
    for row in answered {
        assert!(row["clock_stopped"].is_null(), "{row}");
        assert_eq!(row["views"][0]["verdict"], "equal", "{row}");
    }
    assert_eq!(document["summary"]["failures"], 1, "{document:#}");
}

/// A failure quotes a short stderr whole, and a long one by both ends, the bytes left out counted
/// between them: a JVM exception's class, written first, survives a long stack.
#[test]
fn a_failure_quotes_both_ends_of_a_long_stderr() {
    assert_eq!(protocol::quoted_end(b"short"), "short");
    let whole = vec![b'x'; 2 * STDERR_QUOTED];
    assert_eq!(protocol::quoted_end(&whole), "x".repeat(2 * STDERR_QUOTED));
    let mut long = b"Exception in thread \"main\" scala.MatchError".to_vec();
    long.extend(vec![b'.'; 3 * STDERR_QUOTED]);
    long.extend(b"at Generator.scala:142");
    let quoted = protocol::quoted_end(&long);
    assert!(
        quoted.starts_with("Exception in thread \"main\" scala.MatchError"),
        "{quoted}"
    );
    assert!(quoted.ends_with("at Generator.scala:142"), "{quoted}");
    let left_out = long.len() - 2 * STDERR_QUOTED;
    assert!(
        quoted.contains(&format!("\n[.. {left_out} bytes left out ..]\n")),
        "{quoted}"
    );
    assert_eq!(
        quoted.len(),
        2 * STDERR_QUOTED + format!("\n[.. {left_out} bytes left out ..]\n").len()
    );
}

/// A memoized fake (`super::staged`) that states one call per program, its bytes the length of
/// the request line with the `misses` word's own length taken out (`stop` is two bytes shorter
/// than `record`), so programs of distinct lengths make distinct calls and a walk states the
/// call its record conversation makes. A call made live (`record`) waits until `want` calls have
/// started (each marks `started/`, at most 30 seconds), sleeps `seconds`, writes its start and
/// end under `runs/` as [`sleeping`] does, and replies; then the fake answers.
fn staged_meeting(want: usize, seconds: f64) -> String {
    format!(
        "read -r req\nn=${{#req}}\ncase \"$req\" in *'\"misses\":\"record\"'*) ;; *) n=$((n + 2)) ;; \
         esac\nprintf '{{\"call\":{{\"session\":\"s\",\"request\":\"%s\"}}}}\\n' \"$n\"\nread -r \
         reply\ncase \"$reply\" in\n  *'\"run\":true'*)\n    start=$(date +%s%N)\n    mktemp \
         started/run.XXXXXX > /dev/null\n    i=0\n    while [ \"$(ls started | wc -l)\" -lt {want} \
         ] && [ $i -lt 600 ]; do sleep 0.05; i=$((i + 1)); done\n    sleep {seconds}\n    \
         run=$(mktemp runs/run.XXXXXX)\n    echo \"$start $(date +%s%N)\" > \"$run\"\n    printf \
         '{{\"raw\":\"ran %s\"}}\\n' \"$n\" ;;\n  *'\"raw\"'*) ;;\n  *) exit 0 ;;\nesac\n\
         {FAKE_ANSWER}\n"
    )
}

/// Four programs of distinct lengths: four distinct calls of [`staged_meeting`].
const FOUR_LENGTHS: [(&str, &str); 4] = [
    ("one", "emit(1)"),
    ("two", "emit(22)"),
    ("three", "emit(333)"),
    ("four", "emit(4444)"),
];

/// The memoized leg `a` (`a.sh`, its identities the file `pin`, so that fakes that wait alike
/// share their records), its record conversations declared at `calls_memory`
/// (`calls.memory_mb`, none where empty), and `b`, which accepts every program: the check's other
/// subject, so that a fill asks `a` on every program.
fn staged_pair(calls_memory: &str) -> String {
    format!(
        "\n[[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n[[implementation]]\nname = \
         \"a\"\ngiven = \"inputs\"\ncommand = [\"sh\", \"a.sh\"]\nidentity = {{ file = \"pin\" \
         }}\nanswers = \"answers-a\"\ncalls = {{ identity = {{ file = \"pin\" }}{calls_memory} \
         }}\ntime_ms = 60000\nviews = [{{ projection = \"acc\", required = true }}]\n\n\
         [[implementation]]\nname = \"b\"\ngiven = \"inputs\"\ncommand = [\"sh\", \"b.sh\"]\n\
         identity = {{ file = \"b.sh\" }}\nviews = [{{ projection = \"acc\", required = true \
         }}]\n\n[[check]]\nname = \"agree\"\nprojection = \"acc\"\nsubjects = [\"a\", \"b\"]\n"
    )
}

/// `compare --fill --only a` of [`FOUR_LENGTHS`] under `implementations` with `a.sh` the
/// script `script`, at `--jobs jobs` with `reserve_kib` kept free, on a host whose memory is
/// `memory`: the document, the call records' (name, bytes), and the most calls in flight at once.
fn filled_with(
    name: &str,
    implementations: &str,
    script: &str,
    jobs: usize,
    reserve_kib: Option<u64>,
    memory: jobs::MemoryReader,
) -> (Value, Vec<(String, Vec<u8>)>, usize) {
    with_memory(memory);
    let dir = jobs_flow(
        name,
        &FOUR_LENGTHS,
        implementations,
        &[
            ("a.sh", script.to_owned()),
            ("b.sh", FAKE_ANSWER.to_owned()),
            ("pin", "1\n".to_owned()),
        ],
    );
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let options = CompareOptions {
        only: vec!["a".to_owned()],
        jobs: std::num::NonZeroUsize::new(jobs),
        memory_reserve_kib: reserve_kib,
        ..CompareOptions::default()
    };
    let (document, status) = fill::command(&manifest, &options, Some(&Texts));
    assert_eq!(status, EXIT_YES, "{document:#}");
    let mut records = std::fs::read_dir(dir.join("answers-a"))
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            (
                path.file_name().unwrap().to_str().unwrap().to_owned(),
                std::fs::read(&path).unwrap(),
            )
        })
        .collect::<Vec<_>>();
    records.sort();
    let most = most_at_once(&dir);
    std::fs::remove_dir_all(&dir).unwrap();
    (document, records, most)
}

/// The record pass of `compare --fill --jobs N` (`super::staged`, "The schedule") admits each
/// record conversation at its declared `calls.memory_mb`, the adapter with every backend it
/// starts: with room for two conversations of 1000 MiB beside a reserve of 50 MiB, exactly two of
/// four programs' calls are made at once under a ceiling of four (the calls wait for a second,
/// so two that may overlap do). Undeclared, the conversations are made one at a time, whatever
/// the memory. The documents and records are those of `--jobs 1` either way.
#[test]
fn a_fill_admits_its_record_conversations_at_their_declared_peak() {
    let declared = staged_pair(", memory_mb = 1000");
    let (serial, serial_records, serial_most) = filled_with(
        "fill-record-1",
        &declared,
        &staged_meeting(1, 0.1),
        1,
        None,
        ample_memory,
    );
    assert_eq!(serial_most, 1);
    assert_eq!(
        serial_records.len(),
        8,
        "four calls and four notes: {serial:#}"
    );
    let (two, two_records, two_most) = filled_with(
        "fill-record-2",
        &declared,
        &staged_meeting(2, 0.3),
        4,
        Some(50 * 1024),
        memory_for_two,
    );
    assert_eq!(two_most, 2, "{two:#}");
    let (sole, sole_records, sole_most) = filled_with(
        "fill-record-sole",
        &staged_pair(""),
        &staged_meeting(1, 0.3),
        4,
        None,
        ample_memory,
    );
    assert_eq!(sole_most, 1, "{sole:#}");
    for (document, records) in [(two, two_records), (sole, sole_records)] {
        let mut document = document;
        document
            .as_object_mut()
            .unwrap()
            .remove(ADMITTED_ON_RESERVE);
        assert_eq!(document, serial);
        assert_eq!(records, serial_records);
    }
}

fn aux_scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "kink-flow-test-{name}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// `[auxiliary]` case inputs: parsed on case documents and inline `[[program]]`, excluded from
/// `program_digest`, forwarded only to implementations declaring `auxiliary = [...]` with
/// recursive `$text-file` / `$file` / `$data-file` resolution inside `CaseRoot`, refused on
/// missing keys / path escapes / cycles, and invalidating `request_sha256` when changed.
#[test]
fn auxiliary_case_inputs_resolve_and_stay_out_of_program_digest() {
    let dir = aux_scratch("auxiliary-inputs");
    std::fs::write(
        dir.join("calc.k"),
        "module CALC\n  imports INT\n  configuration <k> $PGM:Int </k>\nendmodule\n",
    )
    .unwrap();
    std::fs::create_dir_all(dir.join("cases/sub")).unwrap();
    std::fs::write(dir.join("cases/prog.src"), "fn main() { 42 }\n").unwrap();
    std::fs::write(dir.join("cases/raw.bin"), [0xde, 0xad, 0xbe, 0xef]).unwrap();
    std::fs::write(dir.join("cases/sub/nested.txt"), "nested-value").unwrap();
    std::fs::write(
        dir.join("cases/sub/meta.toml"),
        "tag = \"v1\"\nbody = { \"$text-file\" = \"nested.txt\" }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("cases/c1.toml"),
        r#"
[inputs]
PGM = "1"

[auxiliary]
source = { "$text-file" = "prog.src" }
blob = { "$file" = "raw.bin" }
meta = { "$data-file" = "sub/meta.toml" }
flag = true
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("cases/named.toml"),
        r#"
[[case]]
name = "one"
[case.inputs]
PGM = "2"
[case.auxiliary]
source = { "$text-file" = "prog.src" }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("FLOW.toml"),
        r#"
[spec]
entry = "calc.k"
main_module = "CALC"

[[program]]
cases = "cases/c1.toml"

[[program]]
cases = "cases/named.toml"

[[implementation]]
name = "plain"
command = ["echo"]
given = "inputs"
views = [{ name = "end", required = true }]

[[implementation]]
name = "opting"
command = ["echo"]
given = "inputs"
auxiliary = ["source", "blob", "meta", "flag"]
views = [{ name = "end", required = true }]
"#,
    )
    .unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let cases = case_root(&manifest).unwrap();
    let p1 = &manifest.programs[0];
    let p2 = &manifest.programs[1];
    assert_eq!(p1.id, "cases/c1.toml");
    assert_eq!(p2.id, "cases/named.toml#one");

    // `program_digest` is completely independent of `[auxiliary]`.
    let mut p1_without_aux = p1.clone();
    p1_without_aux.auxiliary.clear();
    let ci = crate::admit::CaseInputs::text("1");
    assert_eq!(
        crate::digest::program_digest(p1, &ci),
        crate::digest::program_digest(&p1_without_aux, &ci),
    );

    // Non-opting implementation receives no `auxiliary` key and keeps exact `request_sha256`.
    let plain = &manifest.implementations[0];
    let opting = &manifest.implementations[1];
    let plain_aux = resolve_auxiliary(&cases, p1, plain).unwrap();
    assert_eq!(plain_aux, None);
    let plain_req = request(
        &manifest,
        p1,
        plain,
        &json!({"PGM": "1"}),
        None,
        None,
        plain_aux,
    )
    .unwrap();
    assert!(plain_req.get("auxiliary").is_none());

    // Opting implementation receives all declared auxiliary keys resolved recursively.
    let opting_aux = resolve_auxiliary(&cases, p1, opting).unwrap().unwrap();
    assert_eq!(
        opting_aux,
        json!({
            "source": "fn main() { 42 }\n",
            "blob": { "$hex": "deadbeef" },
            "meta": { "tag": "v1", "body": "nested-value" },
            "flag": true,
        })
    );
    let req_before = request(
        &manifest,
        p1,
        opting,
        &json!({"PGM": "1"}),
        None,
        None,
        Some(opting_aux),
    )
    .unwrap();
    let sha_before = digest(canonical_json(&req_before).as_bytes());

    // Editing a referenced auxiliary file changes `request_sha256` (cache/lock invalidation).
    std::fs::write(dir.join("cases/prog.src"), "fn main() { 99 }\n").unwrap();
    let opting_aux_after = resolve_auxiliary(&cases, p1, opting).unwrap();
    let req_after = request(
        &manifest,
        p1,
        opting,
        &json!({"PGM": "1"}),
        None,
        None,
        opting_aux_after,
    )
    .unwrap();
    let sha_after = digest(canonical_json(&req_after).as_bytes());
    assert_ne!(sha_before, sha_after);

    // Missing auxiliary key on `p2` (only declares `source`, not `blob`) -> `missing-auxiliary`.
    let missing = resolve_auxiliary(&cases, p2, opting).unwrap_err();
    assert_eq!(
        (missing.reason(), missing.status()),
        ("missing-auxiliary", EXIT_UNASKED)
    );
    assert!(missing.detail().contains("blob"), "{}", missing.detail());

    // Cycle in `$data-file` is refused cleanly.
    std::fs::write(
        dir.join("cases/a.toml"),
        "next = { \"$data-file\" = \"b.toml\" }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("cases/b.toml"),
        "next = { \"$data-file\" = \"a.toml\" }\n",
    )
    .unwrap();
    let mut cyclic = p1.clone();
    cyclic.auxiliary = toml::from_str("source = { \"$data-file\" = \"a.toml\" }\n").unwrap();
    let mut only_source = opting.clone();
    only_source.auxiliary = vec!["source".to_owned()];
    let err = resolve_auxiliary(&cases, &cyclic, &only_source).unwrap_err();
    assert_eq!(err.reason(), "missing-auxiliary");
    assert!(
        err.detail().contains("already being read"),
        "{}",
        err.detail()
    );

    // Path escape outside CaseRoot is refused cleanly.
    let mut escape = p1.clone();
    escape.auxiliary =
        toml::from_str("source = { \"$text-file\" = \"../../../../etc/passwd\" }\n").unwrap();
    let err = resolve_auxiliary(&cases, &escape, &only_source).unwrap_err();
    assert_eq!(err.reason(), "missing-auxiliary");

    // Sibling keys beside `$text-file` are refused cleanly.
    let mut sibling = p1.clone();
    sibling.auxiliary =
        toml::from_str("source = { \"$text-file\" = \"prog.src\", extra = 1 }\n").unwrap();
    let err = resolve_auxiliary(&cases, &sibling, &only_source).unwrap_err();
    assert_eq!(err.reason(), "missing-auxiliary");
    assert!(err.detail().contains("must hold only"), "{}", err.detail());

    std::fs::remove_dir_all(&dir).unwrap();
}

/// `relation = "peers"` on `[[projection]]`: validation rules, pure peer-to-peer execution
/// skipping spec baselines and emitting zero spec-vs-impl verdict rows/locks, catching peer
/// disagreements and missing/failed peers on required peer checks, and `answer_space = "projected"`
/// manifest + request serialization and K-flow refusal.
#[test]
fn peer_relation_and_answer_space_validation_and_execution() {
    // 1. Validation rules for `relation = "peers"` and `answer_space`.
    let spec = "[spec]\nentry = \"stub.k\"\nmain_module = \"STUB\"\n\n[[program]]\nid = \"p1\"\ntext = \"1\"\n";
    let err = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\nkind = \"trace\"\nchannels = [\"c\"]\nrelation = \"peers\"\n[observe]\n[[observe.point]]\nname = \"c\"\nbefore = [\"r\"]\nstutter = \"count\"\ncells = [\"out\"]\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(err.message.contains("trace"), "{err}");

    let err = FlowManifest::decode(
        &format!(
            "{spec}[run]\nprojections = [\"p\"]\n[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(err.message.contains("peer projection"), "{err}");

    let err = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n[[implementation]]\nname = \"a\"\ncommand = [\"x\"]\ngiven = \"inputs\"\nviews = [{{ projection = \"p\", required = true }}]\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(err.message.contains("relation = \"peers\""), "{err}");

    let err = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n[[implementation]]\nname = \"a\"\ncommand = [\"x\"]\ngiven = \"inputs\"\nviews = [{{ projection = \"p\" }}]\n[[check]]\nname = \"c\"\nprojection = \"p\"\nsubjects = [\"specification\", \"a\"]\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(err.message.contains("no `specification` subject"), "{err}");

    let err = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n[[implementation]]\nname = \"a\"\ncommand = [\"x\"]\ngiven = \"inputs\"\nviews = [{{ projection = \"p\" }}]\n[[check]]\nname = \"c\"\nprojection = \"p\"\nsubjects = \"all\"\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(err.message.contains("at least two"), "{err}");

    // `subjects = "all"` on a peer projection expands to only implementations viewing it,
    // excluding `"specification"`. `run_projections` and `record_cells` ignore peer projections.
    let manifest = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n[[implementation]]\nname = \"a\"\ncommand = [\"x\"]\ngiven = \"inputs\"\nanswer_space = \"projected\"\nviews = [{{ projection = \"p\" }}]\n[[implementation]]\nname = \"b\"\ncommand = [\"y\"]\ngiven = \"inputs\"\nviews = [{{ projection = \"p\" }}]\n[[check]]\nname = \"eq\"\nprojection = \"p\"\nsubjects = \"all\"\n"
        ),
        Path::new("."),
    )
    .unwrap();
    assert_eq!(manifest.checks[0].subjects, ["a", "b"]);
    assert!(manifest.run_projections().is_empty());
    assert_eq!(manifest.record_cells, Some(Vec::new()));
    assert_eq!(
        manifest.implementations[0].answer_space,
        crate::manifest::AnswerSpace::Projected
    );
    assert_eq!(
        manifest.implementations[1].answer_space,
        crate::manifest::AnswerSpace::Cells
    );
    // `request()` includes `answer_space` only when `projected`.
    let req_proj = request(
        &manifest,
        &manifest.programs[0],
        &manifest.implementations[0],
        &json!({}),
        None,
        None,
        None,
    )
    .unwrap();
    assert_eq!(req_proj["answer_space"], "projected");
    let req_cells = request(
        &manifest,
        &manifest.programs[0],
        &manifest.implementations[1],
        &json!({}),
        None,
        None,
        None,
    )
    .unwrap();
    assert!(req_cells.get("answer_space").is_none());
    // OwnVocabulary refuses `answer_space = "projected"` on a K flow.
    let k_refusal = crate::own_vocabulary::refusal(&manifest, &manifest.implementations);
    assert!(
        k_refusal
            .as_deref()
            .is_some_and(|msg| msg.contains("answer_space")),
        "{k_refusal:?}"
    );

    // 2. End-to-end pure peer-to-peer compare against a stub 0-rule K spec.
    let dir = aux_scratch("peers-e2e");
    std::fs::write(
        dir.join("stub.k"),
        "module STUB\n  imports INT\n  configuration <k> $PGM:Int </k> <out> 0 </out>\nendmodule\n",
    )
    .unwrap();
    let script = |name: &str, body: &str| {
        let path = dir.join(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
    };
    script(
        "peer_a.sh",
        r#"printf '{"end":"final","cells":{"out":"42"},"readings":[]}\n'"#,
    );
    script(
        "peer_b.sh",
        r#"printf '{"end":"final","cells":{"out":"42"},"readings":[]}\n'"#,
    );
    std::fs::write(
        dir.join("FLOW.toml"),
        r#"
[spec]
entry = "stub.k"
main_module = "STUB"

[[program]]
id = "p1"
text = "1"

[[projection]]
name = "peer_out"
compare = ["out"]
relation = "peers"

[[implementation]]
name = "peer_a"
command = ["./peer_a.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[implementation]]
name = "peer_b"
command = ["./peer_b.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[check]]
name = "peers_agree"
projection = "peer_out"
subjects = "all"
"#,
    )
    .unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let lock = dir.join("kink.lock");
    let options = CompareOptions {
        lock: Some(lock.clone()),
        ..CompareOptions::default()
    };
    let document = command(&manifest, &options, None);
    assert_eq!(compare_status(&document), EXIT_YES, "{document:#}");
    // Baselines were skipped completely!
    assert_eq!(document["programs"][0]["class"], "not-run", "{document:#}");
    // Zero bogus spec-vs-impl view rows on either peer!
    for row in document["rows"].as_array().unwrap() {
        assert_eq!(row["views"], json!([]), "{row:#}");
    }
    // Check holds with both peers in one class!
    let check_row = &document["checks"][0];
    assert_eq!(check_row["verdict"], "holds", "{check_row:#}");
    assert_eq!(
        check_row["classes"][0]["subjects"],
        json!(["peer_a", "peer_b"])
    );
    // Lock file has [[compare.check]] and zero [[compare.verdict]] rows, and --locked passes!
    let lock_text = std::fs::read_to_string(&lock).unwrap();
    assert!(lock_text.contains("[[compare.check]]"), "{lock_text}");
    assert!(!lock_text.contains("[[compare.verdict]]"), "{lock_text}");
    let locked_doc = command(
        &manifest,
        &CompareOptions {
            lock: Some(lock.clone()),
            locked: true,
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&locked_doc), EXIT_YES, "{locked_doc:#}");

    // Disagreement -> does-not-hold, exit 1.
    script(
        "peer_b.sh",
        r#"printf '{"end":"final","cells":{"out":"99"},"readings":[]}\n'"#,
    );
    let diff_doc = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(compare_status(&diff_doc), EXIT_NO, "{diff_doc:#}");
    assert_eq!(diff_doc["checks"][0]["verdict"], "does-not-hold");

    // Crashed peer on a required peer check -> inconclusive (`too-few-answers`), exit 2 (not 0!).
    script("peer_b.sh", "exit 7");
    let crash_doc = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(compare_status(&crash_doc), EXIT_UNASKED, "{crash_doc:#}");
    assert_eq!(crash_doc["checks"][0]["verdict"], "inconclusive");
    assert_eq!(crash_doc["checks"][0]["reason"], "too-few-answers");

    // `could-not-apply` peer on a required peer check -> exit 1 (not 0!).
    script(
        "peer_b.sh",
        r#"printf '{"end":"could-not-apply","reason":"unsupported","readings":[]}\n'"#,
    );
    let cna_doc = command(&manifest, &CompareOptions::default(), None);
    assert_eq!(compare_status(&cna_doc), EXIT_NO, "{cna_doc:#}");

    // `[[waiver]] check = "view"` on a `relation = "peers"` view is refused.
    let waiver_err = FlowManifest::decode(
        &format!(
            "{spec}[[projection]]\nname = \"p\"\ncompare = [\"out\"]\nrelation = \"peers\"\n\
             [[implementation]]\nname = \"a\"\ncommand = [\"x\"]\ngiven = \"inputs\"\n\
             views = [{{ projection = \"p\" }}]\n\
             [[waiver]]\ncheck = \"view\"\nimplementation = \"a\"\nprogram = \"p1\"\n\
             view = \"p\"\ncites = \"note\"\nreason = \"why\"\n"
        ),
        Path::new("."),
    )
    .unwrap_err();
    assert!(
        waiver_err.message.contains("relation = \"peers\""),
        "{waiver_err}"
    );

    // `--lock --locked --only` over a subset of peer checks must not report false header drift.
    script(
        "peer_b.sh",
        r#"printf '{"end":"final","cells":{"out":"42"},"readings":[]}\n'"#,
    );
    script(
        "peer_c.sh",
        r#"printf '{"end":"final","cells":{"out":"42"},"readings":[]}\n'"#,
    );
    script(
        "peer_d.sh",
        r#"printf '{"end":"final","cells":{"out":"42"},"readings":[]}\n'"#,
    );
    std::fs::write(
        dir.join("FLOW_MULTI.toml"),
        r#"
[spec]
entry = "stub.k"
main_module = "STUB"

[[program]]
id = "p1"
text = "1"

[[projection]]
name = "peer_out"
compare = ["out"]
relation = "peers"

[[implementation]]
name = "peer_a"
command = ["./peer_a.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[implementation]]
name = "peer_b"
command = ["./peer_b.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[implementation]]
name = "peer_c"
command = ["./peer_c.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[implementation]]
name = "peer_d"
command = ["./peer_d.sh"]
given = "inputs"
views = [{ projection = "peer_out" }]

[[check]]
name = "ab"
projection = "peer_out"
subjects = ["peer_a", "peer_b"]

[[check]]
name = "cd"
projection = "peer_out"
subjects = ["peer_c", "peer_d"]
"#,
    )
    .unwrap();
    let multi = FlowManifest::read(&dir.join("FLOW_MULTI.toml")).unwrap();
    let multi_lock = dir.join("multi.lock");
    let full = command(
        &multi,
        &CompareOptions {
            lock: Some(multi_lock.clone()),
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&full), EXIT_YES, "{full:#}");
    let only_ab = command(
        &multi,
        &CompareOptions {
            only: vec!["peer_a".to_owned(), "peer_b".to_owned()],
            lock: Some(multi_lock.clone()),
            locked: true,
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&only_ab), EXIT_YES, "{only_ab:#}");
    // `--locked --only peer_a` renders zero rows (no verdicts, no complete check) and must still
    // match the recorded `[compare]` header without false `stale` drift!
    let only_a = command(
        &multi,
        &CompareOptions {
            only: vec!["peer_a".to_owned()],
            lock: Some(multi_lock.clone()),
            locked: true,
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&only_a), EXIT_YES, "{only_a:#}");

    // `compare --fill` with missing auxiliary input exits non-zero (`EXIT_UNASKED`).
    std::fs::write(
        dir.join("FLOW_FILL.toml"),
        r#"
[spec]
entry = "stub.k"
main_module = "STUB"

[[program]]
id = "p1"
text = "1"

[[projection]]
name = "peer_out"
compare = ["out"]
relation = "peers"

[[implementation]]
name = "peer_a"
command = ["./peer_a.sh"]
given = "inputs"
auxiliary = ["missing_key"]
identity = { file = "peer_a.sh" }
answers = "answers-a"
views = [{ projection = "peer_out" }]
"#,
    )
    .unwrap();
    let fill_manifest = FlowManifest::read(&dir.join("FLOW_FILL.toml")).unwrap();
    let (fill_doc, fill_code) = fill::command(&fill_manifest, &CompareOptions::default(), None);
    assert!(fill_doc["refusal"].is_null(), "{fill_doc:#}");
    assert_eq!(
        fill_doc["implementations"][0]["refused"][0]["reason"], "missing-auxiliary",
        "{fill_doc:#}"
    );
    assert_eq!(fill_code, EXIT_UNASKED, "{fill_doc:#}");

    std::fs::remove_dir_all(&dir).unwrap();
}

/// `compare --program ID`, `--programs-from FILE`, and `--progress`:
/// - filters evaluation to the selected programs (including `scope = "compare"` entries) in
///   corpus order;
/// - leaves `kink.lock` unwritten (`status = "not-written"`, `reason = "programs"`) without
///   altering the lockfile on disk;
/// - leaves committed `answers` records `stale: null` instead of falsely marking unselected
///   records stale;
/// - omits unselected check waivers instead of reporting them `not-waived`;
/// - supports `--fill --program` and emits `--progress` lines in both serial and `--jobs 2` modes.
#[test]
fn compare_program_selection_and_progress() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!(
        "kink-flow-compare-program-progress-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let script = |name: &str, body: &str| {
        let path = dir.join(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    };
    std::fs::write(
        dir.join("stub.k"),
        "module STUB\n  imports INT\n  configuration <k> $PGM:Int </k> <out> 0 </out>\nendmodule\n",
    )
    .unwrap();
    // Echo the input value back in `<out>` so p1/p2/p3 have distinct answers; peer_b diverges on
    // p2 so a check waiver on p2 is exercised when p2 is selected and skipped when p1 is selected.
    script(
        "peer_a.sh",
        r#"cat >/dev/null; printf '{"end":"final","cells":{"out":"1"},"readings":[]}\n'"#,
    );
    script(
        "peer_b.sh",
        r#"req=$(cat); case "$req" in *'"2"'*) printf '{"end":"final","cells":{"out":"99"},"readings":[]}\n' ;; *) printf '{"end":"final","cells":{"out":"1"},"readings":[]}\n' ;; esac"#,
    );
    std::fs::write(
        dir.join("FLOW.toml"),
        r#"
[spec]
entry = "stub.k"
main_module = "STUB"

[[program]]
id = "p1"
text = "1"

[[program]]
id = "p2"
text = "2"

[[program]]
id = "p3"
text = "3"
scope = "compare"

[[projection]]
name = "peer_out"
compare = ["out"]
relation = "peers"

[[implementation]]
name = "peer_a"
command = ["./peer_a.sh"]
given = "inputs"
identity = { file = "peer_a.sh" }
answers = "answers-a"
views = [{ projection = "peer_out" }]

[[implementation]]
name = "peer_b"
command = ["./peer_b.sh"]
given = "inputs"
identity = { file = "peer_b.sh" }
views = [{ projection = "peer_out" }]

[[check]]
name = "ab"
projection = "peer_out"
subjects = ["peer_a", "peer_b"]

[[waiver]]
check = "ab"
program = "p2"
apart = ["peer_b"]
cites = "known divergence"
reason = "fixture divergence on p2"
"#,
    )
    .unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let lock_path = dir.join("kink.lock");

    // 1. Full compare writes the lockfile and committed answer records for all 3 programs.
    let full = command(
        &manifest,
        &CompareOptions {
            lock: Some(lock_path.clone()),
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&full), EXIT_YES, "{full:#}");
    let lock_before = std::fs::read_to_string(&lock_path).unwrap();
    assert_eq!(full["programs"].as_array().unwrap().len(), 3);
    assert_eq!(full["records"]["stale"], json!([]));

    // 2. `--program p3 --program p1` (includes `scope = "compare"` p3, given out of order):
    //    - evaluates only p1 and p3 in corpus order;
    //    - leaves kink.lock unwritten with reason "programs" and file untouched;
    //    - does NOT flag p2's committed answer record as stale (`stale` is null);
    //    - omits p2's check waiver instead of emitting a spurious `not-waived` entry;
    //    - emits progress lines when a progress sink is attached.
    let progress_lines = std::sync::Mutex::new(Vec::<String>::new());
    let sink = |line: &str| progress_lines.lock().unwrap().push(line.to_owned());
    let filtered = command_with_progress(
        &manifest,
        &CompareOptions {
            programs: vec!["p3".to_owned(), "p1".to_owned(), "p3".to_owned()],
            lock: Some(lock_path.clone()),
            ..CompareOptions::default()
        },
        None,
        Some(&sink),
    );
    assert_eq!(compare_status(&filtered), EXIT_YES, "{filtered:#}");
    assert_eq!(
        filtered["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| p["id"].as_str().unwrap())
            .collect::<Vec<_>>(),
        vec!["p1", "p3"]
    );
    assert_eq!(
        filtered[crate::search::PROGRAMS_SELECTED],
        json!({"programs": ["p1", "p3"], "from": null})
    );
    assert_eq!(filtered["lock"]["status"], "not-written", "{filtered:#}");
    assert_eq!(filtered["lock"]["reason"], "programs", "{filtered:#}");
    assert_eq!(std::fs::read_to_string(&lock_path).unwrap(), lock_before);
    assert!(
        filtered["records"]["stale"].is_null(),
        "subset compare must not report unselected records stale: {:#}",
        filtered["records"]
    );
    assert!(
        filtered.get("waivers").is_none(),
        "unselected waiver on p2 must not appear: {filtered:#}"
    );
    let rendered_text = text(&filtered).unwrap();
    assert!(
        rendered_text.contains("stale undecided (program selection)"),
        "{rendered_text}"
    );
    let lines = progress_lines.lock().unwrap().clone();
    assert!(
        lines
            .iter()
            .any(|line| line.contains("compare: 2 implementations on 2 programs")),
        "{lines:?}"
    );
    assert!(
        lines
            .iter()
            .any(|line| line.starts_with("compare 1 of 2 done, `p1`") && line.contains("ETA ")),
        "{lines:?}"
    );
    assert!(
        lines
            .iter()
            .any(|line| line.starts_with("compare 2 of 2 done, `p3`") && line.contains("ETA 0s")),
        "{lines:?}"
    );

    // 3. `--programs-from FILE` (plain text) with `--jobs 2`, fresh cache, and progress (so
    //    `peer_b` actually queues a live run and exercises `CompareQueued` + heartbeat wiring).
    let list_path = dir.join("selected.txt");
    std::fs::write(&list_path, "# pick p2\np2\n").unwrap();
    let fresh_cache = dir.join("fresh-cache");
    let jobs_lines = std::sync::Mutex::new(Vec::<String>::new());
    let jobs_sink = |line: &str| jobs_lines.lock().unwrap().push(line.to_owned());
    let from_file = command_with_progress(
        &manifest,
        &CompareOptions {
            programs_from: Some(list_path.clone()),
            cache: Some(fresh_cache),
            jobs: std::num::NonZeroUsize::new(2),
            ..CompareOptions::default()
        },
        None,
        Some(&jobs_sink),
    );
    assert_eq!(compare_status(&from_file), EXIT_YES, "{from_file:#}");
    assert_eq!(from_file["programs"].as_array().unwrap().len(), 1);
    assert_eq!(from_file["programs"][0]["id"], "p2");
    assert_eq!(
        from_file[crate::search::PROGRAMS_SELECTED],
        json!({"programs": ["p2"], "from": list_path.display().to_string()})
    );
    assert_eq!(from_file["waivers"][0]["outcome"], "waived");
    let jobs_lines = jobs_lines.lock().unwrap().clone();
    assert!(
        jobs_lines
            .iter()
            .any(|line| line.contains("compare: 1 run queued, up to 2 at once")),
        "{jobs_lines:?}"
    );
    assert!(
        jobs_lines
            .iter()
            .any(|line| line.starts_with("compare 1 of 1 done, `p2`")),
        "{jobs_lines:?}"
    );

    // 3b. `--programs-from FILE` with a `compare --summary` JSON document selects its
    //     unexplained/open programs.
    let summary_json = dir.join("compare-summary.json");
    std::fs::write(
        &summary_json,
        json!({
            "schema": super::summary::SUMMARY_SCHEMA,
            "format": super::summary::SUMMARY_FORMAT,
            "refusal": null,
            "differences": {
                "unexplained": [{"program": "p3"}],
                "open": [{"program": "p1"}],
            },
        })
        .to_string(),
    )
    .unwrap();
    let from_summary = command(
        &manifest,
        &CompareOptions {
            programs_from: Some(summary_json.clone()),
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&from_summary), EXIT_YES, "{from_summary:#}");
    assert_eq!(
        from_summary["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| p["id"].as_str().unwrap())
            .collect::<Vec<_>>(),
        vec!["p1", "p3"]
    );
    assert_eq!(
        from_summary[crate::search::PROGRAMS_SELECTED],
        json!({"programs": ["p1", "p3"], "from": summary_json.display().to_string()})
    );

    // 4. Unknown program id is refused with exit 2 and reason `unknown-program`.
    let unknown = command(
        &manifest,
        &CompareOptions {
            programs: vec!["no-such-program".to_owned()],
            lock: Some(lock_path.clone()),
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&unknown), EXIT_UNASKED, "{unknown:#}");
    assert_eq!(unknown["refusal"]["reason"], "unknown-program");
    assert_eq!(unknown["lock"]["status"], "not-written");
    assert_eq!(unknown["lock"]["reason"], "refused");

    // 5. `--locked` combined with `--program` is refused.
    let locked = command(
        &manifest,
        &CompareOptions {
            programs: vec!["p1".to_owned()],
            lock: Some(lock_path.clone()),
            locked: true,
            ..CompareOptions::default()
        },
        None,
    );
    assert_eq!(compare_status(&locked), EXIT_UNASKED, "{locked:#}");
    assert_eq!(locked["refusal"]["reason"], "locked");

    // 6. `--fill --program p3` fills only p3 and emits progress.
    let fill_lines = std::sync::Mutex::new(Vec::<String>::new());
    let fill_sink = |line: &str| fill_lines.lock().unwrap().push(line.to_owned());
    let (fill_doc, fill_code) = fill::command_with_progress(
        &manifest,
        &CompareOptions {
            programs: vec!["p3".to_owned()],
            ..CompareOptions::default()
        },
        None,
        Some(&fill_sink),
    );
    assert_eq!(fill_code, EXIT_YES, "{fill_doc:#}");
    assert_eq!(
        fill_doc[crate::search::PROGRAMS_SELECTED],
        json!({"programs": ["p3"], "from": null})
    );
    assert_eq!(fill_doc["implementations"][0]["counts"]["present"], 1);
    assert!(
        fill_doc["records"]["stale"].is_null(),
        "subset fill must leave stale null: {fill_doc:#}"
    );
    assert!(
        fill_lines
            .lock()
            .unwrap()
            .iter()
            .any(|line| line.starts_with("compare 1 of 1 done, `p3`"))
    );

    std::fs::remove_dir_all(&dir).unwrap();
}
