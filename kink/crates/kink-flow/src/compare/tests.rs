
use super::*;
use crate::manifest::ManifestFile;

#[test]
fn the_definition_refuses_a_program_only_where_every_end_is_refused() {
    let refused = json!({"declared": "refused", "declared_by": "crate::trap", "reason_text": "7"});
    let finished = json!({"declared": "finished", "declared_by": "crate::halt"});
    let normal = json!({"class": "normal"});
    assert!(refused_everywhere(std::slice::from_ref(&refused)));
    assert!(refused_everywhere(&[refused.clone(), refused.clone()]));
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
        Some(IdentitySection::File("bin/cpu".to_owned()))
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
    let document = command(
        &manifest,
        &CompareOptions::default(),
        None,
        "kink-flow compare",
    );
    assert_eq!(document["schema"], COMPARE_SCHEMA);
    assert_eq!(document["refusal"]["reason"], "unsupported-front-end");
    assert_eq!(compare_status(&document), EXIT_UNASKED);
}

#[test]
fn an_answer_is_read_by_the_protocol() {
    assert_eq!(
        read_answer(br#"{"end": "stopped", "cells": {"pc": 1}}"#),
        Ok(Answer::Ended {
            end: EndWord::Stopped,
            cells: json!({"pc": 1})
        })
    );
    assert_eq!(
        read_answer(b" {\"end\": \"final\", \"cells\": {}}\n"),
        Ok(Answer::Ended {
            end: EndWord::Final,
            cells: json!({})
        })
    );
    assert_eq!(
        read_answer(br#"{"end": "could-not-apply", "reason": "late request"}"#),
        Ok(Answer::CouldNotApply {
            reason: "late request".into()
        })
    );
    for (bytes, expected) in [
        (&b"not json"[..], "stdout is not one JSON document"),
        (b"[]", "the answer is not a JSON object"),
        (
            b"{\"end\": \"final\"}",
            "a `final` answer states its end's `cells`",
        ),
        (
            b"{\"end\": \"final\", \"cells\": {}, \"rule\": \"x\"}",
            "the answer has the key `rule`",
        ),
        (
            b"{\"end\": \"stopped\", \"cells\": {}, \"reason\": \"x\"}",
            "a `stopped` answer gives no `reason`",
        ),
        (
            b"{\"end\": \"could-not-apply\"}",
            "a `could-not-apply` answer gives its",
        ),
        (
            b"{\"end\": \"could-not-apply\", \"reason\": \"x\", \"cells\": {}}",
            "a `could-not-apply` answer states no `cells`",
        ),
        (b"{\"end\": \"stuck\", \"cells\": {}}", "`end` is `stuck`"),
        (
            b"{\"end\": \"final\", \"cells\": 1}",
            "`cells` is not a JSON object",
        ),
    ] {
        let error = read_answer(bytes).unwrap_err();
        assert!(error.starts_with(expected), "{error}");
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

// ---- `kink-implementation/2`: trace views ----

const OBSERVE: &str = "[[observe.point]]\nname = \"ticks\"\nbefore = [\"CALC.tick\"]\nstutter \
                           = \"count\"\ncells = [\"n\"]\n\n[[observe.log]]\nname = \
                           \"writes\"\ncell = \"bus\"\nat = [\"ticks\"]\n\n";

/// An implementation `fake` of the second protocol with the views `views`.
fn second(views: &str) -> ImplementationSection {
    decoded(&format!(
        "{OBSERVE}[[implementation]]\nname = \"fake\"\nprotocol = \
             \"kink-implementation/2\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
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

/// A request of the first protocol and its cached answer's record are what they were before
/// a second protocol existed; a request of the second names it and holds `observe`, and its
/// answers are cached apart.
#[test]
fn a_first_protocol_request_and_its_cache_record_are_unchanged() {
    let manifest = decoded(&format!("{PROGRAM}{ONE}")).unwrap();
    let (program, first) = (&manifest.programs[0], &manifest.implementations[0]);
    let start = Ok(json!({"pc": 0}));
    let typed = json!({"n": 3});
    let request = |implementation, observe| {
        request(
            &manifest,
            program,
            implementation,
            &typed,
            Some(&start),
            observe,
        )
        .map(|request| canonical_json(&request))
    };
    assert_eq!(
        request(first, None).unwrap(),
        r#"{"inputs":{"n":3},"program":"p","protocol":"kink-implementation/1","start":{"pc":0}}"#
    );
    let key = AnswerKey::new(first, "aa", "bb");
    assert_eq!(
        canonical_json(&key.record),
        r#"{"command":["bin/cpu","--kink"],"identity_sha256":"aa","protocol":"kink-implementation/1","request_sha256":"bb","version":"kink-flow/implementation-answer/v1"}"#
    );
    assert_eq!(key.name, digest(canonical_json(&key.record).as_bytes()));

    let second = ImplementationSection {
        protocol: Protocol::V2.as_str().to_owned(),
        ..first.clone()
    };
    assert_eq!(
        request(&second, Some(json!({"channels": []}))).unwrap(),
        r#"{"inputs":{"n":3},"observe":{"channels":[]},"program":"p","protocol":"kink-implementation/2","start":{"pc":0}}"#
    );
    let other = AnswerKey::new(&second, "aa", "bb");
    assert_eq!(other.record["protocol"], "kink-implementation/2");
    assert_ne!(other.name, key.name);

    // A fifth protocol request names no program; every other key is as the fourth's.
    let fourth = ImplementationSection {
        protocol: Protocol::V4.as_str().to_owned(),
        ..first.clone()
    };
    assert_eq!(
        request(&fourth, None).unwrap(),
        r#"{"inputs":{"n":3},"program":"p","protocol":"kink-implementation/4","start":{"pc":0}}"#
    );
    let fifth = ImplementationSection {
        protocol: Protocol::V5.as_str().to_owned(),
        ..first.clone()
    };
    assert_eq!(
        request(&fifth, Some(json!({"channels": []}))).unwrap(),
        r#"{"inputs":{"n":3},"observe":{"channels":[]},"protocol":"kink-implementation/5","start":{"pc":0}}"#
    );
}

/// A fifth protocol answer may say that the run spent the implementation's own budget
/// (`exhausted`, with its reason and nothing else): a failure of kind `exhausted`, status 3,
/// never an answer compared; every fourth protocol answer reads as before; under the fourth
/// protocol the word is no answer (`malformed`).
#[test]
fn a_fifth_protocol_answer_may_say_the_budget_is_exhausted() {
    let ended = Asked {
        observe: false,
        end_view: false,
    };
    let failure = read_answer_5(
        br#"{"end": "exhausted", "reason": "out of fuel after 1000 steps"}"#,
        ended,
    )
    .unwrap_err();
    assert_eq!(
        (failure.kind, failure.detail.as_str()),
        (EXHAUSTED, "out of fuel after 1000 steps")
    );
    assert_eq!(failure.status(), EXIT_UNANSWERED);
    let unavailable = br#"{"end": "unavailable", "reason": "no cc on PATH"}"#;
    assert_eq!(
        read_answer_5(unavailable, ended).unwrap_err(),
        read_answer_4(unavailable, ended).unwrap_err()
    );
    let rejected = br#"{"end": "rejected", "message": "bad", "metrics": {"steps": 2}}"#;
    assert_eq!(
        read_answer_5(rejected, ended).unwrap(),
        read_answer_4(rejected, ended).unwrap()
    );
    for (bytes, expected) in [
        (
            &br#"{"end": "exhausted"}"#[..],
            "an `exhausted` answer gives its `reason`",
        ),
        (
            br#"{"end": "exhausted", "reason": "x", "metrics": {}}"#,
            "an `exhausted` answer states no `metrics`",
        ),
        (
            br#"{"end": "exhausted", "reason": "x", "refused": {"end": "e"}}"#,
            "an `exhausted` answer states no `refused`",
        ),
    ] {
        let failure = read_answer_5(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
    let failure = read_answer_4(br#"{"end": "exhausted", "reason": "x"}"#, ended).unwrap_err();
    assert_eq!(failure.kind, "malformed");
    assert!(
        failure.detail.starts_with("`end` is `exhausted`, not"),
        "{}",
        failure.detail
    );
    // A required view of a pair whose run is exhausted is undecided, never a finding.
    let row = json!({"required": true, "views": [],
                         "failure": {"kind": "exhausted", "detail": "x"}});
    assert_eq!(row_status(&row), EXIT_UNANSWERED);
}

/// A third protocol answer may be `rejected`, with its own `message` and the definition's
/// refusal it names (`refused`), and states no `cells`; `message` and `refused` belong to a
/// `rejected` answer alone, and the second protocol has no such word.
#[test]
fn a_third_protocol_answer_may_reject_the_program() {
    let ended = Asked {
        observe: false,
        end_view: true,
    };
    let stated = read_answer_3(
        br#"{"end": "rejected", "message": "bad", "refused": {"end": "crate::trap", "reason": 1}}"#,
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
        read_answer_3(br#"{"end": "rejected"}"#, ended).unwrap().end,
        StatedEnd::Rejected {
            message: None,
            refused: None
        }
    );
    for (bytes, expected) in [
        (
            &br#"{"end": "rejected", "cells": {}}"#[..],
            "a `rejected` answer states no `cells`",
        ),
        (
            br#"{"end": "final", "cells": {}, "message": "x"}"#,
            "a `final` answer states no `message`",
        ),
        (
            br#"{"end": "rejected", "refused": {"reason": 1}}"#,
            "`refused` names its `end`",
        ),
        (
            br#"{"end": "rejected", "refused": {"end": "e", "why": 1}}"#,
            "`refused` has the key `why`",
        ),
        (
            br#"{"end": "rejected", "message": 3}"#,
            "`message` is not a string",
        ),
    ] {
        let error = read_answer_3(bytes, ended).unwrap_err();
        assert!(error.starts_with(expected), "{error}");
    }
    let error = read_answer_2(br#"{"end": "rejected"}"#, ended).unwrap_err();
    assert!(error.starts_with("`end` is `rejected`, not"), "{error}");
    let error =
        read_answer_2(br#"{"end": "final", "cells": {}, "message": "x"}"#, ended).unwrap_err();
    assert!(
        error.starts_with("the answer has the key `message`"),
        "{error}"
    );
}

/// A third protocol answer may state counts of its run (`metrics`, projections PJ-21), on any
/// end but `could-not-apply`; its row's answer reports them; no other protocol has them.
#[test]
fn a_third_protocol_answer_may_state_metrics() {
    let asked = Asked {
        observe: false,
        end_view: false,
    };
    let stated = read_answer_3(br#"{"end": "final", "metrics": {"bytes": 12}}"#, asked).unwrap();
    assert_eq!(
        stated.metrics,
        Some(json!({"bytes": 12}).as_object().unwrap().clone())
    );
    assert_eq!(
        stated.value(),
        json!({"end": "final", "reason": null, "metrics": {"bytes": 12}})
    );
    let rejected =
        read_answer_3(br#"{"end": "rejected", "metrics": {"bytes": 0}}"#, asked).unwrap();
    assert_eq!(rejected.metrics.unwrap()["bytes"], 0);
    // No `metrics`: the row's answer is what it was.
    let plain = read_answer_3(br#"{"end": "final"}"#, asked).unwrap();
    assert_eq!(plain.metrics, None);
    assert_eq!(plain.value(), json!({"end": "final", "reason": null}));
    for (bytes, expected) in [
        (
            &br#"{"end": "could-not-apply", "reason": "no", "metrics": {}}"#[..],
            "a `could-not-apply` answer states no `metrics`",
        ),
        (
            br#"{"end": "final", "metrics": {"bytes": 1.5}}"#,
            "`metrics.bytes` is 1.5, not a metric's value",
        ),
        (
            br#"{"end": "final", "metrics": []}"#,
            "`metrics` is not a JSON object",
        ),
    ] {
        let error = read_answer_3(bytes, asked).unwrap_err();
        assert!(error.starts_with(expected), "{error}");
    }
    let error = read_answer_2(br#"{"end": "final", "metrics": {}}"#, asked).unwrap_err();
    assert!(
        error.starts_with("the answer has the key `metrics`"),
        "{error}"
    );
}

/// A fourth protocol answer may say that the implementation is not set up on the host
/// (`unavailable`, with its reason and nothing else): a failure of kind `unavailable`, never
/// an answer; every third protocol answer reads as before; under the third protocol the word
/// is no answer (`malformed`).
#[test]
fn a_fourth_protocol_answer_may_say_the_implementation_is_unavailable() {
    let traced = Asked {
        observe: true,
        end_view: true,
    };
    let failure = read_answer_4(
        br#"{"end": "unavailable", "reason": "no cc on PATH"}"#,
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
    let rejected = br#"{"end": "rejected", "message": "bad", "metrics": {"steps": 2}}"#;
    assert_eq!(
        read_answer_4(rejected, ended).unwrap(),
        read_answer_3(rejected, ended).unwrap()
    );
    for (bytes, expected) in [
        (
            &br#"{"end": "unavailable"}"#[..],
            "an `unavailable` answer gives its `reason`",
        ),
        (
            br#"{"end": "unavailable", "reason": " "}"#,
            "an `unavailable` answer gives its `reason`",
        ),
        (
            br#"{"end": "unavailable", "reason": "x", "cells": {}}"#,
            "an `unavailable` answer states no `cells`",
        ),
        (
            br#"{"end": "unavailable", "reason": "x", "metrics": {}}"#,
            "an `unavailable` answer states no `metrics`",
        ),
        (
            br#"{"end": "unavailable", "reason": "x", "message": "m"}"#,
            "an `unavailable` answer states no `message`",
        ),
        (
            br#"{"end": "unavailable", "reason": "x", "why": 1}"#,
            "the answer has the key `why`",
        ),
    ] {
        let failure = read_answer_4(bytes, ended).unwrap_err();
        assert_eq!(failure.kind, "malformed", "{}", failure.detail);
        assert!(failure.detail.starts_with(expected), "{}", failure.detail);
    }
    let error = read_answer_3(br#"{"end": "unavailable", "reason": "x"}"#, ended).unwrap_err();
    assert!(error.starts_with("`end` is `unavailable`, not"), "{error}");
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
        definition: &Acceptance::Rejected,
        refused_everywhere: true,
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
        definition: &Acceptance::Rejected,
        refused_everywhere: true,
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

/// FX1 (PJ-02): a definition whose run of a program ends `finished` on one path and takes an
/// undefined step on another (`undefined_steps` on the program's row) is not known to accept
/// the program: an undefined step is no end in kink's record, and read as a rejection it
/// makes the run accept on one path and reject on another. So an acceptance view does not
/// call a `rejected` answer `different` there. A definition that rejects at every listed end
/// rejects whatever its undefined steps are, and a row with no undefined step is read by its
/// ends as before.
#[test]
fn a_definition_that_takes_an_undefined_step_beside_accepted_ends_is_not_known_to_accept() {
    let definition = Definition::Ends {
        ends: BTreeSet::new(),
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
    let undecided = definition_acceptance(&definition, &row("finished", true), true);
    let Acceptance::NotCompared(NotCompared::Undecided(detail)) = &undecided else {
        panic!("{undecided:?}");
    };
    assert!(detail.contains("undefined step"), "{detail}");
    assert_eq!(
        definition_acceptance(&definition, &row("refused", true), true),
        Acceptance::Rejected
    );
    // The acceptance view: a `rejected` answer against it is not compared, never different.
    let implementation = second(&format!(
        "{END}, {{ name = \"accepts\", kind = \"accepts\", required = true }}, {TICKS}"
    ));
    let side = AcceptanceSide {
        definition: &undecided,
        refused_everywhere: false,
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
    assert_eq!(
        (&rows[1]["verdict"], &rows[1]["reason"]),
        (&json!("not-compared"), &json!("undecided")),
        "{rows:#?}"
    );
}

#[test]
fn a_second_protocol_answer_is_read_by_what_its_request_asked() {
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
            read_answer_2(
                br#"{"end": "horizon", "observations": {"schema": "krs-observations/1", "channels": []}}"#,
                traced
            ),
            Ok(Stated {
                end: StatedEnd::Horizon,
                cells: None,
                observations: Some(observations.clone()),
                metrics: None,
            })
        );
    assert_eq!(
            read_answer_2(
                br#"{"end": "final", "cells": {"pc": 1}, "observations": {"schema": "krs-observations/1", "channels": []}}"#,
                both
            ),
            Ok(Stated {
                end: StatedEnd::Ended(EndWord::Final),
                cells: Some(json!({"pc": 1})),
                observations: Some(observations),
                metrics: None,
            })
        );
    // Without an end view the end's cells may be left out.
    assert!(
        read_answer_2(br#"{"end": "stopped", "observations": {}}"#, traced)
            .is_ok_and(|stated| stated.cells.is_none())
    );
    // A request without `observe` is answered as the first protocol's is.
    assert_eq!(
        read_answer_2(br#"{"end": "stopped", "cells": {}}"#, ended),
        Ok(Stated::from(
            read_answer(br#"{"end": "stopped", "cells": {}}"#).unwrap()
        ))
    );
    assert_eq!(
        read_answer_2(br#"{"end": "could-not-apply", "reason": "late"}"#, both),
        Ok(Stated {
            end: StatedEnd::CouldNotApply("late".to_owned()),
            cells: None,
            observations: None,
            metrics: None,
        })
    );
    for (bytes, asked, expected) in [
        (
            &br#"{"end": "final", "cells": {}}"#[..],
            both,
            "a `final` answer to a request with `observe` states its `observations`",
        ),
        (
            br#"{"end": "horizon"}"#,
            traced,
            "a `horizon` answer to a request with `observe` states its `observations`",
        ),
        (
            br#"{"end": "final", "observations": {}}"#,
            both,
            "a `final` answer states its end's `cells`",
        ),
        (
            br#"{"end": "horizon", "cells": {}, "observations": {}}"#,
            both,
            "a `horizon` answer states no `cells`",
        ),
        (
            br#"{"end": "final", "cells": {}, "observations": {}}"#,
            ended,
            "the answer states `observations`, and the request has no `observe`",
        ),
        (
            br#"{"end": "horizon"}"#,
            ended,
            "`end` is `horizon`, and the request has no `observe`",
        ),
        (
            br#"{"end": "final", "cells": {}, "observations": []}"#,
            both,
            "`observations` is not a JSON object",
        ),
        (
            br#"{"end": "could-not-apply", "reason": "x", "observations": {}}"#,
            both,
            "a `could-not-apply` answer states no `observations`",
        ),
        (
            br#"{"end": "final", "cells": {}, "observations": {}, "rule": 1}"#,
            both,
            "the answer has the key `rule`",
        ),
        (
            br#"{"end": "stuck", "observations": {}}"#,
            traced,
            "`end` is `stuck`",
        ),
    ] {
        let error = read_answer_2(bytes, asked).unwrap_err();
        assert!(error.starts_with(expected), "{error}");
    }
    // The first protocol's reader reads no answer of the second.
    for bytes in [
        &br#"{"end": "final", "cells": {}, "observations": {}}"#[..],
        br#"{"end": "horizon", "observations": {}}"#,
    ] {
        assert!(read_answer(bytes).is_err());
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
    }
}

/// The rows of an answer of the second protocol, view by view: a trace view by the front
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
    let summary = summary(&rows, true, &[], &[]);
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

/// The rows, the summary and the text of an implementation of the first protocol are what
/// they were before a second existed, but for each entry's `distance` and each view's
/// agreement (version 5): no key and no word of a trace.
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

#[test]
fn a_first_protocol_row_summary_and_text_are_unchanged() {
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
    let answer = read_answer(br#"{"end": "stopped", "cells": {"pc": 1}}"#).unwrap();
    let rows = answered_rows(
        &mock,
        implementation,
        &Stated::from(answer.clone()),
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
        Stated::from(answer).value().to_string(),
        r#"{"end":"stopped","reason":null}"#
    );
    // A program its bounds cut is told of as before, and nothing is asked.
    assert_eq!(
        serde_json::to_string(&definition_rows(implementation, "comparable-prefix", None)).unwrap(),
        r#"[{"detail":"the definition's run of the program is `comparable-prefix`: it has no end to compare","difference":null,"distance":null,"omitted":[],"reason":"definition","required":true,"status":3,"verdict":"not-compared","view":"writes"},{"detail":"the definition's run of the program is `comparable-prefix`: it has no end to compare","difference":null,"distance":null,"omitted":[],"reason":"definition","required":false,"status":3,"verdict":"not-compared","view":"all"}]"#
    );
    let rows = vec![
        json!({"implementation": "cpu", "program": "p", "required": true,
                               "failure": null, "views": rows}),
    ];
    let summary = summary(&rows, false, &[], &[]);
    assert_eq!(
        summary.to_string(),
        r#"{"failures":0,"required":{"could-not-apply":0,"different":1,"equal":0,"not-compared":0},"verdicts":{"could-not-apply":0,"different":2,"equal":0,"not-compared":0},"views":[{"agreeing":0,"compared":1,"implementation":"cpu","required":true,"view":"writes"},{"agreeing":0,"compared":1,"implementation":"cpu","required":false,"view":"all"}]}"#
    );
    let document = json!({"schema": COMPARE_SCHEMA, "rows": rows, "summary": summary});
    assert_eq!(
        text(&document).unwrap(),
        "cpu p writes (required): different at acc\ncpu p all (reported): different at \
             acc\ncpu writes (required): 0 of 1 programs compared agree\ncpu all (reported): 0 \
             of 1 programs compared agree\nverdicts: 0 equal, 2 different, 0 could-not-apply, 0 not-compared; required \
             views: 0 equal, 1 different, 0 could-not-apply, 0 not-compared; failed runs: 0\n"
    );
    assert!(
        verdict_rows(&json!({"implementations": [{"name": "cpu"}], "rows": document["rows"]}))
            .iter()
            .all(|row| row.get("horizon").is_none())
    );
    // The document names its one protocol as before, and nothing more.
    let refused = command(
        &manifest,
        &CompareOptions::default(),
        None,
        "kink-flow compare",
    );
    assert_eq!(refused["protocol"], "kink-implementation/1");
    assert!(refused.get("protocols").is_none() && refused.get("evidence").is_none());
}

/// The document of a flow with an implementation of the second protocol says what its
/// verdicts are: tests. Each trace line ends with what its verdict rests on, the summary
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
    let summary = summary(&rows, true, &[], &[]);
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

    // The document names the protocols of its implementations and its evidence.
    let manifest = decoded(&format!(
        "{OBSERVE}{ONE}\n[[implementation]]\nname = \"fake\"\nprotocol = \
             \"kink-implementation/2\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
             [{TICKS}]\n"
    ))
    .unwrap();
    let refused = command(
        &manifest,
        &CompareOptions::default(),
        None,
        "kink-flow compare",
    );
    assert_eq!(
        refused["protocols"],
        json!(["kink-implementation/1", "kink-implementation/2"])
    );
    assert_eq!(refused["evidence"], "testing");
    assert!(refused.get("protocol").is_none());
    // Selecting the first protocol's implementation alone gives its document.
    let only = CompareOptions {
        only: vec!["cpu".to_owned()],
        ..CompareOptions::default()
    };
    let refused = command(&manifest, &only, None, "kink-flow compare");
    assert_eq!(refused["protocol"], "kink-implementation/1");
    assert!(refused.get("evidence").is_none());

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
        "{OBSERVE}[[implementation]]\nname = \"fake\"\nprotocol = \
             \"kink-implementation/2\"\ncommand = [\"fake\"]\ngiven = \"inputs\"\nviews = \
             [{TICKS}]\n"
    ))
    .unwrap();
    let mock = Mock {
        shapes: Err("this front end compares no trace yet".to_owned()),
        ..Mock::judging(Vec::new())
    };
    let document = command(
        &manifest,
        &CompareOptions::default(),
        Some(&mock),
        "kink-flow compare",
    );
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
