//! Views on which a side ends at an end the flow declares incomplete (`[[end]] incomplete =
//! true`): the definition gives the program no value yet, or the implementation says so of
//! itself, each naming the ticket of the work that would give one (README, "Verdicts").
//!
//! A view claims that the implementation's value of a program relates to the definition's under
//! the view's relation. An incomplete end gives no value: it says that the definition (or the
//! implementation) has none yet. So the claim is about nothing on such a program, and what the
//! two sides say there is not compared:
//!
//! - both sides end at an incomplete end: they agree that the program has no value yet, whatever
//!   their tickets ([`AGREE_INCOMPLETE`]). A ticket names a work item, not a meaning: two answers
//!   that name different work for one missing value say the same thing of the program. Comparing
//!   the tickets as two refusals' reasons would report two silences as a difference in meaning.
//! - one side ends at an incomplete end and the other answers (a final, a refusal at an end that
//!   is not incomplete, or, from the implementation, a run that did not end): one side gives a
//!   value where the other gives none ([`INCOMPLETE_VERDICT`], `incomplete` naming the silent side). That
//!   is a gap in what is covered, not a disagreement: nothing says the answer is wrong.
//! - the implementation ends at an incomplete end and the definition's acceptance of the program
//!   is not decided (the class of an end of its run is undecided, its run is cut before it ends,
//!   or it has no end): the implementation still gives no value, so whatever the definition's
//!   side turns out to be, the view has nothing of the implementation's to compare with it, and
//!   no difference can follow. The verdict is [`INCOMPLETE_VERDICT`] naming the implementation,
//!   its detail saying that the definition's side is not known (`undecided`). The definition is
//!   silent only where it rejects the program at every end, each at an incomplete end, which is
//!   decided acceptance, so an undecided side is never named silent.
//!
//! Neither verdict is a determination of the view's proposition (reference/checks.toml lists
//! both under `not_run`), and both have status 0: a run again cannot give a value the definition
//! does not have, and no input is wrong, so neither is a run to retry (3) nor a declaration to
//! fix (2). Neither counts as compared in the summary's agreement (`summary.views`), so an
//! incomplete program never reads as an agreement, and neither waives nor lapses a view waiver:
//! a waiver is judged by `equal` and `different` alone. The row's `incomplete` member is
//! `{definition, implementation}`, each side that ends at an incomplete end with its ticket (its
//! reason, null where it states none); the lock records the verdict alone, so a renamed ticket
//! moves no lock row.
//!
//! The checks between subjects (`claims`) read the same facts: a subject at an incomplete end
//! stands beside the classes and splits nothing, so a check of the specification and one
//! implementation where either is silent is `inconclusive` (`too-few-answers`, status 0), never
//! `does-not-hold`. The two cannot drift apart: the definition is silent here exactly where its
//! standing is `incomplete` there ([`definition_ticket`], the same predicate as the check's), and
//! an implementation exactly where its canonical refusal names an incomplete end.
//!
//! An answer that names an incomplete end must state its ticket: a rejection whose `refused`
//! names one with no `reason`, or a blank one, is `malformed` ([`unticketed`]). A definition run
//! whose incomplete end gives no ticket is a program row finding (`unticketed-end`,
//! `crate::expect::UNTICKETED_END`), and its view rows name the definition's ticket as null.

use super::{Acceptance, Definition, Stated, StatedEnd, view_row};
use crate::manifest::ViewSection;
use serde_json::{Value, json};

/// The verdict of a view on which both sides end at an incomplete end.
pub const AGREE_INCOMPLETE: &str = "agree-incomplete";

/// The verdict of a view on which one side ends at an incomplete end and the other answers.
pub const INCOMPLETE_VERDICT: &str = "incomplete";

/// The member of such a view row naming each silent side with its ticket.
const INCOMPLETE_MEMBER: &str = "incomplete";

/// The silent sides of one (implementation, program): each side that ends at an incomplete end,
/// with its ticket (null where it states none); and, where the definition's acceptance of the
/// program is not decided, why (`undecided`), so that the row does not say the definition gives
/// a value it may not give.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Silence {
    pub definition: Option<Value>,
    pub implementation: Option<Value>,
    pub undecided: Option<String>,
}

/// The ticket of a definition run every end of which is of an end the flow declares incomplete
/// (`incomplete`, by the names `declared_by` gives), from its end summaries: the ends' reason
/// (the front end's document, else its K text), one value where they share it and the list of
/// the distinct ones otherwise; `None` where some end is not of such an end, or there is none.
/// An end of several refusals (`several-ends`) is of such an end where every refusal there is,
/// each giving its ticket. This is the check's `incomplete` standing
/// (`claims::specification_refusal`): a run with ends of other classes as well stands at several
/// ends there, and is judged by them here.
#[must_use]
pub(super) fn definition_ticket(summaries: &[Value], incomplete: &[&str]) -> Option<Value> {
    if summaries.is_empty() {
        return None;
    }
    // A refusal of an end the flow declares incomplete, from a refused end's summary or an
    // entry of a `several-ends` end's `declared_ends`: its ticket; `None` for any other.
    let ticket = |refusal: &Value| {
        refusal["declared_by"]
            .as_str()
            .is_some_and(|end| incomplete.contains(&end))
            .then(|| {
                [&refusal["reason"], &refusal["reason_text"]]
                    .into_iter()
                    .find(|reason| !reason.is_null())
                    .cloned()
                    .unwrap_or(Value::Null)
            })
    };
    // Each distinct ticket once, by its K text where the summary writes one (a front end's
    // document and its text are one ticket in two forms, and a `several-ends` entry of a front
    // end may write the text alone), else by its document; the first form seen is listed, a
    // document where one is seen.
    let mut tickets: Vec<(Value, Value, bool)> = Vec::new();
    for summary in summaries {
        // An end of several refusals is silent where every one of them is, as the check reads
        // its refusals (`claims::specification_refusal`).
        let refusals = match summary["declared"].as_str() {
            Some("refused") => std::slice::from_ref(summary),
            Some("several-ends") => summary["declared_ends"]
                .as_array()
                .map_or(&[][..], Vec::as_slice),
            _ => return None,
        };
        if refusals.is_empty() {
            return None;
        }
        for refusal in refusals {
            let ticket = ticket(refusal)?;
            let key = Some(&refusal["reason_text"])
                .filter(|text| !text.is_null())
                .unwrap_or(&ticket)
                .clone();
            let documented = !refusal["reason"].is_null();
            match tickets.iter_mut().find(|(seen, ..)| *seen == key) {
                Some((_, listed, listed_documented)) => {
                    if documented && !*listed_documented {
                        *listed = ticket;
                        *listed_documented = true;
                    }
                }
                None => tickets.push((key, ticket, documented)),
            }
        }
    }
    let mut tickets = tickets
        .into_iter()
        .map(|(_, ticket, _)| ticket)
        .collect::<Vec<_>>();
    Some(if tickets.len() == 1 {
        tickets.remove(0)
    } else {
        Value::Array(tickets)
    })
}

/// The ticket of an answer whose canonical refusal (`canonical`) names an end the flow declares
/// incomplete: its reason (null where it states none); `None` for any other answer.
#[must_use]
pub(super) fn implementation_ticket(
    stated: &Stated,
    canonical: Option<&Value>,
    incomplete: &[&str],
) -> Option<Value> {
    let StatedEnd::Rejected {
        refused: Some(_), ..
    } = &stated.end
    else {
        return None;
    };
    let canonical = canonical?;
    canonical["end"]
        .as_str()
        .is_some_and(|end| incomplete.contains(&end))
        .then(|| canonical["reason"].clone())
}

impl Silence {
    /// `self` with the implementation's ticket written as the document of its reason where the
    /// front end gives one (`document`, of `canonical`, the answer's canonical refusal: a K
    /// flow's string reason is the string), as the definition's ticket is: a ticket is reported,
    /// never compared, so its form moves no verdict and no lock row.
    #[must_use]
    pub(super) fn with_ticket_document(
        mut self,
        document: impl FnOnce(&Value) -> Option<Value>,
        canonical: Option<&Value>,
    ) -> Self {
        if let (Some(ticket), Some(canonical)) = (&mut self.implementation, canonical)
            && !ticket.is_null()
            && let Some(document) = document(canonical)
        {
            *ticket = document;
        }
        self
    }

    /// The silent sides of an answer `stated` (its canonical refusal `canonical`) against the
    /// definition's side (`definition`, its end summaries `summaries` and its acceptance
    /// `acceptance`), where the view's verdict is theirs; `None` where neither side is silent, or
    /// where the answer is `could-not-apply` (its own verdict). The definition is silent only
    /// where it rejects the program (`Acceptance::Rejected`) at incomplete ends alone, the check's
    /// `incomplete` standing; the implementation is silent wherever its refusal names an
    /// incomplete end, whatever the definition's acceptance, as the check reads it: where that
    /// acceptance is not decided, `undecided` says why.
    #[must_use]
    pub(super) fn of(
        incomplete: &[&str],
        definition: &Definition,
        summaries: &[Value],
        acceptance: &Acceptance,
        stated: &Stated,
        canonical: Option<&Value>,
    ) -> Option<Self> {
        if incomplete.is_empty() || matches!(stated.end, StatedEnd::CouldNotApply(_)) {
            return None;
        }
        let definition = match definition {
            Definition::Ends { refused: true, .. } if *acceptance == Acceptance::Rejected => {
                definition_ticket(summaries, incomplete)
            }
            _ => None,
        };
        let implementation = implementation_ticket(stated, canonical, incomplete);
        let undecided = match acceptance {
            Acceptance::NotCompared(reason) => Some(reason.detail()),
            Acceptance::Accepted | Acceptance::Rejected => None,
        };
        (definition.is_some() || implementation.is_some()).then_some(Self {
            definition,
            implementation,
            undecided,
        })
    }

    /// The row of `view` on this program: [`AGREE_INCOMPLETE`] where both sides are silent,
    /// [`INCOMPLETE_VERDICT`] where one is, with `incomplete` naming each silent side and its ticket.
    #[must_use]
    pub fn row(&self, view: &ViewSection, implementation: &str) -> Value {
        let mut row = view_row(view);
        let mut sides = serde_json::Map::new();
        if let Some(ticket) = &self.definition {
            sides.insert("definition".into(), ticket.clone());
        }
        if let Some(ticket) = &self.implementation {
            sides.insert("implementation".into(), ticket.clone());
        }
        let (verdict, detail) = match (&self.definition, &self.implementation) {
            (Some(_), Some(_)) => (
                AGREE_INCOMPLETE,
                format!(
                    "the definition and `{implementation}` both end at an end the flow declares \
                     incomplete: neither gives the program a value yet, so they agree, whatever \
                     their tickets"
                ),
            ),
            (Some(_), None) => (
                INCOMPLETE_VERDICT,
                format!(
                    "the definition's run ends at an end the flow declares incomplete: it gives \
                     the program no value yet, so `{implementation}`'s answer is compared with \
                     nothing (a gap the definition leaves, not a difference)"
                ),
            ),
            (None, _) => (
                INCOMPLETE_VERDICT,
                match &self.undecided {
                    None => format!(
                        "`{implementation}` refuses the program at an end the flow declares \
                         incomplete: it gives no value yet where the definition gives one (a gap \
                         `{implementation}` leaves, not a difference)"
                    ),
                    Some(why) => format!(
                        "`{implementation}` refuses the program at an end the flow declares \
                         incomplete: it gives no value yet, and whether the definition gives one \
                         is not decided ({why}); whatever it gives, no difference follows (a gap \
                         `{implementation}` leaves)"
                    ),
                },
            ),
        };
        row["verdict"] = json!(verdict);
        row["detail"] = json!(detail);
        row["status"] = json!(crate::cli::EXIT_YES);
        row[INCOMPLETE_MEMBER] = Value::Object(sides);
        row
    }
}

/// Why `refused`, an answer's `refused` as written that names an end the flow declares
/// incomplete (`canonical`, its canonical document, says which), is malformed: it states no
/// `reason`, or a blank one (a JSON string with no character but white space). An answer at an
/// incomplete end says that it gives the program no value yet, and only its ticket says which
/// work would; without one the silence could never be closed. `None` for every other refusal.
#[must_use]
pub(super) fn unticketed(
    refused: &Value,
    canonical: &Value,
    incomplete: &[&str],
) -> Option<String> {
    let end = canonical["end"]
        .as_str()
        .filter(|end| incomplete.contains(end))?;
    let blank = match refused.get("reason") {
        None | Some(Value::Null) => true,
        Some(Value::String(text)) => text.trim().is_empty(),
        Some(_) => false,
    };
    blank.then(|| {
        format!(
            "`refused.reason`: `{end}` is an end the flow declares incomplete, so a rejection \
             there names its ticket, the work that would give the program a value, in `reason` \
             (it states none, or a blank one)"
        )
    })
}

#[cfg(test)]
mod tests {
    use super::{Silence, definition_ticket, unticketed};
    use crate::compare::{Acceptance, Definition, EndWord, NotCompared, Stated, StatedEnd};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;

    const INCOMPLETE: &[&str] = &["unsupported"];

    fn refused(end: &str, reason: &str) -> Value {
        json!({"declared": "refused", "declared_by": end, "reason": null, "reason_text": reason})
    }

    fn ends() -> Definition {
        Definition::Ends {
            ends: BTreeSet::new(),
            observable_ends: BTreeSet::new(),
            words: BTreeSet::new(),
            refused: true,
        }
    }

    fn answer(end: StatedEnd) -> Stated {
        Stated {
            end,
            cells: None,
            observations: None,
            metrics: None,
            readings: BTreeSet::new(),
            picks: BTreeSet::new(),
            assumes: BTreeSet::new(),
            class: None,
        }
    }

    fn rejects(end: &str, reason: Value) -> (Stated, Value) {
        let refused = json!({"end": end, "reason": reason});
        (
            answer(StatedEnd::Rejected {
                message: None,
                refused: Some(refused.clone()),
            }),
            refused,
        )
    }

    /// The definition is silent exactly where every end is of an incomplete end (the check's
    /// `incomplete` standing): its ticket is the ends' one reason, or the distinct ones; a run
    /// with another end too, or no end, is not.
    #[test]
    fn the_definition_is_silent_where_every_end_is_incomplete() {
        let silent = refused("unsupported", "\"KK-1\"");
        assert_eq!(
            definition_ticket(&[silent.clone(), silent.clone()], INCOMPLETE),
            Some(json!("\"KK-1\""))
        );
        assert_eq!(
            definition_ticket(
                &[silent.clone(), refused("unsupported", "\"KK-2\"")],
                INCOMPLETE
            ),
            Some(json!(["\"KK-1\"", "\"KK-2\""]))
        );
        assert_eq!(
            definition_ticket(&[silent.clone(), refused("failed", "\"x\"")], INCOMPLETE),
            None
        );
        assert_eq!(definition_ticket(&[], INCOMPLETE), None);
        assert_eq!(definition_ticket(&[silent], &[]), None);
    }

    /// An end of several refusals (`several-ends`) is silent exactly where every refusal there is
    /// of an incomplete end, as the check reads it: each gives its ticket; one refusal at another
    /// end makes the end several refusals, judged by them.
    #[test]
    fn several_refusals_are_silent_where_every_one_is_incomplete() {
        const TWO: &[&str] = &["unsupported", "unimplemented"];
        let several = |entries: &[(&str, &str)]| {
            json!({
                "declared": "several-ends",
                "declared_ends": entries
                    .iter()
                    .map(|(end, reason)| {
                        json!({"declared_by": end, "reason": null, "reason_text": reason})
                    })
                    .collect::<Vec<_>>(),
            })
        };
        assert_eq!(
            definition_ticket(
                &[several(&[
                    ("unsupported", "\"KK-1\""),
                    ("unimplemented", "\"KK-2\"")
                ])],
                TWO
            ),
            Some(json!(["\"KK-1\"", "\"KK-2\""]))
        );
        assert_eq!(
            definition_ticket(
                &[
                    several(&[("unsupported", "\"KK-1\""), ("unimplemented", "\"KK-1\"")]),
                    refused("unsupported", "\"KK-1\"")
                ],
                TWO
            ),
            Some(json!("\"KK-1\""))
        );
        assert_eq!(
            definition_ticket(
                &[several(&[("unsupported", "\"KK-1\""), ("failed", "\"x\"")])],
                TWO
            ),
            None
        );
        assert_eq!(definition_ticket(&[several(&[])], TWO), None);
    }

    /// Each answer against each definition side: two silences agree, one silence against an
    /// answer is a gap naming the silent side (the implementation also where the definition's
    /// acceptance is undecided), and nothing is silent where the flow declares no incomplete
    /// end, or for `could-not-apply`.
    #[test]
    fn a_silent_side_is_named_with_its_ticket() {
        let summaries = [refused("unsupported", "\"KK-7\"")];
        let (at_incomplete, canonical) = rejects("unsupported", json!("\"KK-9\""));
        let (at_failed, failed) = rejects("failed", json!("\"x\""));
        let final_answer = answer(StatedEnd::Ended(EndWord::Final));
        let of = |definition: &Definition,
                  summaries: &[Value],
                  acceptance: &Acceptance,
                  stated: &Stated,
                  canonical: Option<&Value>| {
            Silence::of(
                INCOMPLETE, definition, summaries, acceptance, stated, canonical,
            )
        };
        let both = Silence {
            definition: Some(json!("\"KK-7\"")),
            implementation: Some(json!("\"KK-9\"")),
            undecided: None,
        };
        assert_eq!(
            of(
                &ends(),
                &summaries,
                &Acceptance::Rejected,
                &at_incomplete,
                Some(&canonical)
            ),
            Some(both)
        );
        let definition = Silence {
            definition: Some(json!("\"KK-7\"")),
            implementation: None,
            undecided: None,
        };
        for (stated, canonical) in [
            (&final_answer, None),
            (&at_failed, Some(&failed)),
            (&answer(StatedEnd::Horizon), None),
            (
                &answer(StatedEnd::Rejected {
                    message: None,
                    refused: None,
                }),
                None,
            ),
        ] {
            assert_eq!(
                of(
                    &ends(),
                    &summaries,
                    &Acceptance::Rejected,
                    stated,
                    canonical
                ),
                Some(definition.clone()),
                "{stated:?}"
            );
        }
        let implementation = Silence {
            definition: None,
            implementation: Some(json!("\"KK-9\"")),
            undecided: None,
        };
        let finished = [json!({"declared": "finished", "declared_by": "done"})];
        let accepted = Definition::Ends {
            ends: BTreeSet::new(),
            observable_ends: BTreeSet::new(),
            words: BTreeSet::new(),
            refused: false,
        };
        assert_eq!(
            of(
                &accepted,
                &finished,
                &Acceptance::Accepted,
                &at_incomplete,
                Some(&canonical)
            ),
            Some(implementation.clone())
        );
        // A program the definition rejects before it runs states no end: only the answer is
        // silent.
        let before = Definition::Rejected {
            stage: crate::manifest::RejectedStage::Parse,
        };
        assert_eq!(
            of(
                &before,
                &[],
                &Acceptance::Rejected,
                &at_incomplete,
                Some(&canonical)
            ),
            Some(implementation)
        );
        assert_eq!(
            of(
                &accepted,
                &finished,
                &Acceptance::Accepted,
                &final_answer,
                None
            ),
            None
        );
        // Where the definition's acceptance is not decided, the implementation's silence is
        // still read, as the check reads it, naming why the definition's side is not known; the
        // definition is never silent there, and an answer that is not silent gives nothing.
        let undecided = Acceptance::NotCompared(NotCompared::Undecided("why".to_owned()));
        let silent_beside_undecided = of(
            &ends(),
            &summaries,
            &undecided,
            &at_incomplete,
            Some(&canonical),
        );
        assert_eq!(
            silent_beside_undecided,
            Some(Silence {
                definition: None,
                implementation: Some(json!("\"KK-9\"")),
                undecided: Some("why".to_owned()),
            })
        );
        for acceptance in [
            undecided.clone(),
            Acceptance::NotCompared(NotCompared::SeveralEnds("both".to_owned())),
        ] {
            assert_eq!(
                of(&ends(), &summaries, &acceptance, &final_answer, None),
                None,
                "{acceptance:?}"
            );
        }
        let view = crate::manifest::ViewSection {
            name: "answer".to_owned(),
            required: true,
            channels: None,
            accepts: false,
            front_end: serde_json::Map::new(),
            projection: None,
        };
        let row = silent_beside_undecided.unwrap().row(&view, "krust");
        assert_eq!(row["verdict"], super::INCOMPLETE_VERDICT);
        assert_eq!(row["status"], crate::cli::EXIT_YES);
        assert_eq!(row["incomplete"], json!({"implementation": "\"KK-9\""}));
        let detail = row["detail"].as_str().unwrap();
        assert!(
            detail.contains("whether the definition gives one is not decided (why)"),
            "{detail}"
        );
        // A definition run refusing at incomplete ends alone, whose acceptance is not read as a
        // rejection, is not named silent: its silence is the check's `incomplete` standing,
        // which only a rejection has.
        assert_eq!(
            of(
                &ends(),
                &summaries,
                &Acceptance::Accepted,
                &final_answer,
                None
            ),
            None
        );
        assert_eq!(
            of(
                &ends(),
                &summaries,
                &Acceptance::Rejected,
                &answer(StatedEnd::CouldNotApply("no".to_owned())),
                None
            ),
            None
        );
        assert_eq!(
            Silence::of(
                &[],
                &ends(),
                &summaries,
                &Acceptance::Rejected,
                &at_incomplete,
                Some(&canonical)
            ),
            None
        );
    }

    /// A rejection at an incomplete end must state a ticket: none, null and white space are
    /// refused, a stated reason is not, and a refusal at another end needs none.
    #[test]
    fn a_rejection_at_an_incomplete_end_names_its_ticket() {
        let canonical = json!({"end": "unsupported", "reason": null});
        for refused in [
            json!({"end": "unsupported"}),
            json!({"end": "unsupported", "reason": null}),
            json!({"end": "unsupported", "reason": "  "}),
        ] {
            assert!(
                unticketed(&refused, &canonical, INCOMPLETE).is_some(),
                "{refused}"
            );
        }
        assert_eq!(
            unticketed(
                &json!({"end": "unsupported", "reason": "\"KK-1\""}),
                &canonical,
                INCOMPLETE
            ),
            None
        );
        assert_eq!(
            unticketed(
                &json!({"end": "failed"}),
                &json!({"end": "failed", "reason": null}),
                INCOMPLETE
            ),
            None
        );
    }
}
