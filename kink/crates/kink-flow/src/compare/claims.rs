//! What a flow declares of its subjects' verdicts beside the views: the programs on which an
//! implementation is waived to differ from the definition (`[[waiver]] check = "view"`), and the
//! checks between subjects (`[[check]]`), each of which compares the values its subjects give of
//! one projection.
//!
//! # Waived views
//!
//! `[[waiver]] check = "view", implementation, program, view, cites, reason` says that the
//! implementation's answer on `program` differs from the definition under `view`, resting on
//! `cites`, for `reason`. The waiver is a claim about one verdict, which [`with_waivers`] reads,
//! its outcome a [`WaiverOutcome`]:
//!
//! - `different`: the claim holds, `waived`. The verdict and its first difference are kept (the
//!   lock pins them as it pins every row), the entry has `waiver: {cites, reason, outcome:
//!   "waived"}`, and its status is 0 where a required view's `different` is 1.
//! - `equal`: the claim is false, so the waiver outlives its difference (`lapsed`, status 1,
//!   whether or not the view is required): remove it.
//! - any other verdict (`not-compared`, `pending`, `could-not-apply`, a metric's), or no verdict
//!   (a failed run, a view outside its domain): no evidence either way (`not-waived`). The entry
//!   has the row's own status, and is neither a pass nor a finding by itself.
//!
//! The document lists every view waiver of a selected implementation with its outcome
//! (`waivers`, each `check = "view"`), so a waiver whose row has no verdict entry is reported too.
//!
//! # Checks between subjects
//!
//! `[[check]] {name, projection, subjects, relation = "equal", required}` claims that on every
//! case of the projection's domain the subjects (`specification` and implementations) give one
//! value of the projection. `equal` asks whether two readings are one value, so it is reflexive,
//! symmetric and transitive, and on each (check, program) the subjects that give a value fall into
//! classes: two agree exactly when they share one. One row per (check, program)
//! ([`program_checks`]) states the classes, so no pairwise row is needed; the pairs are a function
//! of it.
//!
//! **Standings.** A subject that gives no value of the projection says nothing about which value
//! is right, so it splits nothing: it stands `beside` the classes with its reason (`no-answer`: a
//! failed run, a run not asked, a `horizon`, or a definition run the clock stopped; `could-not-
//! apply`; `incomplete`: an end the flow declares `incomplete`, at which the definition gives the
//! program no value yet; `several-ends`: a definition run with ends the projection tells apart;
//! `no-end`: a definition run cut by its bounds or with no end). Counting one of them as a class
//! would turn incompleteness into a difference in meaning.
//!
//! **The common part.** Today's comparisons compare two refusals on the parts both state, and an
//! end without `compare` on the cells both answers state. Those are tolerances, not equalities: a
//! refusal stating no reason agrees with refusals of any reason, so A~B and B~C would not give
//! A~C. A check therefore compares, on each (check, program), only the parts every answering
//! subject that has such parts states: the refused end and its reason among the subjects that
//! reject, the compared cells among those that accept. What is left out is named (`unstated`).
//! On that fixed part each side's comparison is equality of values, so the classes are well
//! defined. Acceptance itself is stated by every answer, and splits the subjects first.
//!
//! **Comparisons.** The specification against an implementation is that implementation's view of
//! the projection, made again on the common part where a part is left out (an end view's row of
//! the stripped answer); two implementations are compared by [`judge`], the comparisons a view
//! makes of an answer and the definition's side with a second answer in the definition's place.
//! Every pair of answering subjects is compared, since comparisons run nothing. Classes are the
//! transitive closure of the agreements; a difference between two classes separates every member
//! of one from every member of the other. A pair a comparison left undecided that the closure
//! does not decide leaves the row `inconclusive` (`undecided`). Where the decided comparisons
//! contradict transitivity (a=b, b=c, a≠c) the front end's comparison is no equality, and no
//! determination stands on it: the command is refused (stage `compare`, reason `front-end`).
//!
//! **Determination.** No row outside the projection's domain; `inconclusive` where the domain's
//! membership is undecided (`domain-undecided`), fewer than two subjects answered
//! (`too-few-answers`), the common part compares nothing (`compared-nothing`) or a pair is
//! undecided (`undecided`); `holds` for one class and `does-not-hold` for several, flagged
//! `specification_apart` where the specification answered alone against one class of two or more
//! implementations. A waiver of the (check, program) (`[[waiver]] check = "<name>", apart`)
//! states one two-class partition, `apart` against the check's other subjects: it is `waived`
//! where the classes are that partition among the subjects that answered (never a
//! `specification_apart` row), `lapsed` where the check holds with both sides answering, and
//! `not-waived` otherwise. The status is the check's own, gated by `required` as a view's is
//! ([`check_status`]).
//!
//! **Who is asked.** A check reads the specification's side only through views, so where the
//! definition gives no end each implementation subject of a check with two or more implementation
//! subjects is asked (for no channel), its views' rows staying the definition's `not-compared`.
//! Under `--only` a check is evaluated only where every implementation subject is selected: a
//! check over part of its subjects would be another check.
//!
//! A front end that compares no two answers' cells
//! ([`super::Vocabulary::compares_answer_cells`]) refuses, before anything runs, a check with two
//! implementation subjects under an `end` projection ([`check_refusal`], stage `check`), since
//! the check would compare nothing there and report no difference.
//!
//! The lock's `[compare]` section holds each row as a `[[compare.check]]` row after its
//! `[[compare.verdict]]` rows ([`check_rows`]): the determination before any waiver applies, its
//! `classes`, the subjects that stand `incomplete`, and an inconclusive row's `reason`. A row one
//! of whose subjects rests on a run that gave no answer keeps its recorded row where the recorded
//! classes, restricted to the subjects that answered, are the live ones ([`kept_checks`]).

use super::{
    ANSWERS_DIFFERENCE_FORMAT, Acceptance, AnswerRefusals, AnswersQuestion, Definition, Judged,
    NotCompared, RefusalJudged, Stated, StatedEnd, Vocabulary,
};
use crate::cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES};
use crate::manifest::{
    CheckSection, FlowManifest, ImplementationSection, Membership, Program, ProjectionKind,
    SPECIFICATION, ViewSection, WaiverOutcome,
};
use serde_json::{Value, json};
use std::collections::BTreeSet;

/// One implementation's answer on a program, as compare read it: the answer and its canonical
/// `refused`; `None` where its run gave none.
pub(super) type Side = Option<(Stated, Option<Value>)>;

/// The member of a document that holds the checks' rows, one per (check, program).
pub(super) const CHECKS: &str = "checks";

/// The member of a compare document that states the flow's checks, as written.
pub(super) const CHECK_DECLARATIONS: &str = "check_declarations";

/// The lock section's table of a check row (`[[compare.check]]`).
pub const CHECK_ROW: &str = "check";

/// The table of a pair row (`[[compare.pair]]`), which a lock written before checks replaced
/// pairs holds: such a section is read as one whose rows moved.
pub const PAIR_ROW: &str = "pair";

/// A check row's verdicts, in the order a summary counts them.
pub const CHECK_VERDICTS: [&str; 4] = ["holds", "does-not-hold", "inconclusive", "waived"];

/// The outcomes of a waiver, in the order a summary counts them.
pub(super) const WAIVER_OUTCOMES: [&str; 3] = [
    WaiverOutcome::Waived.as_str(),
    WaiverOutcome::Lapsed.as_str(),
    WaiverOutcome::NotWaived.as_str(),
];

/// The reasons of an `inconclusive` check row.
const DOMAIN_UNDECIDED: &str = "domain-undecided";
const TOO_FEW_ANSWERS: &str = "too-few-answers";
const COMPARED_NOTHING: &str = "compared-nothing";
const UNDECIDED: &str = "undecided";

/// The reasons a subject stands beside the classes: it gives no value of the projection.
const NO_ANSWER: &str = "no-answer";
const COULD_NOT_APPLY: &str = "could-not-apply";
const INCOMPLETE: &str = "incomplete";
const SEVERAL_ENDS: &str = "several-ends";
const NO_END: &str = "no-end";

/// What a front end that compares no two answers' cells says when asked to
/// ([`super::Vocabulary::compare_answers`]); [`check_refusal`] refuses the declarations that would
/// ask it.
pub(super) const NO_ANSWER_COMPARISON: &str = "this front end compares an answer's cells with \
     the definition's ends only, not with another implementation's answer \
     (`Vocabulary::compare_answers`)";

/// Why `checks` of `manifest` are declarations a front end cannot compare, where the front end
/// compares no two answers' cells (`compares_cells` false): the first check with two
/// implementation subjects under an `end` projection, which would compare nothing between them
/// and report no difference. `None` where there is none, or the front end compares cells. An
/// `accepts` projection compares no cell, so every front end compares such a check.
pub(super) fn check_refusal<'c>(
    manifest: &FlowManifest,
    checks: impl IntoIterator<Item = &'c CheckSection>,
    compares_cells: bool,
) -> Option<String> {
    if compares_cells {
        return None;
    }
    checks.into_iter().find_map(|check| {
        let projection = manifest.projection(&check.projection)?;
        if projection.kind != ProjectionKind::End {
            return None;
        }
        let implementations = check.implementations().collect::<Vec<_>>();
        let [first, second, ..] = implementations.as_slice() else {
            return None;
        };
        Some(format!(
            "check `{}`: compares the answers of `{first}` and `{second}` under the end projection \
             `{}`, and {NO_ANSWER_COMPARISON}: compare them under an acceptance projection, or \
             with a front end that compares two answers",
            check.name, check.projection
        ))
    })
}

/// The checks `compare` evaluates when it runs `selected` (the implementations, in the
/// declaration's order): those whose every implementation subject is selected. A check over part
/// of its subjects would be another check, with another partition.
pub(super) fn selected_checks<'m>(
    manifest: &'m FlowManifest,
    selected: &[&ImplementationSection],
) -> Vec<&'m CheckSection> {
    manifest
        .checks
        .iter()
        .filter(|check| {
            check.implementations().all(|name| {
                selected
                    .iter()
                    .any(|implementation| implementation.name == name)
            })
        })
        .collect()
}

/// An implementation's view row for an answer against the definition's side
/// ([`Specification::judge`]): the implementation (declaring that one view), the answer and its
/// canonical `refused`.
pub(super) type JudgeView<'a> =
    dyn Fn(&ImplementationSection, &Stated, Option<&Value>) -> Result<Value, String> + 'a;

/// The specification's side of one program, as a check reads it.
pub(super) struct Specification<'a> {
    pub definition: &'a Definition,
    pub acceptance: &'a Acceptance,
    /// Whether the clock stopped the program's baseline run on this host.
    pub baseline_stopped: bool,
    /// The program row's end summaries (`ends`: `halt`, and `declared`, `declared_by`, `reason`
    /// and `reason_text` where the definition declares ends, `crate::evidence`).
    pub summaries: &'a [Value],
    /// An implementation's view row for an answer against the definition's side, as compare
    /// judges it: the view's own comparison, asked again for an answer cut to the common part.
    /// The implementation given declares that one view.
    pub judge: &'a JudgeView<'a>,
}

/// How a subject stands to a check's projection on one program.
#[derive(Clone, Debug)]
enum Standing {
    /// It gives a value of the projection.
    Value(Reading),
    /// It gives none: the reason and its detail.
    Beside(&'static str, String),
}

/// A subject's value of the projection, as far as a check reads it beside the comparisons.
#[derive(Clone, Debug)]
struct Reading {
    /// Whether it accepts the program; `None` where that is not known (the definition's
    /// acceptance undecided), so that each comparison with it says why.
    accepts: Option<bool>,
    /// A rejection's refused end, where it states one.
    end: Option<String>,
    /// A rejection's reason, where it states one.
    reason: Option<Value>,
    /// The value, as the row reports it (informative, never locked).
    value: Value,
}

impl Reading {
    const fn rejects(&self) -> bool {
        matches!(self.accepts, Some(false))
    }

    const fn accepted(&self) -> bool {
        matches!(self.accepts, Some(true))
    }
}

/// One subject of a check, as compare runs it.
#[derive(Clone, Copy)]
enum Subject<'s> {
    Specification,
    /// An implementation, by its position among the selected ones, and its view of the
    /// projection.
    Implementation(usize, &'s ImplementationSection, &'s ViewSection),
}

/// The comparison of two answering subjects.
#[derive(Clone, Debug, PartialEq)]
enum Compared {
    Agree,
    /// They differ, first here (the comparison's document).
    Differ(Value),
    /// The comparison did not conclude: why.
    Undecided(String),
    /// The comparison compared nothing: why.
    Nothing(String),
}

/// The specification's standing on a program (module documentation, "Standings"). `incomplete`
/// lists the ends the flow declares incomplete; `end_projection` whether the projection compares
/// an end's word and cells (else only acceptance and refusals).
fn specification_standing(
    specification: &Specification<'_>,
    incomplete: &[&str],
    end_projection: bool,
) -> Standing {
    if specification.baseline_stopped {
        return Standing::Beside(
            NO_ANSWER,
            "the clock (budget.time_ms) stopped the definition's run of the program: it gave no \
             answer on this host"
                .to_owned(),
        );
    }
    match specification.definition {
        Definition::None { class, .. } => Standing::Beside(
            NO_END,
            format!("the definition's run of the program is `{class}`: it has no end"),
        ),
        Definition::Prefix => Standing::Beside(
            NO_END,
            "the definition's run of the program is cut by its bounds before it ends \
             (`comparable-prefix`)"
                .to_owned(),
        ),
        // Rejected before it runs: no end, so no refused end or reason is stated.
        Definition::Rejected { .. } => Standing::Value(Reading {
            accepts: Some(false),
            end: None,
            reason: None,
            value: json!({"rejects": {"end": null, "reason": null}}),
        }),
        Definition::Ends { words, .. } => match specification.acceptance {
            Acceptance::Accepted => {
                if end_projection && words.len() > 1 {
                    return Standing::Beside(
                        SEVERAL_ENDS,
                        "the definition's run ends both at the stop and on its own, which an end \
                         projection tells apart"
                            .to_owned(),
                    );
                }
                let word = words.iter().next().copied().unwrap_or_default();
                Standing::Value(Reading {
                    accepts: Some(true),
                    end: None,
                    reason: None,
                    value: json!({"accepts": {"end": word}}),
                })
            }
            Acceptance::Rejected => specification_refusal(specification.summaries, incomplete),
            Acceptance::NotCompared(NotCompared::SeveralEnds(detail)) => {
                Standing::Beside(SEVERAL_ENDS, detail.clone())
            }
            // Its acceptance is not decided: every comparison with it is the view's, which says
            // why it is not compared.
            Acceptance::NotCompared(_) => Standing::Value(Reading {
                accepts: None,
                end: None,
                reason: None,
                value: Value::Null,
            }),
        },
    }
}

/// The standing of a definition run that refuses the program at every end, from its end
/// summaries: one refusal (its refused end and reason, where its summaries state them); several
/// that the projection tells apart, at several ends or at one where the definition gives several
/// (`several-ends`); or `incomplete` where every refusal is at an end the flow declares so.
fn specification_refusal(summaries: &[Value], incomplete: &[&str]) -> Standing {
    // A refusal's end and reason, from a summary of a refused end or an entry of a
    // `several-ends` end's `declared_ends` (`refused`: whether it names a refused end).
    let refusal = |summary: &Value, refused: bool| {
        let end = summary["declared_by"]
            .as_str()
            .filter(|_| refused)
            .map(str::to_owned);
        // A front end writes the reason as a document (`reason`) where it has one (kink-flow's
        // own: a string's), and always as K text (`reason_text`): either states it, the document
        // first.
        let reason = [&summary["reason"], &summary["reason_text"]]
            .into_iter()
            .find(|reason| !reason.is_null())
            .cloned();
        (end, reason)
    };
    // An end of several refusals gives each of them, told apart below as refusals at several
    // ends are.
    let refusals = summaries
        .iter()
        .flat_map(|summary| match summary["declared"].as_str() {
            Some("several-ends") => summary["declared_ends"]
                .as_array()
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .map(|each| refusal(each, true))
                .collect(),
            word => vec![refusal(summary, word == Some("refused"))],
        })
        .collect::<Vec<_>>();
    let incomplete_ends = refusals
        .iter()
        .filter(|(end, _)| end.as_deref().is_some_and(|end| incomplete.contains(&end)))
        .count();
    if incomplete_ends > 0 && incomplete_ends == refusals.len() {
        let end = refusals[0].0.clone().unwrap_or_default();
        return Standing::Beside(
            INCOMPLETE,
            format!(
                "the definition's run ends at `{end}`, an end the flow declares incomplete: the \
                 definition gives the program no value yet"
            ),
        );
    }
    let mut distinct = Vec::new();
    for refusal in refusals {
        if !distinct.contains(&refusal) {
            distinct.push(refusal);
        }
    }
    if incomplete_ends > 0 || distinct.len() > 1 {
        return Standing::Beside(
            SEVERAL_ENDS,
            "the definition's run refuses the program at several ends the projection tells apart \
             (other refused ends, or other reasons)"
                .to_owned(),
        );
    }
    let (end, reason) = distinct.pop().unwrap_or((None, None));
    Standing::Value(Reading {
        accepts: Some(false),
        value: json!({"rejects": {"end": end, "reason": reason}}),
        end,
        reason,
    })
}

/// An implementation's standing on a program, from its answer (`side`), its row's failure, and
/// any reason its request was not built (`unasked`), never from its view's verdict: a run that
/// failed gives no value, whatever an acceptance view says of a crash. `cells`: the cells its
/// value reports, `None` under a projection that compares no cell.
fn implementation_standing(
    implementation: &ImplementationSection,
    row: &Value,
    side: &Side,
    unasked: Option<&NotCompared>,
    incomplete: &[&str],
    cells: Option<&dyn Fn(&Value) -> Value>,
) -> Standing {
    let name = &implementation.name;
    if let Some(kind) = row["failure"]["kind"].as_str() {
        return Standing::Beside(NO_ANSWER, format!("`{name}`'s run failed ({kind})"));
    }
    let Some((stated, canonical)) = side else {
        let detail = match unasked {
            Some(reason) => format!(
                "`{name}` was not asked ({}): {}",
                reason.reason(),
                reason.detail()
            ),
            None => format!("`{name}` was not asked"),
        };
        return Standing::Beside(NO_ANSWER, detail);
    };
    match &stated.end {
        StatedEnd::Horizon => Standing::Beside(
            NO_ANSWER,
            format!("`{name}` answered `horizon`: its run did not end"),
        ),
        StatedEnd::CouldNotApply(reason) => Standing::Beside(COULD_NOT_APPLY, reason.clone()),
        StatedEnd::Rejected { refused, .. } => {
            let canonical = canonical.as_ref().filter(|_| refused.is_some());
            let end = canonical
                .and_then(|canonical| canonical["end"].as_str())
                .map(str::to_owned);
            if let Some(end) = end.as_deref().filter(|end| incomplete.contains(end)) {
                return Standing::Beside(
                    INCOMPLETE,
                    format!(
                        "`{name}` refuses the program at `{end}`, an end the flow declares \
                         incomplete: it gives the program no value yet"
                    ),
                );
            }
            let reason = canonical
                .map(|canonical| canonical["reason"].clone())
                .filter(|reason| !reason.is_null());
            Standing::Value(Reading {
                accepts: Some(false),
                value: json!({"rejects": {"end": end, "reason": reason}}),
                end,
                reason,
            })
        }
        StatedEnd::Ended(word) => {
            let mut value = json!({"end": word.as_str()});
            if let (Some(cells), Some(stated)) = (cells, &stated.cells) {
                value["cells"] = cells(stated);
            }
            Standing::Value(Reading {
                accepts: Some(true),
                end: None,
                reason: None,
                value: json!({ "accepts": value }),
            })
        }
    }
}

/// The parts every answering subject states, on one (check, program): the refused end and its
/// reason among those that reject, the compared cells among those that accept.
struct CommonPart {
    end: bool,
    reason: bool,
    /// Under a projection without `compare`, the cells some accepting implementation omits or
    /// does not state while another states them, which no comparison reads.
    cells: Vec<String>,
}

impl CommonPart {
    /// `side` cut to the common part: a refused end no other rejection states removed, a reason
    /// likewise, and the cells some answer omits.
    fn cut(&self, side: &(Stated, Option<Value>)) -> (Stated, Option<Value>) {
        let (mut stated, mut canonical) = side.clone();
        if let StatedEnd::Rejected { refused, .. } = &mut stated.end {
            if !self.end {
                *refused = None;
                canonical = None;
            } else if !self.reason {
                if let Some(Value::Object(refused)) = refused {
                    refused.remove("reason");
                }
                if let Some(canonical) = &mut canonical {
                    canonical["reason"] = Value::Null;
                }
            }
        }
        if let Some(Value::Object(cells)) = &mut stated.cells {
            for cell in &self.cells {
                cells.remove(cell);
            }
        }
        (stated, canonical)
    }

    /// `implementation` with `view` as its one view, omitting the cells left out too.
    fn declaration(
        &self,
        implementation: &ImplementationSection,
        view: &ViewSection,
    ) -> ImplementationSection {
        let mut omits = implementation.omits.clone();
        for cell in &self.cells {
            if !omits.contains(cell) {
                omits.push(cell.clone());
            }
        }
        ImplementationSection {
            omits,
            views: vec![view.clone()],
            ..implementation.clone()
        }
    }
}

/// What a view entry's verdict says of the specification against the implementation `name`.
fn entry_compared(name: &str, entry: Option<&Value>) -> Compared {
    let Some(entry) = entry else {
        return Compared::Undecided(format!("`{name}` has no verdict of its view"));
    };
    let detail = entry["detail"].as_str().unwrap_or_default();
    match (entry["verdict"].as_str(), entry["reason"].as_str()) {
        (Some("equal"), _) => Compared::Agree,
        (Some("different"), _) => Compared::Differ(entry["difference"].clone()),
        (Some("not-compared"), Some(COMPARED_NOTHING)) => Compared::Nothing(detail.to_owned()),
        (verdict, reason) => Compared::Undecided(format!(
            "`{name}`'s view `{}` is {}{}{}",
            entry["view"].as_str().unwrap_or_default(),
            verdict.unwrap_or("without a verdict"),
            reason
                .map(|reason| format!(" ({reason})"))
                .unwrap_or_default(),
            if detail.is_empty() {
                String::new()
            } else {
                format!(": {detail}")
            }
        )),
    }
}

/// The classes of `count` answering subjects from every pairwise comparison `compared` (module
/// documentation, "Comparisons").
#[derive(Debug, PartialEq)]
struct Partition {
    /// The classes, each by its subjects' indices in order, ordered by their first.
    classes: Vec<Vec<usize>>,
    /// The first pair a comparison left undecided that the closure does not decide, with why.
    undecided: Option<(usize, usize, String)>,
    /// Why a comparison compared nothing, where one did.
    nothing: Option<String>,
}

/// Where the decided comparisons contradict transitivity: two subjects that differ while the
/// agreements put them in one class (its members).
#[derive(Debug, PartialEq)]
struct Contradiction {
    pair: (usize, usize),
    class: Vec<usize>,
}

/// The transitive closure of the agreements among `count` subjects (a=b and b=c give a=c), each
/// difference separating two classes (a=b and b≠c give a≠c).
fn partition(
    count: usize,
    compared: &[(usize, usize, Compared)],
) -> Result<Partition, Contradiction> {
    let mut parent = (0..count).collect::<Vec<_>>();
    fn root(parent: &mut [usize], mut index: usize) -> usize {
        while parent[index] != index {
            parent[index] = parent[parent[index]];
            index = parent[index];
        }
        index
    }
    for (a, b, judged) in compared {
        if *judged == Compared::Agree {
            let (ra, rb) = (root(&mut parent, *a), root(&mut parent, *b));
            parent[ra.max(rb)] = ra.min(rb);
        }
    }
    let roots = (0..count)
        .map(|index| root(&mut parent, index))
        .collect::<Vec<_>>();
    let members = |of: usize| {
        (0..count)
            .filter(|index| roots[*index] == roots[of])
            .collect::<Vec<_>>()
    };
    let differ = compared
        .iter()
        .filter(|(_, _, judged)| matches!(judged, Compared::Differ(_)))
        .map(|(a, b, _)| (*a, *b))
        .collect::<Vec<_>>();
    if let Some(&(a, b)) = differ.iter().find(|(a, b)| roots[*a] == roots[*b]) {
        return Err(Contradiction {
            pair: (a, b),
            class: members(a),
        });
    }
    let separated = |a: usize, b: usize| {
        differ.iter().any(|(x, y)| {
            (roots[*x] == roots[a] && roots[*y] == roots[b])
                || (roots[*x] == roots[b] && roots[*y] == roots[a])
        })
    };
    let mut undecided = None;
    let mut nothing = None;
    for (a, b, judged) in compared {
        let why = match judged {
            Compared::Undecided(why) => why,
            Compared::Nothing(why) => {
                nothing.get_or_insert_with(|| why.clone());
                why
            }
            Compared::Agree | Compared::Differ(_) => continue,
        };
        if undecided.is_none() && roots[*a] != roots[*b] && !separated(*a, *b) {
            undecided = Some((*a, *b, why.clone()));
        }
    }
    let mut classes: Vec<Vec<usize>> = Vec::new();
    for index in 0..count {
        if !classes.iter().any(|class| class.contains(&index)) {
            classes.push(members(index));
        }
    }
    Ok(Partition {
        classes,
        undecided,
        nothing,
    })
}

/// The status of a check row (module documentation, "Determination"): its pre-waiver `verdict`
/// and an inconclusive row's `reason`, the waiver's `outcome` where one names the row, and
/// whether the check is `required`. A lapsed waiver is 1 whether or not the check is required; a
/// waived split is 0; a split nothing accounts for is 1, `undecided` and `domain-undecided` 3 and
/// `compared-nothing` 2 where the check is required, 0 where it is reported only;
/// `too-few-answers` is 0, since each subject that gave no value carries its own status (a failed
/// run its row's, the definition's no end its views'), and an `incomplete` one is open, not a run
/// to retry.
fn check_status(
    verdict: &str,
    reason: Option<&str>,
    outcome: Option<WaiverOutcome>,
    required: bool,
) -> u8 {
    match outcome {
        Some(WaiverOutcome::Lapsed) => return EXIT_NO,
        Some(WaiverOutcome::Waived) => return EXIT_YES,
        _ => {}
    }
    if !required {
        return EXIT_YES;
    }
    match (verdict, reason) {
        ("does-not-hold", _) => EXIT_NO,
        ("inconclusive", Some(UNDECIDED | DOMAIN_UNDECIDED)) => EXIT_UNANSWERED,
        ("inconclusive", Some(COMPARED_NOTHING)) => EXIT_UNASKED,
        _ => EXIT_YES,
    }
}

/// The outcome of a waiver stating that `apart` stand apart from the check's other `subjects`,
/// against a row of `verdict` whose `classes` are the subjects that answered
/// (`specification_apart` its flag): `waived` where the classes are exactly that partition among
/// the subjects that answered (never where the specification stands apart, which no waiver
/// absorbs), `lapsed` where the check holds with both sides answering, `not-waived` otherwise (no
/// evidence either way, or another split).
fn waiver_outcome(
    verdict: &str,
    classes: &[Vec<&str>],
    specification_apart: bool,
    apart: &[String],
    subjects: &[String],
) -> WaiverOutcome {
    let answered = classes.iter().flatten().copied().collect::<BTreeSet<_>>();
    let apart_answered = apart
        .iter()
        .map(String::as_str)
        .filter(|subject| answered.contains(subject))
        .collect::<BTreeSet<_>>();
    let rest_answered = subjects
        .iter()
        .filter(|subject| !apart.contains(subject))
        .map(String::as_str)
        .filter(|subject| answered.contains(subject))
        .collect::<BTreeSet<_>>();
    let both = !apart_answered.is_empty() && !rest_answered.is_empty();
    match verdict {
        "holds" if both => WaiverOutcome::Lapsed,
        "does-not-hold" if both && !specification_apart && classes.len() == 2 => {
            let classes = classes
                .iter()
                .map(|class| class.iter().copied().collect::<BTreeSet<_>>())
                .collect::<Vec<_>>();
            if classes.contains(&apart_answered) && classes.contains(&rest_answered) {
                WaiverOutcome::Waived
            } else {
                WaiverOutcome::NotWaived
            }
        }
        _ => WaiverOutcome::NotWaived,
    }
}

/// The rows of every check of `checks` on one program (module documentation, "Checks between
/// subjects"): `rows` and `sides` are the program's rows and answers, one per implementation of
/// `selected`; `specification` its definition's side. A row is `{check, program, projection,
/// required, verdict, specification_apart, classes: [{subjects, value}], beside: [{subject,
/// reason, detail}], unstated, reason, detail, status}`, with `waiver` where a waiver names it
/// (`corpus`: only a corpus program has waivers).
///
/// # Errors
///
/// A failure of a front end's comparison, or comparisons that contradict transitivity, which
/// fail the command.
#[allow(clippy::too_many_arguments)]
pub(super) fn program_checks(
    manifest: &FlowManifest,
    vocabulary: &dyn Vocabulary,
    checks: &[&CheckSection],
    selected: &[&ImplementationSection],
    program: &Program,
    rows: &[Value],
    sides: &[Side],
    unasked: &[Option<NotCompared>],
    specification: &Specification<'_>,
    not_compared: &[String],
    corpus: bool,
) -> Result<Vec<Value>, String> {
    let incomplete = manifest
        .ends
        .iter()
        .filter(|end| end.incomplete)
        .map(|end| end.function.as_str())
        .collect::<Vec<_>>();
    let mut checked = Vec::new();
    for check in checks {
        let Some(projection) = manifest.projection(&check.projection) else {
            continue;
        };
        let mut row = json!({
            "check": check.name,
            "program": program.id,
            "projection": check.projection,
            "required": check.required,
            "verdict": null,
            "specification_apart": false,
            "classes": [],
            "beside": [],
            "unstated": [],
            "reason": null,
            "detail": null,
            "status": EXIT_YES,
        });
        let waiver = check
            .waivers
            .iter()
            .find(|waiver| waiver.program == program.id)
            .filter(|_| corpus);
        // Outside the domain a check is not run, and that is no failure.
        match projection.membership(program) {
            Membership::Outside => continue,
            Membership::Undecided { detail, .. } => {
                row["verdict"] = json!("inconclusive");
                row["reason"] = json!(DOMAIN_UNDECIDED);
                row["detail"] = json!(format!(
                    "whether the domain of the projection `{}` holds the program is not decided: \
                     {detail}",
                    projection.name
                ));
                let outcome = waiver.map(|_| WaiverOutcome::NotWaived);
                row["status"] = json!(check_status(
                    "inconclusive",
                    Some(DOMAIN_UNDECIDED),
                    outcome,
                    check.required
                ));
                if let (Some(waiver), Some(outcome)) = (waiver, outcome) {
                    row["waiver"] = waiver_value(waiver, outcome);
                }
                checked.push(row);
                continue;
            }
            Membership::Held => {}
        }
        let end_projection = projection.kind == ProjectionKind::End;
        let subjects = check
            .subjects
            .iter()
            .filter_map(|name| {
                if name == SPECIFICATION {
                    return Some(Subject::Specification);
                }
                let position = selected
                    .iter()
                    .position(|implementation| implementation.name == *name)?;
                let implementation = selected[position];
                let view = implementation
                    .views
                    .iter()
                    .find(|view| view.projection.as_deref() == Some(check.projection.as_str()))?;
                Some(Subject::Implementation(position, implementation, view))
            })
            .collect::<Vec<_>>();
        fn subject_name<'s>(subject: &Subject<'s>) -> &'s str {
            match subject {
                Subject::Specification => SPECIFICATION,
                Subject::Implementation(_, implementation, _) => implementation.name.as_str(),
            }
        }
        let name = subject_name;
        // The cells a value reports: the projection's compared cells where it names them.
        let reported = |cells: &Value| match (&projection.compare, cells.as_object()) {
            (Some(compared), Some(stated)) => Value::Object(
                stated
                    .iter()
                    .filter(|(cell, _)| compared.contains(cell))
                    .map(|(cell, value)| (cell.clone(), value.clone()))
                    .collect(),
            ),
            _ => cells.clone(),
        };
        let entry_of = |position: usize, view: &ViewSection| {
            rows[position]["views"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|entry| entry["view"] == view.name.as_str())
        };
        let mut standings = subjects
            .iter()
            .map(|subject| match subject {
                Subject::Specification => {
                    specification_standing(specification, &incomplete, end_projection)
                }
                Subject::Implementation(position, implementation, _) => implementation_standing(
                    implementation,
                    &rows[*position],
                    &sides[*position],
                    unasked.get(*position).and_then(Option::as_ref),
                    &incomplete,
                    end_projection.then_some(&reported as &dyn Fn(&Value) -> Value),
                ),
            })
            .collect::<Vec<_>>();
        // The definition's ends the projection tells apart, as an answering implementation's view
        // of it found them: one answer against several ends is inclusion, so the specification
        // gives no one value.
        if let Some(index) = subjects
            .iter()
            .position(|subject| matches!(subject, Subject::Specification))
            && matches!(standings[index], Standing::Value(_))
            && let Some(detail) = subjects
                .iter()
                .zip(&standings)
                .find_map(|(subject, standing)| {
                    let Subject::Implementation(position, _, view) = subject else {
                        return None;
                    };
                    let entry = entry_of(*position, view)?;
                    (matches!(standing, Standing::Value(_))
                        && entry["verdict"] == "not-compared"
                        && entry["reason"] == SEVERAL_ENDS)
                        .then(|| entry["detail"].as_str().unwrap_or_default().to_owned())
                })
        {
            standings[index] = Standing::Beside(SEVERAL_ENDS, detail);
        }
        let answering = standings
            .iter()
            .enumerate()
            .filter_map(|(index, standing)| match standing {
                Standing::Value(reading) => Some((index, reading)),
                Standing::Beside(..) => None,
            })
            .collect::<Vec<_>>();
        let rejecting = answering.iter().filter(|(_, reading)| reading.rejects());
        let end = rejecting.clone().all(|(_, reading)| reading.end.is_some());
        let common = CommonPart {
            end,
            reason: end
                && rejecting
                    .clone()
                    .all(|(_, reading)| reading.reason.is_some()),
            cells: if end_projection && projection.compare.is_none() {
                // A projection without `compare` compares the cells an answer states: a cell one
                // accepting implementation omits, or states where another does not, is no part
                // every accepting subject states.
                let stated = answering
                    .iter()
                    .filter(|(_, reading)| reading.accepted())
                    .filter_map(|(index, _)| match subjects[*index] {
                        Subject::Implementation(position, implementation, _) => {
                            let cells = sides[position]
                                .as_ref()
                                .and_then(|(stated, _)| stated.cells.as_ref())
                                .and_then(Value::as_object)
                                .map(|cells| cells.keys().cloned().collect::<BTreeSet<_>>())
                                .unwrap_or_default();
                            Some((cells, implementation.omits.iter().cloned()))
                        }
                        Subject::Specification => None,
                    })
                    .collect::<Vec<_>>();
                let every = stated
                    .iter()
                    .map(|(cells, _)| cells.clone())
                    .reduce(|every, cells| &every & &cells)
                    .unwrap_or_default();
                stated
                    .into_iter()
                    .flat_map(|(cells, omits)| {
                        cells
                            .into_iter()
                            .filter(|cell| !every.contains(cell))
                            .chain(omits)
                            .collect::<Vec<_>>()
                    })
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect()
            } else {
                Vec::new()
            },
        };
        // The parts left out of every comparison: of a refusal where some subject rejects, the
        // cells where some subject accepts.
        let mut unstated = Vec::new();
        if answering.iter().any(|(_, reading)| reading.rejects()) {
            if !common.end {
                unstated.push("end".to_owned());
            }
            if !common.reason {
                unstated.push("reason".to_owned());
            }
        }
        if answering.iter().any(|(_, reading)| reading.accepted()) {
            unstated.extend(common.cells.iter().cloned());
        }
        // Every pair of answering subjects, in subject order: N is small, and a comparison runs
        // nothing.
        let mut compared = Vec::new();
        for (first, (a, ra)) in answering.iter().enumerate() {
            for (second, (b, rb)) in answering.iter().enumerate().skip(first + 1) {
                let judged = match (subjects[*a], subjects[*b]) {
                    (
                        Subject::Specification,
                        Subject::Implementation(position, implementation, view),
                    )
                    | (
                        Subject::Implementation(position, implementation, view),
                        Subject::Specification,
                    ) => {
                        let (spec, answer) = if matches!(subjects[*a], Subject::Specification) {
                            (ra, rb)
                        } else {
                            (rb, ra)
                        };
                        specification_against(
                            specification,
                            &common,
                            (spec, answer),
                            implementation,
                            view,
                            sides[position].as_ref(),
                            entry_of(position, view),
                        )?
                    }
                    (
                        Subject::Implementation(one, first_implementation, view),
                        Subject::Implementation(other, second_implementation, _),
                    ) => {
                        let (Some(one), Some(other)) = (&sides[one], &sides[other]) else {
                            continue;
                        };
                        let declarations = [
                            common.declaration(first_implementation, view),
                            common.declaration(second_implementation, view),
                        ];
                        let cut = [common.cut(one), common.cut(other)];
                        // A `relation = "peers"` projection compares two implementations' answers
                        // directly and never reads the definition's baseline record, so cells left
                        // out of the definition's record (`not_compared`) do not restrict it.
                        let peer_not_compared: &[String] = if projection.is_peers() {
                            &[]
                        } else {
                            not_compared
                        };
                        answers_compared(
                            judge(
                                vocabulary,
                                view,
                                [&declarations[0], &declarations[1]],
                                [&cut[0], &cut[1]],
                                peer_not_compared,
                            )?,
                            [&one.0.readings, &other.0.readings],
                        )
                    }
                    (Subject::Specification, Subject::Specification) => continue,
                };
                compared.push((first, second, judged));
            }
        }
        let partition = partition(answering.len(), &compared).map_err(|contradiction| {
            let (a, b) = contradiction.pair;
            format!(
                "check `{}`, program `{}`: the front end's comparison is no equality: `{}` and \
                 `{}` differ, while the comparisons that agree put them in one class ({})",
                check.name,
                program.id,
                name(&subjects[answering[a].0]),
                name(&subjects[answering[b].0]),
                contradiction
                    .class
                    .iter()
                    .map(|index| format!("`{}`", name(&subjects[answering[*index].0])))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })?;
        let class_names = partition
            .classes
            .iter()
            .map(|class| {
                class
                    .iter()
                    .map(|index| name(&subjects[answering[*index].0]))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        row["classes"] = json!(
            partition
                .classes
                .iter()
                .zip(&class_names)
                .map(|(class, names)| json!({
                    "subjects": names,
                    "value": answering[class[0]].1.value,
                }))
                .collect::<Vec<_>>()
        );
        row["beside"] = json!(
            subjects
                .iter()
                .zip(&standings)
                .filter_map(|(subject, standing)| match standing {
                    Standing::Beside(reason, detail) => Some(json!({
                        "subject": name(subject),
                        "reason": reason,
                        "detail": detail,
                    })),
                    Standing::Value(_) => None,
                })
                .collect::<Vec<_>>()
        );
        row["unstated"] = json!(unstated);
        // Each implementation subject whose answer picked a value where the definition names
        // none, with its picks ([`super::read_picks`]): reported beside the classes, deciding no
        // class, verdict or status, and never in the lock's row ([`check_rows`]).
        let registry = subjects
            .iter()
            .filter_map(|subject| match subject {
                Subject::Implementation(position, implementation, _) => sides[*position]
                    .as_ref()
                    .filter(|(stated, _)| !stated.picks.is_empty())
                    .map(|(stated, _)| {
                        (
                            implementation.name.clone(),
                            Value::Array(stated.picks.iter().map(super::Pick::value).collect()),
                        )
                    }),
                Subject::Specification => None,
            })
            .collect::<serde_json::Map<_, _>>();
        if !registry.is_empty() {
            row[super::REGISTRY] = Value::Object(registry);
        }
        // Each implementation subject whose answer states hypotheses, with their names
        // ([`super::read_assumes`]): evidence beside the classes, deciding nothing, and never in
        // the lock's row ([`check_rows`]).
        let assumes = subjects
            .iter()
            .filter_map(|subject| match subject {
                Subject::Implementation(position, implementation, _) => sides[*position]
                    .as_ref()
                    .filter(|(stated, _)| !stated.assumes.is_empty())
                    .map(|(stated, _)| (implementation.name.clone(), json!(stated.assumes))),
                Subject::Specification => None,
            })
            .collect::<serde_json::Map<_, _>>();
        if !assumes.is_empty() {
            row[super::ASSUMES] = Value::Object(assumes);
        }
        // Each implementation subject whose `could-not-apply` answer states a class, with its
        // word ([`super::read_class`]): evidence beside the subject's standing, deciding nothing,
        // and never in the lock's row ([`check_rows`]).
        let class = subjects
            .iter()
            .filter_map(|subject| match subject {
                Subject::Implementation(position, implementation, _) => sides[*position]
                    .as_ref()
                    .and_then(|(stated, _)| stated.class.as_ref())
                    .map(|class| (implementation.name.clone(), json!(class))),
                Subject::Specification => None,
            })
            .collect::<serde_json::Map<_, _>>();
        if !class.is_empty() {
            row[super::CLASS] = Value::Object(class);
        }
        let (verdict, reason, detail) = if answering.len() < 2 {
            (
                "inconclusive",
                Some(TOO_FEW_ANSWERS),
                json!("fewer than two subjects gave a value of the projection"),
            )
        } else if let Some(nothing) = &partition.nothing {
            (
                "inconclusive",
                Some(COMPARED_NOTHING),
                json!(format!(
                    "the parts every answering subject states compare nothing: {nothing}"
                )),
            )
        } else if let Some((a, b, why)) = &partition.undecided {
            (
                "inconclusive",
                Some(UNDECIDED),
                json!(format!(
                    "`{}` and `{}`: {why}",
                    name(&subjects[answering[*a].0]),
                    name(&subjects[answering[*b].0])
                )),
            )
        } else if partition.classes.len() == 1 {
            ("holds", None, Value::Null)
        } else {
            // The first difference between the first two classes, which the row's text names.
            let (first, second) = (&partition.classes[0], &partition.classes[1]);
            let difference = compared.iter().find_map(|(a, b, judged)| match judged {
                Compared::Differ(difference)
                    if (first.contains(a) && second.contains(b))
                        || (first.contains(b) && second.contains(a)) =>
                {
                    Some(json!({
                        "subjects": [
                            name(&subjects[answering[*a].0]),
                            name(&subjects[answering[*b].0])
                        ],
                        "difference": difference,
                    }))
                }
                _ => None,
            });
            ("does-not-hold", None, difference.unwrap_or(Value::Null))
        };
        // The specification answered alone against legs that agree with each other: two or more,
        // since one leg's difference from the specification is that leg's view's finding.
        let specification_apart = verdict == "does-not-hold"
            && class_names.len() == 2
            && class_names
                .iter()
                .any(|class| class.as_slice() == [SPECIFICATION])
            && class_names.iter().any(|class| class.len() >= 2);
        row["verdict"] = json!(verdict);
        row["reason"] = json!(reason);
        row["detail"] = detail;
        row["specification_apart"] = json!(specification_apart);
        let outcome = waiver.map(|waiver| {
            waiver_outcome(
                verdict,
                &class_names,
                specification_apart,
                &waiver.apart,
                &check.subjects,
            )
        });
        let mut status = check_status(verdict, reason, outcome, check.required);
        // On a `relation = "peers"` projection there is no required spec-vs-impl view row to
        // carry a missing/failed peer's exit status, so a required peer check itself surfaces
        // non-incomplete missing peer answers (`could-not-apply` => 1, crash/malformed/missing-
        // auxiliary => 2, timeout/exhausted/horizon => 3).
        if projection.is_peers() && check.required {
            for (subject, standing) in subjects.iter().zip(&standings) {
                let (Subject::Implementation(position, _, _), Standing::Beside(beside_reason, _)) =
                    (subject, standing)
                else {
                    continue;
                };
                let peer_status = match *beside_reason {
                    INCOMPLETE => EXIT_YES,
                    COULD_NOT_APPLY => EXIT_NO,
                    NO_ANSWER => {
                        if let Some(kind) = rows[*position]["failure"]["kind"].as_str() {
                            if kind == "timeout" || kind == super::EXHAUSTED {
                                EXIT_UNANSWERED
                            } else {
                                EXIT_UNASKED
                            }
                        } else if matches!(
                            sides[*position].as_ref().map(|(stated, _)| &stated.end),
                            Some(StatedEnd::Horizon)
                        ) {
                            EXIT_UNANSWERED
                        } else if let Some(why) = unasked.get(*position).and_then(Option::as_ref) {
                            why.status()
                        } else {
                            EXIT_UNASKED
                        }
                    }
                    _ => EXIT_UNANSWERED,
                };
                status = crate::cli::exit_join(status, peer_status);
            }
        }
        row["status"] = json!(status);
        if let (Some(waiver), Some(outcome)) = (waiver, outcome) {
            if outcome == WaiverOutcome::Waived {
                row["verdict"] = json!(WaiverOutcome::Waived.as_str());
            }
            row["waiver"] = waiver_value(waiver, outcome);
        }
        checked.push(row);
    }
    Ok(checked)
}

/// A row's `waiver`: `{cites, reason, ticket, outcome}`.
fn waiver_value(waiver: &crate::manifest::CheckWaiver, outcome: WaiverOutcome) -> Value {
    json!({
        "cites": waiver.cites,
        "reason": waiver.reason,
        "ticket": waiver.ticket,
        "outcome": outcome.as_str(),
    })
}

/// The specification against the implementation `implementation` on one program, by the
/// implementation's view of the projection (`view`, whose row entry is `entry`): its verdict
/// where the common part leaves nothing out of the two answers, else the view's comparison made
/// again on the answer cut to the common part (`readings`: the specification's, the answer's).
fn specification_against(
    specification: &Specification<'_>,
    common: &CommonPart,
    (spec, answer): (&Reading, &Reading),
    implementation: &ImplementationSection,
    view: &ViewSection,
    side: Option<&(Stated, Option<Value>)>,
    entry: Option<&Value>,
) -> Result<Compared, String> {
    let name = &implementation.name;
    let again = |side: &(Stated, Option<Value>)| -> Result<Compared, String> {
        let (stated, canonical) = common.cut(side);
        let entry = (specification.judge)(
            &common.declaration(implementation, view),
            &stated,
            canonical.as_ref(),
        )?;
        Ok(entry_compared(name, Some(&entry)))
    };
    if spec.rejects() && answer.rejects() {
        // The refused ends are left out of every comparison: two rejections agree.
        if !common.end {
            return Ok(Compared::Agree);
        }
        if !common.reason
            && spec.reason.is_some()
            && answer.reason.is_some()
            && let Some(side) = side
        {
            return again(side);
        }
    } else if spec.accepted()
        && answer.accepted()
        && let Some(side) = side
        && common.cells.iter().any(|cell| {
            !implementation.omits.contains(cell)
                && side
                    .0
                    .cells
                    .as_ref()
                    .is_some_and(|cells| cells.get(cell).is_some())
        })
    {
        return again(side);
    }
    Ok(entry_compared(name, entry))
}

/// Whether an answer accepts (`stopped`, `final`) or rejects the program; `None` for one that
/// states neither (`horizon`, `could-not-apply`).
const fn accepts(stated: &Stated) -> Option<&'static str> {
    match &stated.end {
        StatedEnd::Ended(_) => Some("accepts"),
        StatedEnd::Rejected { .. } => Some("rejects"),
        StatedEnd::Horizon | StatedEnd::CouldNotApply(_) => None,
    }
}

/// Two implementations' answers as a check compares them, from their judgement ([`judge`]): a
/// difference carries both answers' readings (`readings`, the first's and the second's) where
/// their lists differ, under the names the `kink-answers/1` difference gives its sides (`first`,
/// `second`; [`super::with_readings`]). The readings are not judged: the judgement is the same
/// whatever either answer lists, so they never move a class or a verdict.
fn answers_compared(judgement: Judgement, readings: [&BTreeSet<String>; 2]) -> Compared {
    match judgement {
        Judgement::Agree => Compared::Agree,
        Judgement::Disagree(mut difference) => {
            super::with_readings(&mut difference, ["first", "second"], readings);
            Compared::Differ(difference)
        }
        Judgement::NoAnswer(detail) => Compared::Undecided(detail),
        Judgement::NotCompared(NotCompared::ComparedNothing(detail)) => Compared::Nothing(detail),
        Judgement::NotCompared(reason) => Compared::Undecided(reason.detail()),
    }
}

/// The comparison of two implementations' answers.
enum Judgement {
    Agree,
    Disagree(Value),
    /// A side states nothing to compare: why.
    NoAnswer(String),
    /// The comparison did not conclude: the reason.
    NotCompared(NotCompared),
}

/// The comparison of two answers under `view` (module documentation, "Comparisons"): the
/// comparisons a view makes of an answer and the definition's side, a second answer in the
/// definition's place. Each asks whether two readings are one value, which does not depend on
/// which is called the first; the difference's sides are `first` and `second`, in that order
/// ([`ANSWERS_DIFFERENCE_FORMAT`]).
fn judge(
    vocabulary: &dyn Vocabulary,
    view: &ViewSection,
    implementations: [&ImplementationSection; 2],
    sides: [&(Stated, Option<Value>); 2],
    not_compared: &[String],
) -> Result<Judgement, String> {
    let difference = |at: &str, first: Value, second: Value| {
        Judgement::Disagree(json!({
            "format": ANSWERS_DIFFERENCE_FORMAT,
            "at": at,
            "first": first,
            "second": second,
        }))
    };
    let mut words = [""; 2];
    for (position, (stated, _)) in sides.iter().enumerate() {
        let Some(word) = accepts(stated) else {
            return Ok(Judgement::NoAnswer(format!(
                "`{}` answered `{}`, which neither accepts nor rejects the program",
                implementations[position].name,
                stated.word()
            )));
        };
        words[position] = word;
    }
    if words[0] != words[1] {
        return Ok(difference("accepts", json!(words[0]), json!(words[1])));
    }
    if words[0] == "rejects" {
        let written = sides.map(|(stated, _)| match &stated.end {
            StatedEnd::Rejected {
                refused: Some(refused),
                ..
            } => Some(refused),
            _ => None,
        });
        return Ok(match (written, sides[0].1.as_ref(), sides[1].1.as_ref()) {
            ([Some(first), Some(second)], Some(one), Some(other)) => {
                match vocabulary.judge_answer_refusals(&AnswerRefusals {
                    implementations,
                    written: [first, second],
                    canonical: [one, other],
                })? {
                    RefusalJudged::Agree => Judgement::Agree,
                    RefusalJudged::Different(difference) => Judgement::Disagree(difference),
                    RefusalJudged::SeveralEnds(detail) | RefusalJudged::Undecided(detail) => {
                        Judgement::NotCompared(NotCompared::Undecided(detail))
                    }
                }
            }
            // No refused end is compared: the common part leaves it out of every rejection.
            _ => Judgement::Agree,
        });
    }
    if view.accepts {
        return Ok(Judgement::Agree);
    }
    let ends = sides.map(|(stated, _)| stated.word());
    if ends[0] != ends[1] {
        return Ok(difference("end", json!(ends[0]), json!(ends[1])));
    }
    let (Some(first), Some(second)) = (sides[0].0.cells.as_ref(), sides[1].0.cells.as_ref()) else {
        return Ok(Judgement::NoAnswer(
            "an answer an end projection compares states no `cells`".to_owned(),
        ));
    };
    Ok(
        match vocabulary.compare_answers(&AnswersQuestion {
            implementations,
            view,
            cells: [first, second],
            not_compared,
        })? {
            Judged::Equal {
                compared_cells: 0, ..
            } => Judgement::NotCompared(NotCompared::ComparedNothing(
                "the projection compares no cell both answers state: a comparison of nothing is \
                 no agreement"
                    .to_owned(),
            )),
            Judged::Equal { .. } => Judgement::Agree,
            Judged::Different { difference, .. } => Judgement::Disagree(difference),
            Judged::NotCompared(reason) => Judgement::NotCompared(reason),
        },
    )
}

/// Each view waiver of `selected` read against its verdict in `rows` (module documentation,
/// "Waived views"): the entry of the view gets `waiver`, `{cites, reason, ticket, outcome}`, and the
/// value is the document's `waivers`, one per waiver, `{check: "view", implementation, program,
/// view, cites, reason, ticket, outcome, verdict}` (`verdict` null where the row has no entry of the
/// view).
pub(super) fn with_waivers(
    selected: &[&ImplementationSection],
    rows: &mut [Value],
    selected_programs: Option<&BTreeSet<&str>>,
) -> Vec<Value> {
    let mut waivers = Vec::new();
    for implementation in selected {
        for difference in &implementation.differences {
            if let Some(programs) = selected_programs
                && !programs.contains(difference.program.as_str())
            {
                continue;
            }
            let row = rows.iter_mut().find(|row| {
                row["implementation"] == implementation.name.as_str()
                    && row["program"] == difference.program.as_str()
            });
            let entry = row.and_then(|row| {
                row["views"]
                    .as_array_mut()
                    .into_iter()
                    .flatten()
                    .find(|entry| entry["view"] == difference.view.as_str())
            });
            let verdict = entry
                .as_ref()
                .map_or(Value::Null, |entry| entry["verdict"].clone());
            let outcome = match verdict.as_str() {
                Some("different") => WaiverOutcome::Waived,
                Some("equal") => WaiverOutcome::Lapsed,
                _ => WaiverOutcome::NotWaived,
            }
            .as_str();
            if let Some(entry) = entry {
                entry["waiver"] = json!({
                    "cites": difference.cites,
                    "reason": difference.reason,
                    "ticket": difference.ticket,
                    "outcome": outcome,
                });
            }
            waivers.push(json!({
                "check": "view",
                "implementation": implementation.name,
                "program": difference.program,
                "view": difference.view,
                "cites": difference.cites,
                "reason": difference.reason,
                "ticket": difference.ticket,
                "outcome": outcome,
                "verdict": verdict,
            }));
        }
    }
    waivers
}

/// The document's `waivers` of the evaluated `checks`, read off their rows (`checked`): one per
/// waiver, `{check, program, apart, cites, reason, ticket, outcome, verdict, classes}`, `verdict`
/// and `classes` (each class's subjects) null where the check has no row on the program (outside
/// the projection's domain), which is no evidence either way (`not-waived`).
pub(super) fn check_waivers(
    checks: &[&CheckSection],
    checked: &[Value],
    selected_programs: Option<&BTreeSet<&str>>,
) -> Vec<Value> {
    let mut waivers = Vec::new();
    for check in checks {
        for waiver in &check.waivers {
            if let Some(programs) = selected_programs
                && !programs.contains(waiver.program.as_str())
            {
                continue;
            }
            let row = checked.iter().find(|row| {
                row["check"] == check.name.as_str() && row["program"] == waiver.program.as_str()
            });
            let outcome = row
                .and_then(|row| row["waiver"]["outcome"].as_str())
                .unwrap_or(WaiverOutcome::NotWaived.as_str());
            waivers.push(json!({
                "check": check.name,
                "program": waiver.program,
                "apart": waiver.apart,
                "cites": waiver.cites,
                "reason": waiver.reason,
                "ticket": waiver.ticket,
                "outcome": outcome,
                "verdict": row.map_or(Value::Null, |row| row["verdict"].clone()),
                "classes": row.map_or(Value::Null, |row| json!(class_subjects(row))),
            }));
        }
    }
    waivers
}

/// The status a view entry's `waiver` gives it, beside its verdict's: `Some(0)` for a waived
/// `different` (in place of the verdict's), `Some(1)` for a lapsed waiver (joined with the
/// verdict's, whether or not the view is required), `None` otherwise (the verdict's own).
pub(super) fn waiver_status(entry: &Value) -> Option<u8> {
    let outcome = &entry["waiver"]["outcome"];
    if outcome == WaiverOutcome::Waived.as_str() {
        Some(EXIT_YES)
    } else if outcome == WaiverOutcome::Lapsed.as_str() {
        Some(EXIT_NO)
    } else {
        None
    }
}

/// The counts of a summary: each check verdict over `checks`, with `specification_apart` the
/// rows so flagged, and each outcome over `waivers`; `None` for a member a document does not
/// have.
pub(super) fn counts(checks: Option<&[Value]>, waivers: Option<&[Value]>) -> [Option<Value>; 2] {
    let count = |rows: &[Value], key: &str, values: &[&str]| {
        let mut counts = serde_json::Map::new();
        for value in values {
            counts.insert(
                (*value).into(),
                json!(rows.iter().filter(|row| row[key] == *value).count()),
            );
        }
        counts
    };
    [
        checks.map(|checks| {
            let mut counts = count(checks, "verdict", &CHECK_VERDICTS);
            counts.insert(
                "specification_apart".into(),
                json!(
                    checks
                        .iter()
                        .filter(|row| row["specification_apart"] == true)
                        .count()
                ),
            );
            Value::Object(counts)
        }),
        waivers.map(|waivers| Value::Object(count(waivers, "outcome", &WAIVER_OUTCOMES))),
    ]
}

/// Each class's subjects of a check row, in order.
fn class_subjects(row: &Value) -> Vec<Value> {
    row["classes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|class| class["subjects"].clone())
        .collect()
}

/// The id of a check row: its (check, program) as one JSON array.
fn check_id(row: &Value) -> String {
    let field = |key: &str| row[key].as_str().unwrap_or_default();
    json!([field("check"), field("program")]).to_string()
}

/// The check rows of a compare document's lock section, in the document's order: `{check,
/// program, verdict, classes, incomplete, reason}`, `verdict` the determination before any waiver
/// applies (a waiver enters no lock), `classes` each class's subjects, `incomplete` the subjects
/// that stand `incomplete` (null where none does) and `reason` an inconclusive row's. A failure
/// and a `could-not-apply` are never recorded, and neither is a difference between classes or a
/// row's `detail`. The rows are `check_verdicts` where a lock set them ([`kept_checks`]), else the
/// live ones.
#[must_use]
pub fn check_rows(document: &Value) -> Vec<Value> {
    if let Some(rows) = document["check_verdicts"].as_array() {
        return rows.clone();
    }
    document[CHECKS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            let incomplete = row["beside"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|beside| beside["reason"] == INCOMPLETE)
                .map(|beside| beside["subject"].clone())
                .collect::<Vec<_>>();
            json!({
                "check": row["check"],
                "program": row["program"],
                "required": row["required"] == true,
                "verdict": if row["verdict"] == WaiverOutcome::Waived.as_str() {
                    json!("does-not-hold")
                } else {
                    row["verdict"].clone()
                },
                "classes": class_subjects(row),
                "incomplete": if incomplete.is_empty() { Value::Null } else { json!(incomplete) },
                "reason": if row["verdict"] == "inconclusive" { row["reason"].clone() } else { Value::Null },
            })
        })
        .collect()
}

/// The recorded check rows of `recorded` (a lock's `[compare]` section), each as JSON.
fn recorded_checks(recorded: Option<&toml::Table>) -> Vec<Value> {
    recorded
        .and_then(|table| table.get(CHECK_ROW))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|row| serde_json::to_value(row).ok())
        .map(|mut row| {
            for key in ["incomplete", "reason"] {
                if row.get(key).is_none() {
                    row[key] = Value::Null;
                }
            }
            row
        })
        .collect()
}

/// Whether `recorded` (a lock's `[compare]` section) holds `[[compare.pair]]` rows, which a
/// build before checks wrote: the section's rows moved, and a run without `--locked` rewrites it.
#[must_use]
pub fn holds_pairs(recorded: Option<&toml::Table>) -> bool {
    recorded.is_some_and(|table| table.contains_key(PAIR_ROW))
}

/// The check rows the lock section holds after a run: each live row ([`check_rows`]), but the
/// recorded row of a (check, program) one of whose subjects rests on a run that gave no answer
/// on this host (an implementation in `undecided`, [`super::keep`]; a specification whose
/// baseline the clock stopped) where the recorded classes, restricted to the subjects that
/// answered now, are the live classes: nothing decided on this host contradicts it. A live
/// determination that contradicts the record (two subjects the record puts in one class now in
/// two, or the reverse) is decided whatever the host, and replaces it. A row with no recorded row
/// has its live row.
pub(super) fn kept_checks(
    recorded: Option<&toml::Table>,
    document: &Value,
    undecided: &BTreeSet<(String, String)>,
) -> Vec<Value> {
    let recorded = recorded_checks(recorded);
    let declared = |check: &Value| {
        document[CHECK_DECLARATIONS]
            .as_array()
            .into_iter()
            .flatten()
            .find(|declaration| declaration["name"] == *check)
            .and_then(|declaration| declaration["subjects"].as_array())
            .cloned()
            .unwrap_or_default()
    };
    let live_rows = document[CHECKS].as_array().cloned().unwrap_or_default();
    check_rows(document)
        .into_iter()
        .zip(live_rows)
        .map(|(live, row)| {
            let program = live["program"].as_str().unwrap_or_default().to_owned();
            let rests = declared(&live["check"]).iter().any(|subject| {
                subject.as_str().is_some_and(|subject| {
                    undecided.contains(&(subject.to_owned(), program.clone()))
                })
            }) || row["beside"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|beside| beside["subject"] == SPECIFICATION && beside["reason"] == NO_ANSWER);
            let Some(kept) = recorded
                .iter()
                .find(|row| check_id(row) == check_id(&live))
                .filter(|_| rests)
            else {
                return live;
            };
            let answered = live["classes"]
                .as_array()
                .into_iter()
                .flatten()
                .flat_map(|class| class.as_array().cloned().unwrap_or_default())
                .collect::<Vec<_>>();
            let restricted = kept["classes"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|class| {
                    class
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter(|subject| answered.contains(subject))
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .filter(|class| !class.is_empty())
                .map(Value::Array)
                .collect::<Vec<_>>();
            if restricted == live["classes"].as_array().cloned().unwrap_or_default() {
                let mut kept = kept.clone();
                kept["required"] = live["required"].clone();
                kept
            } else {
                live
            }
        })
        .collect()
}

/// Each check row a run gives (`document`, after [`super::keep`]) that differs from the one
/// `recorded` holds, or that it does not hold: `{check, program, recorded, now}`, each side
/// `{required, verdict, classes, incomplete, reason}` (`recorded` null for a row the section does
/// not hold), in the document's order. The lock's `check_changes`, which `--locked --only`
/// (comparing the rows it selected, not the whole section) decides by: a check is evaluated only
/// where all its implementation subjects are selected, so every live row is one it selected.
#[must_use]
pub fn check_changes(recorded: Option<&toml::Table>, document: &Value) -> Vec<Value> {
    let recorded = recorded_checks(recorded);
    let compared = |row: &Value| {
        json!({
            "required": row["required"],
            "verdict": row["verdict"],
            "classes": row["classes"],
            "incomplete": row["incomplete"],
            "reason": row["reason"],
        })
    };
    check_rows(document)
        .iter()
        .filter_map(|live| {
            let before = recorded
                .iter()
                .find(|row| check_id(row) == check_id(live))
                .map(compared);
            let now = compared(live);
            (before.as_ref() != Some(&now)).then(|| {
                json!({
                    "check": live["check"],
                    "program": live["program"],
                    "recorded": before,
                    "now": now,
                })
            })
        })
        .collect()
}

/// A determination as a line says it: `VERDICT {a, b} | {c}`, with an inconclusive row's reason
/// and the subjects that stand incomplete.
fn determination_text(side: &Value) -> String {
    let Some(verdict) = side["verdict"].as_str() else {
        return "nothing".to_owned();
    };
    let names = |subjects: &Value| {
        subjects
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let classes = side["classes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|class| format!("{{{}}}", names(class)))
        .collect::<Vec<_>>()
        .join(" | ");
    let mut text = verdict.to_owned();
    if let Some(reason) = side["reason"].as_str() {
        text.push_str(&format!(" ({reason})"));
    }
    if !classes.is_empty() {
        text.push(' ');
        text.push_str(&classes);
    }
    if side["incomplete"].is_array() {
        text.push_str(&format!("; incomplete: {}", names(&side["incomplete"])));
    }
    text
}

/// The stderr lines of a stale lock's `check_changes`: `PATH: CHECK PROGRAM: check recorded
/// VERDICT {a, b} | {c}, now VERDICT {a, b, c}`; and, for a section a build before checks wrote,
/// the line that says its `[[compare.pair]]` rows are replaced.
#[must_use]
pub fn check_change_lines(path: &str, lock: &Value) -> Vec<String> {
    let mut lines = Vec::new();
    if lock["holds_pairs"] == true {
        lines.push(format!(
            "{path}: [[compare.pair]] is replaced by [[compare.check]]; a run without --locked \
             rewrites the section"
        ));
    }
    lines.extend(
        lock["check_changes"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|change| {
                let show_required = change["recorded"].is_object()
                    && change["recorded"]["required"] != change["now"]["required"];
                let suffix = |side: &Value| {
                    if !show_required || !side.is_object() {
                        ""
                    } else {
                        match side["required"].as_bool() {
                            Some(true) => " (required)",
                            Some(false) => " (report-only)",
                            None => " (required unset)",
                        }
                    }
                };
                format!(
                    "{path}: {} {}: check recorded {}{}, now {}{}",
                    change["check"].as_str().unwrap_or("?"),
                    change["program"].as_str().unwrap_or("?"),
                    determination_text(&change["recorded"]),
                    suffix(&change["recorded"]),
                    determination_text(&change["now"]),
                    suffix(&change["now"]),
                )
            }),
    );
    lines
}

/// The `--output text` lines of a document's checks, one per row: `CHECK PROGRAM
/// (required|reported): VERDICT {a, b} | {c}; beside: d (incomplete)`, with an inconclusive row's
/// detail, a split's first difference, and the waiver's outcome.
pub(super) fn check_lines(document: &Value) -> Vec<String> {
    document[CHECKS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            let classes = row["classes"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|class| {
                    format!(
                        "{{{}}}",
                        class["subjects"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(Value::as_str)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                })
                .collect::<Vec<_>>()
                .join(" | ");
            let verdict = row["verdict"].as_str().unwrap_or("?");
            let mut line = format!(
                "{} {} ({}): {verdict}",
                row["check"].as_str().unwrap_or("?"),
                row["program"].as_str().unwrap_or("?"),
                if row["required"] == true {
                    "required"
                } else {
                    "reported"
                }
            );
            if let Some(reason) = row["reason"].as_str() {
                line.push_str(&format!(" ({reason})"));
            }
            if !classes.is_empty() {
                line.push(' ');
                line.push_str(&classes);
            }
            let beside = row["beside"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|beside| {
                    format!(
                        "{} ({})",
                        beside["subject"].as_str().unwrap_or("?"),
                        beside["reason"].as_str().unwrap_or("?")
                    )
                })
                .collect::<Vec<_>>();
            if !beside.is_empty() {
                line.push_str(&format!("; beside: {}", beside.join(", ")));
            }
            match row["waiver"]["outcome"].as_str() {
                Some("waived") => line.push_str(&format!(
                    " (waived: {})",
                    row["waiver"]["cites"].as_str().unwrap_or("?")
                )),
                Some("lapsed") => line.push_str(" (waiver lapsed)"),
                _ => {}
            }
            match &row["detail"] {
                Value::String(detail) => {
                    line.push_str(&format!(": {}", super::quoted_line(detail)));
                }
                Value::Object(first) => line.push_str(&format!(
                    ": first difference between {}: {}",
                    first["subjects"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_str)
                        .collect::<Vec<_>>()
                        .join(" and "),
                    first["difference"]
                )),
                _ => {}
            }
            line
        })
        .collect()
}

/// The `--output text` lines of the view waivers no view entry carries: one per waiver whose
/// row has no verdict of its view (`not-waived` with a null `verdict`).
pub(super) fn waiver_lines(document: &Value) -> Vec<String> {
    document["waivers"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|waiver| waiver["check"] == "view" && waiver["verdict"].is_null())
        .map(|waiver| {
            format!(
                "{} {} {}: waiver not-waived (no verdict): {}",
                waiver["implementation"].as_str().unwrap_or("?"),
                waiver["program"].as_str().unwrap_or("?"),
                waiver["view"].as_str().unwrap_or("?"),
                super::quoted_line(waiver["reason"].as_str().unwrap_or_default())
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        Compared, Contradiction, Judgement, Partition, answers_compared, check_status, judge,
        partition, waiver_outcome,
    };
    use crate::admit::InputFiles;
    use crate::cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES};
    use crate::compare::{
        EndWord, Judged, Question, Stated, StatedEnd, TraceAnswer, TraceQuestion, Vocabulary,
    };
    use crate::manifest::{Given, ImplementationSection, Program, ViewSection, WaiverOutcome};
    use k_rust::kore::ast::Pattern;
    use serde_json::{Value, json};
    use std::collections::BTreeSet;

    /// The specification stands beside the classes where the definition's run gives no end:
    /// `no-end` for a class with none, whatever its cause (here `unknown`, the class of a run
    /// stopped at an open point, which no default-mode run is since k-rust's DECIDE4; kink-flow
    /// `tests/all/claims.rs`, `a_check_where_the_clock_stops_a_run_or_a_decided_reading_ends_one`)
    /// and for a run cut by its bounds (`comparable-prefix`), and `no-answer` where the clock
    /// stopped the run on this host, whatever the class.
    #[test]
    fn a_definition_with_no_end_or_no_answer_stands_beside_the_classes() {
        use super::{Acceptance, Definition, Specification, Standing, specification_standing};
        let judge = |_: &ImplementationSection, _: &Stated, _: Option<&Value>| Ok(Value::Null);
        let unknown = Definition::None {
            class: "unknown".to_owned(),
            cause: Some(
                "a path did not end; 1 leaf stopped at a step depending on bytes-negative-start, \
                 taking no reading of it"
                    .to_owned(),
            ),
        };
        let standing = |definition: &Definition, baseline_stopped: bool| {
            let specification = Specification {
                definition,
                acceptance: &Acceptance::Accepted,
                baseline_stopped,
                summaries: &[],
                judge: &judge,
            };
            match specification_standing(&specification, &[], false) {
                Standing::Beside(reason, detail) => json!([reason, detail]),
                Standing::Value(reading) => json!(["value", reading.value]),
            }
        };
        assert_eq!(
            standing(&unknown, false),
            json!([
                "no-end",
                "the definition's run of the program is `unknown`: it has no end"
            ])
        );
        assert_eq!(standing(&Definition::Prefix, false)[0], "no-end");
        assert_eq!(standing(&unknown, true)[0], "no-answer");
    }

    /// The specification refuses at an end where the definition gives several refusals
    /// (`several-ends`): it stands beside the classes (`several-ends`), never with the first
    /// refusal's value; where every one of them is at an `incomplete` end, it is `incomplete`.
    #[test]
    fn several_refusals_at_one_end_stand_beside_the_classes() {
        let refusal = |end: &str, reason: &str| json!({"declared_by": end, "reason": null, "reason_text": reason});
        let several = |ends: Vec<Value>| {
            [json!({"halt": "own", "declared": "several-ends", "declared_ends": ends})]
        };
        let standing = |summaries: &[Value], incomplete: &[&str]| match super::specification_refusal(
            summaries, incomplete,
        ) {
            super::Standing::Beside(reason, _) => json!(["beside", reason]),
            super::Standing::Value(reading) => json!(["value", reading.value]),
        };
        let other_reasons = several(vec![refusal("a", "1"), refusal("b", "2")]);
        assert_eq!(
            standing(&other_reasons, &[]),
            json!(["beside", "several-ends"])
        );
        // One reason, two ends: the end names the refusal.
        let one_reason = several(vec![refusal("a", "1"), refusal("b", "1")]);
        assert_eq!(
            standing(&one_reason, &[]),
            json!(["beside", "several-ends"])
        );
        assert_eq!(
            standing(&one_reason, &["a"]),
            json!(["beside", "several-ends"])
        );
        assert_eq!(
            standing(&one_reason, &["a", "b"]),
            json!(["beside", "incomplete"])
        );
        // One refusal is its value.
        let one = [
            json!({"halt": "own", "declared": "refused", "declared_by": "a",
                          "reason": null, "reason_text": "1"}),
        ];
        assert_eq!(
            standing(&one, &[]),
            json!(["value", {"rejects": {"end": "a", "reason": "1"}}])
        );
    }

    /// A front end with only what every front end has: it overrides none of the comparisons of
    /// two answers, so each is the trait's default.
    struct Defaults;

    impl Vocabulary for Defaults {
        fn check(&self, _: &ImplementationSection) -> Result<(), String> {
            Ok(())
        }
        fn start(&self, _: &Pattern) -> Result<Value, String> {
            unreachable!()
        }
        fn inputs(&self, _: &Program, _: &mut dyn InputFiles) -> Result<Value, String> {
            unreachable!()
        }
        fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
            unreachable!()
        }
        fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
            unreachable!()
        }
        fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
            unreachable!()
        }
        fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
            unreachable!()
        }
    }

    fn view(accepts: bool) -> ViewSection {
        ViewSection {
            name: "v".to_owned(),
            required: true,
            channels: None,
            accepts,
            front_end: serde_json::Map::new(),
            projection: Some("v".to_owned()),
        }
    }

    fn implementation(name: &str) -> ImplementationSection {
        ImplementationSection {
            name: name.to_owned(),
            command: vec!["x".to_owned()],
            given: Given::Inputs,
            auxiliary: Vec::new(),
            answer_space: crate::manifest::AnswerSpace::Cells,
            omits: Vec::new(),
            identity: None,
            answers: None,
            calls: None,
            time_ms: None,
            memory_mb: None,
            serve: None,
            views: vec![view(true)],
            differences: Vec::new(),
        }
    }

    fn ended(cells: Value) -> (Stated, Option<Value>) {
        (
            Stated {
                end: StatedEnd::Ended(EndWord::Final),
                cells: Some(cells),
                observations: None,
                metrics: None,
                readings: Default::default(),
                picks: Default::default(),
                assumes: Default::default(),
                class: None,
            },
            None,
        )
    }

    fn rejected(refused: Value) -> (Stated, Option<Value>) {
        (
            Stated {
                end: StatedEnd::Rejected {
                    message: None,
                    refused: Some(refused.clone()),
                },
                cells: None,
                observations: None,
                metrics: None,
                readings: Default::default(),
                picks: Default::default(),
                assumes: Default::default(),
                class: None,
            },
            Some(refused),
        )
    }

    /// The verdict, and the first difference's `at`, of `one` against `other` under `view`.
    fn judged(
        view: &ViewSection,
        one: &(Stated, Option<Value>),
        other: &(Stated, Option<Value>),
    ) -> Value {
        let (a, b) = (implementation("a"), implementation("b"));
        match judge(&Defaults, view, [&a, &b], [one, other], &[]).unwrap() {
            Judgement::Agree => json!(["holds"]),
            Judgement::Disagree(difference) => {
                assert_eq!(difference["format"], "kink-answers/1", "{difference}");
                json!(["does-not-hold", difference["at"]])
            }
            Judgement::NoAnswer(_) => json!(["not-compared", "no-answer", 0]),
            Judgement::NotCompared(reason) => {
                json!(["not-compared", reason.reason(), reason.status()])
            }
        }
    }

    /// A check's comparison of two answers does not move with their readings, and a difference
    /// carries both lists where they differ, sorted, by the names `kink-answers/1` gives its
    /// sides (`first`, `second`).
    #[test]
    fn two_answers_ignore_readings_and_a_difference_carries_both_lists() {
        let read = |mut side: (Stated, Option<Value>), ids: &[&str]| {
            side.0.readings = ids.iter().map(|id| (*id).to_owned()).collect();
            side
        };
        let (a, b) = (implementation("a"), implementation("b"));
        let accepting = view(true);
        let compared = |one: &(Stated, Option<Value>), other: &(Stated, Option<Value>)| {
            answers_compared(
                judge(&Defaults, &accepting, [&a, &b], [one, other], &[]).unwrap(),
                [&one.0.readings, &other.0.readings],
            )
        };
        let accepts = ended(json!({}));
        let rejects = rejected(json!({"end": "failed"}));
        // Agreement stays agreement whatever either side lists.
        assert_eq!(
            compared(&read(accepts.clone(), &["kk:t1-a#x"]), &accepts),
            Compared::Agree
        );
        // Equal lists tell the answers no further apart: the difference is the judgement's.
        assert_eq!(
            compared(
                &read(accepts.clone(), &["kk:t1-a#x"]),
                &read(rejects.clone(), &["kk:t1-a#x"])
            ),
            Compared::Differ(json!({"format": "kink-answers/1", "at": "accepts",
                                    "first": "accepts", "second": "rejects"}))
        );
        let both = compared(
            &read(accepts, &["kk:t1-a#x"]),
            &read(rejects, &["kk:t2-b#y", "kk:t1-a#x"]),
        );
        let Compared::Differ(difference) = &both else {
            panic!("{both:?}")
        };
        assert_eq!(difference["at"], "accepts");
        assert_eq!(
            difference["readings"],
            json!({"first": ["kk:t1-a#x"], "second": ["kk:t1-a#x", "kk:t2-b#y"]})
        );
    }

    /// A front end that compares no two answers' cells (the default, as krs's is) refuses a
    /// check with two implementation subjects under an end projection before anything runs
    /// (stage `check`, reason `unsupported-front-end`, naming the check and the projection), and
    /// admits one under an acceptance projection, and one of the specification and one
    /// implementation; kink-flow's own front end (no vocabulary) admits each.
    #[test]
    fn the_default_front_end_refuses_a_check_of_two_answers_under_an_end_projection() {
        let flow = |projection: &str, subjects: &str| {
            let implementation = |name: &str| {
                format!(
                    "[[implementation]]\nname = \"{name}\"\ncommand = [\"x\"]\ngiven = \
                     \"inputs\"\nviews = [{{ projection = \"{projection}\" }}]\n"
                )
            };
            crate::manifest::FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[projection]]\nname \
                     = \"out\"\ncompare = [\"pc\"]\n\n[[projection]]\nname = \"accepts\"\nkind = \
                     \"accepts\"\n\n{}{}[[check]]\nname = \"c\"\nprojection = \
                     \"{projection}\"\nsubjects = {subjects}\n",
                    implementation("a"),
                    implementation("b"),
                ),
                std::path::Path::new("."),
            )
            .unwrap()
        };
        let end = flow("out", "[\"a\", \"b\"]");
        let refusal = crate::compare::checks_compare(&end, end.checks.iter(), Some(&Defaults))
            .expect_err("the check's end projection is refused");
        assert_eq!(refusal.reason, "unsupported-front-end");
        assert!(
            refusal.detail.starts_with(
                "check `c`: compares the answers of `a` and `b` under the end projection `out`, \
                 and this front end compares an answer's cells with the definition's ends only"
            ),
            "{}",
            refusal.detail
        );
        assert!(crate::compare::checks_compare(&end, end.checks.iter(), None).is_ok());
        for (projection, subjects) in [
            ("accepts", "[\"a\", \"b\"]"),
            ("out", "[\"specification\", \"a\"]"),
        ] {
            let flow = flow(projection, subjects);
            assert!(
                crate::compare::checks_compare(&flow, flow.checks.iter(), Some(&Defaults)).is_ok()
            );
        }
    }

    /// A front end that compares no two answers' cells (the default, as krs's is) still compares
    /// two answers' acceptance and refused ends: two refusals of one end whose reasons are other
    /// documents are not decided, status 3 as a definition row's `undecided` is, never a pass;
    /// refusals of other ends differ, and equal documents agree. A refusal whose reason the common
    /// part leaves out compares its end alone.
    #[test]
    fn the_default_front_end_compares_acceptance_and_refused_ends() {
        let accepts = ended(json!({"x": 1}));
        let refused = |end: &str, reason: Value| rejected(json!({"end": end, "reason": reason}));
        let (acceptance, end) = (view(true), view(false));
        assert_eq!(judged(&acceptance, &accepts, &accepts), json!(["holds"]));
        assert_eq!(
            judged(&acceptance, &accepts, &refused("e", Value::Null)),
            json!(["does-not-hold", "accepts"])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("f", json!(1))
            ),
            json!(["does-not-hold", "refused"])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("e", json!(1))
            ),
            json!(["holds"])
        );
        assert_eq!(
            judged(&end, &refused("e", json!(1)), &refused("e", json!(2))),
            json!(["not-compared", "undecided", 3])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("e", Value::Null)
            ),
            json!(["holds"])
        );
    }

    /// The classes are the transitive closure of the agreements; a difference separates two
    /// classes, deciding a pair left undecided between them; a pair the closure does not decide
    /// is reported; and differences that contradict the agreements are a contradiction.
    #[test]
    fn a_partition_is_the_closure_of_the_agreements() {
        let differ = || Compared::Differ(json!({}));
        let undecided = || Compared::Undecided("why".to_owned());
        // a=b, b=c: one class, though a and c were not decided.
        assert_eq!(
            partition(
                3,
                &[
                    (0, 1, Compared::Agree),
                    (1, 2, Compared::Agree),
                    (0, 2, undecided())
                ]
            ),
            Ok(Partition {
                classes: vec![vec![0, 1, 2]],
                undecided: None,
                nothing: None
            })
        );
        // a=c, a≠b, b and c undecided: a≠b and a=c give c≠b.
        assert_eq!(
            partition(
                3,
                &[
                    (0, 1, differ()),
                    (0, 2, Compared::Agree),
                    (1, 2, undecided())
                ]
            ),
            Ok(Partition {
                classes: vec![vec![0, 2], vec![1]],
                undecided: None,
                nothing: None
            })
        );
        // a≠b, a and c, b and c undecided: c is in no decided class.
        assert_eq!(
            partition(
                3,
                &[(0, 1, differ()), (0, 2, undecided()), (1, 2, undecided())]
            ),
            Ok(Partition {
                classes: vec![vec![0], vec![1], vec![2]],
                undecided: Some((0, 2, "why".to_owned())),
                nothing: None
            })
        );
        // a=b, b=c, a≠c: the front end's comparison is no equality.
        assert_eq!(
            partition(
                3,
                &[
                    (0, 1, Compared::Agree),
                    (1, 2, Compared::Agree),
                    (0, 2, differ())
                ]
            ),
            Err(Contradiction {
                pair: (0, 2),
                class: vec![0, 1, 2]
            })
        );
        // A comparison of nothing is reported whatever the closure decides.
        assert_eq!(
            partition(2, &[(0, 1, Compared::Nothing("none".to_owned()))]).map(|p| p.nothing),
            Ok(Some("none".to_owned()))
        );
    }

    /// The status of each outcome: a lapsed waiver is 1 required or not, a waived split 0, a
    /// split nothing accounts for 1 where required; inconclusive by reason where required
    /// (`undecided` and `domain-undecided` 3, `compared-nothing` 2, `too-few-answers` 0); a
    /// check reported only is 0 but for a lapsed waiver.
    #[test]
    fn a_check_row_s_status_is_gated_by_required() {
        let lapsed = Some(WaiverOutcome::Lapsed);
        let waived = Some(WaiverOutcome::Waived);
        let not = Some(WaiverOutcome::NotWaived);
        for (verdict, reason, outcome, required, status) in [
            ("holds", None, None, true, EXIT_YES),
            ("holds", None, lapsed, true, EXIT_NO),
            ("holds", None, lapsed, false, EXIT_NO),
            ("holds", None, not, true, EXIT_YES),
            ("does-not-hold", None, None, true, EXIT_NO),
            ("does-not-hold", None, not, true, EXIT_NO),
            ("does-not-hold", None, None, false, EXIT_YES),
            ("does-not-hold", None, waived, true, EXIT_YES),
            (
                "inconclusive",
                Some("too-few-answers"),
                None,
                true,
                EXIT_YES,
            ),
            (
                "inconclusive",
                Some("undecided"),
                None,
                true,
                EXIT_UNANSWERED,
            ),
            (
                "inconclusive",
                Some("domain-undecided"),
                not,
                true,
                EXIT_UNANSWERED,
            ),
            (
                "inconclusive",
                Some("compared-nothing"),
                None,
                true,
                EXIT_UNASKED,
            ),
            ("inconclusive", Some("undecided"), None, false, EXIT_YES),
        ] {
            assert_eq!(
                check_status(verdict, reason, outcome, required),
                status,
                "{verdict} {reason:?} {outcome:?} {required}"
            );
        }
    }

    /// A front end whose refusal comparison says two reasons differ, every other comparison
    /// left to the defaults.
    struct Refusals;

    impl Vocabulary for Refusals {
        fn check(&self, _: &ImplementationSection) -> Result<(), String> {
            Ok(())
        }
        fn start(&self, _: &Pattern) -> Result<Value, String> {
            unreachable!()
        }
        fn inputs(&self, _: &Program, _: &mut dyn InputFiles) -> Result<Value, String> {
            unreachable!()
        }
        fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
            unreachable!()
        }
        fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
            unreachable!()
        }
        fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
            unreachable!()
        }
        fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
            unreachable!()
        }
        fn judge_answer_refusals(
            &self,
            question: &crate::compare::AnswerRefusals<'_>,
        ) -> Result<crate::compare::RefusalJudged, String> {
            let [first, second] = question.canonical;
            Ok(if first == second {
                crate::compare::RefusalJudged::Agree
            } else {
                crate::compare::RefusalJudged::Different(json!({"at": "refused"}))
            })
        }
    }

    /// The rows of the check `c` (`subjects = "all"`, the acceptance projection) on one program
    /// the definition refuses at the end `e` with the reason 1, against `a` and `b`, each of
    /// whose acceptance views found it `equal`, and who refuse with `reasons` (`None`: no
    /// reason), compared by `vocabulary`; `judged` collects what the view's comparison is asked
    /// again for.
    fn checked(
        vocabulary: &dyn Vocabulary,
        reasons: [Option<Value>; 2],
        judged: &std::cell::RefCell<Vec<Value>>,
    ) -> Result<Vec<Value>, String> {
        checked_with_picks(vocabulary, reasons, judged, Default::default())
    }

    /// [`checked`], `a`'s and `b`'s answers stating `picks`.
    fn checked_with_picks(
        vocabulary: &dyn Vocabulary,
        reasons: [Option<Value>; 2],
        judged: &std::cell::RefCell<Vec<Value>>,
        picks: [BTreeSet<crate::compare::Pick>; 2],
    ) -> Result<Vec<Value>, String> {
        checked_with(vocabulary, reasons, judged, picks, Default::default())
    }

    /// [`checked`], `a`'s and `b`'s answers stating `picks` and `assumes`.
    fn checked_with(
        vocabulary: &dyn Vocabulary,
        reasons: [Option<Value>; 2],
        judged: &std::cell::RefCell<Vec<Value>>,
        picks: [BTreeSet<crate::compare::Pick>; 2],
        assumes: [BTreeSet<String>; 2],
    ) -> Result<Vec<Value>, String> {
        checked_by(vocabulary, reasons, judged, &|index, stated| {
            stated.picks = picks[index].clone();
            stated.assumes = assumes[index].clone();
        })
    }

    /// [`checked`], `edit` changing the answer of `a` (0) or `b` (1) once it is built.
    fn checked_by(
        vocabulary: &dyn Vocabulary,
        reasons: [Option<Value>; 2],
        judged: &std::cell::RefCell<Vec<Value>>,
        edit: &dyn Fn(usize, &mut Stated),
    ) -> Result<Vec<Value>, String> {
        let implementation = |name: &str| {
            format!(
                "[[implementation]]\nname = \"{name}\"\ncommand = [\"x\"]\ngiven = \
                 \"inputs\"\nviews = [{{ projection = \"accepts\" }}]\n"
            )
        };
        let manifest = crate::manifest::FlowManifest::decode(
            &format!(
                "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[program]]\nid = \
                 \"p\"\ntext = \"x\"\n\n[[projection]]\nname = \"accepts\"\nkind = \
                 \"accepts\"\n\n{}{}[[check]]\nname = \"c\"\nprojection = \"accepts\"\nsubjects \
                 = \"all\"\n",
                implementation("a"),
                implementation("b"),
            ),
            std::path::Path::new("."),
        )
        .unwrap();
        let selected = manifest.implementations.iter().collect::<Vec<_>>();
        let checks = manifest.checks.iter().collect::<Vec<_>>();
        let rows = ["a", "b"]
            .map(|name| {
                json!({"implementation": name, "program": "p", "failure": null,
                       "views": [{"view": "accepts", "verdict": "equal"}]})
            })
            .to_vec();
        let sides = reasons
            .into_iter()
            .enumerate()
            .map(|(index, reason)| {
                let mut refused = json!({"end": "e"});
                if let Some(reason) = reason {
                    refused["reason"] = reason;
                }
                let mut canonical = refused.clone();
                if canonical.get("reason").is_none() {
                    canonical["reason"] = Value::Null;
                }
                let (mut stated, _) = rejected(refused);
                edit(index, &mut stated);
                Some((stated, Some(canonical)))
            })
            .collect::<Vec<_>>();
        let definition = crate::compare::Definition::Ends {
            ends: std::collections::BTreeSet::new(),
            observable_ends: std::collections::BTreeSet::new(),
            words: std::collections::BTreeSet::new(),
            refused: true,
        };
        let summaries =
            [json!({"halt": "own", "declared": "refused", "declared_by": "e", "reason": 1})];
        let judge = |_: &ImplementationSection, stated: &Stated, _: Option<&Value>| {
            judged.borrow_mut().push(stated.value());
            Ok(json!({"view": "accepts", "verdict": "equal"}))
        };
        let specification = super::Specification {
            definition: &definition,
            acceptance: &crate::compare::Acceptance::Rejected,
            baseline_stopped: false,
            summaries: &summaries,
            judge: &judge,
        };
        super::program_checks(
            &manifest,
            vocabulary,
            &checks,
            &selected,
            &manifest.programs[0],
            &rows,
            &sides,
            &vec![None; selected.len()],
            &specification,
            &[],
            true,
        )
    }

    /// Where the front end's comparisons contradict transitivity (the specification agrees with
    /// `a` and with `b`, by their views, and `a` and `b` differ), no determination stands on them:
    /// the command is refused, naming the check, the program and the class.
    #[test]
    fn comparisons_that_contradict_transitivity_refuse_the_command() {
        let judged = std::cell::RefCell::new(Vec::new());
        let error = checked(&Refusals, [Some(json!(1)), Some(json!(2))], &judged).unwrap_err();
        assert_eq!(
            error,
            "check `c`, program `p`: the front end's comparison is no equality: `a` and `b` \
             differ, while the comparisons that agree put them in one class (`specification`, \
             `a`, `b`)"
        );
    }

    /// A reason one rejecting subject does not state is compared by no comparison of the row:
    /// `a` and `b` are compared on their refused end alone, the specification against `a` by
    /// `a`'s view asked again for `a`'s refusal without its reason, and the row says what it left
    /// out (`unstated`).
    #[test]
    fn a_reason_one_subject_does_not_state_is_compared_by_none() {
        let judged = std::cell::RefCell::new(Vec::new());
        let rows = checked(&Refusals, [Some(json!(2)), None], &judged).unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0];
        assert_eq!(row["verdict"], "holds", "{row:#}");
        assert_eq!(row["unstated"], json!(["reason"]), "{row:#}");
        assert_eq!(
            row["classes"][0]["subjects"],
            json!(["specification", "a", "b"]),
            "{row:#}"
        );
        assert_eq!(
            judged.borrow().as_slice(),
            [json!({"end": "rejected", "reason": null, "message": null,
                    "refused": {"end": "e"}})],
            "{row:#}"
        );
    }

    /// A check row names, per implementation subject whose answer states picks, those picks
    /// (`registry: {<subject>: [{row, pick}]}`), deciding nothing: the row is the one the same
    /// answers without picks give, but for the member. A row none of whose subjects picks has
    /// no `registry`.
    #[test]
    fn a_check_row_names_each_subject_s_picks() {
        let pick = |row: &str, pick: &str| crate::compare::Pick {
            row: row.to_owned(),
            pick: pick.to_owned(),
        };
        let judged = std::cell::RefCell::new(Vec::new());
        let plain = checked(&Refusals, [Some(json!(1)), Some(json!(1))], &judged).unwrap();
        assert!(plain[0].get("registry").is_none(), "{:#}", plain[0]);
        let picked = checked_with_picks(
            &Refusals,
            [Some(json!(1)), Some(json!(1))],
            &judged,
            [
                BTreeSet::new(),
                [
                    pick("find-negative-index", "from-start"),
                    pick("rangemap-choice-which-key", "least-first"),
                ]
                .into_iter()
                .collect(),
            ],
        )
        .unwrap();
        let mut expected = plain[0].clone();
        expected["registry"] = json!({"b": [
            {"row": "find-negative-index", "pick": "from-start"},
            {"row": "rangemap-choice-which-key", "pick": "least-first"},
        ]});
        assert_eq!(picked[0], expected);
        assert_eq!(
            super::check_rows(&json!({"checks": picked})),
            super::check_rows(&json!({"checks": plain}))
        );
    }

    /// A check row names, per implementation subject whose answer states hypotheses, their names
    /// (`assumes: {<subject>: [name, ...]}`), deciding nothing: the row is the one the same
    /// answers without them give, but for the member, and the lock's row is the same. A row none
    /// of whose subjects states one has no `assumes`.
    #[test]
    fn a_check_row_names_each_subject_s_assumptions() {
        let judged = std::cell::RefCell::new(Vec::new());
        let plain = checked(&Refusals, [Some(json!(1)), Some(json!(1))], &judged).unwrap();
        assert!(plain[0].get("assumes").is_none(), "{:#}", plain[0]);
        let assumed = checked_with(
            &Refusals,
            [Some(json!(1)), Some(json!(1))],
            &judged,
            Default::default(),
            [
                ["free-constructors".to_owned()].into_iter().collect(),
                BTreeSet::new(),
            ],
        )
        .unwrap();
        let mut expected = plain[0].clone();
        expected["assumes"] = json!({"a": ["free-constructors"]});
        assert_eq!(assumed[0], expected);
        assert_eq!(
            super::check_rows(&json!({"checks": assumed})),
            super::check_rows(&json!({"checks": plain}))
        );
    }

    /// A check row names, per implementation subject whose `could-not-apply` answer states a
    /// class, its word (`class: {<subject>: word}`), deciding nothing: the row is the one the
    /// same answers without it give, but for the member, and the lock's row is the same. A row
    /// none of whose subjects states one has no `class`.
    #[test]
    fn a_check_row_names_each_subject_s_class() {
        let judged = std::cell::RefCell::new(Vec::new());
        let declining = |class: Option<&str>| {
            let class = class.map(str::to_owned);
            move |index: usize, stated: &mut Stated| {
                if index == 1 {
                    stated.end = StatedEnd::CouldNotApply("the adapter's words".to_owned());
                    stated.class = class.clone();
                }
            }
        };
        let reasons = || [Some(json!(1)), Some(json!(1))];
        let plain = checked_by(&Refusals, reasons(), &judged, &declining(None)).unwrap();
        assert!(plain[0].get("class").is_none(), "{:#}", plain[0]);
        let classed = checked_by(
            &Refusals,
            reasons(),
            &judged,
            &declining(Some("backend-refused")),
        )
        .unwrap();
        let mut expected = plain[0].clone();
        expected["class"] = json!({"b": "backend-refused"});
        assert_eq!(classed[0], expected);
        assert_eq!(
            super::check_rows(&json!({"checks": classed})),
            super::check_rows(&json!({"checks": plain}))
        );
    }

    /// A front end that compares two answers' cells as whole documents: equal only where the
    /// cells it is given are one object, so a cell one side states and the other does not is a
    /// difference unless the common part cut it from both.
    struct WholeCells;

    impl Vocabulary for WholeCells {
        fn check(&self, _: &ImplementationSection) -> Result<(), String> {
            Ok(())
        }
        fn start(&self, _: &Pattern) -> Result<Value, String> {
            unreachable!()
        }
        fn inputs(&self, _: &Program, _: &mut dyn InputFiles) -> Result<Value, String> {
            unreachable!()
        }
        fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
            unreachable!()
        }
        fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
            unreachable!()
        }
        fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
            unreachable!()
        }
        fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
            unreachable!()
        }
        fn compares_answer_cells(&self) -> bool {
            true
        }
        fn compare_answers(
            &self,
            question: &crate::compare::AnswersQuestion<'_>,
        ) -> Result<Judged, String> {
            let [first, second] = question.cells;
            let compared_cells = first.as_object().map_or(0, serde_json::Map::len);
            Ok(if first == second {
                Judged::Equal {
                    omitted: Vec::new(),
                    compared_cells,
                }
            } else {
                Judged::Different {
                    difference: json!({"at": "cells"}),
                    omitted: Vec::new(),
                    distance: crate::compare::Distance {
                        differing_cells: 1,
                        compared_cells,
                    },
                }
            })
        }
    }

    /// Under a projection without `compare`, whose comparison reads the cells an answer states,
    /// a cell some accepting subject does not state is compared by none: `a`, `b` and `c` agree
    /// on `out`, and `b` states no `seen` while `a` and `c` state two others, so the row holds
    /// with `seen` unstated, by a front end that would tell any two of them apart on whole cells.
    #[test]
    fn a_cell_one_answer_does_not_state_is_compared_by_none() {
        let implementation = |name: &str| {
            format!(
                "[[implementation]]\nname = \"{name}\"\ncommand = [\"x\"]\ngiven = \
                 \"inputs\"\nviews = [{{ projection = \"cells\" }}]\n"
            )
        };
        let manifest = crate::manifest::FlowManifest::decode(
            &format!(
                "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[program]]\nid = \
                 \"p\"\ntext = \"x\"\n\n[[projection]]\nname = \"cells\"\n\n{}{}{}[[check]]\nname \
                 = \"c\"\nprojection = \"cells\"\nsubjects = [\"a\", \"b\", \"c\"]\n",
                implementation("a"),
                implementation("b"),
                implementation("c"),
            ),
            std::path::Path::new("."),
        )
        .unwrap();
        let selected = manifest.implementations.iter().collect::<Vec<_>>();
        let checks = manifest.checks.iter().collect::<Vec<_>>();
        let rows = ["a", "b", "c"]
            .map(|name| {
                json!({"implementation": name, "program": "p", "failure": null, "views": []})
            })
            .to_vec();
        let sides = [
            json!({"out": "3", "seen": ".Set"}),
            json!({"out": "3"}),
            json!({"out": "3", "seen": "SetItem(9)"}),
        ]
        .map(|cells| Some(ended(cells)))
        .to_vec();
        let definition = crate::compare::Definition::Ends {
            ends: std::collections::BTreeSet::new(),
            observable_ends: std::collections::BTreeSet::new(),
            words: std::collections::BTreeSet::new(),
            refused: false,
        };
        let judge = |_: &ImplementationSection,
                     _: &Stated,
                     _: Option<&Value>|
         -> Result<Value, String> { unreachable!("no specification subject") };
        let specification = super::Specification {
            definition: &definition,
            acceptance: &crate::compare::Acceptance::Accepted,
            baseline_stopped: false,
            summaries: &[],
            judge: &judge,
        };
        let rows = super::program_checks(
            &manifest,
            &WholeCells,
            &checks,
            &selected,
            &manifest.programs[0],
            &rows,
            &sides,
            &vec![None; selected.len()],
            &specification,
            &[],
            true,
        )
        .unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0];
        assert_eq!(row["verdict"], "holds", "{row:#}");
        assert_eq!(row["unstated"], json!(["seen"]), "{row:#}");
        assert_eq!(
            row["classes"][0]["subjects"],
            json!(["a", "b", "c"]),
            "{row:#}"
        );
    }

    /// Under a projection without `compare`, a cell every subject omits leaves the common part
    /// empty: `a`, `b` and `c` each declare `omits = ["seen"]` and state no cell, so no
    /// comparison of the row reads anything, and the row is `inconclusive` (`compared-nothing`,
    /// status 2 under a required check), never `holds` over nothing.
    #[test]
    fn a_cell_every_subject_omits_is_compared_nothing() {
        let implementation = |name: &str| {
            format!(
                "[[implementation]]\nname = \"{name}\"\ncommand = [\"x\"]\ngiven = \
                 \"inputs\"\nomits = [\"seen\"]\nviews = [{{ projection = \"cells\" }}]\n"
            )
        };
        let manifest = crate::manifest::FlowManifest::decode(
            &format!(
                "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[program]]\nid = \
                 \"p\"\ntext = \"x\"\n\n[[projection]]\nname = \"cells\"\n\n{}{}{}[[check]]\nname \
                 = \"c\"\nprojection = \"cells\"\nsubjects = [\"a\", \"b\", \"c\"]\n",
                implementation("a"),
                implementation("b"),
                implementation("c"),
            ),
            std::path::Path::new("."),
        )
        .unwrap();
        let selected = manifest.implementations.iter().collect::<Vec<_>>();
        let checks = manifest.checks.iter().collect::<Vec<_>>();
        let rows = ["a", "b", "c"]
            .map(|name| {
                json!({"implementation": name, "program": "p", "failure": null, "views": []})
            })
            .to_vec();
        let sides = [json!({}), json!({}), json!({})]
            .map(|cells| Some(ended(cells)))
            .to_vec();
        let definition = crate::compare::Definition::Ends {
            ends: std::collections::BTreeSet::new(),
            observable_ends: std::collections::BTreeSet::new(),
            words: std::collections::BTreeSet::new(),
            refused: false,
        };
        let judge = |_: &ImplementationSection,
                     _: &Stated,
                     _: Option<&Value>|
         -> Result<Value, String> { unreachable!("no specification subject") };
        let specification = super::Specification {
            definition: &definition,
            acceptance: &crate::compare::Acceptance::Accepted,
            baseline_stopped: false,
            summaries: &[],
            judge: &judge,
        };
        let rows = super::program_checks(
            &manifest,
            &WholeCells,
            &checks,
            &selected,
            &manifest.programs[0],
            &rows,
            &sides,
            &vec![None; selected.len()],
            &specification,
            &[],
            true,
        )
        .unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0];
        assert_eq!(row["verdict"], "inconclusive", "{row:#}");
        assert_eq!(row["reason"], "compared-nothing", "{row:#}");
        assert_eq!(row["status"], 2, "{row:#}");
        assert_eq!(row["unstated"], json!(["seen"]), "{row:#}");
    }

    /// A waiver is matched against the subjects that answered: waived where the two classes are
    /// its partition restricted to them, lapsed where the check holds with both sides answering,
    /// not-waived for another partition, three classes, a `specification_apart` row, an
    /// inconclusive row, or a holding row one side of which did not answer.
    #[test]
    fn a_waiver_states_one_partition_among_the_subjects_that_answered() {
        let subjects = ["specification", "a", "b", "c"].map(str::to_owned).to_vec();
        let apart = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<Vec<_>>()
        };
        let outcome = |verdict: &str, classes: &[&[&str]], flagged: bool, names: &[&str]| {
            let classes = classes
                .iter()
                .map(|class| class.to_vec())
                .collect::<Vec<_>>();
            waiver_outcome(verdict, &classes, flagged, &apart(names), &subjects)
        };
        let spec_a: &[&str] = &["specification", "a"];
        assert_eq!(
            outcome("does-not-hold", &[spec_a, &["b", "c"]], false, &["b", "c"]),
            WaiverOutcome::Waived
        );
        // `c` gave no value: the partition restricted to those that answered.
        assert_eq!(
            outcome("does-not-hold", &[spec_a, &["b"]], false, &["b", "c"]),
            WaiverOutcome::Waived
        );
        assert_eq!(
            outcome("does-not-hold", &[spec_a, &["b", "c"]], false, &["b"]),
            WaiverOutcome::NotWaived
        );
        assert_eq!(
            outcome(
                "does-not-hold",
                &[spec_a, &["b"], &["c"]],
                false,
                &["b", "c"]
            ),
            WaiverOutcome::NotWaived
        );
        assert_eq!(
            outcome(
                "does-not-hold",
                &[&["specification"], &["a", "b"]],
                true,
                &["a", "b"]
            ),
            WaiverOutcome::NotWaived
        );
        assert_eq!(
            outcome("holds", &[&["specification", "a", "b"]], false, &["b"]),
            WaiverOutcome::Lapsed
        );
        assert_eq!(
            outcome("holds", &[spec_a], false, &["b"]),
            WaiverOutcome::NotWaived
        );
        assert_eq!(
            outcome("inconclusive", &[spec_a, &["b"]], false, &["b"]),
            WaiverOutcome::NotWaived
        );
    }
}
