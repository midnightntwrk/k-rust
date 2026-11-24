//! The order of the rewrite axioms at a sort, where marks that state several numbers leave it
//! open (kk:t410-two-priority-attributes, kk:t424-rewrite-owise-beside-another-priority).
//!
//! A rule has one number ([`RuleNumbers`]). Where an axiom's marks state several, each reading of
//! the entry gives it one of them, and a guard of the step reads only which rewrite axioms of its
//! sort have a smaller number. So the readings differ exactly where the order of two rewrite
//! axioms of one sort differs between them: for an axiom of the form whose candidates range from
//! N1 to N2, where another rewrite axiom of its sort has one number q with N1 <= q <= N2 (q = N1
//! or q = N2 moves a tie to a strict order; t410's and t424's [ruling.kore], "Where it bears").
//! A run steps terms of its start's sort only, so the point is answered at a step from that sort
//! ([`crate::rewrite::IndeterminateReason::OpenPoint`]), and nowhere else: at any other sort
//! every candidate gives the one order, and the axiom runs with the least of them (its
//! [`crate::rule::RuleAttributes::priority`]).
//!
//! Two cases are refused at load as unsupported, naming a ticket:
//! - two axioms of a form whose candidates order each other with no single number in either's
//!   interval: no entry rules how their readings combine (ticket
//!   rewrite-several-numbers-overlap);
//! - a rewrite rule this backend ranks after every explicit number for owise (its least
//!   candidate is owise's 200) beside a rewrite rule of its sort with a number from 200 to 254
//!   that can match a term it matches: K's text gives owise 200, so the two orders differ, and on
//!   that term the order is observable (ticket krust-priority-numbers). Two rules that match no
//!   common term need no order ([`unranked_owise`]).
//!
//! The rewrite axioms of a sort with sort parameters stand for their instances, which the first
//! check does not form; they are left out of it. The second reads the internal rules, those of
//! such axioms included, and so refuses at least where it would on the instances.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast as kore;

use crate::definition::{BackendDefinition, DefinitionError, SortInfo, internalize_sort};
use crate::open_point::OpenPoint;
use crate::rule::{
    ClassifiedAxiom, IndexedRewriteRule, OWISE_NUMBER, RuleNumbers, SeveralNumbers,
    left_sides_apart,
};
use crate::term::{Name, Sort};

/// The sorts at which the order of the rewrite axioms is an open point, each with the point and
/// how a diagnostic names the axiom whose marks leave it open; or the unsupported case the text
/// holds.
pub(crate) fn open_rule_orders(
    axioms: &[ClassifiedAxiom],
    sorts: &BTreeMap<Name, SortInfo>,
) -> Result<BTreeMap<Sort, (OpenPoint, String)>, DefinitionError> {
    // Each sort with its written form, for a message, and its rewrite axioms.
    let mut by_sort = BTreeMap::<Sort, (String, Vec<(&RuleNumbers, String)>)>::new();
    for axiom in axioms {
        let ClassifiedAxiom::Rewrite {
            sort_parameters,
            lhs,
            attributes,
            ..
        } = axiom
        else {
            continue;
        };
        if !attributes.executable || !sort_parameters.is_empty() {
            continue;
        }
        let kore::Pattern::And { sort, .. } = lhs else {
            continue;
        };
        let Ok(internal) = internalize_sort(sort, sorts, &BTreeSet::new()) else {
            continue;
        };
        by_sort
            .entry(internal)
            .or_insert_with(|| (sort.to_string(), Vec::new()))
            .1
            .push((
                &attributes.numbers,
                attributes.diagnostic_name(str::to_owned),
            ));
    }
    let mut open = BTreeMap::new();
    for (sort, (written, rules)) in by_sort {
        if rules
            .iter()
            .all(|(numbers, _)| numbers.several().is_none() && !numbers.owise)
        {
            continue;
        }
        let rules = rules
            .iter()
            .map(|(numbers, name)| (*numbers, name.as_str()))
            .collect::<Vec<_>>();
        match verdict(&rules) {
            Verdict::Agreed => {}
            Verdict::Open(point, rule) => {
                open.insert(sort, (point, rule));
            }
            Verdict::Unsupported { ticket, detail } => {
                return Err(DefinitionError::UnsupportedRuleOrder {
                    sort: written,
                    ticket,
                    detail,
                });
            }
        }
    }
    Ok(open)
}

#[derive(Debug, Eq, PartialEq)]
enum Verdict {
    /// Every reading gives the rules of the sort one order.
    Agreed,
    /// The order differs between the readings of the point, at the axiom named.
    Open(OpenPoint, String),
    Unsupported {
        ticket: &'static str,
        detail: String,
    },
}

/// The verdict at one sort, from its rewrite axioms' numbers and unique ids. The open points come
/// first, t410's before t424's (whose form presupposes the priority attributes state one number);
/// an open point's answer does not depend on how the backend ranks the rules, so it holds
/// whatever the unsupported cases after it (and [`unranked_owise`]) would say.
fn verdict(rules: &[(&RuleNumbers, &str)]) -> Verdict {
    let candidates = rules
        .iter()
        .map(|(numbers, _)| numbers.candidates())
        .collect::<Vec<_>>();
    let interval = |index: usize| {
        let numbers = &candidates[index];
        (
            *numbers.first().expect("an axiom has a number"),
            *numbers.last().expect("an axiom has a number"),
        )
    };
    let others = |index: usize| (0..rules.len()).filter(move |&other| other != index);
    let fixed_within = |index: usize| {
        let (least, most) = interval(index);
        others(index).any(|other| {
            candidates[other].len() == 1 && {
                let number = interval(other).0;
                least <= number && number <= most
            }
        })
    };
    for (form, point) in [
        (SeveralNumbers::TwoNumbers, OpenPoint::T410),
        (SeveralNumbers::OwiseBeside, OpenPoint::T424),
    ] {
        if let Some(index) = (0..rules.len())
            .find(|&index| rules[index].0.several() == Some(form) && fixed_within(index))
        {
            return Verdict::Open(point, rules[index].1.to_owned());
        }
    }
    // Two intervals meet where neither lies wholly below the other. A single number in an
    // interval was an open point above, so a meeting here is of two axioms of a form.
    for index in 0..rules.len() {
        if rules[index].0.several().is_none() {
            continue;
        }
        let (least, most) = interval(index);
        if let Some(other) = others(index).find(|&other| {
            let (other_least, other_most) = interval(other);
            !(other_most < least || most < other_least)
        }) {
            return Verdict::Unsupported {
                ticket: "rewrite-several-numbers-overlap",
                detail: format!(
                    "the rewrite axioms {} and {} each state several numbers, and their \
                     candidates order each other, which no catalogue entry rules",
                    rules[index].1, rules[other].1
                ),
            };
        }
    }
    Verdict::Agreed
}

/// The owise guard, once the rewrite rules are internalized and keyed: at a sort whose order is
/// not open, a rule this backend ranks [`k_rust_kore::names::OWISE_RULE_PRIORITY`] (an owise
/// rule whose least candidate is owise's 200) beside a rule with a stated number from 200 to 254
/// is unsupported unless no term is matched by both left-hand sides. K's text ranks the first
/// 200, at or before the second, where this backend ranks it after; on a term both match the
/// step tries them in the two orders. Where no term is matched by both, at most one applies to
/// any instance of a state, so the order is not observable. Two rules this backend ranks alike
/// are no pair: both have owise's 200 as least candidate, which K's text ties, unless one is of a
/// form whose interval holds the other's 200, an open point the first check found.
pub(crate) fn unranked_owise(definition: &BackendDefinition) -> Result<(), DefinitionError> {
    let owise_rank = k_rust_kore::names::OWISE_RULE_PRIORITY;
    let mut by_sort = BTreeMap::<Sort, Vec<&IndexedRewriteRule>>::new();
    for rule in definition
        .rewrite_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
    {
        by_sort.entry(rule.lhs.sort()).or_default().push(rule);
    }
    for (sort, rules) in by_sort {
        if definition.open_rule_order(|| sort).is_some() {
            continue;
        }
        let ranked_late = |number: &u64| (OWISE_NUMBER..u64::from(owise_rank)).contains(number);
        for owise in rules
            .iter()
            .filter(|rule| rule.attributes.priority == owise_rank)
        {
            let Some(other) = rules.iter().find(|other| {
                other.attributes.priority != owise_rank
                    && other.attributes.numbers.stated.iter().any(ranked_late)
                    && !left_sides_apart(definition, owise, other)
            }) else {
                continue;
            };
            let name = |rule: &IndexedRewriteRule| rule.attributes.diagnostic_name(str::to_owned);
            return Err(DefinitionError::UnsupportedRuleOrder {
                sort: crate::externalize::sort(&sort).to_string(),
                ticket: "krust-priority-numbers",
                detail: format!(
                    "the owise rewrite axiom {} stands beside the rewrite axiom {} of a number \
                     from {OWISE_NUMBER} to {}, and a term may match both: K's text gives owise \
                     {OWISE_NUMBER}, and this backend ranks owise after every explicit number",
                    name(owise),
                    name(other),
                    owise_rank - 1
                ),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(stated: &[u64], owise: bool) -> RuleNumbers {
        RuleNumbers {
            stated: stated.iter().copied().collect(),
            owise,
        }
    }

    fn at(rules: &[(RuleNumbers, &str)]) -> Verdict {
        verdict(
            &rules
                .iter()
                .map(|(numbers, rule)| (numbers, *rule))
                .collect::<Vec<_>>(),
        )
    }

    fn open(point: OpenPoint, rule: &str) -> Verdict {
        Verdict::Open(point, rule.to_owned())
    }

    /// t410's text: [40, 60] beside an unstated 50 is open; beside 30 or 70 alone, or alone at
    /// its sort, every candidate gives one order. A number at either end opens it too.
    #[test]
    fn two_numbers_are_open_where_another_number_lies_between_them() {
        let r = numbers(&[40, 60], false);
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[], false), "s")]),
            open(OpenPoint::T410, "r")
        );
        assert_eq!(at(&[(r.clone(), "r")]), Verdict::Agreed);
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[30], false), "s")]),
            Verdict::Agreed
        );
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[70], false), "s")]),
            Verdict::Agreed
        );
        for end in [40, 60] {
            assert_eq!(
                at(&[(r.clone(), "r"), (numbers(&[end], false), "s")]),
                open(OpenPoint::T410, "r")
            );
        }
        // One number stated twice ("40" and "040") is of no form: t422's control runs.
        assert_eq!(numbers(&[40], false).several(), None);
        assert_eq!(
            at(&[(numbers(&[40], false), "r"), (numbers(&[], false), "s")]),
            Verdict::Agreed
        );
    }

    /// t424's text: owise beside 40, with a 50 at the sort, is open; a pure owise rule counts as
    /// 200; owise with "200" is one number; owise beside two numbers is t410's form, which wins.
    #[test]
    fn owise_beside_a_number_is_open_where_another_number_lies_between_them() {
        let r = numbers(&[40], true);
        assert_eq!(r.several(), Some(SeveralNumbers::OwiseBeside));
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[50], false), "s")]),
            open(OpenPoint::T424, "r")
        );
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[], true), "s")]),
            open(OpenPoint::T424, "r")
        );
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[30], false), "s")]),
            Verdict::Agreed
        );
        assert_eq!(at(&[(r, "r")]), Verdict::Agreed);
        assert_eq!(numbers(&[200], true).several(), None);
        assert_eq!(
            numbers(&[40, 200], true).several(),
            Some(SeveralNumbers::TwoNumbers)
        );
        assert_eq!(
            at(&[
                (numbers(&[40], true), "u"),
                (numbers(&[40, 60], false), "r"),
                (numbers(&[50], false), "s"),
            ]),
            open(OpenPoint::T410, "r")
        );
    }

    /// Two axioms of a form whose intervals meet with no single number in either: unsupported.
    /// An owise axiom beside a number from 200 to 254 is no verdict at a sort: its guard reads
    /// the rules' left-hand sides (`unranked_owise`).
    #[test]
    fn the_unruled_case_is_unsupported() {
        let ticket = |verdict: Verdict| match verdict {
            Verdict::Unsupported { ticket, .. } => ticket,
            other => panic!("expected unsupported, found {other:?}"),
        };
        assert_eq!(
            ticket(at(&[
                (numbers(&[40, 60], false), "r"),
                (numbers(&[50, 70], false), "s")
            ])),
            "rewrite-several-numbers-overlap"
        );
        for number in [199, 200, 254] {
            assert_eq!(
                at(&[(numbers(&[], true), "o"), (numbers(&[number], false), "s")]),
                Verdict::Agreed
            );
        }
        assert_eq!(at(&[(numbers(&[200], true), "o")]), Verdict::Agreed);
    }
}
