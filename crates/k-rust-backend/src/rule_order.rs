//! The order of the rewrite axioms at a sort, where marks that state several numbers leave it
//! open (kk:t410-two-priority-attributes, kk:t424-rewrite-owise-beside-another-priority).
//!
//! A rule has one number ([`RuleNumbers`]). Where an axiom's marks state several, each reading of
//! the entry gives it one of them, and a guard of the step reads only which rewrite axioms of its
//! sort have a smaller number. So the readings differ exactly where the order of two rewrite
//! axioms of one sort differs between them: for an axiom of the form whose candidates range from
//! N1 to N2, where another rewrite axiom of its sort has one number q with N1 <= q <= N2 (q = N1
//! or q = N2 moves a tie to a strict order; t410's and t424's [ruling.kore], "Where it bears").
//! Two axioms of a form whose intervals meet order each other differently too.
//!
//! A run steps terms of its start's sort only, so the point is met at a step from that sort and
//! nowhere else: at any other sort every candidate gives the one order. Each axiom of a form
//! runs with the least of its candidates (its [`crate::rule::RuleAttributes::priority`]), which
//! is what its parameter's choice gives (`crate::open_point`): rule-with-two-priorities' default
//! `priority-smaller` for two or more stated numbers, and for owise beside one number N
//! rule-owise-beside-priority's policy `least-candidate`, whose pick is `priority-attribute`
//! where N < 200 and `priority-owise` where N > 200. So at a sort where the order is open a
//! step in default mode runs as at any other sort and records the readings of the axioms whose
//! numbers bear on the order there ([`OpenRuleOrder::readings`]); in strict mode it answers the
//! point ([`crate::rewrite::IndeterminateReason::OpenPoint`]), a parameter's name. Where each of
//! two meeting axioms takes its own parameter's choice, the readings combine as the two choices
//! do, and nothing further is chosen.
//!
//! An owise function equation has owise's number 200 beside its function's other equations
//! (kk:t12-eq-priority-owise): after every sibling below 200. Its written premise is kept
//! (kk:t426-eq-owise-beside-numbered-sibling (6)): one that states exactly that no executable
//! sibling applies is discharged by trying the equation after every sibling group, a sibling of
//! 200 or above included (kk:t211, kk:t248), and any other is evaluated as written
//! (`owise_premise`).
//!
//! A function equation marked owise beside one other number N (kk:t425-eq-owise-beside-another-
//! priority, parameter equation-owise-beside-priority, policy `least-candidate`) ranks at
//! min(N, 200), its [`crate::rule::RuleAttributes::priority`]: under kk:t12's restriction of an
//! equation by the equations of smaller numbers, an equation's number restricts its premise as a
//! rule's does, and the policy picks `priority-attribute` where N < 200 and `priority-owise`
//! where N > 200 (at N = 200 the marks state one number, of no form, and nothing is read). The
//! two readings give the function's equations one order except against an equation whose number
//! q lies in [min(N, 200), max(N, 200)], both included (q at either end moves a tie to a strict
//! order), and they give the function one value wherever the two do not both apply. So the
//! point is met at an application where the scan applied one of the two and the other may apply
//! ([`equation_pair_readings`], `simplify::scan`): a default-mode run takes the pick there and
//! records it, a strict run stops (the `open(equation-owise-beside-priority)` halt), and work no
//! run answers with leaves the application unevaluated. The equation keeps its written premise:
//! where the load discharged it by trying the equation after every sibling group
//! (`owise_premise`), the premise states that no sibling it names applies and every sibling it
//! does not name has a number below the equation's, so the equation and a sibling never both
//! apply and only another `owise` equation can meet it.
//!
//! An axiom whose `priority` attribute is a sign and digits naming a non-negative integer
//! (`"+5"`, `"-0"`) has that integer as its number by priority-not-a-numeral's pick `as-integer`
//! ([`crate::rule::RuleNumbers::as_integer`]; kk:t409-priority-not-numeral). Under the row's
//! other pick, `unstated`, its number is any natural, below, equal to or above any other, so its
//! order against every other axiom of its group rests on the pick: at a sort where such a rewrite
//! axiom is beside another, a step from the sort answers that point as above (strict mode stops
//! naming priority-not-a-numeral, default mode records `as-integer`), and where an equation that
//! applied and another equation of its function that may apply are of two axioms, either of them
//! so read, the application's value rests on it ([`equation_pair_readings`]). Where several
//! numbers leave the order open too, the step names their point first, and records every
//! reading.
//!
//! The rewrite axioms of a sort with sort parameters stand for their instances, which this check
//! does not form; they are left out of it, and one whose number `as-integer` read is refused at
//! load (`rule::AsIntegerUnasked`), since no step here would record the pick.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast as kore;

use crate::definition::{SortInfo, internalize_sort};
use crate::open_point::{
    OpenPoint, PRIORITY_AS_INTEGER, PRIORITY_ATTRIBUTE, PRIORITY_OWISE, ParameterReading,
    SMALLER_PRIORITY, parameter_reading,
};
use crate::rule::{ClassifiedAxiom, OWISE_NUMBER, RewriteRule, RuleNumbers, SeveralNumbers};
use crate::term::{Name, Sort};

/// The function symbols at whose applications [`equation_pair_readings`] may give readings: those
/// with an executable function equation marked owise beside one other number, and those with an
/// executable function equation whose number priority-not-a-numeral's `as-integer` read beside
/// another executable function equation of theirs.
pub(crate) fn order_point_heads(axioms: &[ClassifiedAxiom]) -> BTreeSet<Name> {
    let mut equations = BTreeMap::<&str, usize>::new();
    let mut heads = BTreeSet::new();
    let mut as_integer = BTreeSet::new();
    for axiom in axioms {
        let ClassifiedAxiom::Function {
            lhs: kore::Pattern::Application { symbol, .. },
            attributes,
            ..
        } = axiom
        else {
            continue;
        };
        if !attributes.executable {
            continue;
        }
        *equations.entry(symbol.name.as_str()).or_default() += 1;
        if attributes.numbers.several() == Some(SeveralNumbers::OwiseBeside) {
            heads.insert(Name::from(symbol.name.as_str()));
        }
        if attributes.numbers.as_integer {
            as_integer.insert(symbol.name.as_str());
        }
    }
    heads.extend(
        as_integer
            .into_iter()
            .filter(|head| equations[head] > 1)
            .map(Name::from),
    );
    heads
}

/// Whether some axiom of `axioms` whose number priority-not-a-numeral's `as-integer` read has
/// another axiom of its group, whose order against it that number decides (module
/// documentation): another rewrite axiom of its sort, or another function equation of its
/// function. Executable or not, so that the load's own verdicts over the order (a `next` axiom's
/// competitors, `definition::check_next_axioms`) are covered; a rewrite axiom with sort
/// parameters, whose instances may be of any sort, counts as of every sort. The load refuses an
/// axiom so read where no step records the pick (`rule::AsIntegerUnasked`: a rewrite axiom with
/// sort parameters, a ceil axiom), so neither reaches here so read; an axiom so read of any
/// other kind still counts as resting on the pick.
pub(crate) fn order_rests_on_as_integer(axioms: &[ClassifiedAxiom]) -> bool {
    let rewrite_sort = |axiom: &ClassifiedAxiom| match axiom {
        ClassifiedAxiom::Rewrite {
            sort_parameters,
            lhs,
            ..
        } => Some(match lhs {
            kore::Pattern::And { sort, .. } if sort_parameters.is_empty() => Some(sort.clone()),
            _ => None,
        }),
        _ => None,
    };
    let function = |axiom: &ClassifiedAxiom| match axiom {
        ClassifiedAxiom::Function {
            lhs: kore::Pattern::Application { symbol, .. },
            ..
        } => Some(symbol.name.clone()),
        _ => None,
    };
    let competes = |one: &ClassifiedAxiom, other: &ClassifiedAxiom| {
        match (rewrite_sort(one), rewrite_sort(other)) {
            (Some(one), Some(other)) => {
                return one.is_none() || other.is_none() || one == other;
            }
            (Some(_), None) | (None, Some(_)) => return false,
            (None, None) => {}
        }
        match (function(one), function(other)) {
            (Some(one), Some(other)) => one == other,
            _ => false,
        }
    };
    axioms.iter().enumerate().any(|(index, axiom)| {
        axiom.attributes().numbers.as_integer
            && (rewrite_sort(axiom).is_none() && function(axiom).is_none()
                || axioms
                    .iter()
                    .enumerate()
                    .any(|(other, against)| other != index && competes(axiom, against)))
    })
}

/// The readings of equation-owise-beside-priority that the order of two function equations of
/// one function rests on where both may apply (module documentation): for each of the two marked
/// owise beside one other number whose candidates meet the other's, its policy's pick; nothing
/// where neither is of that form, where their candidates do not meet, or where they are rules of
/// one axiom, which share its number. An equation whose premise the load discharged by trying it
/// after every sibling group never applies together with a sibling (an equation not marked
/// `owise`), so against one it reads nothing.
///
/// Beside those, priority-not-a-numeral's `as-integer` where either of the two, of two axioms,
/// has a number that pick read: under `unstated` that number is any natural, so the order of the
/// two rests on the pick whatever the other's number.
pub(crate) fn equation_pair_readings(
    first: &RewriteRule,
    second: &RewriteRule,
) -> Vec<ParameterReading> {
    let (one, other) = (&first.attributes, &second.attributes);
    if !one.origins.is_empty() && one.origins == other.origins {
        return Vec::new();
    }
    let interval = |numbers: &RuleNumbers| {
        let candidates = numbers.candidates();
        (
            *candidates.first().expect("an axiom has a number"),
            *candidates.last().expect("an axiom has a number"),
        )
    };
    let mut readings = Vec::new();
    if one.numbers.as_integer || other.numbers.as_integer {
        readings.push(PRIORITY_AS_INTEGER);
    }
    for (own, against) in [(first, second), (second, first)] {
        let numbers = &own.attributes.numbers;
        if numbers.several() != Some(SeveralNumbers::OwiseBeside)
            || (own.computed_attributes.ranked_after_siblings && !against.attributes.numbers.owise)
        {
            continue;
        }
        let (least, most) = interval(numbers);
        let (other_least, other_most) = interval(&against.attributes.numbers);
        if other_most < least || most < other_least {
            continue;
        }
        let stated = *numbers
            .stated
            .first()
            .expect("owise beside a number states one");
        readings.push(if stated < OWISE_NUMBER {
            parameter_reading!(OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY, PRIORITY_ATTRIBUTE)
        } else {
            parameter_reading!(OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY, PRIORITY_OWISE)
        });
    }
    readings.sort();
    readings.dedup();
    readings
}

/// How a step from a sort answers where the order of the sort's rewrite axioms is an open point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OpenRuleOrder {
    /// The point strict mode answers.
    pub(crate) point: OpenPoint,
    /// How a diagnostic names the axiom whose marks leave the order open.
    pub(crate) rule: String,
    /// What the parameters' choices give the axioms of a form whose numbers bear on the order
    /// at the sort, sorted, each once: what a step in default mode runs on and records.
    pub(crate) readings: Vec<ParameterReading>,
}

/// The sorts at which the order of the rewrite axioms is an open point, each with how a step
/// from it answers.
pub(crate) fn open_rule_orders(
    axioms: &[ClassifiedAxiom],
    sorts: &BTreeMap<Name, SortInfo>,
) -> BTreeMap<Sort, OpenRuleOrder> {
    // Each sort with its rewrite axioms.
    let mut by_sort = BTreeMap::<Sort, Vec<(&RuleNumbers, String)>>::new();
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
        by_sort.entry(internal).or_default().push((
            &attributes.numbers,
            attributes.diagnostic_name(str::to_owned),
        ));
    }
    let mut open = BTreeMap::new();
    for (sort, rules) in by_sort {
        if rules
            .iter()
            .all(|(numbers, _)| numbers.several().is_none() && !numbers.as_integer)
        {
            continue;
        }
        let rules = rules
            .iter()
            .map(|(numbers, name)| (*numbers, name.as_str()))
            .collect::<Vec<_>>();
        if let Some(order) = verdict(&rules) {
            open.insert(sort, order);
        }
    }
    open
}

/// The readings the choices of the axiom's parameters give an axiom of a form: its rank, the
/// least of its candidates ([`crate::rule::RuleAttributes::priority`]), composes each of them.
/// Two or more stated numbers take rule-with-two-priorities' `priority-smaller`; owise beside
/// them, or beside one number other than 200, takes rule-owise-beside-priority's
/// `least-candidate` pick between the least stated number and owise's 200: `priority-attribute`
/// where the stated number is below 200, `priority-owise` where it is above (they differ from
/// 200 for the form beside one number; beside several, a least stated number of 200 makes the
/// two agree, which the policy reads as the attribute's).
fn axiom_readings(numbers: &RuleNumbers, form: SeveralNumbers) -> Vec<ParameterReading> {
    let least = *numbers
        .stated
        .first()
        .expect("an axiom of a form states a number");
    let owise_pick = || {
        if least <= OWISE_NUMBER {
            parameter_reading!(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, PRIORITY_ATTRIBUTE)
        } else {
            parameter_reading!(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, PRIORITY_OWISE)
        }
    };
    match form {
        SeveralNumbers::TwoNumbers => {
            let mut readings = vec![parameter_reading!(
                OpenPoint::RULE_WITH_TWO_PRIORITIES,
                SMALLER_PRIORITY,
            )];
            if numbers.owise {
                readings.push(owise_pick());
            }
            readings
        }
        SeveralNumbers::OwiseBeside => vec![owise_pick()],
    }
}

/// The answer at one sort, from its rewrite axioms' numbers and unique ids: `None` where every
/// reading gives the rules of the sort one order. The point strict mode answers is
/// rule-with-two-priorities' where an axiom of two numbers has a single number in its interval,
/// then rule-owise-beside-priority's where an axiom of owise beside a number has (its form
/// presupposes the priority attributes state one number); where only two axioms of a form meet,
/// rule-with-two-priorities' if either of them states two numbers, rule-owise-beside-priority's
/// otherwise.
///
/// Where an axiom whose number priority-not-a-numeral's `as-integer` read is beside another
/// axiom of the sort, the order rests on that pick too (module documentation): the readings list
/// `as-integer`, and where no axiom of several numbers leaves the order open, the point strict
/// mode answers is priority-not-a-numeral's, naming the first such axiom.
fn verdict(rules: &[(&RuleNumbers, &str)]) -> Option<OpenRuleOrder> {
    let as_integer = (rules.len() > 1)
        .then(|| rules.iter().find(|(numbers, _)| numbers.as_integer))
        .flatten();
    let Some(&(_, rule)) = as_integer else {
        return several_numbers_verdict(rules);
    };
    let mut order = several_numbers_verdict(rules).unwrap_or_else(|| OpenRuleOrder {
        point: OpenPoint::PRIORITY_NOT_A_NUMERAL,
        rule: rule.to_owned(),
        readings: Vec::new(),
    });
    order.readings.push(PRIORITY_AS_INTEGER);
    order.readings.sort();
    order.readings.dedup();
    Some(order)
}

/// [`verdict`] from the several numbers some axioms' marks state alone.
fn several_numbers_verdict(rules: &[(&RuleNumbers, &str)]) -> Option<OpenRuleOrder> {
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
    // Two intervals meet where neither lies wholly below the other; a single number meets an
    // interval where it lies within it.
    let meet = |index: usize, other: usize| {
        let (least, most) = interval(index);
        let (other_least, other_most) = interval(other);
        !(other_most < least || most < other_least)
    };
    let fixed_within = |index: usize| {
        others(index).any(|other| candidates[other].len() == 1 && meet(index, other))
    };
    // The axioms of a form whose candidates order some other axiom of the sort differently: a
    // single number in its interval, or another axiom of a form whose interval meets it. Every
    // other axiom of a form has one order against every other axiom whatever its number.
    let bearing = (0..rules.len())
        .filter_map(|index| {
            let form = rules[index].0.several()?;
            others(index)
                .any(|other| meet(index, other))
                .then_some((index, form))
        })
        .collect::<Vec<_>>();
    let readings = bearing
        .iter()
        .flat_map(|&(index, form)| axiom_readings(rules[index].0, form))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    let open = |point: OpenPoint, index: usize| {
        Some(OpenRuleOrder {
            point,
            rule: rules[index].1.to_owned(),
            readings: readings.clone(),
        })
    };
    for (form, point) in [
        (
            SeveralNumbers::TwoNumbers,
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
        ),
        (
            SeveralNumbers::OwiseBeside,
            OpenPoint::RULE_OWISE_BESIDE_PRIORITY,
        ),
    ] {
        if let Some(&(index, _)) = bearing
            .iter()
            .find(|&&(index, found)| found == form && fixed_within(index))
        {
            return open(point, index);
        }
    }
    // No single number lies in an interval, so a bearing axiom meets another axiom of a form.
    let &(index, form) = bearing.first()?;
    let other = others(index)
        .find(|&other| meet(index, other))
        .expect("a bearing axiom meets another");
    if form == SeveralNumbers::TwoNumbers {
        open(OpenPoint::RULE_WITH_TWO_PRIORITIES, index)
    } else if rules[other].0.several() == Some(SeveralNumbers::TwoNumbers) {
        open(OpenPoint::RULE_WITH_TWO_PRIORITIES, other)
    } else {
        open(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(stated: &[u64], owise: bool) -> RuleNumbers {
        RuleNumbers {
            stated: stated.iter().copied().collect(),
            owise,
            as_integer: false,
        }
    }

    /// The strict answer at a sort.
    #[derive(Debug, Eq, PartialEq)]
    enum Verdict {
        Agreed,
        Open(OpenPoint, String),
    }

    fn order(rules: &[(RuleNumbers, &str)]) -> Option<OpenRuleOrder> {
        verdict(
            &rules
                .iter()
                .map(|(numbers, rule)| (numbers, *rule))
                .collect::<Vec<_>>(),
        )
    }

    fn at(rules: &[(RuleNumbers, &str)]) -> Verdict {
        match order(rules) {
            None => Verdict::Agreed,
            Some(order) => Verdict::Open(order.point, order.rule),
        }
    }

    /// The readings a step in default mode takes at a sort, as (parameter, reading).
    fn readings(rules: &[(RuleNumbers, &str)]) -> Vec<(&'static str, &'static str)> {
        order(rules)
            .map(|order| {
                order
                    .readings
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect()
            })
            .unwrap_or_default()
    }

    const TWO: (&str, &str) = ("rule-with-two-priorities", "priority-smaller");
    const ATTRIBUTE: (&str, &str) = ("rule-owise-beside-priority", "priority-attribute");
    const OWISE: (&str, &str) = ("rule-owise-beside-priority", "priority-owise");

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
            open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "r")
        );
        assert_eq!(
            readings(&[(r.clone(), "r"), (numbers(&[], false), "s")]),
            [TWO]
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
                open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "r")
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
    fn owise_beside_two_numbers_records_both_readings_its_rank_composes() {
        // {300, 400} with owise ranks 200, the least candidate: the reading of two priorities
        // (the least stated number, 300) and the owise policy's pick (owise's 200 below 300).
        let r = numbers(&[300, 400], true);
        assert_eq!(r.several(), Some(SeveralNumbers::TwoNumbers));
        let sort = [(r.clone(), "r"), (numbers(&[250], false), "s")];
        assert_eq!(at(&sort), open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "r"));
        assert_eq!(readings(&sort), [OWISE, TWO]);
        // {40, 60} with owise ranks 40: the owise policy picks the attribute's number.
        let sort = [
            (numbers(&[40, 60], true), "r"),
            (numbers(&[50], false), "s"),
        ];
        assert_eq!(readings(&sort), [ATTRIBUTE, TWO]);
    }

    #[test]
    fn owise_beside_a_number_is_open_where_another_number_lies_between_them() {
        let r = numbers(&[40], true);
        assert_eq!(r.several(), Some(SeveralNumbers::OwiseBeside));
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[50], false), "s")]),
            open(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, "r")
        );
        assert_eq!(
            readings(&[(r.clone(), "r"), (numbers(&[50], false), "s")]),
            [ATTRIBUTE]
        );
        assert_eq!(
            at(&[(r.clone(), "r"), (numbers(&[], true), "s")]),
            open(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, "r")
        );
        // Owise beside 300 is ranked 200, owise's number: the policy picks priority-owise.
        assert_eq!(
            readings(&[(numbers(&[300], true), "r"), (numbers(&[250], false), "s")]),
            [OWISE]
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
            open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "r")
        );
        assert_eq!(
            readings(&[
                (numbers(&[40], true), "u"),
                (numbers(&[40, 60], false), "r"),
                (numbers(&[50], false), "s"),
            ]),
            [ATTRIBUTE, TWO]
        );
    }

    /// Two axioms of a form whose intervals meet with no single number in either: each takes its
    /// own parameter's choice, and strict mode answers rule-with-two-priorities where either
    /// states two numbers. A pure owise axiom beside a single number, below, at or above its
    /// 200, agrees: owise ranks 200, as K's text gives it.
    #[test]
    fn two_axioms_of_a_form_that_meet_take_each_its_own_choice() {
        let two = [
            (numbers(&[40, 60], false), "r"),
            (numbers(&[50, 70], false), "s"),
        ];
        assert_eq!(at(&two), open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "r"));
        assert_eq!(readings(&two), [TWO]);
        let mixed = [
            (numbers(&[40], true), "u"),
            (numbers(&[50, 70], false), "s"),
        ];
        assert_eq!(at(&mixed), open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "s"));
        assert_eq!(readings(&mixed), [ATTRIBUTE, TWO]);
        let owise = [(numbers(&[40], true), "u"), (numbers(&[300], true), "v")];
        assert_eq!(at(&owise), open(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, "u"));
        assert_eq!(readings(&owise), [ATTRIBUTE, OWISE]);
        for number in [199, 200, 254, 300] {
            assert_eq!(
                at(&[(numbers(&[], true), "o"), (numbers(&[number], false), "s")]),
                Verdict::Agreed
            );
        }
        assert_eq!(at(&[(numbers(&[200], true), "o")]), Verdict::Agreed);
    }

    const AS_INTEGER: (&str, &str) = ("priority-not-a-numeral", "as-integer");

    fn signed(stated: &[u64], owise: bool) -> RuleNumbers {
        RuleNumbers {
            as_integer: true,
            ..numbers(stated, owise)
        }
    }

    /// A number `as-integer` read ("+5") orders its axiom against every other axiom of the sort
    /// only under that pick, whatever the other's number: beside any other axiom the order is
    /// open at priority-not-a-numeral, and alone at its sort it is not. Beside an axiom of
    /// several numbers whose order is open too, that point is named first and both readings are
    /// recorded.
    #[test]
    fn a_number_as_integer_read_is_open_beside_any_other_axiom() {
        let r = signed(&[5], false);
        for other in [
            numbers(&[], false),
            numbers(&[5], false),
            numbers(&[1], false),
            numbers(&[], true),
        ] {
            let sort = [(r.clone(), "r"), (other, "s")];
            assert_eq!(at(&sort), open(OpenPoint::PRIORITY_NOT_A_NUMERAL, "r"));
            assert_eq!(readings(&sort), [AS_INTEGER]);
        }
        let sort = [(numbers(&[], false), "s"), (r.clone(), "r")];
        assert_eq!(at(&sort), open(OpenPoint::PRIORITY_NOT_A_NUMERAL, "r"));
        assert_eq!(at(&[(r.clone(), "r")]), Verdict::Agreed);
        let sort = [
            (numbers(&[40, 60], false), "t"),
            (r.clone(), "r"),
            (numbers(&[50], false), "s"),
        ];
        assert_eq!(at(&sort), open(OpenPoint::RULE_WITH_TWO_PRIORITIES, "t"));
        assert_eq!(readings(&sort), [AS_INTEGER, TWO]);
    }
}
