//! Machine-integer literals their width cannot hold: the parameter `mint-literal-out-of-range`
//! (kk:t427-mint-literal-width, `crate::open_point`).
//!
//! A literal gets its element when its text is internalized (`Term::domain_value_of`), so no
//! evaluation can leave it open. The literal rules leave open the element of a machine-integer
//! literal its width cannot hold, an integer outside `[-2^(W-1), 2^W)` (`term::mint_literal_open`;
//! a literal of the half range, `-1p64` or `2^64-1` at width 64, names the one bit pattern
//! both readings of two's complement give, and is no open literal), and k-rust builds its own
//! element of each, the residue modulo 2^W: the parameter's default reading, `residue`. A literal
//! whose suffix names another width than its sort's, and a literal with no width suffix, name no
//! element at all and are refused where their text is read (`k_rust_domain::validate_text`).
//! A Float literal in range names one element: its rational rounded as IEEE 754's correctly
//! rounded decimal-to-binary conversion under roundTiesToEven, an `Infinity` lexeme the infinity
//! of its sign (`docs/amendments.md`, AM-8). A Float literal above range (its rational, rounded at
//! its format's precision with an unbounded exponent, exceeds the largest finite value) names
//! none: float-literal-above-range is decided `rest`. It is no open literal here, since it is not
//! one of several elements: the canonicalizer keeps it as its own term, its above-range text keyed
//! by its format and exact rational (`k_rust_domain::float`), never the infinity; the Float hooks
//! withhold at it (`builtin::float`), and an answer that identifies or separates it with another
//! value is routed by its class (`term::float_class`).
//!
//! So the text is classified where it is read: every internalization of a sentence or a request
//! runs [`recording`], and [`observe`], called on every domain value read from text, adds the
//! open ones to the innermost recording. The load, which reads no mode, stores a sentence's in
//! `ComputedRuleAttributes::open_literals` and a claim's in `ReachabilityClaim::open_literals`: a
//! default-mode proof of such a claim takes the residue and records it, and a strict one stops at
//! the claim's left-hand side, taking no reading of it, and is indeterminate
//! (`proof::prove_claim`). A run's request collects its own
//! (`definition::Admitted::for_execution`, [`note_request_literals`]): in default mode every
//! leaf records the reading `residue`, and in strict mode the initial state stops, taking no
//! reading; a request that is no run (an implication, a simplification) reads them through
//! `open_point::read_request` where its route does (RPC), and is refused
//! (`DefinitionError::OpenLiteral`) elsewhere. An attempt of a rule or an equation holding one
//! whose left-hand side may match the subject under some reading ([`answer_where`]) records the
//! reading and goes on with the residue in a default-mode run, stops there, taking no reading of
//! it (the `open(mint-literal-out-of-range)` halt), in a strict run, and is withheld (left
//! undecided) by every evaluation outside a run; an attempt whose left-hand side cannot match
//! takes no reading.
//!
//! No hook builds a `Float` from text: `STRING.string2float` and `STRING.float2string` have no
//! evaluator (their applications are the unsupported-hook outcome). An evaluator added for them
//! must read `String2Float`'s argument as a literal is read (AM-8), and treat `Float2String`'s
//! spelling of every value as open: the round trip `domains.md` states fixes the value a text
//! reads back as, not the text.

use std::{cell::RefCell, sync::Arc};

use crate::{
    definition::BackendDefinition,
    open_point::{Answer, OpenPoint, ParameterReading},
    term::{DomainKind, Term, TermKind},
};

/// Whether the domain value text `text` of `kind` names an element the literal rules leave open.
pub fn open(kind: DomainKind, text: &str) -> bool {
    match kind {
        DomainKind::MInt(width) => crate::term::mint_literal_open(text, width),
        DomainKind::Float
        | DomainKind::Int
        | DomainKind::Bool
        | DomainKind::String
        | DomainKind::Bytes
        | DomainKind::Token
        | DomainKind::UnknownHook => false,
    }
}

std::thread_local! {
    /// The open literals each recording open on this thread has observed, innermost last.
    static RECORDINGS: RefCell<Vec<Vec<Arc<str>>>> = const { RefCell::new(Vec::new()) };
}

/// Run `action`, an internalization, and return with its result the distinct open literals it
/// read, as written, in first-read order. A recording opened inside `action` keeps its own.
pub(crate) fn recording<T>(action: impl FnOnce() -> T) -> (T, Vec<Arc<str>>) {
    struct Frame;
    impl Drop for Frame {
        fn drop(&mut self) {
            RECORDINGS.with_borrow_mut(|frames| {
                frames.pop();
            });
        }
    }
    RECORDINGS.with_borrow_mut(|frames| frames.push(Vec::new()));
    let frame = Frame;
    let result = action();
    let literals = RECORDINGS.with_borrow_mut(|frames| {
        std::mem::take(frames.last_mut().expect("the recording's frame"))
    });
    drop(frame);
    (result, literals)
}

/// Note that the text `text` of a domain value of `kind` was read, for the innermost recording.
pub(crate) fn observe(kind: DomainKind, text: &[u8]) {
    if !matches!(kind, DomainKind::MInt(_)) || RECORDINGS.with_borrow(Vec::is_empty) {
        return;
    }
    let Ok(text) = std::str::from_utf8(text) else {
        return;
    };
    if !open(kind, text) {
        return;
    }
    RECORDINGS.with_borrow_mut(|frames| {
        let frame = frames.last_mut().expect("a recording is open");
        if !frame.iter().any(|seen| &**seen == text) {
            frame.push(Arc::from(text));
        }
    });
}

/// Whether the domain value `term` may be an open literal's element: one of machine-integer
/// sort, or of a sort whose kind the definition does not name (a sort-parametric value, say).
fn may_be_open(definition: &BackendDefinition, term: &Term) -> bool {
    matches!(term.kind(), TermKind::DomainValue { sort, .. }
    if !matches!(
        definition.domain_kind(sort),
        Some(
            DomainKind::Float
                | DomainKind::Int
                | DomainKind::Bool
                | DomainKind::String
                | DomainKind::Bytes
                | DomainKind::Token
                | DomainKind::UnknownHook
        )
    ))
}

/// `term` with every domain value that may be an open literal's element ([`may_be_open`])
/// replaced by a variable of its sort, each its own, named apart from the variables of `term` and
/// of `subject`. In every model of the literals' elements the term's instances are instances of
/// this pattern (a variable of the value's sort matches whatever the value matches), so where it
/// does not match a subject, the term matches it in none: a proof route reads a failed match of
/// it as the rule's refutation (`rewrite::apply`).
pub(crate) fn generalized(definition: &BackendDefinition, term: &Term, subject: &Term) -> Term {
    let taken = term
        .attributes()
        .variables
        .iter()
        .chain(subject.attributes().variables.iter())
        .map(|variable| variable.name.clone())
        .collect::<std::collections::BTreeSet<_>>();
    let mut next = 0usize;
    let mut fresh = |sort: crate::term::Sort| loop {
        let name = crate::term::Name::from(format!("VarLiteral{next}"));
        next += 1;
        if !taken.contains(&name) {
            return Term::variable(crate::term::Variable::new(name, sort));
        }
    };
    fn walk(
        definition: &BackendDefinition,
        term: &Term,
        fresh: &mut impl FnMut(crate::term::Sort) -> Term,
    ) -> Term {
        if may_be_open(definition, term) {
            return fresh(term.sort());
        }
        term.try_map_children::<std::convert::Infallible>(|child| {
            Ok(walk(definition, child, fresh))
        })
        .unwrap_or_else(|never| match never {})
    }
    walk(definition, term, &mut fresh)
}

/// Whether `term` holds a domain value of a sort whose literals can be open (a machine integer,
/// or a sort whose kind the definition does not name): the only terms an open literal
/// can have put in a sentence's internalized term. A term holding none matches a subject, and is
/// indexed, the same whatever element a literal of its sentence names. Evaluated once per
/// left-hand side at load (`rule::internalize_axiom`).
pub(crate) fn may_hold_open_literal(definition: &BackendDefinition, term: &Term) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if may_be_open(definition, term) {
            return true;
        }
        pending.extend(crate::term::immediate_children(term.kind()));
    }
    false
}

/// The reading a run in default mode takes of every machine-integer literal its width cannot
/// hold: `mint-literal-out-of-range`'s default, `residue`, the numeral modulo 2^W, which is the
/// element k-rust builds (`crate::open_point`).
fn residue() -> ParameterReading {
    crate::open_point::parameter_reading!(
        OpenPoint::MINT_LITERAL_OUT_OF_RANGE,
        crate::open_point::RESIDUE,
    )
}

/// How an attempt of a sentence holding `open_literals` answers, where the attempt's outcome may
/// rest on their element (`None` where it holds none): a run in default reading mode goes on
/// with the residue of each literal and records the reading from the attempt's own scope
/// ([`Answer::Read`]); a strict run stops there, taking no reading of it ([`Answer::Open`]:
/// a rewrite step's indeterminate cause, an equation's [`open_point_failure`]); work no run
/// answers with (an implication, a simplification request, a load analysis, a judgement that
/// must hold in every reading) leaves the attempt undecided ([`Answer::Withhold`]). It never
/// skips the attempt: a skipped attempt would be read as a sentence that does not apply.
pub(crate) fn answer(open_literals: &[Arc<str>]) -> Option<Answer> {
    (!open_literals.is_empty())
        .then(|| crate::open_point::answer(OpenPoint::MINT_LITERAL_OUT_OF_RANGE, &[residue()]))
}

/// How an attempt of the equation `rule` at `subject` answers for the out-of-range literals the
/// equation holds ([`answer_where`]).
#[derive(Debug)]
pub(crate) enum Attempt {
    /// The left-hand side matches `subject` under no reading of the literals: the equation does
    /// not apply, and no reading is taken.
    Refuted(crate::matching::MatchFailed),
    /// A default-mode run took the reading `residue`; the attempt goes on.
    Read,
    /// Work no run answers with: the attempt is undecided.
    Withheld,
    /// A strict run: the evaluation stops, taking no reading (the
    /// `open(mint-literal-out-of-range)` halt).
    Open,
}

/// How an attempt of the equation `rule` at `subject` answers for the out-of-range literals it
/// holds (`None` where it holds none). First, whether its left-hand side may match `subject`
/// under some reading: one that holds no such literal is refuted as written (`key_refutes`, the
/// caller's refutation by the left-hand side's key), and one that holds one with each value an
/// open literal may have written replaced by a variable of its sort ([`generalized`]), which
/// matches whatever the left-hand side matches under any reading; a refuted equation takes no
/// reading. Then [`answer`].
pub(crate) fn answer_where(
    definition: &BackendDefinition,
    rule: &crate::rule::RewriteRule,
    subject: &Term,
    key_refutes: impl FnOnce() -> Option<crate::matching::MatchFailed>,
) -> Option<Attempt> {
    if rule.computed_attributes.open_literals.is_empty() {
        return None;
    }
    let pattern = if rule.computed_attributes.open_literal_in_lhs {
        generalized(definition, &rule.lhs, subject)
    } else {
        rule.lhs.clone()
    };
    let refuted = key_refutes()
        .filter(|_| !rule.computed_attributes.open_literal_in_lhs)
        .or_else(|| {
            crate::matching::match_terms_in_definition(
                crate::matching::MatchMode::Evaluate,
                definition,
                &pattern,
                subject,
            )
            .refutation()
        });
    if let Some(failed) = refuted {
        return Some(Attempt::Refuted(failed));
    }
    Some(match answer(&rule.computed_attributes.open_literals)? {
        Answer::Read => Attempt::Read,
        Answer::Withhold => Attempt::Withheld,
        Answer::Open => Attempt::Open,
    })
}

/// Whether an attempt of a sentence holding `open_literals` stops here ([`answer`] is not
/// [`Answer::Read`]).
pub(crate) fn withheld(open_literals: &[Arc<str>]) -> bool {
    !matches!(answer(open_literals), None | Some(Answer::Read))
}

/// The failure an evaluation of `term` answers where a strict run meets an equation holding an
/// out-of-range literal that may apply to it: `open(mint-literal-out-of-range)`, which a rewrite
/// step reports as its open-point cause.
pub(crate) fn open_point_failure(term: &Term) -> crate::simplify::SimplificationError {
    crate::simplify::SimplificationError::OpenPoint {
        point: OpenPoint::MINT_LITERAL_OUT_OF_RANGE,
        term: term.clone(),
    }
}

/// Note that a request's own out-of-range literals (`literals`, as written) are read by every
/// path of the run: in default mode each path takes the reading `residue`, recorded as a fact of
/// the initial states. `false` where the run takes no reading (strict mode): the request's
/// states then stop without a step, taking no reading of them.
pub(crate) fn note_request_literals(literals: &[Arc<str>]) -> bool {
    literals.is_empty()
        || crate::open_point::takes_readings(OpenPoint::MINT_LITERAL_OUT_OF_RANGE, &[residue()])
}

#[cfg(test)]
mod tests {
    use std::{collections::BTreeMap, sync::Arc};

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use crate::{
        confluence::{CheckScope, UnjoinedReason},
        definition::{BackendDefinition, DefinitionError, RequestLiterals},
        evaluation::{EvaluationMode, with_evaluation},
        open_point::{ReadingMode, ReadingScope},
        simplify::SimplificationOptions,
        term::{Term, TermKind},
    };

    /// The nullary function `name` at `sort` and its one equation `name() = value`, with the
    /// `UNIQUE_ID` `name`.
    fn constant(name: &str, sort: &str, value: &str) -> String {
        format!(
            r#"symbol {name}{{}}() : {sort} [function{{}}(), total{{}}()]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(), \top{{R}}()),
                \equals{{{sort}, R}}({name}{{}}(), \and{{{sort}}}(\dv{{{sort}}}("{value}"), \top{{{sort}}}()))
            ) [label{{}}("{name}"), UNIQUE'Unds'ID{{}}("{name}")]"#
        )
    }

    /// An equation whose literal's element the literal rules leave open (`wide`) beside
    /// determined ones: `narrow`, the least 8-bit integer; `big`, past the overflow threshold,
    /// and `near`, between the largest finite value and that threshold (neither is an open
    /// literal: `near` is the largest finite value, AM-8, and `big`, above range, names no value
    /// and is kept as its own term, float-literal-above-range).
    fn definition() -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortFloat{{}} [hook{{}}("FLOAT.Float"), hasDomainValues{{}}()]
                hooked-sort SortMInt{{S}} [hook{{}}("MINT.MInt"), hasDomainValues{{}}()]
                sort Sort8{{}} []
                {}
                {}
                {}
                {}
            endmodule []"#,
            constant("big", "SortFloat{}", "1.0e400"),
            constant("near", "SortFloat{}", "1.7976931348623158e308"),
            constant("wide", "SortMInt{Sort8{}}", "256p8"),
            constant("narrow", "SortMInt{Sort8{}}", "-128p8"),
        );
        BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap()
    }

    fn term(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .admit_unverified(&parse_pattern(source).unwrap(), &[])
            .internalize_term()
            .unwrap()
    }

    #[test]
    fn the_load_records_the_open_literals_of_each_sentence_as_written() {
        let definition = definition();
        let recorded = definition
            .function_theory()
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .map(|rule| {
                (
                    rule.attributes.unique_id.clone(),
                    rule.computed_attributes.open_literals.to_vec(),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let literal = |text: &str| vec![Arc::<str>::from(text)];
        assert_eq!(
            recorded,
            BTreeMap::from([
                ("big".to_owned(), Vec::new()),
                ("near".to_owned(), Vec::new()),
                ("wide".to_owned(), literal("256p8")),
                ("narrow".to_owned(), Vec::new()),
            ])
        );
    }

    /// An execution evaluates an equation holding an open literal with k-rust's element and
    /// marks the attempt; every other evaluation leaves the application unevaluated, and an
    /// equation of determined literals is evaluated in every mode.
    #[test]
    fn an_equation_holding_an_open_literal_takes_the_residue_in_default_mode_only() {
        let definition = definition();
        // The simplification of `name()` in reading mode `mode` (none: no scope, as outside a
        // run), under either evaluation mode, with the readings its path took.
        let simplified = |mode: Option<ReadingMode>, evaluation, name: &str| {
            let subject = term(&definition, &format!("{name}{{}}()"));
            let _scope = mode.map(ReadingScope::enter);
            with_evaluation(evaluation, || {
                let ((value, facts), _run) = crate::path_facts::run(|| {
                    crate::path_facts::collect(|| {
                        crate::simplify::simplify(
                            &definition,
                            &subject,
                            SimplificationOptions::default(),
                        )
                        .unwrap()
                        .map(|simplified| simplified.term)
                    })
                });
                let readings = crate::diagnostic::parameter_readings(
                    &crate::path_facts::diagnostics(&facts.all()),
                )
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
                let marks = facts
                    .all()
                    .iter()
                    .filter_map(crate::path_facts::PathFact::chosen_value)
                    .count();
                assert_eq!(marks, 0, "{name}: an open literal is no chosen value");
                (value, readings)
            })
        };
        for evaluation in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let name = "wide";
            // Outside every run the equation is withheld: the application stays as written.
            let (value, readings) = simplified(None, evaluation, name);
            assert!(
                matches!(value, Ok(ref value) if matches!(value.kind(), TermKind::Application { .. })),
                "{name}: {value:?}"
            );
            assert!(readings.is_empty(), "{name}: {readings:?}");
            // A strict run stops there, taking no reading of it.
            let (value, readings) = simplified(Some(ReadingMode::Strict), evaluation, name);
            assert!(
                matches!(
                    value,
                    Err(crate::simplify::SimplificationError::OpenPoint { point, .. })
                        if point == crate::open_point::OpenPoint::MINT_LITERAL_OUT_OF_RANGE
                ),
                "{name}: {value:?}"
            );
            assert!(readings.is_empty(), "{name}: {readings:?}");
            let (value, readings) = simplified(Some(ReadingMode::Default), evaluation, name);
            assert!(
                matches!(value, Ok(ref value) if matches!(value.kind(), TermKind::DomainValue { .. })),
                "{name}: {value:?}"
            );
            assert_eq!(readings, [("mint-literal-out-of-range", "residue")]);
            for name in ["big", "near", "narrow"] {
                for mode in [None, Some(ReadingMode::Strict), Some(ReadingMode::Default)] {
                    let (value, readings) = simplified(mode, evaluation, name);
                    assert!(
                        matches!(value, Ok(ref value) if matches!(value.kind(), TermKind::DomainValue { .. })),
                        "{name}: {value:?}"
                    );
                    assert!(readings.is_empty(), "{name}: {readings:?}");
                }
            }
        }
    }

    /// A literal of the half range names the one bit pattern both readings of two's complement
    /// give, and is no open literal: `-1p64`, `2^63p64` and `(2^64 - 1)p64`; one past either end
    /// is.
    #[test]
    fn half_range_literals_are_ordinary_values() {
        use crate::term::DomainKind;
        let width = k_rust_domain::MIntWidth::Bits(64);
        for text in [
            "-1p64",
            "9223372036854775808p64",
            "18446744073709551615p64",
            "-9223372036854775808p64",
            "0p64",
        ] {
            assert!(!super::open(DomainKind::MInt(width), text), "{text}");
        }
        for text in ["18446744073709551616p64", "-9223372036854775809p64"] {
            assert!(super::open(DomainKind::MInt(width), text), "{text}");
        }
    }

    /// The critical-pair check joins an equation holding an open literal with nothing: it is
    /// reported on its own, naming the literal.
    #[test]
    fn the_critical_pair_check_reports_an_equation_holding_an_open_literal() {
        let definition = definition();
        let claims = definition.value_claims_in_scope(CheckScope::All);
        let reported = claims
            .unjoined()
            .iter()
            .map(|pair| (pair.first.attributes.unique_id.clone(), pair.reason.clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            reported,
            [(
                "wide".to_owned(),
                UnjoinedReason::OpenLiteral("256p8".to_owned())
            )]
        );
        assert!(
            claims
                .unjoined()
                .iter()
                .all(|pair| pair.reason.describes_one_equation())
        );
    }

    /// `f(c(literal)) = 1` (`a`) beside the `anywhere` equation `c(near) = m(near)` (`b`), over
    /// the hooked sort `sort`, where `c` is an `anywhere` head, `m` a constructor and `f`
    /// a total function.
    fn overlapping(sort: &str, literal: &str, near: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortFloat{{}} [hook{{}}("FLOAT.Float"), hasDomainValues{{}}()]
                hooked-sort SortMInt{{S}} [hook{{}}("MINT.MInt"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                sort Sort8{{}} []
                sort SortS{{}} []
                symbol c{{}}({sort}) : SortS{{}} [anywhere{{}}()]
                symbol m{{}}({sort}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol f{{}}(SortS{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortS{{}}, R}}(X0:SortS{{}}, c{{}}(\dv{{{sort}}}("{literal}"))), \top{{R}}())),
                    \equals{{SortInt{{}}, R}}(f{{}}(X0:SortS{{}}), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}}()))
                ) [UNIQUE'Unds'ID{{}}("a")]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{{sort}, R}}(X0:{sort}, \dv{{{sort}}}("{near}")), \top{{R}}())),
                    \equals{{SortS{{}}, R}}(c{{}}(X0:{sort}), \and{{SortS{{}}}}(m{{}}(X0:{sort}), \top{{SortS{{}}}}()))
                ) [anywhere{{}}(), UNIQUE'Unds'ID{{}}("b")]
            endmodule []"#
        );
        BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap()
    }

    /// The critical-pair check computes no overlap of `a` and `b` where `a`'s literal is `256p8`:
    /// k-rust's element, the residue 0, is apart from `255p8`, while in a model where the literal
    /// names `255p8` the two overlap at `f(c(255p8))` (`1` against `f(m(255p8))`). Seeding `a`
    /// alone taints `c`, which `a` mentions, and so `b`, whose left-hand side is rooted at `c`, as
    /// seeding that pair would (`confluence.rs`, the `OpenLiteral` report). With `1p8`, apart
    /// from `255p8` in every model, `c` keeps its claims; and so with `1.0e400` beside the
    /// largest finite binary64 value, which is no open literal (above range, it names no value and
    /// seeds no taint). That the pair is apart rests on the term layer, which routes an
    /// above-range term's pairs (`term::float_class`); this case is to be re-read where that
    /// routing lands.
    #[test]
    fn an_open_literal_taints_the_equations_its_element_may_overlap() {
        let name = |text: &str| crate::term::Name::from(text);
        let mint = "SortMInt{Sort8{}}";
        let open = overlapping(mint, "256p8", "255p8").value_claims_in_scope(CheckScope::All);
        assert!(open.tainted_symbols().contains(&name("c")), "{open:?}");
        let report = open
            .unjoined()
            .iter()
            .find(|pair| pair.reason == UnjoinedReason::OpenLiteral("256p8".to_owned()))
            .expect("the open equation is reported");
        assert!(report.withdrawn.contains(&name("c")), "{report:?}");
        for determined in [
            overlapping(mint, "1p8", "255p8"),
            overlapping("SortFloat{}", "1.0e400", "1.7976931348623157e308"),
        ] {
            let determined = determined.value_claims_in_scope(CheckScope::All);
            assert!(
                !determined.tainted_symbols().contains(&name("c")),
                "{determined:?}"
            );
        }
    }

    /// A request's open literal is refused unless the request is an execution's, which collects
    /// it as written. A Float request literal is no open literal and is admitted on every route:
    /// an `Infinity`, a tie and a nonzero value rounding to a zero (AM-8), and a literal above
    /// range, kept as its own term (float-literal-above-range).
    #[test]
    fn a_request_holding_an_open_literal_is_refused_outside_an_execution() {
        let definition = definition();
        for (source, literal) in [
            (r#"\dv{SortMInt{Sort8{}}}("0377p8")"#, "0377p8"),
            (r#"\dv{SortMInt{Sort8{}}}("256p8")"#, "256p8"),
        ] {
            let syntax = parse_pattern(source).unwrap();
            assert_eq!(
                definition.admit_unverified(&syntax, &[]).internalize_term(),
                Err(DefinitionError::OpenLiteral(literal.to_owned()))
            );
            let literals = RequestLiterals::new();
            definition
                .admit_unverified(&syntax, &[])
                .for_execution(&literals)
                .internalize_term()
                .unwrap();
            assert_eq!(literals.to_vec(), [Arc::<str>::from(literal)]);
        }
        for source in [
            r#"\dv{SortMInt{Sort8{}}}("255p8")"#,
            r#"\dv{SortFloat{}}("Infinity")"#,
            r#"\dv{SortFloat{}}("-Infinity")"#,
            r#"\dv{SortFloat{}}("9007199254740993")"#,
            r#"\dv{SortFloat{}}("1.0e400")"#,
            r#"\dv{SortFloat{}}("-1.0e-400")"#,
        ] {
            let syntax = parse_pattern(source).unwrap();
            let literals = RequestLiterals::new();
            assert!(
                definition
                    .admit_unverified(&syntax, &[])
                    .internalize_term()
                    .is_ok(),
                "{source}"
            );
            definition
                .admit_unverified(&syntax, &[])
                .for_execution(&literals)
                .internalize_term()
                .unwrap();
            assert!(literals.to_vec().is_empty(), "{source}");
        }
    }
}
