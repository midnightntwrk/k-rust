//! ENDCHECK step 1, part C: the validation set, run once. Each row is a (case, assignment,
//! answer) and gets one verdict:
//! - FALSIFIED: a model of the encoded theory where the answer is false;
//! - QUIET: the theory has a model up to the bound and no falsifier was found;
//! - VACUOUS: no model up to the bound (information only, not a pass);
//! - NOT CHECKABLE: the text or the assignment is outside what the engine encodes;
//! - UNKNOWN: Z3 stopped.
//!
//! A `nomodel` answer has no QUIET: its falsifier is the theory itself, so it is FALSIFIED or
//! VACUOUS. The answers are hard-coded from each case's end.toml and the hand-back labels
//! (draft-personal/k-semantics-core-2026-11), not read from end.toml.

use std::path::PathBuf;

use super::engine::{
    Answer, Budget, CtorMeaning, DvOutside, OverloadPick, Reading, TermsFinite, Text, Theory, ValueCount,
    Verdict,
};
use k_rust_kore::kore::{
    ast::{Pattern, Sentence},
    parser::{parse_definition, parse_pattern, parse_sentence},
};

const BOUND: usize = 6;
const TIMEOUT_MS: u32 = 120_000;

fn control_source(dir: &str) -> (String, String) {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls")
        .join(dir);
    let source = std::fs::read_to_string(base.join(format!("{dir}.kore"))).expect("control text");
    let start = std::fs::read_to_string(base.join("start.kore")).expect("control start");
    (source, start.trim().to_string())
}

/// Loads a text; a load error is NOT CHECKABLE.
fn load(source: &str, replace_last: Option<&str>) -> Result<Text, String> {
    let mut definition = parse_definition(source).map_err(|e| format!("parse: {e:?}"))?;
    let module = definition.modules.last_mut().expect("a module");
    if let Some(sentence) = replace_last {
        let old = module.sentences.pop().expect("a sentence");
        assert!(
            matches!(old, Sentence::Axiom { .. }),
            "the replaced sentence is an axiom"
        );
        module
            .sentences
            .push(parse_sentence(sentence).expect("replacement parses"));
    }
    let name = module.name.clone();
    Text::load(&definition, &name)
}

fn pat(text: &str) -> Pattern {
    parse_pattern(text).expect("pattern parses")
}

fn finals(patterns: &[&str]) -> Answer {
    Answer::Finals(patterns.iter().map(|p| pat(p)).collect())
}

/// One verdict, printed as a table row.
fn row(
    case: &str,
    text: &Result<Text, String>,
    start: &Pattern,
    answer: &Answer,
    reading: Reading,
) {
    let label = reading.label();
    let what = match answer {
        Answer::NoModel => "nomodel".to_string(),
        Answer::Empty(_) => "empty (refutation)".to_string(),
        Answer::Finals(f) => format!("finals x{}", f.len()),
    };
    let verdict = match text {
        Err(e) => format!("NOT CHECKABLE (load: {e})"),
        Ok(text) => {
            let mut extra = vec![start];
            match answer {
                Answer::Finals(f) => extra.extend(f.iter()),
                Answer::Empty(p) => extra.push(p),
                Answer::NoModel => {}
            }
            match Theory::new(text, reading, BOUND, &extra) {
                Err(e) => format!("NOT CHECKABLE (encode: {e})"),
                Ok(theory) => match theory.search(&z3::ast::Bool::from_bool(true), Budget::wall(TIMEOUT_MS)) {
                    Verdict::NoModelUpTo(n) => format!("VACUOUS (no model up to {n})"),
                    Verdict::Unknown(w) => format!("UNKNOWN (vacuity: {w})"),
                    Verdict::Model(m) if matches!(answer, Answer::NoModel) => {
                        format!("FALSIFIED\n{m}")
                    }
                    Verdict::Model(_) => match theory.negation(start, answer) {
                        Err(e) => format!("NOT CHECKABLE (answer: {e})"),
                        Ok(q) => match theory.search(&q, Budget::wall(TIMEOUT_MS)) {
                            Verdict::Model(m) => format!("FALSIFIED\n{m}"),
                            Verdict::NoModelUpTo(n) => {
                                format!("QUIET (a model exists; no falsifier up to {n})")
                            }
                            Verdict::Unknown(w) => format!("UNKNOWN (falsifier: {w})"),
                        },
                    },
                },
            }
        }
    };
    eprintln!("ROW | {case} | {label} | {what} | {verdict}");
}

fn with(f: impl FnOnce(&mut Reading)) -> Reading {
    let mut r = Reading::DECIDED;
    f(&mut r);
    r
}

const QC1: &str = r#"[]
module QC1
  sort SortS{} []
  symbol Lble{}() : SortS{} [constructor{}()]
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}())]
endmodule []
"#;

const QY1: &str = r#"[]
module QY1
  sort SortS{} []
  symbol Lble{}() : SortS{} [constructor{}()]
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblk{}(SortS{}) : SortS{} [constructor{}()]
  symbol Lblg{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}())]
endmodule []
"#;

const NJONE2: &str = r#"[]
module NJONE2
  sort SortD{} []
  sort SortS{} []
  symbol Lbla{}() : SortD{} []
  symbol Lblh{}() : SortD{} []
  symbol Lblf{}(SortD{}) : SortS{} [function{}()]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{} \or{SortD{}} (Lbla{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \equals{SortS{}, R} (Lblf{}(Lbla{}()), \bottom{SortS{}}()) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblf{}(Lblh{}())) []
endmodule []
"#;

#[test]
#[ignore = "research harness: ENDCHECK validation set"]
fn endcheck_validation_set() {
    let decided = Reading::DECIDED;
    let covered = with(|r| r.overload = OverloadPick::CoveredOnly);
    let one_step = with(|r| r.finite = TermsFinite::OneStep);
    let at_least = with(|r| r.value_count = ValueCount::AtLeastOne);
    let stated = with(|r| r.ctor = CtorMeaning::StatedLawsOnly);
    let no_conf = with(|r| r.ctor = CtorMeaning::NoConfusion);
    let for_sort = with(|r| r.ctor = CtorMeaning::ConstructorsForSort);

    // Controls with their main end and, where named, the pre-fix answer.
    let case = |dir: &str, rows: &[(Reading, Answer)]| {
        let (source, start) = control_source(dir);
        let text = load(&source, None);
        let start = pat(&start);
        for (reading, answer) in rows {
            row(dir, &text, &start, answer, *reading);
        }
    };
    // c4503: KCore's hand countermodel is under t400 at-least-one (KItem two elements).
    case(
        "c4503-listhole-nojunk-list-commute-nomodel",
        &[(decided, Answer::NoModel), (at_least, Answer::NoModel)],
    );
    // Klop (c5276): pre-KLOPREF answer finals [check(b())]; end nomodel {t836}.
    case(
        "c5276-tieprobe-klop-nonlinear-tie-rewrite-nomodel",
        &[
            (decided, Answer::NoModel),
            (decided, finals(&["Lblcheck{}(Lblb{}())"])),
            (stated, finals(&["Lblcheck{}(Lblb{}())"])),
            (one_step, finals(&["Lblcheck{}(Lblb{}())"])),
        ],
    );
    // c5298 and its c5232 form: pre-REACH answer finals [start]; end open t407, default nomodel.
    for dir in [
        "c5298-reach-membership-collapse-nomodel",
        "c5232-linvleft-unreached-sort-variables-one-way-nomodel",
    ] {
        let start = "top{}(inj{SortInt{}, SortExp{}}(one{}()))";
        case(
            dir,
            &[
                (decided, Answer::NoModel),
                (decided, finals(&[start])),
                (covered, finals(&[start])),
                (covered, finals(&["fin{}()"])),
            ],
        );
    }
    // c5101: end nomodel {t401, t836}; before T400UNNAME {t400, t401, t836} with t400 open.
    case(
        "c5101-probe2-onto-c-unvalued",
        &[(decided, Answer::NoModel), (at_least, Answer::NoModel)],
    );
    // c125, c1753, c171: default nomodel {t710} under generated; one-step has models.
    for dir in [
        "c125-kdefaults-t396-unit-one-way",
        "c1753-kdt396-t396-function-side",
        "c171-nomodel-t396-unit-near-miss",
    ] {
        case(
            dir,
            &[(decided, Answer::NoModel), (one_step, Answer::NoModel)],
        );
    }
    // c5325: default nomodel {t396, t836}, strict open t396.
    case(
        "c5325-probec3-t396-nojunk-fn-apart-nomodel",
        &[
            (decided, Answer::NoModel),
            (stated, Answer::NoModel),
            (no_conf, Answer::NoModel),
            (at_least, Answer::NoModel),
        ],
    );
    // c5325 with \not\equals in place of \not\and (KCore, kcore.md:378): its no model needs c's
    // at-most part, so t400 at-least-one has a model.
    {
        let (source, start) = control_source("c5325-probec3-t396-nojunk-fn-apart-nomodel");
        let text = load(
            &source,
            Some(r"axiom{R} \not{R} (\equals{SortS{}, R} (Lblc{}(), Lblf{}())) []"),
        );
        let start = pat(&start);
        for reading in [decided, at_least] {
            row(
                "c5325 \\not\\equals variant",
                &text,
                &start,
                &Answer::NoModel,
                reading,
            );
        }
    }
    // c5327: default nomodel {t396, t836} under t815 no-sentence; strict open t815.
    case(
        "c5327-probec3-nojunk-bare-dv-kept-nomodel",
        &[
            (decided, Answer::NoModel),
            (
                with(|r| r.dv_outside = DvOutside::NotValid),
                Answer::NoModel,
            ),
        ],
    );
    // Q-C1: the cycle X = c(X, a) at a unit symbol, refuted before KCore's self-correction;
    // countermodel {e, a}, c(a, a) = a.
    {
        let text = load(QC1, None);
        let cycle = pat(
            r"\exists{SortS{}}(X:SortS{}, \and{SortS{}}(X:SortS{}, Lblc{}(X:SortS{}, Lbla{}())))",
        );
        for reading in [decided, for_sort] {
            row(
                "Q-C1",
                &text,
                &cycle,
                &Answer::Empty(cycle.clone()),
                reading,
            );
        }
    }
    // Q-Y1: Y = k(Y) refuted while g carries unit{}(e()); KCore's countermodel is infinite.
    {
        let text = load(QY1, None);
        let cycle =
            pat(r"\exists{SortS{}}(Y:SortS{}, \and{SortS{}}(Y:SortS{}, Lblk{}(Y:SortS{})))");
        for reading in [decided, one_step] {
            row(
                "Q-Y1",
                &text,
                &cycle,
                &Answer::Empty(cycle.clone()),
                reading,
            );
        }
    }
    // NJONE-2's rewrite-RHS counterexample: end finals [] (t03 applied-blocks), not nomodel.
    {
        let text = load(NJONE2, None);
        let start = pat("Lblgo{}()");
        row("NJONE-2", &text, &start, &Answer::NoModel, decided);
        row("NJONE-2", &text, &start, &Answer::Finals(vec![]), decided);
    }
    // QUIET controls: right ends whose theory has a finite model.
    case(
        "c447-inj-ctor-idem",
        &[(
            decided,
            finals(&[
                r"\and{SortT{}}(Lblc{}(Lbld{}(), Lbld{}()), \not{SortT{}}(inj{SortS{}, SortT{}}(Lbla{}())))",
                r"\and{SortT{}}(Lbld{}(), \ceil{SortT{}, SortT{}}(\and{SortT{}}(Lblc{}(Lbld{}(), Lbld{}()), inj{SortS{}, SortT{}}(Lbla{}()))))",
            ]),
        )],
    );
    case(
        "c4955-ovlfix3-mirror-other-member-equated-nomodel",
        &[(covered, finals(&["fin{}()"]))],
    );
    case(
        "c4958-ovlfix5-uncovered-member-equated-nomodel",
        &[(covered, finals(&["fin{}()"]))],
    );
}

/// A reading block's document runs the points its readings do not name at their decided
/// defaults, so the points the strict block leaves open are held there (not varied as must-hold),
/// in whichever order the blocks are written; default_end still varies them as open evidence.
#[test]
fn reading_blocks_hold_the_strict_open_points() {
    let registry = super::sweep::Registry::load();
    let src = r#"
module = "M"
argument = "a"

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ['Lbld{}()']

[[end]]
open = ["kk:t400-ctor-functional", "kk:t843-float-root-inexact"]

[default_end]
defaults = { constructor-term-value-count = "one-value" }
finals = ['Lbld{}()']
"#;
    let spec = super::sweep::read_spec(src, &registry).expect("spec");
    let block = spec
        .decided
        .iter()
        .find(|d| d.label.contains("readings="))
        .expect("the reading block");
    assert!(block.fixed.contains(&super::sweep::Point::Blocks));
    assert!(block.fixed.contains(&super::sweep::Point::ValueCount));
    assert!(block.fixed.contains(&super::sweep::Point::FloatRootInexact));
    assert!(!block.fixed.contains(&super::sweep::Point::Ctor));
    let default = spec
        .decided
        .iter()
        .find(|d| d.label.starts_with("default_end"))
        .expect("default_end");
    assert!(!default.fixed.contains(&super::sweep::Point::FloatRootInexact));
    assert_eq!(default.open.len(), 2);
}
