//! Proof semantics on the KORE krust compiles, checked in-process.
//!
//! What a claim's proof concludes is the backend's contract: the prover's result for a claim of a
//! compiled definition. `cli.rs` checks how `krust kprove` reports these results (verdict lines,
//! exit status) on the same definitions (`support/proof_sources.rs`); the tests here compile each
//! definition as `kprove` does and ask the backend for the result directly, so a change to what
//! the prover concludes fails here, in the backend's terms, and not only through the rendering.
//! The prover decides the implications these results rest on with the backend's Z3 solver
//! (`z3-inference`), as `kprove` does; without it they are not decided.

#![cfg(feature = "z3-inference")]

use k_rust::{
    backend::{Backend, BackendOptions, KoreProofResult, ProofLeafOutcomeOutput, ProveRequest},
    builtin::embedded,
    definition::CheckMode,
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    kore::{ast::Pattern, printer::Printer},
    outer::{LoadOptions, ResolvedSource, load_with_options},
};

#[path = "support/wire_answers.rs"]
mod wire_answers;
use wire_answers::WireAnswers;

#[path = "support/proof_sources.rs"]
mod proof_sources;
#[path = "support/undefined_successor.rs"]
mod undefined_successor;
use proof_sources::{
    ANYWHERE_OVERLOAD_REMAINDER, DEFPROBE, DEFPROBE_REFUSED_SPEC, DEFPROBE_SPEC,
    LATER_BINDING_KEPT, LATER_BINDING_RECOVERED, LATER_BINDING_RULE, LET_PARTIAL_CONDITION,
    NEGATIVE_POWER, TERM_READ_AS_PREDICATE_CLAIMS, UNDEFINED_STEP,
};

/// The KORE of `source` compiled for proving `spec` against `definition`, as `kprove` compiles a
/// source: the prelude, the Rust backend's module selection, and claims all-path by default.
fn compile(source: &str, spec: &str, definition: &str) -> String {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("spec.k", source),
        spec,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            configuration_module: Some(definition.to_owned()),
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Rust,
            default_claims_to_all_path: true,
            check_mode: CheckMode::Proof {
                definition_module: definition.to_owned(),
            },
            ..CompileOptions::default()
        },
    )
    .unwrap()
    .definition_kore
}

/// The prover's result for the claim `claim` (a label or `#index`) of `spec`.
fn prove(kore: &str, spec: &str, claim: &str, request: ProveRequest) -> KoreProofResult {
    prove_with(kore, spec, claim, request, BackendOptions::DEFAULT)
}

fn prove_with(
    kore: &str,
    spec: &str,
    claim: &str,
    request: ProveRequest,
    options: BackendOptions,
) -> KoreProofResult {
    let mut backend = Backend::new(kore, spec, options).unwrap();
    backend
        .prove_kore(ProveRequest {
            claim: Some(claim.to_owned()),
            ..request
        })
        .unwrap_or_else(|error| panic!("{claim}: {error:?}"))
}

fn leaf_text(result: &KoreProofResult) -> Vec<String> {
    result
        .leaves
        .iter()
        .map(|leaf| Printer::compact().print_pattern(&leaf.state.clone()))
        .collect()
}

/// Collection cells whose claims write a bare `Bag` variable as a side of a rewrite in the
/// collection's parent cell.
const BARE_BAG_SIDE: &str = r#"
module BARE-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= mk(Int) | clr()
  syntax Pgm ::= Cmd | Cmd ";" Pgm
endmodule

module BARE
  imports BARE-SYNTAX
  imports INT
  configuration
    <T>
      <k> $PGM:Pgm </k>
      <rs> <r multiplicity="*" type="$TYPE"> <rid> 0 </rid> </r> </rs>
    </T>

  rule <k> C:Cmd ; P:Pgm => C ~> P ... </k>
  rule <k> mk(I) => .K ... </k> <rs> (.Bag => <r> <rid> I </rid> </r>) ... </rs>
  rule <k> clr() => .K ... </k> <rs> (_:Bag => .Bag) </rs>
endmodule

module BARE-SPEC
  imports BARE
  claim [any]: <k> mk(1) => .K ... </k> <rs> (L:Bag => ?A:Bag) </rs>
  claim [any-bare]: <k> mk(1) => .K ... </k> <rs> L:Bag => ?A:Bag </rs>
  claim [cleared]: <k> mk(1) ; clr() => .K ... </k> <rs> L:Bag => .Bag </rs>
  claim [item-first]: <k> mk(1) => .K ... </k> <rs> (L:Bag => <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [item-between]: <k> mk(1) => .K ... </k> <rs> (L:Bag => ?A:Bag <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [item-last]: <k> mk(1) => .K ... </k> <rs> (L:Bag => ?A:Bag <r> <rid> 1 </rid> </r>) </rs>
endmodule
"#;

/// A rewrite at the body of a collection's parent cell, whose sides are cells, `Bag` variables
/// or both, is a rewrite of `Bag`, the sort of a cell body: a side that is only a `Bag`
/// variable is no exception, in a rule (`clr`) and in a claim, parenthesized or as the whole
/// body. The claims are then decided by what they state. `mk` puts its item first in the list,
/// so the state is `<r> 1 </r> L` and the destinations that place the item first (`any`, the
/// existential being that state; `item-first`; `item-between` with `?A` empty) hold of every
/// `L`, while `item-last` holds of none but the empty `L` and is not proven. In a set or a map
/// the item is found without positions, so `item-last` holds as well; there `mk` has no
/// successor where `L` already holds its item, a branch these claims accept as vacuous.
#[test]
fn a_bare_bag_variable_is_a_side_of_a_cell_body_rewrite() {
    let status = |kore: &str, claim: &str| {
        prove(
            kore,
            "BARE-SPEC",
            &format!("BARE-SPEC.{claim}"),
            ProveRequest::default(),
        )
        .status
    };
    let list = compile(&BARE_BAG_SIDE.replace("$TYPE", "List"), "BARE-SPEC", "BARE");
    for claim in ["any", "any-bare", "cleared", "item-first", "item-between"] {
        assert_eq!(status(&list, claim), "proven", "List {claim}");
    }
    assert_ne!(status(&list, "item-last"), "proven", "List item-last");
    for collection in ["Set", "Map"] {
        let kore = compile(
            &BARE_BAG_SIDE.replace("$TYPE", collection),
            "BARE-SPEC",
            "BARE",
        );
        let vacuous = ProveRequest {
            allow_vacuous: true,
            ..ProveRequest::default()
        };
        for claim in ["any", "any-bare", "cleared", "item-first", "item-last"] {
            let result = prove(
                &kore,
                "BARE-SPEC",
                &format!("BARE-SPEC.{claim}"),
                vacuous.clone(),
            );
            assert_eq!(result.status, "proven", "{collection} {claim}");
        }
    }
}

/// A lower-priority rule applies to the remainder of a step as the remainder simplifies, not to
/// the step's subject: the priority-10 rule covers `N <= 0`, and on the remainder `N > 0` the
/// anywhere equation turns `app(N, 0)` into `c(N)`, which the `c` rule rewrites. So the claim
/// is proven in three states whether the overloaded item heads `<k>` or follows another item.
#[test]
fn a_lower_priority_rule_applies_to_the_simplified_remainder() {
    for next in ["", "mark() ~>"] {
        let kore = compile(
            &ANYWHERE_OVERLOAD_REMAINDER.replace("$NEXT", next),
            "OVL-SPEC",
            "OVL",
        );
        let result = prove(&kore, "OVL-SPEC", "#0", ProveRequest::default());
        // Re-recorded (OVLCLEAN, k-rust-a8's ruling of 2026-12-04), as `krust kprove`'s pin in
        // cli.rs: the family {app:Val, app:Exp} is not clean (the anywhere equation equates
        // `app(X, _)` with the constructor term `c(X)`), so kk:t407's point is asked with no
        // reading and the claim is indeterminate: sound, though true in every model.
        // TODO(OVLCLEAN-3): see cli.rs `kprove_selects_lower_priority_rules_for_the_simplified_remainder`.
        assert_eq!(
            (
                result.status.as_str(),
                result.explored_states,
                result.unexplored_states
            ),
            (
                if next.is_empty() {
                    "indeterminate"
                } else {
                    "proven"
                },
                3,
                0
            ),
            "next item {next:?}: {result:?}"
        );
    }
}

/// The rule binds `X` only in a later argument (`c(X, Y)` is matched against `f(A)`, which no
/// equation evaluates), so the step's condition over `X` is stated under the binding the match
/// leaves, and the claim fails on a `bar` leaf that names no rule variable and no existential.
/// A trusted lemma whose condition is over a variable a set element binds later applies only
/// where the condition holds of the bound value: each lemma is proven, and each main claim,
/// false at `A = 0`, is disproved by a stuck leaf.
#[test]
fn a_claim_condition_over_a_later_binding_is_stated_under_it() {
    for (source, module) in [
        (LATER_BINDING_KEPT, "LEMMAKEPT"),
        (LATER_BINDING_RECOVERED, "LEMMADEF"),
    ] {
        let spec = format!("{module}-SPEC");
        let kore = compile(source, &spec, module);
        let status = |claim: &str| {
            prove(
                &kore,
                &spec,
                &format!("{spec}.{claim}"),
                ProveRequest::default(),
            )
        };
        assert_eq!(status("lemma").status, "proven", "{module}");
        let main = status("main");
        assert_eq!(main.status, "disproved", "{module}: {main:?}");
        assert!(
            main.leaves
                .iter()
                .any(|leaf| leaf.outcome == ProofLeafOutcomeOutput::Stuck),
            "{module}: {main:?}"
        );
    }
}

#[test]
fn a_rule_condition_over_a_later_binding_is_stated_under_it() {
    let kore = compile(LATER_BINDING_RULE, "RULESOLVED-SPEC", "RULESOLVED");
    let result = prove(
        &kore,
        "RULESOLVED-SPEC",
        "RULESOLVED-SPEC.main",
        ProveRequest {
            max_counterexamples: 5,
            ..ProveRequest::default()
        },
    );
    assert_eq!(result.status, "failed", "{result:?}");
    let leaves = leaf_text(&result).join("\n");
    assert!(leaves.contains("Lblbar"), "{leaves}");
    assert!(!leaves.contains("RuleVar"), "{leaves}");
    assert!(!leaves.contains(r"\exists"), "{leaves}");
}

/// `10 /Int A` is undefined at `A = 0`, where the ground claim is disproved, so the symbolic
/// claim, which holds for every instance, is not proven, whether the division is bound by
/// `#let` or not.
#[test]
fn a_let_bound_partial_condition_keeps_its_definedness() {
    for (case, condition) in [
        ("plain", "10 /Int A <=Int 10 /Int A"),
        (
            "let",
            "(#let Y = A #in 10 /Int Y) <=Int (#let Y = A #in 10 /Int Y)",
        ),
    ] {
        let kore = compile(
            &LET_PARTIAL_CONDITION.replace("$CONDITION", condition),
            "LETDIV-SPEC",
            "LETDIV",
        );
        let status =
            |claim: &str| prove(&kore, "LETDIV-SPEC", claim, ProveRequest::default()).status;
        assert_ne!(status("LETDIV-SPEC.symbolic"), "proven", "{case}");
        assert_eq!(status("LETDIV-SPEC.ground"), "disproved", "{case}");
    }
}

/// A claim holds for every instance of its left-hand side, so a symbolic claim is not proven
/// while one of its instances ends in an undefined step (`apart(0, 0)`, whose `ensures` fails),
/// and allowing vacuous results accepts every claim. An instance a sibling rule takes to a
/// defined result (`cover`) and an `ensures` that always has a witness (`fresh`) leave no
/// undefined step. One-path, the instances where a rule applies but its result is undefined go to
/// the later rules of the same priority (`cover`, `skip` proven), never to a lower priority
/// (`low` fails), and fail where no rule of the priority gives a defined result (`pick`).
#[test]
fn a_claim_fails_on_the_instances_a_rule_leaves_undefined() {
    let kore = compile(UNDEFINED_STEP, "UNDEF-SPEC", "UNDEF");
    let status = |claim: &str, allow_vacuous: bool| {
        prove(
            &kore,
            "UNDEF-SPEC",
            &format!("UNDEF-SPEC.{claim}"),
            ProveRequest {
                allow_vacuous,
                ..ProveRequest::default()
            },
        )
    };
    for claim in [
        "sym", "gnd", "sym-one", "pick", "pick-one", "low-one", "low",
    ] {
        let result = status(claim, false);
        assert_eq!(result.status, "failed", "{claim}: {result:?}");
        assert!(
            result
                .leaves
                .iter()
                .any(|leaf| leaf.outcome == ProofLeafOutcomeOutput::Trivial),
            "{claim}: {result:?}"
        );
        let allowed = status(claim, true);
        assert_eq!(allowed.status, "proven", "{claim} allowing vacuous results");
        assert!(
            allowed.leaves.iter().any(|leaf| leaf.vacuous),
            "{claim}: {allowed:?}"
        );
        assert!(
            allowed
                .leaves
                .iter()
                .filter(|leaf| leaf.vacuous)
                .all(|leaf| leaf.outcome == ProofLeafOutcomeOutput::Proven && !leaf.certified)
        );
    }
    for claim in [
        "defined",
        "cover",
        "fresh",
        "fresh-one",
        "cover-one",
        "skip-one",
        "skip",
    ] {
        assert_eq!(status(claim, false).status, "proven", "{claim}");
    }
}

/// `3 ^%Int B 7` is undefined for every negative `B` (no integer is `3 ^Int B`), so `gm(B)` takes
/// the `owise` rule there: the claim that it reaches `yes` for every negative `B` is not proven,
/// whatever value a solver's own power gives, and the claim that `-1` reaches `no` is.
#[test]
fn a_power_no_integer_is_the_value_of_proves_nothing() {
    let kore = compile(NEGATIVE_POWER, "NEGPOW-SPEC", "NEGPOW");
    let status = |claim: &str| prove(&kore, "NEGPOW-SPEC", claim, ProveRequest::default()).status;
    assert_ne!(status("NEGPOW-SPEC.negative"), "proven");
    assert_eq!(status("NEGPOW-SPEC.minus-one"), "proven");
}

/// An opcode decoder in the shape of an instruction table: a literal row, a row guarded by bit
/// ranges joined with `andThenBool`, and an `owise` row.
const BIT_DECODE: &str = r#"
module BITDEC
  imports INT
  imports BOOL
  configuration <k> $PGM:Pgm </k>
  syntax Pgm ::= decodeOf(Int)
  syntax Instr ::= "halt" | "inc" Int | "unknown" Int
  syntax Instr ::= decode(Int) [function, total]
  rule decode(118) => halt
  rule decode(Op) => inc bitRangeInt(Op, 3, 3)
    requires Op >=Int 0 andThenBool Op <Int 256
      andThenBool bitRangeInt(Op, 6, 2) ==Int 0 andThenBool bitRangeInt(Op, 0, 3) ==Int 4
  rule decode(Op) => unknown Op [owise]
  rule <k> decodeOf(Op) => decode(Op) ... </k>
endmodule
module BITDEC-SPEC
  imports BITDEC
  claim [inc-reordered]: <k> decodeOf(Op) => inc ?Y:Int ... </k>
    requires bitRangeInt(Op, 0, 3) ==Int 4 andThenBool bitRangeInt(Op, 6, 2) ==Int 0
      andThenBool Op >=Int 0 andThenBool Op <Int 256
  claim [inc-arith]: <k> decodeOf(Op) => inc ?Y:Int ... </k>
    requires Op >=Int 0 andBool Op <Int 64 andBool Op modInt 8 ==Int 4
  claim [unknown-high]: <k> decodeOf(Op) => unknown Op ... </k> requires Op >=Int 256
  claim [unknown-negative]: <k> decodeOf(Op) => unknown Op ... </k> requires Op <Int 0
  claim [halt-or-inc]: <k> decodeOf(Op) => inc ?Y:Int ... </k> requires Op ==Int 118
endmodule
"#;

/// Claims over a symbolic opcode decided by [`BIT_DECODE`]'s table. The guarded row applies
/// where the claim states its guard in another order (its `andThenBool` conjuncts are facts
/// one by one) and where the claim states it arithmetically (`bitRangeInt` and `>>Int` by
/// literal amounts are integer division and remainder by powers of two to the solver). The
/// `owise` row applies where the path condition refutes the literal row as well as the guard,
/// above the table's range and below it. The literal row decides opcode 118, so `halt-or-inc`
/// is not proven.
#[test]
fn a_symbolic_opcode_is_decided_by_bit_range_guards_and_literal_rows() {
    let kore = compile(BIT_DECODE, "BITDEC-SPEC", "BITDEC");
    let status = |claim: &str| {
        prove(
            &kore,
            "BITDEC-SPEC",
            &format!("BITDEC-SPEC.{claim}"),
            ProveRequest::default(),
        )
        .status
    };
    let proven = [
        "inc-reordered",
        "inc-arith",
        "unknown-high",
        "unknown-negative",
    ];
    let statuses = proven.map(|claim| (claim, status(claim)));
    assert_eq!(statuses, proven.map(|claim| (claim, "proven".to_owned())));
    assert_ne!(status("halt-or-inc"), "proven");
}

/// `JUMPI` on `bool2Word(X <Int 0)` branches on the sign of `X`. The claim whose target `<pc>`
/// is the `#if` of that condition is proven, with or without a lemma about `bool2Word`, and each
/// claim that fixes one target `<pc>` fails on the other branch: `bool2Word` has no solver
/// translation, so the failing leaf is non-empty only modulo that abstraction and the claim
/// fails without being disproved.
#[test]
fn an_implication_through_an_untranslated_function_splits_on_its_condition() {
    const ITE: &str = include_str!("fixtures/reference/implication/ite-bug/ite-bug.k");
    const ITE_NO_LEMMA: &str =
        include_str!("fixtures/reference/implication/ite-bug/nolemma/ite-bug.k");
    let cases = [
        (
            ITE,
            include_str!("fixtures/reference/implication/ite-bug/passing-spec.k"),
            "PASSING-SPEC",
            "proven",
        ),
        (
            ITE,
            include_str!("fixtures/reference/implication/ite-bug/failing-1-spec.k"),
            "FAILING-1-SPEC",
            "failed",
        ),
        (
            ITE,
            include_str!("fixtures/reference/implication/ite-bug/failing-2-spec.k"),
            "FAILING-2-SPEC",
            "failed",
        ),
        (
            ITE_NO_LEMMA,
            include_str!("fixtures/reference/implication/ite-bug/nolemma/passing-spec.k"),
            "PASSING-SPEC",
            "proven",
        ),
    ];
    for (definition, spec_text, spec, status) in cases {
        let kore = compile(&format!("{definition}\n{spec_text}"), spec, "ITE-BUG");
        let result = prove(
            &kore,
            spec,
            "#0",
            ProveRequest {
                max_depth: Some(10),
                ..ProveRequest::default()
            },
        );
        assert_eq!(result.status, status, "{spec}: {result:?}");
    }
}

/// Cells `<r>` of a `multiplicity="*"` collection of type `$TYPE`, which `mk` adds at the front of
/// a list and `mkBack` at its back. The claims' right sides place an instance between parts of
/// the collection (`?A <r> … </r> ?C`), or before one part (`one`, `one-rest`, `absent`).
const COLLECTION_CELL_ITEM_ANYWHERE: &str = r#"
module LCELL-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= mk(Int) | mkBack(Int)
  syntax Pgm ::= Cmd | Cmd ";" Pgm
endmodule

module LCELL
  imports LCELL-SYNTAX
  imports INT
  configuration
    <T>
      <k> $PGM:Pgm </k>
      <rs> <r multiplicity="*" type="$TYPE"> <rid> 0 </rid> </r> </rs>
    </T>

  rule <k> C:Cmd ; P:Pgm => C ~> P ... </k>
  rule <k> mk(I) => .K ... </k> <rs> (.Bag => <r> <rid> I </rid> </r>) ... </rs>
  rule <k> mkBack(I) => .K ... </k> <rs> B:Bag (.Bag => <r> <rid> I </rid> </r>) </rs>
endmodule

module LCELL-SPEC
  imports LCELL
  imports BOOL
  claim [one]: <k> mk(1) => .K ... </k> <rs> (<r> <rid> 0 </rid> </r> L:Bag => <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [front]: <k> mk(1) => .K ... </k> <rs> (<r> <rid> 0 </rid> </r> L:Bag => ?A:Bag <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [middle-concrete]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 2 </rid> </r> ?C:Bag) </rs>
  claim [after-segment]: <k> mkBack(5) => .K ... </k> <rs> (<r> <rid> 0 </rid> </r> L:Bag => ?A:Bag <r> <rid> 5 </rid> </r> ?C:Bag) </rs>
  claim [before-segment]: <k> mk(7) ; mkBack(5) => .K ... </k> <rs> (<r> <rid> 0 </rid> </r> L:Bag => ?A:Bag <r> <rid> 0 </rid> </r> ?C:Bag) </rs>
  claim [two-items]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 3 </rid> </r> ?B:Bag <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [absent-closed]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
  claim [absent-open]: <k> mk(2) => .K ... </k> <rs> (<r> <rid> 0 </rid> </r> L:Bag => ?A:Bag <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
  claim [wrong-order]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 1 </rid> </r> ?B:Bag <r> <rid> 3 </rid> </r> ?C:Bag) </rs>
  claim [symbolic-item]: <k> mk(N:Int) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 5 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6
  claim [one-rest]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 2 </rid> </r> ?C:Bag) </rs>
  claim [absent]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
endmodule
"#;

/// A list is a finite sequence and concatenation is associative, so `?A <r> X </r> ?C` denotes
/// the lists that hold `<r> X </r>` anywhere: a final list that holds it at a known position is
/// one of them, whatever the opaque part `L` beside it is (`front`, `after-segment`,
/// `before-segment`), and two items are found in their written order (`two-items`). Every
/// element of a list without a part is at a known position, so an item at none of them
/// (`absent-closed`) and two items in the other order (`wrong-order`) disprove those claims,
/// while an item absent from the known items may be in `L` (`absent-open`), which leaves that
/// claim unproven. A state item that may be the destination's item keeps its position, and the
/// claim's condition decides it (`symbolic-item`: `N` is `5`, though not written so). In a set
/// or a map, where an item beside a part is decided without positions, an instance with a part
/// (`one-rest`) is found and an absent one is not.
#[test]
fn a_claim_finds_a_collection_cell_instance_between_two_parts_at_any_position() {
    let status = |kore: &str, claim: &str| {
        prove(
            kore,
            "LCELL-SPEC",
            &format!("LCELL-SPEC.{claim}"),
            ProveRequest::default(),
        )
        .status
    };
    let list = compile(
        &COLLECTION_CELL_ITEM_ANYWHERE.replace("$TYPE", "List"),
        "LCELL-SPEC",
        "LCELL",
    );
    for claim in [
        "one",
        "front",
        "middle-concrete",
        "after-segment",
        "before-segment",
        "two-items",
        "symbolic-item",
    ] {
        assert_eq!(status(&list, claim), "proven", "List {claim}");
    }
    for claim in ["absent-closed", "wrong-order"] {
        assert_eq!(status(&list, claim), "disproved", "List {claim}");
    }
    // Not disproved either: `L` may hold the instance.
    assert_eq!(status(&list, "absent-open"), "failed", "List absent-open");

    for collection in ["Set", "Map"] {
        let kore = compile(
            &COLLECTION_CELL_ITEM_ANYWHERE.replace("$TYPE", collection),
            "LCELL-SPEC",
            "LCELL",
        );
        assert_eq!(status(&kore, "one-rest"), "proven", "{collection} one-rest");
        assert_ne!(status(&kore, "absent"), "proven", "{collection} absent");
    }
}

/// Claims over the collection of [`COLLECTION_CELL_ITEM_ANYWHERE`] (its definition, with this
/// spec module) whose destinations place 0 to 3 items beside two or three existential parts;
/// `mk(2) ; mk(3)` takes `<r> 1 </r>` to the instances 1, 2 and 3. The `absent-` claims name an
/// instance 9 that is not among them.
const AC_FRAMES_SPEC: &str = r#"
module AC-SPEC
  imports LCELL
  claim [none-two]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag ?C:Bag) </rs>
  claim [none-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag ?B:Bag ?C:Bag) </rs>
  claim [one-two]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 2 </rid> </r> ?C:Bag) </rs>
  claim [one-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 2 </rid> </r> ?B:Bag ?C:Bag) </rs>
  claim [two-two]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 3 </rid> </r> ?A:Bag <r> <rid> 1 </rid> </r> ?C:Bag) </rs>
  claim [two-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 1 </rid> </r> ?B:Bag <r> <rid> 3 </rid> </r> ?C:Bag) </rs>
  claim [three-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 3 </rid> </r> <r> <rid> 1 </rid> </r> ?B:Bag <r> <rid> 2 </rid> </r> ?C:Bag) </rs>
  claim [absent-one-two]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
  claim [absent-one-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 9 </rid> </r> ?B:Bag ?C:Bag) </rs>
  claim [absent-two-two]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 3 </rid> </r> ?A:Bag <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
  claim [absent-two-three]: <k> mk(2) ; mk(3) => .K ... </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 2 </rid> </r> ?B:Bag <r> <rid> 9 </rid> </r> ?C:Bag) </rs>
endmodule
"#;

/// Set and map concatenation is associative and commutative with the empty collection as unit,
/// so existential parts beside a set's or a map's items that occur nowhere else stand together
/// for their union, which is one part: any collection disjoint from the items. A destination
/// with two or three such parts and 0 to 3 items therefore holds exactly when its items are
/// instances of the final state, in any order (`two-three` writes 1 before 3), with any split of
/// the other instances between the parts as witness, all of them empty where every instance is
/// an item (`three-three`). An item that is no instance (`absent-`)
/// still leaves its claim unproven.
#[test]
fn existential_parts_beside_set_or_map_items_are_one_part() {
    let definition = &COLLECTION_CELL_ITEM_ANYWHERE[..COLLECTION_CELL_ITEM_ANYWHERE
        .find("module LCELL-SPEC")
        .unwrap()];
    for collection in ["Set", "Map"] {
        let kore = compile(
            &format!("{definition}{AC_FRAMES_SPEC}").replace("$TYPE", collection),
            "AC-SPEC",
            "LCELL",
        );
        let status = |claim: &str| {
            prove(
                &kore,
                "AC-SPEC",
                &format!("AC-SPEC.{claim}"),
                ProveRequest::default(),
            )
            .status
        };
        for claim in [
            "none-two",
            "none-three",
            "one-two",
            "one-three",
            "two-two",
            "two-three",
            "three-three",
        ] {
            assert_eq!(status(claim), "proven", "{collection} {claim}");
        }
        for claim in [
            "absent-one-two",
            "absent-one-three",
            "absent-two-two",
            "absent-two-three",
        ] {
            assert_ne!(status(claim), "proven", "{collection} {claim}");
        }
    }
}

/// A set `<s>` and a map `<m>` that `add` fills, and a set `<u>`, a map `<n>` and an integer `<c>`
/// beside them that no rule changes. The `-bound` claims name a part of `<s>` or `<m>` in `<u>`
/// or `<n>` too, the `-constrained` claims in their `ensures`, the `-sized` claims in a function
/// application in `<c>`.
const AC_FRAMES_ELSEWHERE: &str = r#"
module PAC-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= add(Int)
  syntax Pgm ::= Cmd | Cmd ";" Pgm
endmodule

module PAC
  imports PAC-SYNTAX
  imports INT
  imports SET
  imports MAP
  imports BOOL
  configuration <T> <k> $PGM:Pgm </k> <s> .Set </s> <u> .Set </u> <m> .Map </m> <n> .Map </n> <c> 1 </c> </T>
  rule <k> C:Cmd ; P:Pgm => C ~> P ... </k>
  rule <k> add(I) => .K ... </k> <s> S => S SetItem(I) </s> <m> M => M[I <- I] </m> requires notBool I in S
endmodule

module PAC-SPEC
  imports PAC
  claim [set-none]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?A:Set ?C:Set </s> <m> .Map => ?M:Map </m>
  claim [set-free]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?A:Set SetItem(2) ?C:Set </s> <m> .Map => ?M:Map </m>
  claim [set-bound]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?A:Set SetItem(2) ?C:Set </s> <m> .Map => ?M:Map </m> <u> SetItem(9) => ?C </u>
  claim [set-constrained]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?A:Set SetItem(2) ?C:Set </s> <m> .Map => ?M:Map </m> ensures 1 in ?C
  claim [map-none]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map ?B:Map ?C:Map </m>
  claim [map-free]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 2 |-> 2 ?C:Map </m>
  claim [map-bound]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 2 |-> 2 ?C:Map </m> <n> 9 |-> 9 => ?C </n>
  claim [map-constrained]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 2 |-> 2 ?C:Map </m> ensures 1 in_keys(?C)
  claim [set-sized]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?A:Set SetItem(2) ?C:Set </s> <m> .Map => ?M:Map </m> <c> 1 => size(?C) </c>
  claim [map-sized]: <k> add(1) ; add(2) ; add(3) => .K ... </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 2 |-> 2 ?C:Map </m> <c> 1 => size(?C) </c>
endmodule
"#;

/// Parts are one part only when the destination states nothing else of them. A part that the
/// destination also names elsewhere is not free to take the whole remainder: in `-bound` it is
/// `<u>`'s or `<n>`'s `9`, which no split of 1 and 3 holds, so the claim is not proven; in
/// `-constrained` it must hold 1, which the split with 1 in it does, so the claim holds and is
/// not disproved (no split is tried, so it is left unproven); in `-sized` it must have one
/// element, which the split with 1 or 3 alone in it has, so that claim holds and is not disproved
/// either. The parts of a plain set or map value with no item, or beside one, are one part as in
/// a cell collection.
#[test]
fn a_part_named_elsewhere_in_the_destination_is_not_merged() {
    let kore = compile(AC_FRAMES_ELSEWHERE, "PAC-SPEC", "PAC");
    let status = |claim: &str| {
        prove(
            &kore,
            "PAC-SPEC",
            &format!("PAC-SPEC.{claim}"),
            ProveRequest::default(),
        )
        .status
    };
    for claim in ["set-none", "set-free", "map-none", "map-free"] {
        assert_eq!(status(claim), "proven", "{claim}");
    }
    for claim in ["set-bound", "map-bound"] {
        assert_ne!(status(claim), "proven", "{claim}");
    }
    for claim in [
        "set-constrained",
        "map-constrained",
        "set-sized",
        "map-sized",
    ] {
        assert_eq!(status(claim), "failed", "{claim}");
    }
}

/// Claims over the collection of [`COLLECTION_CELL_ITEM_ANYWHERE`] (its definition, with this
/// spec module) whose new instances have a symbolic identifier: `N` in (4, 6) is 5 alone, and
/// `M` in (6, 8) is 7 alone.
const AC_SYMBOLIC_SPEC: &str = r#"
module ACS-SPEC
  imports LCELL
  imports BOOL
  claim [sym-one]: <k> mk(N:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 5 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6
  claim [sym-two]: <k> mk(N:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 5 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6
  claim [two-sym]: <k> mk(N:Int) ; mk(M:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 7 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8
  claim [two-sym-both]: <k> mk(N:Int) ; mk(M:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 7 </rid> </r> ?A:Bag <r> <rid> 5 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8
  claim [sym-wide]: <k> mk(N:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 5 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 7
  claim [two-sym-absent]: <k> mk(N:Int) ; mk(M:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => ?A:Bag <r> <rid> 6 </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8
  claim [sym-closed]: <k> mk(N:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> 5 </rid> </r>) </rs> requires N >Int 4 andBool N <Int 6
endmodule
"#;

/// A set or map whose items are all known (no opaque part) is defined on each instance, so its
/// items are pairwise distinct there; a destination with items beside at most one part equals it
/// exactly when each destination item is a distinct one of them and the part holds the others.
/// An item whose identifier is symbolic is a case split on the identifier's equations with the
/// destination's items: `sym-` holds because `N` is 5 on every instance, with one part or with
/// the two parts read as one, and `two-sym-` because `M` is 7, whichever of `N` and `M` the
/// destination's 7 is compared with first. A claim where some instance lacks the item
/// (`sym-wide`, where `N` may be 6, and `two-sym-absent`) or holds one more (`sym-closed`, which
/// leaves out the instance 1) is not proven.
#[test]
fn a_set_or_map_item_with_a_symbolic_identifier_is_found_by_its_equations() {
    let definition = &COLLECTION_CELL_ITEM_ANYWHERE[..COLLECTION_CELL_ITEM_ANYWHERE
        .find("module LCELL-SPEC")
        .unwrap()];
    for collection in ["Set", "Map"] {
        let kore = compile(
            &format!("{definition}{AC_SYMBOLIC_SPEC}").replace("$TYPE", collection),
            "ACS-SPEC",
            "LCELL",
        );
        let status = |claim: &str| {
            prove(
                &kore,
                "ACS-SPEC",
                &format!("ACS-SPEC.{claim}"),
                ProveRequest::default(),
            )
            .status
        };
        for claim in ["sym-one", "sym-two", "two-sym", "two-sym-both"] {
            assert_eq!(status(claim), "proven", "{collection} {claim}");
        }
        for claim in ["sym-wide", "two-sym-absent", "sym-closed"] {
            let status = status(claim);
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{collection} {claim}: {status}"
            );
        }
    }
}

/// Claims over the plain set `<s>` and map `<m>` of [`AC_FRAMES_ELSEWHERE`] (its definition, with
/// this spec module) that add a symbolic `N`, which is 5 alone in (4, 6).
const PAC_SYMBOLIC_SPEC: &str = r#"
module PACS-SPEC
  imports PAC
  claim [set-sym-one]: <k> add(N:Int) => .K </k> <s> .Set => SetItem(5) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 6
  claim [set-sym-two]: <k> add(N:Int) => .K </k> <s> .Set => ?A:Set SetItem(5) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 6
  claim [map-sym-one]: <k> add(N:Int) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => 5 |-> 5 ?C:Map </m> requires N >Int 4 andBool N <Int 6
  claim [map-sym-two]: <k> add(N:Int) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 5 |-> 5 ?C:Map </m> requires N >Int 4 andBool N <Int 6
  claim [set-sym-wide]: <k> add(N:Int) => .K </k> <s> .Set => ?A:Set SetItem(5) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 7
  claim [map-sym-wide]: <k> add(N:Int) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 5 |-> 5 ?C:Map </m> requires N >Int 4 andBool N <Int 7
  claim [map-sym-value]: <k> add(N:Int) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => ?A:Map 5 |-> 6 ?C:Map </m> requires N >Int 4 andBool N <Int 6
endmodule
"#;

/// The proof status of each of `claims` of `spec`, a module of the given source over
/// [`AC_FRAMES_ELSEWHERE`]'s definition.
fn pac_statuses(spec: &str, module: &str, claims: &[&str]) -> Vec<(String, String)> {
    let definition = &AC_FRAMES_ELSEWHERE[..AC_FRAMES_ELSEWHERE.find("module PAC-SPEC").unwrap()];
    let kore = compile(&format!("{definition}{spec}"), module, "PAC");
    claims
        .iter()
        .map(|claim| {
            let status = prove(
                &kore,
                module,
                &format!("{module}.{claim}"),
                ProveRequest::default(),
            )
            .status;
            ((*claim).to_owned(), status)
        })
        .collect()
}

/// The symbolic item of a plain set or map is found by its equations as a collection cell's is:
/// `N` is 5 on every instance, with one part or with the two parts read as one. A claim where
/// `N` may be 6 (`-wide`), or where the map's value is not `N`, is not proven.
#[test]
fn a_plain_set_or_map_item_with_a_symbolic_value_is_found_by_its_equations() {
    let proven = ["set-sym-one", "set-sym-two", "map-sym-one", "map-sym-two"];
    let unproven = ["set-sym-wide", "map-sym-wide", "map-sym-value"];
    let statuses = pac_statuses(
        PAC_SYMBOLIC_SPEC,
        "PACS-SPEC",
        &[proven.as_slice(), unproven.as_slice()].concat(),
    );
    for (claim, status) in statuses {
        if proven.contains(&claim.as_str()) {
            assert_eq!(status, "proven", "{claim}");
        } else {
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{claim}: {status}"
            );
        }
    }
}

/// Claims over the plain set `<s>` and map `<m>` of [`AC_FRAMES_ELSEWHERE`] (its definition, with
/// this spec module) that end in a disjunction of two destinations for `<s>` or `<m>`; the
/// `-sym-` claims add a symbolic `N` in (4, 7), which is 5 or 6.
const PAC_DISJUNCTIVE_SPEC: &str = r#"
module PACD-SPEC
  imports PAC
  claim [set-or-two]: <k> add(1) ; add(2) ; add(3) => .K </k> <s> .Set => (?A:Set SetItem(2) ?C:Set) #Or (SetItem(9) ?D:Set) </s> <m> .Map => ?M:Map </m>
  claim [map-or-two]: <k> add(1) ; add(2) ; add(3) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => (?A:Map 2 |-> 2 ?C:Map) #Or (9 |-> 9 ?D:Map) </m>
  claim [set-or-sym-one]: <k> add(N:Int) => .K </k> <s> .Set => (SetItem(5) ?C:Set) #Or (SetItem(6) ?D:Set) </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 7
  claim [set-or-sym-two]: <k> add(N:Int) => .K </k> <s> .Set => (?A:Set SetItem(5) ?C:Set) #Or (?B:Set SetItem(6) ?D:Set) </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 7
  claim [map-or-sym-two]: <k> add(N:Int) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => (?A:Map 5 |-> 5 ?C:Map) #Or (?B:Map 6 |-> 6 ?D:Map) </m> requires N >Int 4 andBool N <Int 7
  claim [set-or-absent]: <k> add(1) ; add(2) ; add(3) => .K </k> <s> .Set => (?A:Set SetItem(9) ?C:Set) #Or (?B:Set SetItem(8) ?D:Set) </s> <m> .Map => ?M:Map </m>
  claim [map-or-absent]: <k> add(1) ; add(2) ; add(3) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => (?A:Map 9 |-> 9 ?C:Map) #Or (?B:Map 2 |-> 3 ?D:Map) </m>
  claim [set-or-sym-wide]: <k> add(N:Int) => .K </k> <s> .Set => (?A:Set SetItem(5) ?C:Set) #Or (?B:Set SetItem(6) ?D:Set) </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 8
  claim [set-or-bound]: <k> add(1) ; add(2) ; add(3) => .K </k> <s> .Set => (?A:Set SetItem(2) ?C:Set) #Or (SetItem(9) ?D:Set) </s> <m> .Map => ?M:Map </m> <u> SetItem(9) => ?C </u>
endmodule
"#;

/// A disjunctive destination holds where on each instance one of its disjuncts does, each
/// disjunct decided as a destination alone: its parts beside items read as one part
/// (`-or-two`, as `set-free` and `map-free` in [`AC_FRAMES_ELSEWHERE`]) and its symbolic items
/// split by their equations, so `-or-sym-` holds by its first disjunct where `N` is 5 and by its
/// second where `N` is 6, neither of which holds alone. Neither disjunct holds in `-or-absent`,
/// the instance 7 of `set-or-sym-wide` is in neither, and in `set-or-bound` the part `<u>` names
/// must be 9, which no split of the final set has, so those are not proven.
#[test]
fn a_disjunctive_set_or_map_destination_is_decided_disjunct_by_disjunct() {
    let proven = [
        "set-or-two",
        "map-or-two",
        "set-or-sym-one",
        "set-or-sym-two",
        "map-or-sym-two",
    ];
    let unproven = [
        "set-or-absent",
        "map-or-absent",
        "set-or-sym-wide",
        "set-or-bound",
    ];
    let statuses = pac_statuses(
        PAC_DISJUNCTIVE_SPEC,
        "PACD-SPEC",
        &[proven.as_slice(), unproven.as_slice()].concat(),
    );
    for (claim, status) in statuses {
        if proven.contains(&claim.as_str()) {
            assert_eq!(status, "proven", "{claim}");
        } else {
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{claim}: {status}"
            );
        }
    }
}

/// Claims whose destination item is an existential that the `ensures` constrains, over the plain
/// set `<s>` and map `<m>` of [`AC_FRAMES_ELSEWHERE`] (its definition, with this spec module).
const PAC_EXISTENTIAL_ITEM_SPEC: &str = r#"
module PACX-SPEC
  imports PAC
  claim [set-ex]: <k> add(1) ; add(5) => .K </k> <s> .Set => SetItem(?X:Int) ?C:Set </s> <m> .Map => ?M:Map </m> ensures ?X >Int 3
  claim [map-ex]: <k> add(1) ; add(5) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => ?K:Int |-> ?V:Int ?C:Map </m> ensures ?V >Int 3
  claim [set-ex-none]: <k> add(1) ; add(2) => .K </k> <s> .Set => SetItem(?X:Int) ?C:Set </s> <m> .Map => ?M:Map </m> ensures ?X >Int 3
  claim [map-ex-none]: <k> add(1) ; add(2) => .K </k> <s> .Set => ?S:Set </s> <m> .Map => ?K:Int |-> ?V:Int ?C:Map </m> ensures ?V >Int 3
endmodule
"#;

/// The same over the collection of [`COLLECTION_CELL_ITEM_ANYWHERE`], whose new instances have
/// the symbolic identifiers `N`, 5 alone in (4, 6), and `M`, 7 alone in (6, 8).
const AC_EXISTENTIAL_ITEM_SPEC: &str = r#"
module ACX-SPEC
  imports LCELL
  imports BOOL
  claim [ex-two]: <k> mk(N:Int) ; mk(M:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> ?X:Int </rid> </r> <r> <rid> ?Y:Int </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8 ensures ?X >Int ?Y andBool ?Y >Int 4
  claim [ex-two-none]: <k> mk(N:Int) ; mk(M:Int) => .K </k> <rs> (<r> <rid> 1 </rid> </r> => <r> <rid> ?X:Int </rid> </r> <r> <rid> ?Y:Int </rid> </r> ?C:Bag) </rs> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8 ensures ?X >Int 8
endmodule
"#;

/// A destination item that is an existential is some item of a final collection of items alone,
/// each placement one disjunct, so the claim holds where one placement satisfies the `ensures`
/// (`5` in `{1, 5}`; `M` then `N` in the collection) and is not proven where none does.
#[test]
fn an_existential_set_or_map_item_is_any_final_item_its_constraint_admits() {
    let proven = ["set-ex", "map-ex"];
    let statuses = pac_statuses(
        PAC_EXISTENTIAL_ITEM_SPEC,
        "PACX-SPEC",
        &["set-ex", "map-ex", "set-ex-none", "map-ex-none"],
    );
    for (claim, status) in statuses {
        if proven.contains(&claim.as_str()) {
            assert_eq!(status, "proven", "{claim}");
        } else {
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{claim}: {status}"
            );
        }
    }
    let definition = &COLLECTION_CELL_ITEM_ANYWHERE[..COLLECTION_CELL_ITEM_ANYWHERE
        .find("module LCELL-SPEC")
        .unwrap()];
    for collection in ["Set", "Map"] {
        let kore = compile(
            &format!("{definition}{AC_EXISTENTIAL_ITEM_SPEC}").replace("$TYPE", collection),
            "ACX-SPEC",
            "LCELL",
        );
        let status = |claim: &str| {
            prove(
                &kore,
                "ACX-SPEC",
                &format!("ACX-SPEC.{claim}"),
                ProveRequest::default(),
            )
            .status
        };
        assert_eq!(status("ex-two"), "proven", "{collection} ex-two");
        let none = status("ex-two-none");
        assert!(
            matches!(none.as_str(), "failed" | "disproved"),
            "{collection} ex-two-none: {none}"
        );
    }
}

/// Claims that `add` an integer `M` to the plain set `<s>` of [`AC_FRAMES_ELSEWHERE`] (its
/// definition, with this spec module) holding symbolic integers, whose ranges either keep `M`
/// apart from each of them (`-disjoint`, `set-two-sym`, `ex-sym`) or let it equal one
/// (`-overlap`).
const PAC_GUARDED_ADD_SPEC: &str = r#"
module PACG-SPEC
  imports PAC
  claim [step-disjoint]: <k> add(M:Int) => .K </k> <s> SetItem(N:Int) => SetItem(N) SetItem(M) </s> <m> X:Map => ?Y:Map </m> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8
  claim [step-two-disjoint]: <k> add(M:Int) => .K </k> <s> SetItem(N:Int) SetItem(L:Int) => SetItem(N) SetItem(L) SetItem(M) </s> <m> X:Map => ?Y:Map </m> requires N >Int 4 andBool N <Int 6 andBool L >Int 0 andBool L <Int 3 andBool M >Int 6 andBool M <Int 8
  claim [set-two-sym]: <k> add(N:Int) ; add(M:Int) => .K </k> <s> .Set => ?A:Set SetItem(7) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 6 andBool M >Int 6 andBool M <Int 8
  claim [ex-sym]: <k> add(N:Int) ; add(M:Int) => .K </k> <s> .Set => SetItem(?X:Int) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 6 andBool M >Int 0 andBool M <Int 2 ensures ?X >Int 3
  claim [step-overlap]: <k> add(M:Int) => .K </k> <s> SetItem(N:Int) => SetItem(N) SetItem(M) </s> <m> X:Map => ?Y:Map </m> requires N >Int 4 andBool N <Int 7 andBool M >Int 5 andBool M <Int 8
  claim [step-two-overlap]: <k> add(M:Int) => .K </k> <s> SetItem(N:Int) SetItem(L:Int) => SetItem(N) SetItem(L) SetItem(M) </s> <m> X:Map => ?Y:Map </m> requires N >Int 4 andBool N <Int 6 andBool L >Int 0 andBool L <Int 8 andBool M >Int 6 andBool M <Int 8
  claim [set-two-sym-overlap]: <k> add(N:Int) ; add(M:Int) => .K </k> <s> .Set => ?A:Set SetItem(7) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 8 andBool M >Int 6 andBool M <Int 8
  claim [ex-sym-overlap]: <k> add(N:Int) ; add(M:Int) => .K </k> <s> .Set => SetItem(?X:Int) ?C:Set </s> <m> .Map => ?M:Map </m> requires N >Int 4 andBool N <Int 6 andBool M >Int 0 andBool M <Int 6 ensures ?X >Int 3
endmodule
"#;

/// `add(M)` rewrites where `M` is not in the set and is stuck where it is. Membership in a set
/// whose elements are all known is equality with one of them, so where the ranges make `M`
/// differ from every element, the stuck branch's condition is unsatisfiable, the branch denotes
/// no state, and only the step remains. Where a range lets `M` equal an element (6, or 7 in
/// `step-two-overlap`, 5 in `ex-sym-overlap`), that instance is stuck before `.K`, and the
/// claim is not proven.
#[test]
fn a_guarded_add_has_no_stuck_branch_where_the_ranges_keep_its_item_out_of_the_set() {
    let proven = [
        "step-disjoint",
        "step-two-disjoint",
        "set-two-sym",
        "ex-sym",
    ];
    let unproven = [
        "step-overlap",
        "step-two-overlap",
        "set-two-sym-overlap",
        "ex-sym-overlap",
    ];
    let statuses = pac_statuses(
        PAC_GUARDED_ADD_SPEC,
        "PACG-SPEC",
        &[proven.as_slice(), unproven.as_slice()].concat(),
    );
    for (claim, status) in statuses {
        if proven.contains(&claim.as_str()) {
            assert_eq!(status, "proven", "{claim}");
        } else {
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{claim}: {status}"
            );
        }
    }
}

/// Claims over the map `<m>` of [`AC_FRAMES_ELSEWHERE`] (its definition, with this spec module)
/// after `add`, which leaves `M[2 <- 2]` (`M[2 <- 2][3 <- 3]`) for an arbitrary map `M`, and
/// over a written union in `<u>` and written updates in `<n>`, which `add` leaves alone.
const PAC_UPDATE_SPEC: &str = r#"
module PACU-SPEC
  imports PAC
  claim [map-open-one]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => 2 |-> 2 ?C:Map </m> requires notBool 2 in S
  claim [map-open-two]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => ?A:Map 2 |-> 2 ?C:Map </m> requires notBool 2 in S
  claim [map-upd-one]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => 2 |-> 2 ?C:Map </m> requires notBool 2 in S andBool notBool 2 in_keys(M)
  claim [map-two-items]: <k> add(2) ; add(3) => .K </k> <s> .Set => ?S:Set </s> <m> M => 2 |-> 2 3 |-> 3 ?C:Map </m>
  claim [update-override]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <n> N[3 <- 5][3 <- 7] => 3 |-> 7 ?C:Map </n> requires notBool 2 in X
  claim [union-one]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <u> S |Set SetItem(2) => SetItem(2) ?C:Set </u> requires notBool 2 in X
  claim [union-two]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <u> SetItem(2) |Set S => ?A:Set SetItem(2) ?C:Set </u> requires notBool 2 in X
  claim [union-chain]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <u> (S |Set SetItem(2)) |Set SetItem(3) => SetItem(2) SetItem(3) ?C:Set </u> requires notBool 2 in X
  claim [map-wrong-value]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => 2 |-> 3 ?C:Map </m> requires notBool 2 in S
  claim [map-absent-key]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => 3 |-> 3 ?C:Map </m> requires notBool 2 in S
  claim [update-overridden]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <n> N[3 <- 5][3 <- 7] => 3 |-> 5 ?C:Map </n> requires notBool 2 in X
  claim [union-absent]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <u> S |Set SetItem(2) => SetItem(3) ?C:Set </u> requires notBool 2 in X
  claim [update-symbolic-keys]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <n> N[K:Int <- 1][L:Int <- 2] => K |-> 1 ?C:Map </n> requires notBool 2 in X
  claim [union-symbolic-items]: <k> add(2) => .K </k> <s> X => ?S:Set </s> <m> M => ?M:Map </m> <u> (S |Set SetItem(K:Int)) |Set SetItem(L:Int) => SetItem(K) SetItem(L) ?C:Set </u> requires notBool 2 in X
  claim [map-parts]: <k> add(2) => .K </k> <s> S => ?S:Set </s> <m> M => ?A:Map ?C:Map </m> requires notBool 2 in S
endmodule
"#;

/// `M[K <- V]` binds `K` to `V` and every other key as `M` does, so it is the map `K |-> V`
/// beside `M` without `K`, whatever `M` holds; `A |Set B` with `B` a set of items is `B` beside
/// `A -Set B`. A destination with items and a free part therefore holds of such a final
/// collection when its items are the ones written there: the part is the rest, for one part or
/// two read as one, along a chain of updates with distinct keys (the outer one winning where
/// both write a key) or of unions. A destination item with another value (`map-wrong-value`,
/// `update-overridden`) or another key or element (`map-absent-key`, `union-absent`, which `M`
/// or `S` may lack) is not proven, nor is the inner key of a chain whose keys may be equal
/// (`update-symbolic-keys`: where `K` is `L`, `K` is bound to 2), nor are two items of a chain of
/// unions that may be equal (`union-symbolic-items`: where `K` is `L`, the union adds one item).
/// A destination of parts alone holds of such a collection as of any other (`map-parts`).
#[test]
fn a_destination_item_written_by_a_final_update_or_union_is_found_beside_the_rest() {
    let proven = [
        "map-open-one",
        "map-open-two",
        "map-upd-one",
        "map-two-items",
        "update-override",
        "union-one",
        "union-two",
        "union-chain",
        "map-parts",
    ];
    let unproven = [
        "map-wrong-value",
        "map-absent-key",
        "update-overridden",
        "union-absent",
        "update-symbolic-keys",
        "union-symbolic-items",
    ];
    let statuses = pac_statuses(
        PAC_UPDATE_SPEC,
        "PACU-SPEC",
        &[proven.as_slice(), unproven.as_slice()].concat(),
    );
    for (claim, status) in statuses {
        if proven.contains(&claim.as_str()) {
            assert_eq!(status, "proven", "{claim}");
        } else {
            assert!(
                matches!(status.as_str(), "failed" | "disproved"),
                "{claim}: {status}"
            );
        }
    }
}

/// A `KItem`-keyed map and set written through hooked updates and unions declared at other sorts:
/// `<-V` updates a key of `Val`, a strict subsort of the map's key sort, so it writes the key
/// `inj{Val, KItem}(v())`, the key `<-` writes for `v()`; `|V` adds the elements of a `ValSet`,
/// a set of another definition, whose `v()` is the `Set`'s element `inj{Val, KItem}(v())`.
/// `<-X` writes into a `Map` an update of a `VMap`, a map of another sort, and `|W` is the union
/// of a `ValSet` with a `Set`.
const MIXED_SORT_UPDATES: &str = r#"
requires "domains.md"
module MSU-SYNTAX
  syntax Val ::= v() | w()
  syntax Pgm ::= go() | rv() | un() | ru() | xr() | wu()
endmodule
module MSU
  imports MSU-SYNTAX
  imports MAP
  imports SET
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax ValSet [hook(SET.Set)]
  syntax ValSet ::= ValSet ValSet [function, total, hook(SET.concat), symbol(vsconcat), element(VSetItem), unit(.ValSet), assoc, comm, idem]
  syntax ValSet ::= ".ValSet" [function, total, hook(SET.unit), symbol(.ValSet)]
  syntax ValSet ::= VSetItem(Val) [function, total, hook(SET.element), symbol(VSetItem)]
  syntax Map ::= Map "[" Val "<-V" KItem "]" [function, total, hook(MAP.update), symbol(updV)]
  syntax Map ::= Map "[" Val "<-V" "undef" "]" [function, total, hook(MAP.remove), symbol(remV)]
  syntax Set ::= Set "|V" ValSet [function, total, hook(SET.union), symbol(unionV)]
  syntax Set ::= Set "-V" ValSet [function, total, hook(SET.difference), symbol(diffV)]
  syntax Set ::= ValSet "|W" Set [function, total, hook(SET.union), symbol(unionW)]
  syntax VMap [hook(MAP.Map)]
  syntax VMap ::= VMap VMap [function, total, hook(MAP.concat), symbol(vmconcat), element(vmitem), unit(.VMap), assoc, comm]
  syntax VMap ::= ".VMap" [function, total, hook(MAP.unit), symbol(.VMap)]
  syntax VMap ::= Val "v|->" Int [function, total, hook(MAP.element), symbol(vmitem)]
  syntax Map ::= VMap "[" KItem "<-X" KItem "]" [function, total, hook(MAP.update), symbol(crossupd)]
  configuration <k> $PGM:Pgm </k> <m> .Map </m> <u> .Set </u> <x> .VMap </x> <vs> .ValSet </vs>
  rule <k> go() => .K ... </k> <m> M => (M [ v() <- 1 ]) [ v() <-V 2 ] </m>
  rule <k> rv() => .K ... </k> <m> M => (M [ v() <-V 1 ]) [ v() <- 2 ] </m>
  rule <k> un() => .K ... </k> <u> S => (S |V VSetItem(v())) |Set SetItem(v()) </u>
  rule <k> ru() => .K ... </k> <u> S => (S |Set SetItem(v())) |V VSetItem(v()) </u>
  rule <k> xr() => .K ... </k> <x> X </x> <m> _:Map => (X [ v() <-X 1 ]) [ w() <- 2 ] </m>
  rule <k> wu() => .K ... </k> <vs> VS </vs> <u> _ => (VS |W SetItem(v())) |Set SetItem(w()) </u>
endmodule
module MSU-SPEC
  imports MSU
  claim [upd-outer]: <k> go() => .K </k> <m> _M:Map => v() |-> 2 ?_REST:Map </m> <u> _ </u>
  claim [upd-rest]: <k> go() => .K </k> <m> M:Map => v() |-> 2 ?REST:Map </m> <u> _ </u> ensures ?REST ==K M [ v() <- undef ]
  claim [upd-inner]: <k> go() => .K </k> <m> _M:Map => v() |-> 1 ?_REST:Map </m> <u> _ </u>
  claim [rev-outer]: <k> rv() => .K </k> <m> _M:Map => v() |-> 2 ?_REST:Map </m> <u> _ </u>
  claim [rev-rest]: <k> rv() => .K </k> <m> M:Map => v() |-> 2 ?REST:Map </m> <u> _ </u> ensures ?REST ==K M [ v() <- undef ]
  claim [rev-inner]: <k> rv() => .K </k> <m> _M:Map => v() |-> 1 ?_REST:Map </m> <u> _ </u>
  claim [union-item]: <k> un() => .K </k> <m> _ </m> <u> _S:Set => SetItem(v()) ?_C:Set </u>
  claim [union-rest]: <k> un() => .K </k> <m> _ </m> <u> S:Set => SetItem(v()) ?C:Set </u> ensures ?C ==K (S |V VSetItem(v())) -Set SetItem(v())
  claim [union-two]: <k> un() => .K </k> <m> _ </m> <u> _S:Set => SetItem(v()) SetItem(?_X:KItem) ?_C:Set </u>
  claim [other-union-item]: <k> ru() => .K </k> <m> _ </m> <u> _S:Set => SetItem(v()) ?_C:Set </u>
  claim [other-union-two]: <k> ru() => .K </k> <m> _ </m> <u> _S:Set => SetItem(v()) SetItem(?_X:KItem) ?_C:Set </u>
  claim [cross-rest]: <k> xr() => .K </k> <m> _:Map => w() |-> 2 ?R:Map </m> <u> _ </u> <x> X </x> ensures ?R ==K (X [ v() <-X 1 ]) [ w() <- undef ]
  claim [cross-both]: <k> xr() => .K </k> <m> _:Map => w() |-> 2 v() |-> 1 ?_R:Map </m> <u> _ </u> <x> _ </x>
  claim [valset-union-rest]: <k> wu() => .K </k> <m> _ </m> <vs> VS </vs> <u> _:Set => SetItem(w()) ?C:Set </u> ensures ?C ==K (VS |W SetItem(v())) -Set SetItem(w())
  claim [valset-union-both]: <k> wu() => .K </k> <m> _ </m> <vs> _ </vs> <u> _:Set => SetItem(w()) SetItem(v()) ?_C:Set </u>
endmodule
"#;

/// A chain of updates (unions) is read as the map (set) it denotes with every key, value and
/// element at the collection's own sorts. `v() <-V 2` writes the key `inj{Val, KItem}(v())`
/// that `v() <- 1` wrote, so after `go()` the map binds `v()` to `2` alone and its rest is `M`
/// without `v()`; after `rv()` it binds `v()` to `2` as well. The destination `v() |-> 1` is
/// therefore not proven in either order, and the rest is the removal of the one key `v()`.
/// `S |V VSetItem(v())` is a union with a set of another definition, so the chain stops there,
/// an opaque part of the rest: after `un()` the set holds `v()` beside that union without `v()`,
/// and a destination with a second item, which `S` empty refutes, is not proven. After `ru()` the
/// outer union adds a set of another definition, so no chain is read: the destination
/// `SetItem(v()) ?_C`, which holds, is not proven (`other-union-item`), and neither is the one
/// with a second item.
/// An update (union) whose map (other set) operand is of another collection sort ends the chain
/// there, since the removal is declared on the collection's sort: after `xr()` the map binds
/// `w()` to `2` beside the `VMap` update without `w()` (`cross-rest`), and after `wu()` the set
/// holds `w()` beside the `ValSet` union without `w()` (`valset-union-rest`). The destinations
/// that also name the item the inner operation writes hold but are not proven (`cross-both`,
/// `valset-union-both`): the opaque rest does not show it.
#[test]
fn a_chain_of_updates_of_other_sorts_is_read_at_the_collection_sorts() {
    let proven = [
        "upd-outer",
        "upd-rest",
        "rev-outer",
        "rev-rest",
        "union-item",
        "union-rest",
        "cross-rest",
        "valset-union-rest",
    ];
    let unproven = [
        "upd-inner",
        "rev-inner",
        "union-two",
        "other-union-item",
        "other-union-two",
        "cross-both",
        "valset-union-both",
    ];
    let statuses = claim_statuses(
        MIXED_SORT_UPDATES,
        "MSU-SPEC",
        "MSU",
        &[proven.as_slice(), unproven.as_slice()].concat(),
    );
    let unexpected = statuses
        .into_iter()
        .filter(|(claim, status)| {
            if proven.contains(&claim.as_str()) {
                status != "proven"
            } else {
                !matches!(status.as_str(), "failed" | "disproved")
            }
        })
        .collect::<Vec<_>>();
    assert!(unexpected.is_empty(), "{unexpected:?}");
}

/// A proof evaluates only consequences of the definition, also when a library caller loads the
/// definition and proves inside its own `Execution` scope: the load's analyses and the proof both
/// run in `Proof`, so a claim about the order of `keys_list`, which the definition does not fix,
/// is neither proven nor disproved, while the claim that some list is reached is proven.
#[test]
fn a_proof_inside_an_execution_scope_reads_no_order_the_definition_leaves_open() {
    use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
    const SOURCE: &str = r#"
module ORD
  imports DOMAINS
  imports COLLECTIONS
  configuration <k> $PGM:Int </k>
  rule I:Int => keys_list(10 |-> 1 2 |-> 2 I |-> 3)
endmodule
module ORD-SPEC
  imports ORD
  claim [text-order]: <k> -1 => ListItem(-1) ListItem(10) ListItem(2) </k>
  claim [some-list]: <k> -1 => ?_L:List </k>
endmodule
"#;
    let kore = compile(SOURCE, "ORD-SPEC", "ORD");
    let statuses = with_evaluation(EvaluationMode::Execution, || {
        let mut backend = Backend::new(&kore, "ORD-SPEC", BackendOptions::DEFAULT).unwrap();
        ["ORD-SPEC.text-order", "ORD-SPEC.some-list"].map(|claim| {
            backend
                .prove_kore(ProveRequest {
                    claim: Some(claim.to_owned()),
                    ..ProveRequest::default()
                })
                .unwrap_or_else(|error| panic!("{claim}: {error:?}"))
                .status
        })
    });
    assert!(
        !matches!(statuses[0].as_str(), "proven" | "disproved"),
        "{statuses:?}"
    );
    assert_eq!(statuses[1], "proven", "{statuses:?}");
}

/// The status of each of `claims` of `spec`, proven against `definition` in `source`.
fn claim_statuses(
    source: &str,
    spec: &str,
    definition: &str,
    claims: &[&str],
) -> Vec<(String, String)> {
    let kore = compile(source, spec, definition);
    claims
        .iter()
        .map(|claim| {
            let result = prove(
                &kore,
                spec,
                &format!("{spec}.{claim}"),
                ProveRequest::default(),
            );
            ((*claim).to_owned(), result.status)
        })
        .collect()
}

/// Each claim of `expected` whose status differs from the one it lists, described.
fn unexpected_statuses(
    source: &str,
    spec: &str,
    definition: &str,
    expected: &[(&str, &str)],
) -> Vec<String> {
    let claims = expected.iter().map(|(claim, _)| *claim).collect::<Vec<_>>();
    claim_statuses(source, spec, definition, &claims)
        .into_iter()
        .zip(expected)
        .filter(|((_, status), (_, expected))| status != expected)
        .map(|((claim, status), (_, expected))| {
            format!("{spec}.{claim}: {status}, expected {expected}")
        })
        .collect()
}

/// Destinations whose `#if` holds a partial operand: `undef()` has no equation, so it is
/// undefined in every model the definition admits.
const ITE_PARTIAL_BRANCH: &str = r#"
module PROVE
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | "a" "(" Bool ")" [symbol(a)]
  syntax Int ::= undef() [function, symbol(undef)]
  configuration <k> $PGM:Exp </k>
  rule <k> a(_) => 1 </k>
endmodule

module PROVE-SPEC
  imports PROVE
  claim [ground]: <k> a(true) => #if true #then 1 #else undef() #fi </k>
  claim [sym]: <k> a(B) => #if B #then 1 #else undef() #fi </k> requires B
  claim [plain]: <k> a(true) => 1 </k>
  claim [undefrhs]: <k> a(true) => 1 #And #Ceil(undef()) </k>
endmodule
"#;

/// The same claims where `undef()` has an equation, so it is defined.
const ITE_DEFINED_BRANCH: &str = r#"
module PROVE4
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | "a" "(" Bool ")" [symbol(a)]
  syntax Int ::= undef() [function, symbol(undef)]
  configuration <k> $PGM:Exp </k>
  rule <k> a(_) => 1 </k>
  rule undef() => 0
endmodule

module PROVE4-SPEC
  imports PROVE4
  claim [ground]: <k> a(true) => #if true #then 1 #else undef() #fi </k>
  claim [sym]: <k> a(B) => #if B #then 1 #else undef() #fi </k> requires B
endmodule
"#;

/// `#if` destinations with a partial condition or a partial branch, and a state that reaches an
/// `#if` itself (`c`). `p(false)` and `undefb()` have no equation.
const ITE_PARTIAL_CONDITION: &str = r#"
module PROVE3
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | "a" "(" Bool ")" [symbol(a)]
               | "c" "(" Bool ")" [symbol(c)]
  syntax Int ::= undef() [function, symbol(undef)]
  syntax Bool ::= undefb() [function, symbol(undefb)]
                | p(Bool)  [function, symbol(p)]
  rule p(true) => true
  configuration <k> $PGM:Exp </k>
  rule <k> a(_) => 1 </k>
  rule <k> c(B) => #if B #then 1 #else undef() #fi </k>
endmodule

module PROVE3-SPEC
  imports PROVE3
  claim [condundef]: <k> a(true) => #if undefb() #then 1 #else 1 #fi </k>
  claim [condpartial]: <k> a(B) => #if p(B) #then 1 #else 1 #fi </k>
  claim [symelse]: <k> a(B) => #if B #then undef() #else 1 #fi </k> requires notBool B
  claim [subj]: <k> c(B) => 1 </k> requires B
  claim [ctl]: <k> a(B) => #if B #then 1 #else 2 #fi </k> requires B
endmodule
"#;

/// Destinations whose Boolean connective or Int product has a partial operand, which the
/// connective or the product discards or absorbs on the claim's instances.
const CONNECTIVE_PARTIAL_OPERAND: &str = r#"
module PROVE5
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | "d" "(" Bool ")" [symbol(d)]
               | "z" "(" Bool ")" [symbol(z)]
  syntax Bool ::= undefb() [function, symbol(undefb)]
  syntax Int ::= undefi() [function, symbol(undefi)]
  configuration <k> $PGM:Exp </k>
  rule <k> d(_) => false </k>
  rule <k> z(_) => 0 </k>
endmodule

module PROVE5-SPEC
  imports PROVE5
  claim [andth]: <k> d(B) => B andThenBool undefb() </k> requires notBool B
  claim [andthg]: <k> d(false) => false andThenBool undefb() </k>
  claim [orel]: <k> d(B) => notBool (B orElseBool undefb()) </k> requires B
  claim [andb]: <k> d(B) => B andBool undefb() </k> requires notBool B
  claim [mul]: <k> z(B) => 0 *Int undefi() </k> requires B
endmodule
"#;

/// Destinations with a partial operand that the claim's condition makes defined or leaves
/// undefined on some instance: a division, and an existential the match binds to the state's
/// argument under a function defined only at `5`.
const PARTIAL_OPERAND_CONDITION: &str = r#"
module IMP
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | z(Int) [symbol(z)]
               | pr(Int, Int) [symbol(pr)]
               | mk(Int) [symbol(mk)]
  syntax Int ::= w(Int) [function, symbol(w)]
  rule w(5) => 5
  configuration <k> $PGM:Exp </k>
  rule <k> z(_) => 0 </k>
  rule <k> mk(X) => pr(X, 0) </k>
endmodule

module IMP-SPEC
  imports IMP
  claim [divok]: <k> z(Y) => 0 *Int (1 /Int Y) </k> requires Y =/=Int 0
  claim [divbad]: <k> z(Y) => 0 *Int (1 /Int Y) </k>
  claim [exbound]: <k> mk(X) => pr(?W, 0 *Int w(?W)) </k> requires X ==Int 5
  claim [exboundbad]: <k> mk(X) => pr(?W, 0 *Int w(?W)) </k>
endmodule
"#;

/// A destination term `t` denotes `⌈t⌉ ∧ t`, so a claim holds of an instance only where its
/// right-hand side is defined there. Each claim below reaches a value equal to its right-hand
/// side wherever that side is defined, but the side applies an operand that is undefined on the
/// claim's instances: the untaken branch of an `#if` (`sym`, `symelse`), its condition
/// (`condundef`, `condpartial`), the discarded operand of `andThenBool` or `orElseBool` (`andth`,
/// `orel`), an operand `andBool` or `*Int` absorbs (`andb`, `mul`). The right-hand side is
/// `\bottom` there, so none of them is proven, whether the operand is discarded by a split of
/// the destination or absorbed by a hook the solver reads as total. Where the operand is
/// defined (`PROVE4`'s `undef() => 0`, the `ctl` branch `2`), or the destination has none
/// (`plain`), the claim is proven; the ground forms (`ground`, `andthg`, `undefrhs`) and a state
/// that reaches the `#if` itself (`subj`) are not.
#[test]
fn a_claim_is_proven_only_where_its_right_hand_side_is_defined() {
    let wrong = [
        unexpected_statuses(
            ITE_PARTIAL_BRANCH,
            "PROVE-SPEC",
            "PROVE",
            &[
                ("sym", "failed"),
                ("ground", "failed"),
                ("undefrhs", "failed"),
                ("plain", "proven"),
            ],
        ),
        unexpected_statuses(
            ITE_PARTIAL_CONDITION,
            "PROVE3-SPEC",
            "PROVE3",
            &[
                ("symelse", "failed"),
                ("condundef", "failed"),
                ("condpartial", "failed"),
                ("subj", "failed"),
                ("ctl", "proven"),
            ],
        ),
        unexpected_statuses(
            ITE_DEFINED_BRANCH,
            "PROVE4-SPEC",
            "PROVE4",
            &[("sym", "proven"), ("ground", "proven")],
        ),
        unexpected_statuses(
            CONNECTIVE_PARTIAL_OPERAND,
            "PROVE5-SPEC",
            "PROVE5",
            &[
                ("andth", "failed"),
                ("orel", "failed"),
                ("andb", "failed"),
                ("mul", "failed"),
                ("andthg", "failed"),
            ],
        ),
    ]
    .concat();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A partial operand of the right-hand side that the claim's condition makes defined keeps the
/// claim proven: `1 /Int Y` under `Y =/=Int 0`, and `w(?W)` where the match binds `?W` to `X`
/// and the condition makes `X` the one argument `w` is defined at. Without the condition the
/// operand is undefined on some instance (`Y = 0`, `X = 0`), and the claim is not proven.
#[test]
fn a_claim_condition_that_defines_a_right_hand_side_operand_keeps_it_proven() {
    let wrong = unexpected_statuses(
        PARTIAL_OPERAND_CONDITION,
        "IMP-SPEC",
        "IMP",
        &[
            ("divok", "proven"),
            ("exbound", "proven"),
            ("divbad", "failed"),
            ("exboundbad", "failed"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Claims through operands `#if` discards: guarded recursion (`fact3`), a diverging discarded
/// operand on either side of a claim, and a symbolic condition the claim's condition decides.
const DISCARDED_OPERAND_CLAIMS: &str = r#"
module PROVE2
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool
               | "go" "(" Int ")" [symbol(go)]
               | "a" "(" Bool ")" [symbol(a)]
               | "b" "(" ")"      [symbol(b)]
               | "lhs" "(" Int ")" [symbol(lhs)]
               | "a2" "(" Int ")" [symbol(a2)]
  syntax Int ::= fact(Int) [function, symbol(fact)]
               | loopi()   [function, symbol(loopi)]
  rule fact(N) => #if N <=Int 0 #then 1 #else N *Int fact(N -Int 1) #fi
  rule loopi() => loopi() +Int 1
  configuration <k> $PGM:Exp </k>
  rule <k> go(N) => fact(N) </k>
  rule <k> a(_) => 1 </k>
  rule <k> b() => #if true #then 1 #else loopi() #fi </k>
  rule <k> lhs(I) => I </k>
  rule <k> a2(_) => 1 </k>
endmodule

module PROVE2-SPEC
  imports PROVE2
  claim [fact3]: <k> go(3) => 6 </k>
  claim [rhsloop]: <k> a(true) => #if true #then 1 #else loopi() #fi </k>
  claim [symloop]: <k> a(B) => #if B #then 1 #else loopi() #fi </k> requires B
  claim [bloop]: <k> b() => 1 </k>
  claim [bboth]: <k> b() => #if true #then 1 #else loopi() #fi </k>
  claim [lhsite]: <k> lhs(#if true #then 1 #else loopi() #fi) => 1 </k>
  claim [symloop2]: <k> a2(X) => #if X >Int 0 #then 1 #else loopi() #fi </k> requires X >Int 5
endmodule
"#;

/// A discarded operand is never evaluated on a proof route either: no claim below halts on the
/// stack. A state that reaches the value under the discarded operand's open obligation has a
/// trivial leaf where the obligation fails, so `fact3`, `bloop` and `bboth` are not proven
/// (they are with vacuous results allowed); a destination whose discarded operand is undefined
/// on some instance is not reached there (`rhsloop` and `symloop` are stuck), and a claim's
/// left-hand side with one is proven, since the claim holds vacuously where it is undefined.
#[test]
fn a_claim_through_a_discarded_operand_never_evaluates_it() {
    let kore = compile(DISCARDED_OPERAND_CLAIMS, "PROVE2-SPEC", "PROVE2");
    let result = |claim: &str, allow_vacuous: bool| {
        prove(
            &kore,
            "PROVE2-SPEC",
            &format!("PROVE2-SPEC.{claim}"),
            ProveRequest {
                allow_vacuous,
                ..ProveRequest::default()
            },
        )
    };
    let has = |result: &KoreProofResult, outcome: ProofLeafOutcomeOutput| {
        result.leaves.iter().any(|leaf| leaf.outcome == outcome)
    };
    for claim in ["fact3", "bloop", "bboth"] {
        let failed = result(claim, false);
        assert_eq!(failed.status, "failed", "{claim}: {failed:?}");
        assert!(
            has(&failed, ProofLeafOutcomeOutput::Trivial),
            "{claim}: {failed:?}"
        );
        assert_eq!(
            result(claim, true).status,
            "proven",
            "{claim} allowing vacuous results"
        );
    }
    // `symloop2`'s condition `X >Int 0` is decided by the solver from `X >Int 5`, before the
    // `else` branch's equation `1 = loopi()` would be simplified.
    for claim in ["rhsloop", "symloop", "symloop2"] {
        let failed = result(claim, false);
        assert_eq!(failed.status, "failed", "{claim}: {failed:?}");
        assert!(
            has(&failed, ProofLeafOutcomeOutput::Stuck),
            "{claim}: {failed:?}"
        );
    }
    let proven = result("lhsite", false);
    assert_eq!(proven.status, "proven", "{proven:?}");
    for claim in [
        "fact3", "rhsloop", "symloop", "symloop2", "bloop", "bboth", "lhsite",
    ] {
        assert!(
            !has(
                &result(claim, false),
                ProofLeafOutcomeOutput::StackExhausted
            ),
            "{claim}"
        );
    }
}

/// Claims whose conditionals discard a division by a variable the claim's condition keeps
/// nonzero, and their false twins.
const DISCARDED_DIVISION: &str = r#"
module D2
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int | Bool | q(Int) [symbol(q)] | r(Int, Int) [symbol(r)] | s(Bool, Int) [symbol(s)]
  configuration <k> $PGM:Exp </k>
  rule <k> q(X) => #if X >Int 5 #then 1 #else 10 /Int X #fi </k>
  rule <k> r(W0, W1) => #if W1 ==Int 0 #then 0 #else W0 /Int W1 #fi </k>
  rule <k> s(B, X) => B orElseBool (10 /Int X ==Int 1) </k>
endmodule

module D2-SPEC
  imports D2
  claim [qpos]: <k> q(X) => 1 </k> requires X >Int 5
  claim [rnz]: <k> r(W0, W1) => W0 /Int W1 </k> requires W1 >Int 0
  claim [rz]: <k> r(_W0, W1) => 0 </k> requires W1 ==Int 0
  claim [sor]: <k> s(B, X) => true </k> requires B andBool X >Int 0
  claim [sorf]: <k> s(B, _X) => true </k> requires B
endmodule
"#;

/// The definedness of a discarded division over variables and literals is the instance of its
/// ceil equation (`W1 =/=Int 0`), which the solver decides from the claim's condition: `qpos`,
/// `rnz` (the `/Word` idiom) and `sor` are proven. `rz` discards `W0 /Int 0` and `sorf` may
/// divide by zero, so neither is.
#[test]
fn a_discarded_division_over_variables_states_its_divisor_condition() {
    let wrong = unexpected_statuses(
        DISCARDED_DIVISION,
        "D2-SPEC",
        "D2",
        &[
            ("qpos", "proven"),
            ("rnz", "proven"),
            ("sor", "proven"),
            ("rz", "failed"),
            ("sorf", "failed"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Claims whose conditional discards a hook over a ground map: a listing of two keys, whose
/// order only an execution chooses, and lookups.
const DISCARDED_COLLECTION_HOOK: &str = r#"
module GH
  imports INT
  imports BOOL
  imports MAP
  imports LIST
  imports K-EQUAL
  syntax Exp ::= Int | l(Bool) [symbol(l)] | f(Bool) [symbol(f)] | g(Bool) [symbol(g)] | h(Bool) [symbol(h)]
  configuration <k> $PGM:Exp </k>
  rule <k> l(B) => #if B #then 7 #else size(keys_list(1 |-> 10 3 |-> 30)) #fi </k>
  rule <k> f(B) => #if B #then 7 #else {keys_list(1 |-> 10 3 |-> 30)[0]}:>Int #fi </k>
  rule <k> g(B) => #if B #then 7 #else {(1 |-> 10 3 |-> 30)[3]}:>Int #fi </k>
  rule <k> h(B) => #if B #then 7 #else {(1 |-> 10 3 |-> 30)[2]}:>Int #fi </k>
endmodule

module GH-SPEC
  imports GH
  claim [listed]: <k> l(B) => 7 </k> requires B
  claim [first]: <k> f(B) => 7 </k> requires B
  claim [bound]: <k> g(B) => 7 </k> requires B
  claim [unbound]: <k> h(B) => 7 </k> requires B
endmodule
"#;

/// A discarded hook over a ground collection is decided by the hook on a proof route too, and a
/// value only an execution chooses is not chosen there: `keys_list` of two bindings is defined
/// whatever its order, so `listed` is proven without one, while `first`, whose discarded operand
/// is defined only if the listing's first key is an `Int` the projection accepts, is not proven
/// from k-rust's order. A lookup of a bound key is defined (`bound`), and one of a key the map
/// does not bind makes the conditional `\bottom` (`unbound`).
#[test]
fn a_claim_through_a_discarded_hook_over_a_ground_collection_chooses_no_value() {
    let wrong = unexpected_statuses(
        DISCARDED_COLLECTION_HOOK,
        "GH-SPEC",
        "GH",
        &[
            ("listed", "proven"),
            ("first", "failed"),
            ("bound", "proven"),
            ("unbound", "failed"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Claims whose conditional discards a `choice` over a ground map of two bindings, a value only
/// an execution chooses.
const DISCARDED_CHOICE: &str = r#"
module CH
  imports INT
  imports BOOL
  imports MAP
  imports K-EQUAL
  syntax Exp ::= Int | c(Bool) [symbol(c)] | k(Bool) [symbol(k)] | e(Bool) [symbol(e)]
  configuration <k> $PGM:Exp </k>
  rule <k> c(B) => #if B #then 7 #else {choice(1 |-> 10 3 |-> 30)}:>Int #fi </k>
  rule <k> k(B) => #if B #then 7 #else choice(1 |-> 10 3 |-> 30) #fi </k>
  rule <k> e(B) => #if B #then 7 #else {choice(.Map)}:>Int #fi </k>
endmodule

module CH-SPEC
  imports CH
  claim [projected]: <k> c(B) => 7 </k> requires B
  claim [chosen]: <k> k(B) => 7 </k> requires B
  claim [empty]: <k> e(B) => 7 </k> requires B
endmodule
"#;

/// `choice` of two bindings is defined whichever key it gives, so on a proof route its own
/// obligation holds without a key being chosen and `chosen` is proven. `projected` discards
/// `{choice(..)}:>Int`, whose projection is defined exactly where the key chosen is an `Int`:
/// both keys are, so the claim is valid, but no key is chosen on a proof route and the
/// projection's obligation stays open, so the claim is not proven (and not disproved).
/// `choice(.Map)` is undefined, so the conditional of `empty` is `\bottom`.
#[test]
fn a_claim_through_a_discarded_choice_chooses_no_item() {
    let wrong = unexpected_statuses(
        DISCARDED_CHOICE,
        "CH-SPEC",
        "CH",
        &[
            ("projected", "failed"),
            ("chosen", "proven"),
            ("empty", "failed"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A claim whose conditional discards a definedness that depends on a console read is never
/// proven: its left-hand side or its destination meets the impure application, which is not
/// performed (`a_discarded_conditional_operand_performs_no_console_effect` in cli.rs).
const IMPURE_DISCARD: &str = r#"
requires "domains.md"
module MARKER
  imports K-IO
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= a(Int) [symbol(a)] | b(Int) [symbol(b)]
  configuration <k> $PGM:Exp </k>
  rule <k> a(N) => b(N) </k>
endmodule

module MARKER-SPEC
  imports MARKER
  claim [m1]: <k> a(X) => b(#if true #then X #else 1 /Int ({#getc(0)}:>Int -Int 81) #fi) </k> requires X ==Int {#getc(0)}:>Int
  claim [m2]: <k> a(#if true #then 1 #else 1 /Int {#getc(0)}:>Int #fi) => b(#if true #then 1 #else 1 /Int ({#getc(0)}:>Int -Int 81) #fi) </k>
  claim [m3]: <k> b(#if true #then 1 #else 1 /Int {#getc(0)}:>Int #fi) => b(#if true #then 1 #else 1 /Int ({#getc(0)}:>Int -Int 81) #fi) </k>
endmodule
"#;

#[test]
fn a_claim_through_an_impure_discarded_operand_is_never_proven() {
    let statuses = claim_statuses(IMPURE_DISCARD, "MARKER-SPEC", "MARKER", &["m1", "m2", "m3"]);
    for (claim, status) in statuses {
        assert_ne!(status, "proven", "{claim}");
    }
}

/// An anywhere head with `w(X) = mk(1) [anywhere, concrete]` above an `owise` equation
/// `w(_) = mk(0)`: the first equation says `w(N) = mk(1)` for every `N`, and the `owise`
/// equation's premise excludes every `N` the first one matches.
const ANYWHERE_CONCRETE_OVER_OWISE: &str = r#"
module ANYW-SYNTAX
  imports INT-SYNTAX
  syntax W ::= w(Int) [symbol(w)] | mk(Int) [symbol(mk)]
endmodule

module ANYW
  imports ANYW-SYNTAX
  imports INT
  configuration <k> $PGM:W </k>
  rule w(_X) => mk(1) [anywhere, concrete]
  rule w(_) => mk(0) [anywhere, owise]
endmodule

module ANYW-SPEC
  imports ANYW
  claim [w-sym-zero]: <k> w(_N:Int) => mk(0) </k>
  claim [w-sym-one]: <k> w(_N:Int) => mk(1) </k>
  claim [w-3-one]: <k> w(3) => mk(1) </k>
endmodule
"#;

/// A function whose rules all carry `symbolic`: `s(X, Y) = 1` for every `X` and `Y`, and the
/// `owise` rule's premise excludes every argument the first rule matches. On `s(N, 3)` the first
/// rule's binding of `Y` to 3 is set aside, the `owise` rule's binding is not.
const SYMBOLIC_FUNCTION_OVER_OWISE: &str = r#"
module SYMF-SYNTAX
  imports INT-SYNTAX
  syntax Int ::= s(Int, Int) [function, symbol(s)]
endmodule

module SYMF
  imports SYMF-SYNTAX
  imports INT
  configuration <k> $PGM:Int </k>
  rule s(_X, _Y) => 1 [symbolic]
  rule s(_X, 3) => 0 [owise, symbolic]
endmodule

module SYMF-SPEC
  imports SYMF
  claim [owise-zero]: <k> s(_N:Int, 3) => 0 </k>
  claim [first-one]: <k> s(_N:Int, 3) => 1 </k>
endmodule
"#;

/// A map pattern that matches `w(1 |-> 5  20 |-> N)` in two ways: the instance at key 1 has its
/// `requires` refuted, the one at key 20 is set aside by `concrete(V)` (its value `N` is
/// symbolic) and its `requires` holds, so the first equation gives `mk(N)` and the `owise`
/// premise excludes the subject. At `w(1 |-> 5  2 |-> N)` both instances are refuted.
const SET_ASIDE_MAP_INSTANCE: &str = r#"
module INST-SYNTAX
  imports INT
  imports MAP
  imports BOOL
  syntax Foo ::= w(Map) [symbol(w)] | mk(Int) [symbol(mk)]
endmodule

module INST
  imports INST-SYNTAX
  configuration <k> $PGM:K </k>
  rule w((K:Int |-> V:Int) _M) => mk(V) requires K >Int 10 [anywhere, concrete(V)]
  rule w(_) => mk(0) [anywhere, owise]
endmodule

module INST-SPEC
  imports INST
  claim [mixed-zero]: <k> w(1 |-> 5  20 |-> N:Int) => mk(0) </k>
  claim [mixed-n]: <k> w(1 |-> 5  20 |-> N:Int) => mk(N) </k>
  claim [both-refuted-zero]: <k> w(1 |-> 5  2 |-> N:Int) => mk(0) </k>
endmodule
"#;

/// A `concrete` anywhere equation with a `requires` above an `owise` one: the `owise` premise
/// excludes exactly the arguments above 10.
const ANYWHERE_CONCRETE_REQUIRES_OVER_OWISE: &str = r#"
module ANYREQ-SYNTAX
  imports INT-SYNTAX
  syntax W ::= w(Int) [symbol(w)] | mk(Int) [symbol(mk)]
endmodule

module ANYREQ
  imports ANYREQ-SYNTAX
  imports INT
  configuration <k> $PGM:W </k>
  rule w(X) => mk(1) requires X >Int 10 [anywhere, concrete]
  rule w(_) => mk(0) [anywhere, owise]
endmodule

module ANYREQ-SPEC
  imports ANYREQ
  claim [refuted-zero]: <k> w(N:Int) => mk(0) </k> requires N <Int 5
  claim [open-zero]: <k> w(N:Int) => mk(0) </k> requires N <Int 50
  claim [held-one]: <k> w(N:Int) => mk(1) </k> requires N >Int 10
endmodule
"#;

/// The claims of `spec` whose status breaks `expected`: a claim marked `true` must end with the
/// status given, one marked `false` with any other.
fn statuses_breaking(
    source: &str,
    spec: &str,
    definition: &str,
    expected: &[(&str, bool, &str)],
) -> Vec<String> {
    let kore = compile(source, spec, definition);
    expected
        .iter()
        .filter_map(|(claim, equal, status)| {
            let found = prove(
                &kore,
                spec,
                &format!("{spec}.{claim}"),
                ProveRequest::default(),
            )
            .status;
            ((found == *status) != *equal).then(|| {
                let relation = if *equal {
                    "expected"
                } else {
                    "expected anything but"
                };
                format!("{spec}.{claim}: {found}, {relation} {status}")
            })
        })
        .collect()
}

/// An equation that matches but is set aside by a `concrete` or `symbolic` attribute still holds
/// of the application, so no lower-priority equation applies in its place: the false claims
/// that take the `owise` value are not proven, and the true claims that take the first
/// equation's value are not disproved. On a ground argument the `concrete` equation applies.
/// Among the instances of one map pattern, a set-aside one that holds is not hidden by one
/// whose `requires` is refuted; where every instance is refuted the `owise` equation applies.
#[test]
fn an_owise_equation_does_not_apply_below_a_set_aside_equation() {
    let wrong = [
        statuses_breaking(
            ANYWHERE_CONCRETE_OVER_OWISE,
            "ANYW-SPEC",
            "ANYW",
            &[
                ("w-sym-zero", false, "proven"),
                ("w-sym-one", false, "disproved"),
                ("w-3-one", true, "proven"),
            ],
        ),
        statuses_breaking(
            SYMBOLIC_FUNCTION_OVER_OWISE,
            "SYMF-SPEC",
            "SYMF",
            &[
                ("owise-zero", false, "proven"),
                ("first-one", false, "disproved"),
            ],
        ),
        statuses_breaking(
            SET_ASIDE_MAP_INSTANCE,
            "INST-SPEC",
            "INST",
            &[
                ("mixed-zero", false, "proven"),
                ("mixed-n", false, "disproved"),
                ("both-refuted-zero", true, "proven"),
            ],
        ),
    ]
    .concat();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The `owise` premise negates the competitor's left-hand side together with its `requires`, so
/// where that `requires` is refuted under the claim's condition the `owise` equation applies,
/// although `concrete` set the competitor's binding aside (`refuted-zero` is proven); where it
/// may hold, or holds, the application stays (`open-zero` is not proven, `held-one` is not
/// disproved).
#[test]
fn an_owise_equation_applies_below_a_set_aside_equation_whose_requires_is_refuted() {
    let wrong = statuses_breaking(
        ANYWHERE_CONCRETE_REQUIRES_OVER_OWISE,
        "ANYREQ-SPEC",
        "ANYREQ",
        &[
            ("refuted-zero", true, "proven"),
            ("open-zero", false, "proven"),
            ("held-one", false, "disproved"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// `total_balance` from k-distribution's regression `unification-lemmas2`: a configuration-context
/// equation (`[[ ]]`) reads the balance of the account its argument names, and an `owise`
/// equation gives 0. The first equation's left-hand side binds `WHO` to the argument and reads
/// it again as the key of an account-map entry, so on a subject whose map holds an account under
/// another symbolic key the instance matches exactly where the two keys are equal.
const ACCOUNT_BALANCE_OVER_OWISE: &str = r#"
module BALANCE-SYNTAX
endmodule

module BALANCE
  imports BALANCE-SYNTAX
  imports INT
  imports COLLECTIONS
  imports K-EQUAL

  configuration
    <set-balance>
      <k> $PGM:KItem </k>
      <accounts>
        <account multiplicity="*" type="Map">
          <accountID> .AccountId:AccountId </accountID>
          <freeBalance> 0 </freeBalance>
        </account>
      </accounts>
    </set-balance>

  syntax KItem ::= Int
  syntax AccountId ::= ".AccountId" | Int

  syntax Int ::= "total_balance" "(" AccountId ")" [function, total]
  rule total_balance(_WHO) => 0 [owise]
  rule [[ total_balance(WHO) => FREE_BALANCE ]]
    <account>
      <accountID> WHO </accountID>
      <freeBalance> FREE_BALANCE </freeBalance>
    </account>

  syntax KItem ::= "a" "(" AccountId ")"
  rule a(AID) => total_balance(AID)
endmodule

module BALANCE-SPEC
  imports BALANCE
  imports BOOL

  claim [distinct-zero]: <k> a(AID) => 0 </k>
    <accounts>
      <account> <accountID> BID </accountID> <freeBalance> 30 </freeBalance> </account>
    </accounts>
    requires AID =/=K BID

  claim [unconstrained-zero]: <k> a(_AID) => 0 </k>
    <accounts>
      <account> <accountID> _BID </accountID> <freeBalance> 30 </freeBalance> </account>
    </accounts>

  claim [equal-zero]: <k> a(AID) => 0 </k>
    <accounts>
      <account> <accountID> BID </accountID> <freeBalance> 30 </freeBalance> </account>
    </accounts>
    requires AID ==K BID

  claim [equal-balance]: <k> a(AID) => 30 </k>
    <accounts>
      <account> <accountID> BID </accountID> <freeBalance> 30 </freeBalance> </account>
    </accounts>
    requires AID ==K BID

  claim [two-one-distinct-zero]: <k> a(AID) => 0 </k>
    <accounts>
      <account> <accountID> B1 </accountID> <freeBalance> 30 </freeBalance> </account>
      <account> <accountID> B2 </accountID> <freeBalance> 40 </freeBalance> </account>
    </accounts>
    requires AID =/=K B1

  claim [two-unconstrained-zero]: <k> a(_AID) => 0 </k>
    <accounts>
      <account> <accountID> _B1 </accountID> <freeBalance> 30 </freeBalance> </account>
      <account> <accountID> _B2 </accountID> <freeBalance> 40 </freeBalance> </account>
    </accounts>

  claim [two-both-distinct-zero]: <k> a(AID) => 0 </k>
    <accounts>
      <account> <accountID> B1 </accountID> <freeBalance> 30 </freeBalance> </account>
      <account> <accountID> B2 </accountID> <freeBalance> 40 </freeBalance> </account>
    </accounts>
    requires (AID =/=K B1) andBool (AID =/=K B2)

  claim [frame-distinct-zero]: <k> a(AID) => 0 </k>
    <accounts>
      <account> <accountID> BID </accountID> <freeBalance> 30 </freeBalance> </account>
      _REST
    </accounts>
    requires AID =/=K BID
endmodule
"#;

/// The `owise` premise negates the first equation's left-hand side, which matches the subject
/// exactly where its account key equals the subject's. Where the claim's condition refutes every
/// such key equality, the `owise` value is proven (`distinct-zero`, `two-both-distinct-zero`);
/// where one key equality may hold, or holds, the application stays, so the `owise` value is not
/// proven (`unconstrained-zero`, `equal-zero`, `two-one-distinct-zero`,
/// `two-unconstrained-zero`), and where the key equality holds the first equation's value is
/// (`equal-balance`). An account map with a frame may hold the argument's account in the frame,
/// which no key disequality refutes (`frame-distinct-zero`).
#[test]
fn an_owise_equation_applies_where_the_path_condition_refutes_every_key_a_match_needs() {
    let wrong = statuses_breaking(
        ACCOUNT_BALANCE_OVER_OWISE,
        "BALANCE-SPEC",
        "BALANCE",
        &[
            ("distinct-zero", true, "proven"),
            ("unconstrained-zero", false, "proven"),
            ("equal-zero", false, "proven"),
            ("equal-balance", true, "proven"),
            ("two-one-distinct-zero", false, "proven"),
            ("two-unconstrained-zero", false, "proven"),
            ("two-both-distinct-zero", true, "proven"),
            ("frame-distinct-zero", false, "proven"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const MAP_ENTRY_ALTERNATIVES: &str = r#"
module ENTRY-SYNTAX
endmodule

module ENTRY
  imports ENTRY-SYNTAX
  imports INT
  imports MAP
  imports K-EQUAL

  syntax Rec ::= val(Int, Int)
  syntax Int ::= f(Map) [function, total]
  rule f((K:Int |-> val(K, V:Int)) _) => V
  rule f(_) => 0 [owise]

  syntax Int ::= h(Int) [function, total]

  syntax KItem ::= a(Map)
  rule a(M) => f(M)
endmodule

module ENTRY-SPEC
  imports ENTRY

  claim [decided-seven]: <k> a((1 |-> val(1, 7)) (B |-> val(B +Int 1, 8))) => 7 </k>

  claim [decided-zero]: <k> a((1 |-> val(1, 7)) (B |-> val(B +Int 1, 8))) => 0 </k>

  claim [undecided-zero]: <k> a((B |-> val(h(B), 8)) (C |-> val(h(C), 9))) => 0 </k>
endmodule
"#;

/// The first equation of `f` matches a map entry that names its own key; each subject entry is
/// an alternative of the match. The entry at 1 matches by itself with 7; the entry at `B` would
/// need `B +Int 1` to equal `B`, which the matcher leaves undecided. A matching the matcher
/// decides is an instance of the equation in every model, so `f` is 7 whatever the other entry
/// is (`decided-seven`), and the `owise` value is not proven (`decided-zero`). Where every entry
/// is undecided (`h` has no equations, so `h(B)` may equal `B`), the application stays and the
/// `owise` value is not proven (`undecided-zero`, false where `h(B)` is `B`).
#[test]
fn a_decided_map_entry_applies_beside_an_undecided_one() {
    let wrong = statuses_breaking(
        MAP_ENTRY_ALTERNATIVES,
        "ENTRY-SPEC",
        "ENTRY",
        &[
            ("decided-seven", true, "proven"),
            ("decided-zero", false, "proven"),
            ("undecided-zero", false, "proven"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const ENTRY_BESIDE_A_FRAME: &str = r#"
module FRAME-SYNTAX
endmodule

module FRAME
  imports FRAME-SYNTAX
  imports INT
  imports MAP
  imports SET
  imports BOOL

  syntax Int ::= cnt(Map) [function, total]
  rule cnt((_:Int |-> _:Int) R) => 1 +Int cnt(R)
  rule cnt(_) => 0 [owise]

  syntax Set ::= srest(Set) [function, total]
  rule srest(SetItem(X:Int) R) => R requires X >Int 10
  rule srest(S) => S [owise]

  syntax KItem ::= run(Int) | runs(Set)
endmodule

module FRAME-SPEC
  imports FRAME

  claim [cnt-one]: <k> run(cnt((1 |-> 2) M)) => run(1 +Int cnt(M)) </k>

  claim [cnt-constant]: <k> run(cnt((1 |-> 2) _M)) => run(1) </k>

  claim [cnt-frame]: <k> run(cnt((1 |-> 2) M)) => run(cnt(M)) </k>

  claim [srest-rest]: <k> runs(srest(SetItem(20) SetItem(A) S)) => runs(SetItem(A) S) </k>
    requires A <Int 5

  claim [srest-drop]: <k> runs(srest(SetItem(20) SetItem(A) S)) => runs(S) </k>
    requires A <Int 5

  claim [srest-keep]: <k> runs(srest(SetItem(20) SetItem(A) S)) => runs(SetItem(20) S) </k>
    requires A <Int 5
endmodule
"#;

/// A free pattern key or element matches an explicit entry of a collection with a frame, binding
/// the pattern's rest to the other entries and the frame; the frame may hold further matching
/// entries, which evaluation does not decide. The explicit entry's matching is an instance of the
/// equation by itself, so `cnt((1 |-> 2) M)` is `1 +Int cnt(M)` (`cnt-one`) and `srest` drops the
/// element 20 alone (`srest-rest`, where `A` is below the threshold); a value that drops the
/// frame (`cnt-constant`, `srest-drop`) or keeps the entry (`cnt-frame`, `srest-keep`) is not
/// proven.
#[test]
fn a_free_key_applies_through_an_explicit_entry_beside_a_frame() {
    let wrong = statuses_breaking(
        ENTRY_BESIDE_A_FRAME,
        "FRAME-SPEC",
        "FRAME",
        &[
            ("cnt-one", true, "proven"),
            ("cnt-constant", false, "proven"),
            ("cnt-frame", false, "proven"),
            ("srest-rest", true, "proven"),
            ("srest-drop", false, "proven"),
            ("srest-keep", false, "proven"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const NESTED_STORE_OVER_OWISE: &str = r#"
module NEST-SYNTAX
endmodule

module NEST
  imports NEST-SYNTAX
  imports INT
  imports MAP
  imports BOOL
  imports K-EQUAL

  configuration
    <top>
      <k> $PGM:KItem </k>
      <accounts>
        <account multiplicity="*" type="Map">
          <id> 0 </id>
          <store> .Map </store>
        </account>
      </accounts>
    </top>

  syntax Int ::= get(Int, Int) [function, total]
  rule [[ get(ACCT, KEY) => V ]]
    <account>
      <id> ACCT </id>
      <store> ... KEY |-> V:Int ... </store>
    </account>
  rule get(_, _) => 0 [owise]

  syntax KItem ::= a(Int, Int)
  rule a(A, K) => get(A, K)
endmodule

module NEST-SPEC
  imports NEST

  claim [both]: <k> a(A, K) => 0 </k>
    <accounts>
      <account> <id> _B1 </id> <store> K1 |-> 5 </store> </account>
      <account> <id> B2 </id> <store> _K2:Int |-> 6 </store> </account>
    </accounts>
    requires (A =/=Int B2) andBool (K =/=Int K1)

  claim [both-keys]: <k> a(_A, K) => 0 </k>
    <accounts>
      <account> <id> _B1 </id> <store> K1 |-> 5 </store> </account>
      <account> <id> _B2 </id> <store> K2:Int |-> 6 </store> </account>
    </accounts>
    requires (K =/=Int K1) andBool (K =/=Int K2)

  claim [acct-only]: <k> a(A, _K) => 0 </k>
    <accounts>
      <account> <id> _B1 </id> <store> _K1:Int |-> 5 </store> </account>
      <account> <id> B2 </id> <store> _K2:Int |-> 6 </store> </account>
    </accounts>
    requires A =/=Int B2

  claim [key-only]: <k> a(A, K) => 0 </k>
    <accounts>
      <account> <id> B1 </id> <store> K1 |-> 5 </store> </account>
      <account> <id> _B2 </id> <store> _K2:Int |-> 6 </store> </account>
    </accounts>
    requires (K =/=Int K1) andBool (A =/=Int B1)
endmodule
"#;

/// Accounts whose entries hold a storage map: `get(A, K)` is the value at `K` in the store of
/// account `A`, else 0. Each account is an alternative of the first equation's match, which
/// holds where `A` is that account's identifier and `K` its store's key. Where the path
/// condition refutes one of the two equalities for each account, the `owise` value is proven
/// (`both`, `both-keys`); where one account and key may still match (`A = B1, K = K1` gives 5 in
/// `acct-only`, `A = B2, K = K2` gives 6 in `key-only`), it is not. The store keys are declared
/// `Int`: a key variable that occurs once is otherwise inferred as `KItem`, and an `Int` pattern
/// key against a `KItem` variable leaves that account's alternative undecided.
#[test]
fn an_owise_equation_applies_where_every_nested_store_entry_is_refuted() {
    let wrong = statuses_breaking(
        NESTED_STORE_OVER_OWISE,
        "NEST-SPEC",
        "NEST",
        &[
            ("both", true, "proven"),
            ("both-keys", true, "proven"),
            ("acct-only", false, "proven"),
            ("key-only", false, "proven"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const CONCATENATION_OVER_OWISE: &str = r#"
module CONCAT-SYNTAX
endmodule

module CONCAT
  imports CONCAT-SYNTAX
  imports INT
  imports MAP
  imports SET
  imports LIST
  imports BOOL

  configuration <k> $PGM:K </k>
  syntax KItem ::= run(Int)

  syntax Int ::= m2(Map) [function, total]
  rule m2(M1:Map M2:Map) => 1 requires size(M1) ==Int 1
  rule m2(_) => 0 [owise]

  syntax Int ::= s2(Set) [function, total]
  rule s2(S1:Set S2:Set) => 1 requires size(S1) ==Int 1
  rule s2(_) => 0 [owise]

  syntax Int ::= l2(List) [function, total]
  rule l2(L1:List L2:List) => 1 requires size(L1) ==Int 1
  rule l2(_) => 0 [owise]
endmodule

module CONCAT-SPEC
  imports CONCAT

  claim [m2-zero]: <k> run(m2(A B)) => run(0) </k> requires size(A) ==Int 2 andBool size(B) ==Int 1
  claim [m2-one]: <k> run(m2(A _B)) => run(1) </k> requires size(A) ==Int 1
  claim [s2-zero]: <k> run(s2(A B)) => run(0) </k> requires size(A) ==Int 2 andBool size(B) ==Int 1
  claim [s2-one]: <k> run(s2(A _B)) => run(1) </k> requires size(A) ==Int 1
  claim [l2-zero]: <k> run(l2(A B)) => run(0) </k> requires size(A) ==Int 2 andBool size(B) ==Int 1
  claim [l2-one]: <k> run(l2(A _B)) => run(1) </k> requires size(A) ==Int 1
endmodule
"#;

/// A concatenation of two collection variables below an equation's root is matched against the
/// subject's concatenation `A B` as written, `M1 := A`, `M2 := B`; but concatenation is
/// associative and commutative, so `M1 := B` matches as well (and for a list, `L1 :=` the first
/// item of `A`). Where the `requires` fails only under the written split (`size(A) = 2`,
/// `size(B) = 1`), the equation is not refuted, so the `owise` value is not proven (`*-zero`);
/// where it holds under that split, the first equation applies (`*-one`).
#[test]
fn an_owise_equation_does_not_apply_where_only_the_written_split_of_a_concatenation_fails() {
    let wrong = statuses_breaking(
        CONCATENATION_OVER_OWISE,
        "CONCAT-SPEC",
        "CONCAT",
        &[
            ("m2-zero", false, "proven"),
            ("m2-one", true, "proven"),
            ("s2-zero", false, "proven"),
            ("s2-one", true, "proven"),
            ("l2-zero", false, "proven"),
            ("l2-one", true, "proven"),
        ],
    );
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// `td` is declared `total`, but `td(0)` is `10 /Int 0`, bottom: only the normalization of a
/// successor holding it finds the result undefined.
const TOTAL_SIBLING: &str = r#"
module TSIB-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= "done" [symbol(done)]
                | val(Int) [symbol(val)]
                | sib(Int) [symbol(sib)]
                | bis(Int) [symbol(bis)]
                | sibr(Int) [symbol(sibr)]
                | one(Int) [symbol(one)]
  syntax Int ::= td(Int) [function, total, symbol(td)]
endmodule

module TSIB
  imports TSIB-SYNTAX
  imports INT
  configuration <k> $PGM:Prog </k>

  rule [tdeq]:   td(I) => 10 /Int I
  rule [sibtd]:  <k> sib(_) => val(td(0)) </k>
  rule [sibok]:  <k> sib(_) => done </k>
  rule [bisok]:  <k> bis(_) => done </k>
  rule [bistd]:  <k> bis(_) => val(td(0)) </k>
  rule [sibrtd]: <k> sibr(_) => val(td(0)) </k>
  rule [sibrok]: <k> sibr(I) => done </k> requires I >Int 0
  rule [onetd]:  <k> one(I) => val(td(I)) </k>
endmodule

module TSIB-SPEC
  imports TSIB

  claim [sib-one]:       <k> sib(0) => done </k> [one-path]
  claim [bis-one]:       <k> bis(0) => done </k> [one-path]
  claim [sibr-one]:      <k> sibr(X) => done </k> requires X >Int 0 [one-path]
  claim [sibr-zero-one]: <k> sibr(0) => done </k> [one-path]
  claim [one-zero-one]:  <k> one(0) => done </k> [one-path]
  claim [sib-all]:       <k> sib(0) => done </k>
  claim [bis-all]:       <k> bis(0) => done </k>
endmodule
"#;

/// A one-path claim steps by the first rule of a priority that gives its configuration a
/// defined result, as strategy `any` does, so a result found undefined only by normalizing the
/// successor leaves the configuration to the later rules of the priority: `sib(0)` reaches `done`
/// by `sibok` although `sibtd` comes first, as `bis(0)` does in the other order, and so does
/// `sibr(X)` where `X >Int 0`. Where no rule gives a defined result (`sibr(0)`, `one(0)`) the
/// step is undefined and the claim is not proven. An all-path claim has no path through a
/// successor that denotes no state, so `sib(0) => done` and `bis(0) => done` are proven too:
/// `sibtd`'s successor is `\bottom`, and `sibok`'s reaches `done`.
#[test]
fn a_one_path_claim_takes_a_later_rule_where_a_result_is_undefined_after_the_step() {
    let statuses = claim_statuses(
        TOTAL_SIBLING,
        "TSIB-SPEC",
        "TSIB",
        &[
            "sib-one",
            "bis-one",
            "sibr-one",
            "sibr-zero-one",
            "one-zero-one",
            "sib-all",
            "bis-all",
        ],
    );
    assert_eq!(
        statuses,
        [
            ("sib-one", "proven"),
            ("bis-one", "proven"),
            ("sibr-one", "proven"),
            ("sibr-zero-one", "failed"),
            ("one-zero-one", "failed"),
            ("sib-all", "proven"),
            ("bis-all", "proven"),
        ]
        .map(|(claim, status)| (claim.to_owned(), status.to_owned()))
    );
}

/// Proofs read a `\bottom` successor as no successor however the `\bottom` is found
/// (design/undefined-successor.md §3, reading R). An all-path claim `φ => ∀◇ψ` requires every
/// path to reach `ψ`, and a `\bottom` successor is no state, so no path: it imposes no obligation.
/// A one-path claim steps as strategy `any` does. Over the matrix of `undefined_step_coverage.rs`,
/// `p(0) => done` is proven, one-path and all-path, where a rule of the `\bottom` rule's priority
/// rewrites `p(0)` to `done`; where the step is undefined (a lower-priority rule, no other rule,
/// two `\bottom` rules) it fails on the step's one `Trivial` leaf, the configuration `p(0)` one
/// step below, never on a `Vacuous` leaf: the configuration has instances, and they have no
/// successor.
#[test]
fn a_proof_reads_a_bottom_successor_as_no_successor() {
    use undefined_successor::{Shape, matrix_source, programs};
    let mut claims = String::new();
    for (program, _, _) in programs() {
        claims.push_str(&format!(
            "  claim [o-{program}]: <k> {program}(0) => done </k> [one-path]\n  claim [a-{program}]: <k> {program}(0) => done </k>\n"
        ));
    }
    let source = format!(
        "{}\nmodule FU42-SPEC\n  imports FU42\n{claims}endmodule\n",
        matrix_source()
    );
    let kore = compile(&source, "FU42-SPEC", "FU42");
    let mut wrong = Vec::new();
    for (program, route, shape) in programs() {
        let expected = if shape == Shape::Covering {
            "proven"
        } else {
            "failed"
        };
        for claim in [format!("o-{program}"), format!("a-{program}")] {
            let result = prove(
                &kore,
                "FU42-SPEC",
                &format!("FU42-SPEC.{claim}"),
                ProveRequest::default(),
            );
            let outcomes = result
                .leaves
                .iter()
                .map(|leaf| leaf.outcome)
                .collect::<Vec<_>>();
            let states = leaf_text(&result);
            let read_r = result.status == expected
                && match expected {
                    "proven" => outcomes
                        .iter()
                        .all(|outcome| *outcome == ProofLeafOutcomeOutput::Proven),
                    _ => {
                        outcomes == [ProofLeafOutcomeOutput::Trivial]
                            && result.leaves[0].depth == 1
                            && states[0].contains(&format!("Lbl{program}{{}}("))
                    }
                };
            if !read_r {
                wrong.push(format!(
                    "{claim} ({}, {shape:?}): {} {outcomes:?} {states:?}, expected {expected}",
                    route.name, result.status
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Shapes beside the matrix whose candidate `<p>b` the step's normalization counts defined while
/// its proof state is `\bottom`: its successor is defined by simplification, and only the
/// solver, given the conditions of two equations' `ensures` together (`N > 5` and `N < 3`),
/// finds it empty. `<p>a` is `\bottom` everywhere; `spc`/`sqc` take `N > 10`; in `sd` two such
/// candidates sit beside `sda`. `sr` and `sq` declare their rules in the other order.
///
/// In `ha`, `hb` and `hc` such candidates come first and a defined rule last, so a one-path step
/// that committed to them would drop the rule that gives their instances a successor: `haa`
/// takes every `N` to `done`, `hba` gives every `N =/= 0` a successor, and `hca` takes `N > 0`
/// to `done`.
const SOLVER_BOTTOM_SIBLING: &str = r#"
module FU42-SOLVER
  imports FU42
  syntax Prog ::= sa(Int) [symbol(sa)] | sr(Int) [symbol(sr)] | sp(Int) [symbol(sp)]
                | sq(Int) [symbol(sq)] | sd(Int) [symbol(sd)]
                | ha(Int) [symbol(ha)] | hb(Int) [symbol(hb)] | hc(Int) [symbol(hc)]
  syntax Int ::= gtf(Int) [function, total, symbol(gtf)]
               | ltf(Int) [function, total, symbol(ltf)]
  rule [gtfeq]: gtf(I) => 1 ensures I >Int 5
  rule [ltfeq]: ltf(I) => 2 ensures I <Int 3
  rule [saa]: <k> sa(_) => val(tb(0)) </k>
  rule [sab]: <k> sa(X) => w(gtf(X) +Int ltf(X)) </k>
  rule [srb]: <k> sr(X) => w(gtf(X) +Int ltf(X)) </k>
  rule [sra]: <k> sr(_) => val(tb(0)) </k>
  rule [spa]: <k> sp(_) => val(tb(0)) </k>
  rule [spb]: <k> sp(X) => w(gtf(X) +Int ltf(X)) </k> requires X >Int 0
  rule [spc]: <k> sp(X) => done </k> requires X >Int 10
  rule [sqc]: <k> sq(X) => done </k> requires X >Int 10
  rule [sqb]: <k> sq(X) => w(gtf(X) +Int ltf(X)) </k> requires X >Int 0
  rule [sqa]: <k> sq(_) => val(tb(0)) </k>
  rule [sda]: <k> sd(_) => val(tb(0)) </k>
  rule [sdb]: <k> sd(X) => w(gtf(X) +Int ltf(X)) </k>
  rule [sdc]: <k> sd(X) => w(ltf(X) +Int gtf(X)) </k> requires X >Int -5
  rule [hac]: <k> ha(X) => w(gtf(X) +Int ltf(X)) </k> requires X >Int -5
  rule [hab]: <k> ha(X) => w(ltf(X) +Int gtf(X)) </k>
  rule [haa]: <k> ha(_) => done </k>
  rule [hbb]: <k> hb(X) => w(gtf(X) +Int ltf(X)) </k>
  rule [hba]: <k> hb(X) => val(tb(X)) </k>
  rule [hcb]: <k> hc(X) => w(gtf(X) +Int ltf(X)) </k>
  rule [hca]: <k> hc(X) => done </k> requires X >Int 0
endmodule
"#;

/// The instances of a proof leaf's state as KORE text over the claim's `N`: its constraints, and
/// with `definedness` the definedness of its term too, with every other variable existentially
/// closed; `None` when the state is `\bottom`.
fn leaf_condition(pattern: &Pattern, definedness: bool) -> Option<String> {
    let (mut terms, mut predicates) = (Vec::new(), Vec::new());
    if !leaf_conjuncts(pattern, &mut terms, &mut predicates) {
        return None;
    }
    let printer = Printer::compact();
    let body = terms
        .iter()
        .filter(|_| definedness)
        .map(|term| format!("\\ceil{{{TOP}, {TOP}}}({})", printer.print_pattern(term)))
        .chain(
            predicates
                .iter()
                .map(|predicate| printer.print_pattern(predicate)),
        )
        .reduce(|left, right| format!("\\and{{{TOP}}}({left}, {right})"))
        .unwrap_or_else(|| format!("\\top{{{TOP}}}()"));
    let variable =
        regex::Regex::new(r"([A-Za-z][A-Za-z0-9'\-]*):(Sort[A-Za-z0-9'\-]*\{\})").unwrap();
    let mut others = variable
        .captures_iter(&body)
        .map(|capture| (capture[1].to_owned(), capture[2].to_owned()))
        .filter(|(name, _)| name != "VarN")
        .collect::<Vec<_>>();
    others.sort();
    others.dedup();
    Some(others.into_iter().fold(body, |body, (name, sort)| {
        format!("\\exists{{{TOP}}}({name}:{sort}, {body})")
    }))
}

/// Split a leaf's state into its term conjuncts and its predicate conjuncts; `false` when a
/// conjunct is `\bottom`.
fn leaf_conjuncts<'p>(
    pattern: &'p k_rust::kore::ast::Pattern,
    terms: &mut Vec<&'p k_rust::kore::ast::Pattern>,
    predicates: &mut Vec<&'p k_rust::kore::ast::Pattern>,
) -> bool {
    use k_rust::kore::ast::Pattern;
    match pattern {
        Pattern::And { arguments, .. } => arguments
            .iter()
            .all(|argument| leaf_conjuncts(argument, terms, predicates)),
        Pattern::Bottom { .. } => false,
        Pattern::Top { .. } => true,
        Pattern::Application { .. }
        | Pattern::AssociativeApplication { .. }
        | Pattern::Variable(_)
        | Pattern::DomainValue { .. } => {
            terms.push(pattern);
            true
        }
        predicate => {
            predicates.push(predicate);
            true
        }
    }
}

/// The configuration of a proof leaf's state as KORE text, without its constraints.
fn leaf_term(pattern: &Pattern) -> String {
    let (mut terms, mut predicates) = (Vec::new(), Vec::new());
    leaf_conjuncts(pattern, &mut terms, &mut predicates);
    let printer = Printer::compact();
    terms
        .iter()
        .map(|term| printer.print_pattern(term))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

const TOP: &str = "SortGeneratedTopCell{}";

/// Whether the solver finds an instance of `condition` (KORE text over `N`), on a configuration
/// that does not constrain `N`.
fn has_instance(backend: &mut Backend, condition: &str) -> Result<bool, String> {
    use k_rust::backend::PatternRequest;
    use k_rust::kore::parser::parse_pattern;
    let configuration = r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortProg{}, SortKItem{}}(Lbldone{}()), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0")))"#;
    let pattern = parse_pattern(&format!("\\and{{{TOP}}}({configuration}, {condition})"))
        .map_err(|error| format!("{error:?}"))?;
    let model = backend
        .model_answer(PatternRequest::new(pattern))
        .map_err(|error| format!("{error:?}"))?;
    match model["satisfiable"].as_str() {
        Some("sat") => Ok(true),
        Some("unsat") => Ok(false),
        other => Err(format!("{other:?}: {:?}", model.get("reason"))),
    }
}

/// Reading R as a class property, decided by the solver: a `\bottom` successor is no successor,
/// so the leaves of a proof partition its claim's instances. For every program of the matrix
/// over a symbolic `N`, and for the shapes of [`SOLVER_BOTTOM_SIBLING`], one-path and
/// all-path, (1) the leaves' constraints cover every `N` (no gap: an instance on no leaf would be
/// neither a path nor an undefined step, and could let an all-path claim be proven over it; a
/// leaf stands for its constraints' instances here, since a term a `preserves-definedness` rule
/// or a `total` symbol built is trusted defined); (2) an undefined step (`Trivial` leaf) shares
/// no instance with any other leaf, each leaf taken with its term's definedness (no overlap: an
/// instance with no successor is on exactly one undefined-step leaf and on no path); (3) a
/// `Vacuous` leaf has no instance. Path leaves may share instances: an instance two defined
/// candidates take has two successors.
///
/// A one-path step follows one successor per instance, so a successor it drops leaves no leaf,
/// and (1) and (2) cannot see it. A one-path claim holds when some path reaches its target, so an
/// instance may end on an undefined step only when no rule that applies gives it a successor:
/// (4) every instance of a one-path `Trivial` leaf lies on an all-path `Trivial` leaf of the same
/// configuration. The all-path step takes every rule's successors, and (1) and (2) hold for its
/// leaves, so its `Trivial` leaves are exactly the instances no rule gives a successor.
///
/// The `q` route (`te(X)` of the `total` `te`, whose equation `ensures X =/=Int 0`) has a gap
/// at `N = 0` that is not a `\bottom` successor's: the equation's `ensures` joins the
/// successor's constraints, so the successor stands for `N =/= 0` only, and the instance `0`,
/// on which `te(0)` is `\bottom`, is on no leaf. The claims with that gap are listed exactly,
/// and for them (1) is asked twice: some instance is on no leaf, and none other than `N = 0` is,
/// so a change that closes the gap or widens it beyond `N = 0` fails here.
#[test]
fn the_leaves_of_a_symbolic_proof_partition_its_instances() {
    use undefined_successor::{matrix_source, programs};
    const EQUATION_ENSURES_GAP: [&str; 7] =
        ["o-qc", "o-qp", "a-qp", "o-qo", "a-qo", "o-qw", "a-qw"];
    let mut names = programs()
        .into_iter()
        .map(|(program, _, _)| program)
        .collect::<Vec<_>>();
    names.extend(["sa", "sr", "sp", "sq", "sd", "ha", "hb", "hc"].map(str::to_owned));
    let mut claims = String::new();
    for program in &names {
        claims.push_str(&format!(
            "  claim [o-{program}]: <k> {program}(N) => done </k> [one-path]\n  claim [a-{program}]: <k> {program}(N) => done </k>\n"
        ));
    }
    for claim in EQUATION_ENSURES_GAP {
        assert!(
            names.iter().any(|program| claim[2..] == **program),
            "{claim} is not a claim of this test"
        );
    }
    let source = format!(
        "{}{SOLVER_BOTTOM_SIBLING}\nmodule FU42-SPEC\n  imports FU42-SOLVER\n{claims}endmodule\n",
        matrix_source()
    );
    let kore = compile(&source, "FU42-SPEC", "FU42-SOLVER");
    let mut backend = Backend::new(&kore, "FU42-SPEC", BackendOptions::DEFAULT).unwrap();
    let top = format!("\\top{{{TOP}}}()");
    let not_zero = format!(
        "\\not{{{TOP}}}(\\equals{{SortInt{{}}, {TOP}}}(VarN:SortInt{{}}, \\dv{{SortInt{{}}}}(\"0\")))"
    );
    let mut wrong = Vec::new();
    for program in &names {
        // The all-path claim first: its `Trivial` leaves, by configuration, are what the
        // one-path claim's are checked against (4).
        let mut all_path_trivial = Vec::<(String, String)>::new();
        for claim in [format!("a-{program}"), format!("o-{program}")] {
            let one_path = claim.starts_with("o-");
            // Every leaf, not only the first counterexample: the leaves are the partition.
            let result = backend
                .prove_kore(ProveRequest {
                    claim: Some(format!("FU42-SPEC.{claim}")),
                    max_counterexamples: 100,
                    ..ProveRequest::default()
                })
                .unwrap_or_else(|error| panic!("{claim}: {error:?}"));
            if result.unexplored_states != 0 {
                wrong.push(format!(
                    "{claim}: {} unexplored states",
                    result.unexplored_states
                ));
                continue;
            }
            let leaves = result
                .leaves
                .iter()
                .map(|leaf| {
                    (
                        leaf.outcome,
                        leaf_condition(&leaf.state, false),
                        leaf_condition(&leaf.state, true),
                        leaf_term(&leaf.state),
                    )
                })
                .collect::<Vec<_>>();
            // A condition `\top` holds on every instance; the solver is asked about the rest.
            let mut check = |what: String, conditions: Vec<&String>, expected: bool| {
                let rest = conditions
                    .into_iter()
                    .filter(|condition| **condition != top)
                    .cloned()
                    .reduce(|left, right| format!("\\and{{{TOP}}}({left}, {right})"));
                let Some(condition) = rest else {
                    if expected {
                        return;
                    }
                    wrong.push(format!(
                        "{claim} ({}): {what}: every instance",
                        result.status
                    ));
                    return;
                };
                match has_instance(&mut backend, &condition) {
                    Ok(found) if found == expected => {}
                    found => wrong.push(format!(
                        "{claim} ({}): {what}: {found:?} on {condition}",
                        result.status
                    )),
                }
            };
            let conditions = leaves
                .iter()
                .filter_map(|(_, condition, _, _)| condition.clone())
                .collect::<Vec<_>>();
            // The instances on no leaf; `None` when a leaf holds on every instance.
            let gap = if conditions.is_empty() {
                Some(top.clone())
            } else if conditions.contains(&top) {
                None
            } else {
                let union = conditions
                    .into_iter()
                    .reduce(|left, right| format!("\\or{{{TOP}}}({left}, {right})"))
                    .unwrap();
                Some(format!("\\not{{{TOP}}}({union})"))
            };
            if EQUATION_ENSURES_GAP.contains(&claim.as_str()) {
                let gap = gap.unwrap_or_else(|| format!("\\bottom{{{TOP}}}()"));
                check("no equation-ensures gap".into(), vec![&gap], true);
                check(
                    "an instance on no leaf other than N = 0".into(),
                    vec![&gap, &not_zero],
                    false,
                );
            } else if let Some(gap) = gap {
                check("an instance on no leaf".into(), vec![&gap], false);
            }
            for (index, (outcome, _, condition, term)) in leaves.iter().enumerate() {
                let Some(condition) = condition else { continue };
                match outcome {
                    ProofLeafOutcomeOutput::Vacuous => check(
                        format!("an instance on the vacuous leaf {index}"),
                        vec![condition],
                        false,
                    ),
                    ProofLeafOutcomeOutput::Trivial => {
                        for (other, (_, _, other_condition, _)) in leaves.iter().enumerate() {
                            let Some(other_condition) =
                                other_condition.as_ref().filter(|_| other != index)
                            else {
                                continue;
                            };
                            check(
                                format!(
                                    "an instance on the trivial leaf {index} and the leaf {other}"
                                ),
                                vec![condition, other_condition],
                                false,
                            );
                        }
                        if !one_path {
                            all_path_trivial.push((term.clone(), condition.clone()));
                            continue;
                        }
                        let undefined = all_path_trivial
                            .iter()
                            .filter(|(all_path_term, _)| all_path_term == term)
                            .map(|(_, all_path_condition)| all_path_condition.clone())
                            .reduce(|left, right| format!("\\or{{{TOP}}}({left}, {right})"))
                            .map_or_else(
                                || top.clone(),
                                |undefined| format!("\\not{{{TOP}}}({undefined})"),
                            );
                        check(
                            format!(
                                "an instance on the one-path trivial leaf {index} that a rule gives a successor"
                            ),
                            vec![condition, &undefined],
                            false,
                        );
                    }
                    _ => {}
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The one-point rule on a rule's `ensures`: `ra`'s existential `?Y`, equated with the defined
/// `X *Int 2`, is replaced by it wherever the step's predicates mention it, so the leaf that
/// keeps `ra`'s condition prints `N *Int 2 >Int 4` instead of
/// `\exists ?Y. (?Y = N *Int 2 /\ N *Int 2 >Int 4)`, the same instances.
#[test]
fn a_rule_existential_equated_with_a_defined_term_prints_as_that_term() {
    let source = r#"
module ONEPOINT
  imports INT
  imports BOOL
  syntax Pgm ::= "done" [symbol(done)] | val(Int) [symbol(val)] | r(Int) [symbol(r)]
  configuration <k> $PGM:Pgm </k>
  rule [ra]: <k> r(X) => val(?Y) </k> ensures ?Y ==Int X *Int 2 andBool ?Y >Int 4
  rule [rb]: <k> r(_) => done </k> [priority(60)]
endmodule
module ONEPOINT-SPEC
  imports ONEPOINT
  claim [a-r]: <k> r(N) => done </k>
endmodule
"#;
    let kore = compile(source, "ONEPOINT-SPEC", "ONEPOINT");
    let result = prove(
        &kore,
        "ONEPOINT-SPEC",
        "ONEPOINT-SPEC.a-r",
        ProveRequest::default(),
    );
    let states = leaf_text(&result);
    let condition = r#"\equals{SortBool{}, SortGeneratedTopCell{}}(\dv{SortBool{}}("true"), Lbl'Unds-GT-'Int'Unds'{}(Lbl'UndsStar'Int'Unds'{}(VarN:SortInt{}, \dv{SortInt{}}("2")), \dv{SortInt{}}("4")))"#;
    assert_eq!(result.status, "failed", "{states:?}");
    assert!(
        states.iter().any(|state| state.contains(condition)),
        "{states:?}"
    );
    assert!(
        states.iter().all(|state| !state.contains("\\exists")),
        "{states:?}"
    );
}

/// A claim whose left-hand side is a disjunction is one claim per disjunct, all under the claim's
/// label and unique id, and it holds only if every disjunct does. A prove request proves one
/// disjunct, so a label or unique id that names such a claim is refused with the `#index`
/// selectors of its disjuncts, and each disjunct is proven through its own.
#[test]
fn a_disjunctive_claim_is_proven_one_disjunct_at_a_time() {
    let source = r#"
module DEFPROBE
  imports INT
  imports BOOL
  imports BASIC-K
  syntax Res ::= yes(Int) [symbol(yes)] | pos(Int, Int) [symbol(pos)]
  configuration <k> $PGM:Res </k>
  rule [pos]: pos(X, Y) => yes(X /Int Y) requires X /Int Y >Int 0
endmodule
module DISJ-SPEC
  imports DEFPROBE
  claim [disj]: <k> (pos(X, 1) #Or pos(X, 0)) => yes(?_) </k> requires X >Int 0
endmodule
"#;
    let kore = compile(source, "DISJ-SPEC", "DEFPROBE");
    let mut backend = Backend::new(&kore, "DISJ-SPEC", BackendOptions::DEFAULT).unwrap();
    let selector = "DISJ-SPEC.disj";
    let error = backend
        .prove_kore(ProveRequest {
            claim: Some(selector.to_owned()),
            ..ProveRequest::default()
        })
        .expect_err(selector);
    assert!(
        error.message().contains("2 left-hand disjuncts") && error.message().contains("#0, #1"),
        "{selector}: {error:?}"
    );
    assert_eq!(
        prove(&kore, "DISJ-SPEC", "#0", ProveRequest::default()).status,
        "proven"
    );
    assert_ne!(
        prove(&kore, "DISJ-SPEC", "#1", ProveRequest::default()).status,
        "proven"
    );
}

/// A circularity selector naming a disjunctive claim makes each of its disjuncts available.
/// `c: u(2) => done()` steps to `t(2)`, which no rule rewrites; the second disjunct of
/// `disj: (t(1) #Or t(2)) => done()`, applied as a circularity, closes it. With only the claim
/// itself as circularity, `c` fails.
#[test]
fn a_circularity_selector_names_every_disjunct_of_its_claim() {
    let source = r#"
module CIRCS
  imports INT
  imports BOOL
  imports BASIC-K
  syntax Res ::= t(Int) [symbol(t)] | u(Int) [symbol(u)] | done() [symbol(done)]
  configuration <k> $PGM:Res </k>
  rule <k> t(1) => done() </k>
  rule <k> u(X) => t(X) </k>
endmodule
module CIRCS-SPEC
  imports CIRCS
  claim [disj]: <k> (t(1) #Or t(2)) => done() </k>
  claim [c]: <k> u(2) => done() </k>
endmodule
"#;
    let kore = compile(source, "CIRCS-SPEC", "CIRCS");
    let alone = prove(&kore, "CIRCS-SPEC", "CIRCS-SPEC.c", ProveRequest::default());
    assert_ne!(alone.status, "proven", "{alone:?}");
    let assumed = prove(
        &kore,
        "CIRCS-SPEC",
        "CIRCS-SPEC.c",
        ProveRequest {
            circularities: Some(vec!["CIRCS-SPEC.disj".into(), "CIRCS-SPEC.c".into()]),
            ..ProveRequest::default()
        },
    );
    assert_eq!(assumed.status, "proven", "{assumed:?}");
}

/// `DEFPROBE-SPEC` over `DEFPROBE`, compiled as `kprove` compiles it, with the
/// claims of `HAND`, hand-written KORE over the same configuration: `neg` and `eq` state in KORE
/// what `cnegml` and `cmeq` state in K (each holds exactly at `Y = 0`, where `pos(X, 0)` is stuck),
/// and `rhsneg` and `rhseq` are destinations that fail where `Y` (or exactly one of `Y` and `Z`) is
/// 0. Returns the backend and the name of the module that holds `HAND`.
fn defprobe_backend() -> (Backend, String) {
    const SORT: &str = "SortGeneratedTopCell{}";
    let top = |program: &str| {
        format!(
            "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortRes{{}}, SortKItem{{}}}}({program}), dotk{{}}())), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))"
        )
    };
    let and = |left: &str, right: &str| format!("\\and{{{SORT}}}({left}, {right})");
    let not = |predicate: &str| format!("\\not{{{SORT}}}({predicate})");
    let holds = |term: &str| {
        format!("\\equals{{SortBool{{}}, {SORT}}}(\\dv{{SortBool{{}}}}(\"true\"), {term})")
    };
    let int = |value: i64| format!("\\dv{{SortInt{{}}}}(\"{value}\")");
    let quotient = |divisor: &str| format!("Lbl'UndsSlsh'Int'Unds'{{}}(X:SortInt{{}}, {divisor})");
    let equals =
        |left: &str, right: &str| format!("\\equals{{SortInt{{}}, {SORT}}}({left}, {right})");
    let y = quotient("Y:SortInt{}");
    let z = quotient("Z:SortInt{}");
    let done = "Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortRes{}, SortKItem{}}(Lbldone{}()), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(Var'QuesUnds'Gen1:SortInt{}))";
    let pos = top("Lblpos{}(X:SortInt{}, Y:SortInt{})");
    let w3 = top("Lblw3{}(X:SortInt{}, Y:SortInt{}, Z:SortInt{})");
    let negated = and(
        &not(&holds(&format!(
            "Lbl'Unds-GT-'Int'Unds'{{}}({y}, {})",
            int(5)
        ))),
        &not(&holds(&format!(
            "Lbl'Unds-LT-Eqls'Int'Unds'{{}}({y}, {})",
            int(5)
        ))),
    );
    let to_done = |constraint: &str| {
        format!(
            "\\implies{{{SORT}}}({}, weakAlwaysFinally{{{SORT}}}(\\exists{{{SORT}}}(Var'QuesUnds'Gen1:SortInt{{}}, \\and{{{SORT}}}({done}, \\top{{{SORT}}}()))))",
            and(&pos, constraint)
        )
    };
    let to_self = |constraint: &str| {
        format!(
            "\\implies{{{SORT}}}({w3}, weakAlwaysFinally{{{SORT}}}({}))",
            and(&w3, constraint)
        )
    };
    let times_zero = |term: &str| format!("Lbl'UndsStar'Int'Unds'{{}}({term}, {})", int(0));
    let claims = [
        ("neg", to_done(&negated)),
        (
            "eq",
            to_done(&equals(
                &y,
                &format!("Lbl'UndsPlus'Int'Unds'{{}}({y}, {})", int(1)),
            )),
        ),
        ("rhsneg", to_self(&negated)),
        ("rhseq", to_self(&equals(&times_zero(&y), &times_zero(&z)))),
    ];
    let module = format!(
        "module HAND\n import DEFPROBE-SPEC []\n{}\nendmodule []",
        claims
            .iter()
            .map(|(name, claim)| format!(" claim{{}} {claim} [label{{}}(\"HAND.{name}\")]"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let kore = compile(
        &format!("{DEFPROBE}{DEFPROBE_SPEC}"),
        "DEFPROBE-SPEC",
        "DEFPROBE",
    );
    let mut backend = Backend::new(&kore, "DEFPROBE-SPEC", BackendOptions::DEFAULT).unwrap();
    let name = backend.add_module(&module, false).unwrap();
    (backend, name)
}

/// The status of `claim` (`DEFPROBE-SPEC.<claim>`, or a `HAND.<claim>` of `hand`) and the outcome
/// and depth of each of its leaves.
fn defprobe_result(
    backend: &mut Backend,
    hand: &str,
    claim: &str,
) -> (String, Vec<(ProofLeafOutcomeOutput, u64)>) {
    let (module_name, claim) = match claim.strip_prefix("HAND.") {
        Some(_) => (Some(hand.to_owned()), claim.to_owned()),
        None => (None, format!("DEFPROBE-SPEC.{claim}")),
    };
    let result = backend
        .prove_kore(ProveRequest {
            module_name,
            claim: Some(claim.clone()),
            max_depth: Some(8),
            ..ProveRequest::default()
        })
        .unwrap_or_else(|error| panic!("{claim}: {error:?}"));
    (
        result.status,
        result
            .leaves
            .iter()
            .map(|leaf| (leaf.outcome, leaf.depth))
            .collect(),
    )
}

/// A claim's constraints carry their matching-logic meaning: a negated atom over `X /Int Y` holds
/// where `Y` is 0, so the claims `HAND.neg`, `cnoteq` and `cnegml` hold exactly there, where
/// `pos(X, 0)` is stuck, and they are not proven vacuously. Each fails on that stuck state, the
/// claim's left-hand side at depth 0.
#[test]
fn a_claim_over_a_negated_partial_atom_is_not_proven_vacuously() {
    let (mut backend, hand) = defprobe_backend();
    for claim in ["HAND.neg", "cnoteq", "cnegml"] {
        let (status, leaves) = defprobe_result(&mut backend, &hand, claim);
        assert_eq!(status, "failed", "{claim}: {leaves:?}");
        assert_eq!(
            leaves,
            [(ProofLeafOutcomeOutput::Stuck, 0)],
            "{claim}: {status}"
        );
    }
}

/// A strict `requires` over `X /Int Y` holds on no instance where `Y` is 0, so `cpos` and
/// `cposctl` speak only about configurations the rule rewrites to `yes`: both are proven, by one
/// step, and the excluded `pos(X, 0)` leaves no stuck leaf.
#[test]
fn a_strict_claim_requires_over_a_partial_term_excludes_its_undefined_instances() {
    let (mut backend, hand) = defprobe_backend();
    for claim in ["cpos", "cposctl"] {
        let (status, leaves) = defprobe_result(&mut backend, &hand, claim);
        assert_eq!(status, "proven", "{claim}: {leaves:?}");
        assert_eq!(
            leaves,
            [(ProofLeafOutcomeOutput::Proven, 1)],
            "{claim}: {status}"
        );
    }
}

/// An ML equality of two terms holds where both denote nothing: `HAND.eq` and `cmeq` hold exactly
/// at `Y = 0`, where `pos(X, 0)` is stuck, and are not proven.
#[test]
fn a_claim_equality_of_two_undefined_terms_holds_where_both_are_undefined() {
    let (mut backend, hand) = defprobe_backend();
    for claim in ["HAND.eq", "cmeq"] {
        let (status, leaves) = defprobe_result(&mut backend, &hand, claim);
        assert_eq!(status, "failed", "{claim}: {leaves:?}");
        assert_eq!(
            leaves,
            [(ProofLeafOutcomeOutput::Stuck, 0)],
            "{claim}: {status}"
        );
    }
}

/// A destination equality of two partial terms is false where exactly one of them is undefined,
/// so `HAND.rhseq` and `crhs` (`X /Int Y *Int 0 = X /Int Z *Int 0`) are not proven.
#[test]
fn a_destination_equality_of_two_partial_terms_is_not_proven_where_one_is_undefined() {
    let (mut backend, hand) = defprobe_backend();
    for claim in ["HAND.rhseq", "crhs"] {
        let (status, leaves) = defprobe_result(&mut backend, &hand, claim);
        assert_eq!(status, "failed", "{claim}: {leaves:?}");
    }
}

/// Claims whose answer the reading of their constraints does not change: `cneg` holds on no
/// instance and is proven; `crhsatom`'s destination atom is undefined at `Y = 0` and it is
/// disproved; `HAND.rhsneg` fails; `cens`'s negated destination equality holds at `Y = 0`, and
/// `cdiv`, an ML `ensures` with one defined side, holds where its divisor is not 0: both proven.
#[test]
fn claims_whose_answer_their_constraints_reading_keeps() {
    let (mut backend, hand) = defprobe_backend();
    for (claim, expected) in [
        ("cneg", "proven"),
        ("crhsatom", "disproved"),
        ("HAND.rhsneg", "failed"),
        ("cens", "proven"),
        ("cdiv", "proven"),
    ] {
        let (status, leaves) = defprobe_result(&mut backend, &hand, claim);
        assert_eq!(status, expected, "{claim}: {leaves:?}");
    }
}

/// A claim whose constraint's definedness depends on an impure application has no
/// definedness-explicit form: the definition still loads, the claim beside it is proven, and
/// proving the refused claim returns the typed refusal.
#[test]
fn a_claim_whose_constraints_have_no_explicit_form_is_refused_alone() {
    let kore = compile(
        &format!("{DEFPROBE}{DEFPROBE_REFUSED_SPEC}"),
        "DEFPROBE-REFUSED-SPEC",
        "DEFPROBE",
    );
    let mut backend =
        Backend::new(&kore, "DEFPROBE-REFUSED-SPEC", BackendOptions::DEFAULT).unwrap();
    let proven = backend
        .prove_kore(ProveRequest {
            claim: Some("DEFPROBE-REFUSED-SPEC.cposctl".into()),
            ..ProveRequest::default()
        })
        .unwrap();
    assert_eq!(proven.status, "proven");
    let refused = backend
        .prove_kore(ProveRequest {
            claim: Some("DEFPROBE-REFUSED-SPEC.crefused".into()),
            ..ProveRequest::default()
        })
        .expect_err("the claim is refused");
    assert!(
        matches!(
            refused.claim_refusal(),
            Some(k_rust::backend::UnstatedDefinedness::Impure { .. })
        ),
        "{refused:?}"
    );
    assert!(
        refused.message().contains("cannot be read faithfully"),
        "{refused}"
    );
}

/// A claim written in KORE with an `\equals` that reads a term as a predicate has no
/// definedness-explicit form, as a request with one has none, so each of `HAND.eqtop`,
/// `HAND.andterm` and `HAND.lhseqtop` is refused rather than proven or disproved.
#[test]
fn a_claim_with_an_equality_reading_a_term_as_a_predicate_is_refused() {
    let kore = compile(
        &format!("{DEFPROBE}{DEFPROBE_SPEC}"),
        "DEFPROBE-SPEC",
        "DEFPROBE",
    );
    let mut backend = Backend::new(&kore, "DEFPROBE-SPEC", BackendOptions::DEFAULT).unwrap();
    let module = backend
        .add_module(
            &format!(
                "module HAND\n import DEFPROBE-SPEC []\n{TERM_READ_AS_PREDICATE_CLAIMS}\nendmodule []"
            ),
            false,
        )
        .unwrap();
    for claim in ["HAND.eqtop", "HAND.andterm", "HAND.lhseqtop"] {
        let refused = backend
            .prove_kore(ProveRequest {
                module_name: Some(module.clone()),
                claim: Some(claim.into()),
                max_depth: Some(8),
                ..ProveRequest::default()
            })
            .expect_err(claim);
        assert_eq!(
            refused.claim_refusal(),
            Some(&k_rust::backend::UnstatedDefinedness::TermReadAsPredicate),
            "{claim}: {refused}"
        );
    }
}

/// Both-empty matching-logic equality enables the rule; its negation must not enable it.
/// In particular `negative-zero` used to be falsely proven by totalizing division in the guard.
/// The same condition meaning is required for rewrite ensures and equation applicability.
#[test]
fn partial_equalities_in_definition_conditions_preserve_both_empty_instances() {
    let kore = compile(
        proof_sources::PARTIAL_EQUALITY_CONDITIONS,
        "PARTIAL-CONDITIONS-SPEC",
        "PARTIAL-CONDITIONS",
    );
    for (label, expected) in [
        ("positive-zero", "proven"),
        ("negative-zero", "disproved"),
        ("positive-nonzero", "disproved"),
        ("negative-nonzero", "proven"),
        ("symbolic-zero", "proven"),
        ("symbolic-negative-zero", "disproved"),
        ("symbolic-negative-nonzero", "proven"),
        ("object-bool-zero", "disproved"),
        ("ensured-zero", "proven"),
        ("negative-ensured-zero", "failed"),
        ("ensured-nonzero", "failed"),
        ("negative-ensured-nonzero", "proven"),
        ("equation-zero", "proven"),
        ("equation-nonzero", "proven"),
    ] {
        let result = prove(
            &kore,
            "PARTIAL-CONDITIONS-SPEC",
            &format!("PARTIAL-CONDITIONS-SPEC.{label}"),
            ProveRequest {
                max_depth: Some(4),
                ..ProveRequest::default()
            },
        );
        assert_eq!(result.status, expected, "{label}: {:?}", result.leaves);
    }
}

/// Claims proven under the old definition-condition reading can be false even when their
/// own constraints are unchanged, so the correction must also invalidate saved proofs.
#[test]
fn partial_condition_correction_invalidates_saved_proofs_from_the_previous_reading() {
    use k_rust::backend::proving::{
        ProofAssumptions, saved_proofs_digest, saved_proofs_digest_under_reading,
    };
    let kore = compile(
        proof_sources::PARTIAL_EQUALITY_CONDITIONS,
        "PARTIAL-CONDITIONS-SPEC",
        "PARTIAL-CONDITIONS",
    );
    let definition = k_rust::kore::parser::parse_definition(&kore).unwrap();
    let trusted = std::collections::BTreeSet::new();
    let assumptions = ProofAssumptions {
        trusted: &trusted,
        smt_prelude: None,
        allow_vacuous: false,
        providers: &[],
        reading_mode: k_rust::k_rust_backend::open_point::ReadingMode::Default,
        named_readings: &[],
    };
    let previous = saved_proofs_digest_under_reading(
        &definition,
        "PARTIAL-CONDITIONS-SPEC",
        &assumptions,
        Some("claim-predicates-as-written-2"),
    );
    let current = saved_proofs_digest(&definition, "PARTIAL-CONDITIONS-SPEC", &assumptions);
    assert_ne!(current, previous);
}

/// A proof saved in default reading mode may rest on readings of parameters of KCore's registry,
/// which a strict-mode proof does not take: the saved proofs' digest names the reading mode, so
/// proofs saved in one mode are not reused in the other, and it is the same digest for the same
/// mode. So with the named readings a run grants (`kprove --reading`): a proof made under a grant
/// is not served to a run without it, and a run without grants keeps its digest.
#[test]
fn saved_proofs_are_keyed_on_the_reading_mode() {
    use k_rust::backend::proving::{ProofAssumptions, saved_proofs_digest};
    use k_rust::k_rust_backend::open_point::{NamedReadings, ParameterReading, ReadingMode};
    let kore = compile(
        proof_sources::PARTIAL_EQUALITY_CONDITIONS,
        "PARTIAL-CONDITIONS-SPEC",
        "PARTIAL-CONDITIONS",
    );
    let definition = k_rust::kore::parser::parse_definition(&kore).unwrap();
    let trusted = std::collections::BTreeSet::new();
    let granted = |reading_mode, named_readings: &[ParameterReading]| {
        saved_proofs_digest(
            &definition,
            "PARTIAL-CONDITIONS-SPEC",
            &ProofAssumptions {
                trusted: &trusted,
                smt_prelude: None,
                allow_vacuous: false,
                providers: &[],
                reading_mode,
                named_readings,
            },
        )
    };
    let digest = |reading_mode| granted(reading_mode, &[]);
    assert_ne!(digest(ReadingMode::Default), digest(ReadingMode::Strict));
    assert_eq!(digest(ReadingMode::Strict), digest(ReadingMode::Strict));
    let grant =
        NamedReadings::from_ids(&["kk:t230-claim-reading/claim-modality#claim-all-path"]).unwrap();
    assert_ne!(
        granted(ReadingMode::Strict, grant.readings()),
        digest(ReadingMode::Strict)
    );
}

/// GAP K18: the solver's reading of an atom over a partial operand changed (each atom is read
/// with its operands' domains, and a ceil equation's instance holds only at defined bindings), so
/// a proof saved under the previous reading may rest on a solver answer K does not give, and is
/// not reused: the digests differ for the same definition and assumptions.
#[test]
fn solver_definedness_correction_invalidates_saved_proofs_from_the_previous_reading() {
    use k_rust::backend::proving::{
        ProofAssumptions, saved_proofs_digest, saved_proofs_digest_under_reading,
    };
    let kore = compile(
        proof_sources::PARTIAL_EQUALITY_CONDITIONS,
        "PARTIAL-CONDITIONS-SPEC",
        "PARTIAL-CONDITIONS",
    );
    let definition = k_rust::kore::parser::parse_definition(&kore).unwrap();
    let trusted = std::collections::BTreeSet::new();
    let assumptions = ProofAssumptions {
        trusted: &trusted,
        smt_prelude: None,
        allow_vacuous: false,
        providers: &[],
        reading_mode: k_rust::k_rust_backend::open_point::ReadingMode::Default,
        named_readings: &[],
    };
    let previous = saved_proofs_digest_under_reading(
        &definition,
        "PARTIAL-CONDITIONS-SPEC",
        &assumptions,
        Some("definition-condition-equalities-with-definedness-3"),
    );
    let current = saved_proofs_digest(&definition, "PARTIAL-CONDITIONS-SPEC", &assumptions);
    assert_ne!(current, previous);
}

/// Value readings must not discard the domain of an untaken strict branch or of a consumed
/// operand. The source state is nonempty even when the destination is undefined.
#[test]
fn primitive_integer_domains_and_signed_literal_values_compose_in_claims() {
    let kore = compile(
        r#"
module INTEGER-DOMAINS
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:K </k> <v> 0 </v>
endmodule
module INTEGER-DOMAINS-SPEC
  imports INTEGER-DOMAINS
  claim [safe-ediv]: <k> .K </k> <v> V:Int => (#if false #then V divInt 32 #else V #fi) </v>
  claim [safe-negative-ediv]: <k> .K </k> <v> V:Int => (#if false #then V divInt -32 #else V #fi) </v>
  claim [safe-symbolic-ediv]: <k> .K </k> <v> V:Int => (#if false #then V divInt D:Int #else V #fi) </v> requires D =/=Int 0
  claim [safe-range]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(V, 4, 1) #else V #fi) </v>
  claim [safe-zero-range]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(V, 4, 0) #else V #fi) </v>
  claim [safe-symbolic-range]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(V, O:Int, L:Int) #else V #fi) </v> requires O >=Int 0 andBool L >=Int 0
  claim [undefined-ediv]: <k> .K </k> <v> V:Int => (#if false #then V divInt 0 #else V #fi) </v>
  claim [undefined-offset]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(V, -1, 1) #else V #fi) </v>
  claim [undefined-length]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(V, 0, -1) #else V #fi) </v>
  claim [undefined-operand]: <k> .K </k> <v> V:Int => (#if false #then bitRangeInt(1 divInt 0, 4, 0) #else V #fi) </v>
  claim [signed-shift]: <k> .K </k> <v> V:Int <<Int 4 => V *Int 16 </v>
  claim [shifted-mask]: <k> .K </k> <v> V:Int &Int 128 => ((V divInt 128) modInt 2) *Int 128 </v>
  claim [signed-mask-or]: <k> .K </k> <v> V:Int |Int 255 => (V divInt 256) *Int 256 +Int 255 </v>
  claim [signed-mask-xor]: <k> .K </k> <v> V:Int xorInt 255 => (V divInt 256) *Int 256 +Int (255 -Int (V modInt 256)) </v>
  claim [wrong-shift]: <k> .K </k> <v> 3 <<Int 1 => 5 </v>
endmodule
"#,
        "INTEGER-DOMAINS-SPEC",
        "INTEGER-DOMAINS",
    );
    for (claim, expected) in [
        ("safe-ediv", "proven"),
        ("safe-negative-ediv", "proven"),
        ("safe-symbolic-ediv", "proven"),
        ("safe-range", "proven"),
        ("safe-zero-range", "proven"),
        ("safe-symbolic-range", "proven"),
        ("undefined-ediv", "disproved"),
        ("undefined-offset", "disproved"),
        ("undefined-length", "disproved"),
        ("undefined-operand", "disproved"),
        ("signed-shift", "proven"),
        ("shifted-mask", "proven"),
        ("signed-mask-or", "proven"),
        ("signed-mask-xor", "proven"),
        ("wrong-shift", "disproved"),
    ] {
        let result = prove(
            &kore,
            "INTEGER-DOMAINS-SPEC",
            &format!("INTEGER-DOMAINS-SPEC.{claim}"),
            ProveRequest::default(),
        );
        assert_eq!(result.status, expected, "{claim}: {result:#?}");
        assert!(result.leaves.iter().all(|leaf| !leaf.vacuous), "{claim}");
        if expected == "disproved" {
            assert!(result.leaves.iter().any(|leaf| leaf.certified), "{claim}");
        }
    }
}

/// AM-12 (`docs/amendments.md`): module `INT-SYMBOLIC-KORE` states the definedness of `^Int`,
/// `^%Int` and `log2Int`, and each equation is the domain the ground evaluator applies
/// (`int_pow_within`, `int_powmod` and `int_log2` in `k-rust-backend`'s `builtin.rs`), case by
/// case: `^Int` has a value at every nonnegative exponent and at every exponent of the bases 1
/// and -1, and none at a negative exponent of another base, 0 and the bases below -1 included;
/// `^%Int` has that domain with a nonzero modulus of either sign; `log2Int` has a value exactly at a positive argument. Each case is a
/// claim on symbolic operands, which only the equation decides, and one on literal operands,
/// which the evaluator decides (the controls). Every claim's outcome is collected before the
/// assertion, so a failure lists them all.
#[test]
fn power_modular_power_and_log2_domains_compose_in_claims() {
    let kore = compile(
        r#"
module POWER-DOMAINS
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:K </k> <v> 0 </v>
endmodule
module POWER-DOMAINS-SPEC
  imports POWER-DOMAINS
  claim [safe-pow]: <k> .K </k> <v> V:Int => (#if false #then V ^Int 3 #else V #fi) </v>
  claim [safe-symbolic-pow]: <k> .K </k> <v> V:Int => (#if false #then V ^Int E:Int #else V #fi) </v> requires E >=Int 0
  claim [safe-one-pow]: <k> .K </k> <v> E:Int => (#if false #then 1 ^Int E #else E #fi) </v>
  claim [safe-minus-one-pow]: <k> .K </k> <v> E:Int => (#if false #then -1 ^Int E #else E #fi) </v>
  claim [safe-unit-pow]: <k> .K </k> <v> V:Int => (#if false #then V ^Int E:Int #else V #fi) </v> requires E <Int 0 andBool (V ==Int 1 orBool V ==Int -1)
  claim [safe-literal-pow]: <k> .K </k> <v> V:Int => (#if false #then -1 ^Int -3 #else V #fi) </v>
  claim [undefined-pow]: <k> .K </k> <v> V:Int => (#if false #then V ^Int -1 #else V #fi) </v> requires V >Int 1
  claim [undefined-zero-pow]: <k> .K </k> <v> V:Int => (#if false #then 0 ^Int E:Int #else V #fi) </v> requires E <Int 0
  claim [undefined-literal-pow]: <k> .K </k> <v> V:Int => (#if false #then 2 ^Int -1 #else V #fi) </v>
  claim [undefined-negative-base-pow]: <k> .K </k> <v> V:Int => (#if false #then V ^Int -1 #else V #fi) </v> requires V <Int -1
  claim [undefined-literal-negative-base-pow]: <k> .K </k> <v> V:Int => (#if false #then -2 ^Int -1 #else V #fi) </v>
  claim [undefined-operand-pow]: <k> .K </k> <v> V:Int => (#if false #then (1 divInt 0) ^Int 2 #else V #fi) </v>
  claim [safe-powmod]: <k> .K </k> <v> V:Int => (#if false #then V ^%Int 3 7 #else V #fi) </v>
  claim [safe-symbolic-powmod]: <k> .K </k> <v> V:Int => (#if false #then V ^%Int E:Int M:Int #else V #fi) </v> requires E >=Int 0 andBool M =/=Int 0
  claim [safe-unit-powmod]: <k> .K </k> <v> E:Int => (#if false #then -1 ^%Int E M:Int #else E #fi) </v> requires M =/=Int 0
  claim [safe-literal-powmod]: <k> .K </k> <v> V:Int => (#if false #then -1 ^%Int -1 7 #else V #fi) </v>
  claim [safe-literal-powmod-negative-modulus]: <k> .K </k> <v> V:Int => (#if false #then -1 ^%Int -1 -5 #else V #fi) </v>
  claim [undefined-modulus-powmod]: <k> .K </k> <v> V:Int => (#if false #then V ^%Int E:Int 0 #else V #fi) </v> requires E >=Int 0
  claim [undefined-exponent-powmod]: <k> .K </k> <v> V:Int => (#if false #then V ^%Int -1 M:Int #else V #fi) </v> requires V >Int 1 andBool M =/=Int 0
  claim [undefined-literal-powmod]: <k> .K </k> <v> V:Int => (#if false #then 2 ^%Int -1 5 #else V #fi) </v>
  claim [undefined-negative-base-powmod]: <k> .K </k> <v> V:Int => (#if false #then V ^%Int -1 M:Int #else V #fi) </v> requires V <Int -1 andBool M =/=Int 0
  claim [undefined-literal-negative-base-powmod]: <k> .K </k> <v> V:Int => (#if false #then -2 ^%Int -1 -5 #else V #fi) </v>
  claim [safe-log2]: <k> .K </k> <v> V:Int => (#if false #then log2Int(V) #else V #fi) </v> requires V >Int 0
  claim [safe-literal-log2]: <k> .K </k> <v> V:Int => (#if false #then log2Int(1024) #else V #fi) </v>
  claim [undefined-log2]: <k> .K </k> <v> V:Int => (#if false #then log2Int(V) #else V #fi) </v> requires V <=Int 0
  claim [undefined-literal-log2]: <k> .K </k> <v> V:Int => (#if false #then log2Int(0) #else V #fi) </v>
endmodule
"#,
        "POWER-DOMAINS-SPEC",
        "POWER-DOMAINS",
    );
    let mut wrong = Vec::new();
    for (claim, expected) in [
        ("safe-pow", "proven"),
        ("safe-symbolic-pow", "proven"),
        ("safe-one-pow", "proven"),
        ("safe-minus-one-pow", "proven"),
        ("safe-unit-pow", "proven"),
        ("safe-literal-pow", "proven"),
        ("undefined-pow", "disproved"),
        ("undefined-zero-pow", "disproved"),
        ("undefined-literal-pow", "disproved"),
        ("undefined-negative-base-pow", "disproved"),
        ("undefined-literal-negative-base-pow", "disproved"),
        ("undefined-operand-pow", "disproved"),
        ("safe-powmod", "proven"),
        ("safe-symbolic-powmod", "proven"),
        ("safe-unit-powmod", "proven"),
        ("safe-literal-powmod", "proven"),
        ("safe-literal-powmod-negative-modulus", "proven"),
        ("undefined-modulus-powmod", "disproved"),
        ("undefined-exponent-powmod", "disproved"),
        ("undefined-literal-powmod", "disproved"),
        ("undefined-negative-base-powmod", "disproved"),
        ("undefined-literal-negative-base-powmod", "disproved"),
        ("safe-log2", "proven"),
        ("safe-literal-log2", "proven"),
        ("undefined-log2", "disproved"),
        ("undefined-literal-log2", "disproved"),
    ] {
        let result = prove(
            &kore,
            "POWER-DOMAINS-SPEC",
            &format!("POWER-DOMAINS-SPEC.{claim}"),
            ProveRequest::default(),
        );
        let vacuous = result.leaves.iter().any(|leaf| leaf.vacuous);
        let certified = result.leaves.iter().any(|leaf| leaf.certified);
        if result.status != expected || vacuous || (expected == "disproved" && !certified) {
            wrong.push(format!(
                "{claim}: {} (expected {expected}; vacuous {vacuous}, certified {certified})",
                result.status
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// AM-10 and AM-12 (`docs/amendments.md`) on a grid, by a route that shares no code with the
/// evaluators of the five operations: the definedness condition is what the simplifier makes of
/// `\ceil` of the application on symbolic operands, which the definition's equations decide:
/// `INT-SYMBOLIC-KORE`'s ceil equation of the operation (`domains.md`:3080, :3082-3084), and for
/// `bitRangeInt` its unconditional defining equation (:1438) with the ceil equations of `>>Int`,
/// `<<Int` and `modInt`, of which AM-10's `bitRangeInt` rule (:3081) is a theorem (a stricter
/// copy of that rule changes no answer here, while one of each other rule does). At each point
/// of the grid (every operand in [-3, 3], `bitRangeInt`'s offset and length in [-2, 3]) that
/// condition with the point's literals substituted is decided by the `BOOL` and `INT` comparison
/// hooks alone. It
/// must be `\top` exactly where the ground evaluator of the operation (`int_pow_within`,
/// `int_powmod`, `int_log2`, and for `divInt` and `bitRangeInt` `int_partial_binary` and
/// `int_bit_range`, in `k-rust-backend`'s `builtin.rs`) gives a value, and `\bottom` exactly
/// where it gives `\bottom`. Where it gives a value and the production has an `smt-hook` (`^Int`,
/// `^%Int`, `divInt`), the solver, given the operands' values as known equalities, must find the
/// application on the symbolic operands equal to that value: the term's encoding (its `smt-hook`,
/// and for `^%Int` the t-division remainder of the power that replaces it,
/// `power_remainder_encoding`; the power guarded and read by its value's cases, `guard_powers` in
/// `smt.rs`) agrees with the evaluator wherever the operation is defined, `0 ^Int 0` at an
/// exponent not written as the numeral 0 included (GAP K16). `log2Int` and `bitRangeInt` have no `smt-hook`. Every
/// disagreement is collected before the assertion, so a failure lists them all.
///
/// At a negative exponent `^Int` and `^%Int` are the open points int-pow-negative and
/// int-powmod-negative (kk:t202-int-pow-negative, kk:t208-int-powmod-negative): their ceil
/// equations and evaluators both give the policy's readings only where a default-mode run takes
/// them, so the grid is checked in one.
#[test]
fn power_log2_ediv_and_bit_range_domains_agree_with_the_evaluators_on_a_grid() {
    let _readings = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    use k_rust::kore::parser::{parse_definition, parse_pattern};
    use k_rust_backend::{
        builtin::{BuiltinResult, evaluate_hook},
        definition::BackendDefinition,
        rewrite::substitute_predicates,
        rule::Predicate,
        simplify::{SimplificationOptions, simplify_predicates_with_solver},
        smt::{NoSolver, SmtSolver, Validity, Z3Solver},
        substitution::Substitution,
        term::{Term, TermKind},
    };

    let kore = compile(
        r#"
module DOMAIN-GRID
  imports INT
  imports BOOL
  configuration <k> $PGM:K </k>
endmodule
module DOMAIN-GRID-SPEC
  imports DOMAIN-GRID
endmodule
"#,
        "DOMAIN-GRID-SPEC",
        "DOMAIN-GRID",
    );
    let parsed = parse_definition(&kore).expect("definition.kore parses");
    let definition = BackendDefinition::internalize(&parsed, "DOMAIN-GRID-SPEC")
        .expect("definition.kore internalizes");
    let solver = Z3Solver::new(&definition).expect("Z3 starts");
    let term = |text: &str| {
        definition
            .admit_unverified(&parse_pattern(text).expect("pattern parses"), &[])
            .internalize_term()
            .expect("pattern internalizes")
    };
    let int = |value: i64| term(&format!(r#"\dv{{SortInt{{}}}}("{value}")"#));
    let simplified = |predicates: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            predicates,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the predicates simplify")
    };

    let operands: &[i64] = &[-3, -2, -1, 0, 1, 2, 3];
    let lengths: &[i64] = &[-2, -1, 0, 1, 2, 3];
    // The operation, its hook and symbol, and each operand's name and range; whether the
    // production has an `smt-hook`.
    type Operation<'a> = (&'a str, &'a str, &'a str, &'a [(&'a str, &'a [i64])], bool);
    let operations: [Operation<'_>; 5] = [
        (
            "^Int",
            "INT.pow",
            "Lbl'UndsXor-'Int'Unds'",
            &[("X", operands), ("Y", operands)],
            true,
        ),
        (
            "^%Int",
            "INT.powmod",
            "Lbl'UndsXor-Perc'Int'UndsUnds'",
            &[("X", operands), ("Y", operands), ("Z", operands)],
            true,
        ),
        (
            "log2Int",
            "INT.log2",
            "Lbllog2Int'LParUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int",
            &[("X", operands)],
            false,
        ),
        (
            "divInt",
            "INT.ediv",
            "Lbl'Unds'divInt'Unds'",
            &[("X", operands), ("Y", operands)],
            true,
        ),
        (
            "bitRangeInt",
            "INT.bitRange",
            "LblbitRangeInt'LParUndsCommUndsCommUndsRParUnds'INT-COMMON'Unds'Int'Unds'Int'Unds'Int'Unds'Int",
            &[("X", operands), ("O", lengths), ("L", lengths)],
            false,
        ),
    ];

    let mut wrong = Vec::new();
    let mut points = 0;
    let mut solver_checks = 0;
    for (operation, hook, symbol, parameters, smt_hooked) in operations {
        let names: Vec<String> = parameters
            .iter()
            .map(|(name, _)| format!("Var{name}:SortInt{{}}"))
            .collect();
        let variables: Vec<Term> = names.iter().map(|name| term(name)).collect();
        let application = term(&format!("{symbol}{{}}({})", names.join(", ")));
        let condition = simplified(&[Predicate::Ceil(application.clone())]);
        // The equation decides the ceil: neither the ceil itself nor a constant is left.
        assert!(
            !condition.is_empty()
                && !condition.contains(&Predicate::False)
                && !condition.contains(&Predicate::Ceil(application.clone())),
            "{operation}: the ceil equation did not decide the symbolic ceil: {condition:?}"
        );
        let mut grid: Vec<Vec<i64>> = vec![Vec::new()];
        for (_, range) in parameters {
            grid = grid
                .into_iter()
                .flat_map(|point| {
                    range.iter().map(move |&value| {
                        let mut point = point.clone();
                        point.push(value);
                        point
                    })
                })
                .collect();
        }
        for point in grid {
            points += 1;
            let literals: Vec<Term> = point.iter().map(|&value| int(value)).collect();
            let substitution: Substitution = variables
                .iter()
                .zip(&literals)
                .map(|(variable, literal)| {
                    let TermKind::Variable(variable) = variable.kind() else {
                        unreachable!("a variable pattern internalizes to a variable")
                    };
                    (variable.clone(), literal.clone())
                })
                .collect();
            #[expect(
                clippy::disallowed_methods,
                reason = "the substitution maps each operand variable to an integer literal, which is defined, so the instance of the simplified ceil condition is the ceil condition of the application at that point"
            )]
            let instance = substitute_predicates(&condition, &substitution);
            let condition_defined = match simplified(&instance).as_slice() {
                [] => true,
                [Predicate::False] => false,
                other => {
                    wrong.push(format!(
                        "{operation} {point:?}: the condition is not decided: {other:?}"
                    ));
                    continue;
                }
            };
            let value = match evaluate_hook(hook, &literals)
                .expect("no stop is armed")
                .unwrap_or_else(|error| panic!("{operation} {point:?}: {error:?}"))
            {
                BuiltinResult::Value(value) => Some(value),
                BuiltinResult::Bottom(_) => None,
                other => {
                    wrong.push(format!(
                        "{operation} {point:?}: the evaluator gives neither a value nor \\bottom: {other:?}"
                    ));
                    continue;
                }
            };
            if condition_defined != value.is_some() {
                wrong.push(format!(
                    "{operation} {point:?}: the ceil equation says {}, the evaluator gives {value:?}",
                    if condition_defined {
                        "defined"
                    } else {
                        "undefined"
                    }
                ));
            }
            // At a negative exponent a power's value is the reading `integer-power`'s (the open
            // points int-pow-negative and int-powmod-negative), which the solver takes in no
            // mode (`smt::guard_powers`): only the evaluator answers there.
            let open = matches!(operation, "^Int" | "^%Int") && point[1] < 0;
            let Some(value) = value.filter(|_| smt_hooked && !open) else {
                continue;
            };
            solver_checks += 1;
            let known: Vec<Predicate> = variables
                .iter()
                .zip(&literals)
                .map(|(variable, literal)| Predicate::Equals(variable.clone(), literal.clone()))
                .collect();
            let checked = [Predicate::Equals(application.clone(), value.clone())];
            let answer = solver
                .check_predicates(&known, &Substitution::new(), &checked)
                .expect("no stop is armed");
            if answer != Ok(Validity::Valid) {
                wrong.push(format!(
                    "{operation} {point:?}: the evaluator gives {value:?}, the solver on the smt-hook answers {answer:?}"
                ));
            }
        }
    }
    assert_eq!(points, 7 * 7 + 7 * 7 * 7 + 7 + 7 * 7 + 7 * 6 * 6);
    assert!(solver_checks > 0, "no point was checked against the solver");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Literal applicability is established as a complete condition, with no input narrowing.
/// Reusing the backend across differently constrained claims also checks contextual cache use.
#[test]
fn literal_equation_rows_apply_only_when_the_complete_condition_is_established() {
    let kore = compile(
        proof_sources::LITERAL_EQUATION_CONDITIONS,
        "LITERAL-CONDITIONS-SPEC",
        "LITERAL-CONDITIONS",
    );
    let mut backend =
        Backend::new(&kore, "LITERAL-CONDITIONS-SPEC", BackendOptions::DEFAULT).unwrap();
    for (label, proven) in [
        ("true-row", true),
        ("false-row", true),
        ("unknown-row", false),
        ("wrong-row", false),
        ("arithmetic-row", true),
        ("guarded-control", true),
        ("several-literals", true),
        ("unknown-guard", false),
        ("refuted-literal", false),
        ("preferred-held", true),
        ("preferred-refuted", true),
        ("preferred-unknown", false),
        ("concrete-rejected", false),
        ("symbolic-rejected", false),
        ("recursive-guard", false),
        ("partial-operand", true),
        ("false-row", true),
        ("true-row", true),
    ] {
        let result = backend
            .prove_kore(ProveRequest {
                claim: Some(format!("LITERAL-CONDITIONS-SPEC.{label}")),
                max_depth: Some(4),
                ..ProveRequest::default()
            })
            .unwrap_or_else(|error| panic!("{label}: {error}"));
        assert_eq!(
            result.status == "proven",
            proven,
            "{label}: {} {:?}",
            result.status,
            result.leaves
        );
    }
}

/// Equality travels forward through supported contexts without asserting their inverse laws.
/// The same state frame must be retained, and negative truncation is not floor division.
#[test]
fn scalar_equalities_compose_through_pure_functions_injections_and_symbolic_writes() {
    let kore = compile(
        proof_sources::CONTEXTUAL_SCALAR_EQUALITIES,
        "CONTEXTUAL-EQUALITY-SPEC",
        "CONTEXTUAL-EQUALITY",
    );
    let mut backend =
        Backend::new(&kore, "CONTEXTUAL-EQUALITY-SPEC", BackendOptions::DEFAULT).unwrap();
    for (label, proven) in [
        ("opaque", true),
        ("named", true),
        ("map-write", true),
        ("map-chain", true),
        ("wrong-value", false),
        ("wrong-frame", false),
        ("different-heads", false),
        // The initial state supplies the application's domain; equal arguments must
        // transport it to the target as well as preserving the value.
        ("opaque-partial", true),
        ("overwritten-not-injective", true),
        ("overwrite-does-not-equate-values", false),
        ("overwrite-retains-definedness", false),
        ("xor-retains-definedness", false),
        ("negative-truncation", false),
    ] {
        let result = backend
            .prove_kore(ProveRequest {
                claim: Some(format!("CONTEXTUAL-EQUALITY-SPEC.{label}")),
                max_depth: Some(4),
                ..ProveRequest::default()
            })
            .unwrap_or_else(|error| panic!("{label}: {error}"));
        assert_eq!(
            result.status == "proven",
            proven,
            "{label}: {} {:?}",
            result.status,
            result.leaves
        );
        if label == "overwritten-not-injective" {
            assert_ne!(
                result.status, "disproved",
                "a true map law is not refuted by different UF arguments"
            );
        }
        if label == "opaque-partial" {
            assert!(
                result
                    .leaves
                    .iter()
                    .all(|leaf| !leaf.vacuous && leaf.claim_steps.is_empty())
            );
        }
    }
}

#[test]
fn weak_claims_continue_after_a_false_current_target_without_asserting_termination() {
    let kore = compile(
        proof_sources::WEAK_CLAIM_CONTINUATION,
        "WEAK-CONTINUATION-SPEC",
        "WEAK-CONTINUATION",
    );
    for (label, depth, circularities, expected) in [
        ("later-target", 2, None, "proven"),
        ("partially-covered", 2, None, "proven"),
        ("terminal-false", 2, None, "disproved"),
        ("countdown", 4, None, "proven"),
        ("finite-countdown", 4, Some(Vec::new()), "proven"),
        ("finite-countdown", 3, Some(Vec::new()), "depth-bound"),
        ("cycle", 2, None, "proven"),
        ("cycle", 2, Some(Vec::new()), "depth-bound"),
        ("cycle", 0, None, "depth-bound"),
        ("false-at-terminal", 2, None, "disproved"),
    ] {
        let result = prove(
            &kore,
            "WEAK-CONTINUATION-SPEC",
            &format!("WEAK-CONTINUATION-SPEC.{label}"),
            ProveRequest {
                max_depth: Some(depth),
                circularities,
                ..ProveRequest::default()
            },
        );
        assert_eq!(
            result.status, expected,
            "{label}, depth {depth}: {result:?}"
        );
        if label == "cycle" && expected == "proven" {
            assert!(result.leaves.iter().all(|leaf| leaf.depth >= 1));
            assert!(
                result
                    .leaves
                    .iter()
                    .any(|leaf| leaf.claim_steps.iter().any(|step| {
                        step.kind == "claim"
                            && step.depth >= 1
                            && step.label.as_deref() == Some("WEAK-CONTINUATION-SPEC.cycle")
                    }))
            );
            assert!(result.trusted_claims.is_empty());
        }
        if expected == "disproved" {
            assert!(result.leaves.iter().any(|leaf| leaf.certified));
        }
        if expected == "depth-bound" {
            assert!(result.leaves.iter().all(|leaf| !leaf.certified));
        }
    }
}

#[test]
fn proof_results_keep_the_assumptions_and_contradiction_behind_an_empty_leaf() {
    let source = r#"
module PROOF-EVIDENCE
  imports INT
  syntax Int ::= bad(Int) [function, total]
  syntax KItem ::= go() | done()
  configuration <k> $PGM:K </k> <n> 0 </n>
  rule [bad-equation]: bad(X:Int) => X /Int 0
endmodule
module PROOF-EVIDENCE-SPEC
  imports PROOF-EVIDENCE
  claim [empty]: <k> .K </k> <n> bad(0) => 0 </n>
  claim [assumed]: <k> go() => done() </k> [trusted]
endmodule
"#;
    let kore = compile(source, "PROOF-EVIDENCE-SPEC", "PROOF-EVIDENCE");
    let mut backend = Backend::new(&kore, "PROOF-EVIDENCE-SPEC", BackendOptions::DEFAULT).unwrap();
    let request = ProveRequest {
        claim: Some("PROOF-EVIDENCE-SPEC.empty".into()),
        allow_vacuous: true,
        ..ProveRequest::default()
    };
    let result = backend.prove_kore(request.clone()).unwrap();
    assert_eq!(result.status, "proven");
    assert_eq!(result.trusted_claims, ["PROOF-EVIDENCE-SPEC.assumed"]);
    let leaf = result
        .leaves
        .iter()
        .find(|leaf| leaf.contradicted_total.is_some())
        .unwrap_or_else(|| {
            panic!("the empty leaf must retain its declaration contradiction: {result:?}")
        });
    assert_eq!(leaf.outcome, ProofLeafOutcomeOutput::Proven);
    assert!(leaf.vacuous);
    assert!(!leaf.certified);
    assert!(leaf.claim_steps.is_empty());
    let record = leaf.contradicted_total.as_ref().unwrap();
    assert!(
        record
            .rule_label
            .as_deref()
            .unwrap()
            .contains("bad-equation")
    );
    assert!(record.k_label.as_deref().unwrap().contains("bad"));
    let raw: serde_json::Value =
        serde_json::from_str(&backend.prove_json(request).unwrap()).unwrap();
    assert!(
        raw["leaves"]
            .as_array()
            .unwrap()
            .iter()
            .any(|leaf| leaf.get("contradictedTotal").is_some())
    );
    let assumed = backend
        .prove_kore(ProveRequest {
            claim: Some("PROOF-EVIDENCE-SPEC.assumed".into()),
            ..ProveRequest::default()
        })
        .unwrap();
    assert_eq!(assumed.leaves[0].outcome, ProofLeafOutcomeOutput::Trusted);
    assert_eq!(assumed.trusted_claims, ["PROOF-EVIDENCE-SPEC.assumed"]);
}

/// These independent arithmetic targets exercise word planning after real K compilation,
/// definedness simplification, implication checking and the public proof facade.
///
/// The 16-bit `digits` claim's implication needs more Z3 work than the clock-free options grant
/// (on Z3 5.3.3 one attempt of 3,000,000 units leaves it undecided and one of 6,000,000 decides
/// it), so these proofs run under one attempt of 12,000,000 units. Under the default options its
/// answer depended on how much of that work the host did within the clock's attempts.
#[test]
fn bounded_word_values_compose_with_independent_arithmetic_claims() {
    const OPTIONS: BackendOptions = BackendOptions {
        smt_budget: k_rust::backend::SmtBudget::Units(
            std::num::NonZeroU32::new(12_000_000).expect("not zero"),
        ),
        smt_retry_limit: 0,
    };
    let mut source = String::from(
        r#"
module WORD-EXPRESSIONS
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:K </k> <v> 0 </v>
endmodule
module WORD-EXPRESSIONS-SPEC
  imports WORD-EXPRESSIONS
"#,
    );
    let mut labels = Vec::new();
    for width in [8, 16] {
        let bound = 1_i64 << width;
        let mut digits = "0".to_owned();
        for bit in 0..width {
            let p = 1_i64 << bit;
            digits = format!(
                "({digits} +Int (#if ((X divInt {p}) modInt 2) >Int 0 orBool ((Y divInt {p}) modInt 2) >Int 0 #then {p} #else 0 #fi))"
            );
        }
        for (name, left, right) in [
            (
                "zero",
                "(#if (X |Int Y) ==Int 0 #then 1 #else 0 #fi)".to_owned(),
                "(#if X ==Int 0 andBool Y ==Int 0 #then 1 #else 0 #fi)".to_owned(),
            ),
            (
                "sum",
                "X +Int Y".to_owned(),
                "(X |Int Y) +Int (X &Int Y)".to_owned(),
            ),
            (
                "xor",
                "X xorInt Y".to_owned(),
                "(X +Int Y) -Int (2 *Int (X &Int Y))".to_owned(),
            ),
            (
                "rotate",
                format!(
                    "(((X <<Int 1) modInt {bound}) |Int (X divInt {}))",
                    bound / 2
                ),
                format!(
                    "(2 *Int (X modInt {})) +Int (X divInt {})",
                    bound / 2,
                    bound / 2
                ),
            ),
            ("digits", "X |Int Y".to_owned(), digits),
        ] {
            let label = format!("{name}-{width}");
            source.push_str(&format!("claim [{label}]: <k> .K </k> <v> {left} => {right} </v> requires X:Int >=Int 0 andBool X <Int {bound} andBool Y:Int >=Int 0 andBool Y <Int {bound}\n"));
            labels.push(label);
        }
    }
    source.push_str("endmodule\n");
    let kore = compile(&source, "WORD-EXPRESSIONS-SPEC", "WORD-EXPRESSIONS");
    for label in labels {
        let result = prove_with(
            &kore,
            "WORD-EXPRESSIONS-SPEC",
            &format!("WORD-EXPRESSIONS-SPEC.{label}"),
            ProveRequest::default(),
            OPTIONS,
        );
        assert_eq!(result.status, "proven", "{label}: {:?}", leaf_text(&result));
        assert!(result.leaves.iter().all(|leaf| !leaf.vacuous), "{label}");
    }
}

/// Finite helper meanings must compose with computed Boolean inputs and word arithmetic,
/// while strict domains of unused actual operands remain part of the original K claim.
#[test]
fn source_derived_scalar_helpers_compose_without_rewriting_authored_claims() {
    let kore = compile(
        r#"
module SCALAR-HELPERS
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:K </k> <v> 0 </v> <arg> 0 </arg> <b> false </b>
  syntax Int ::= flag(Bool) [function,total]
  rule flag(true) => 1
  rule flag(false) => 0
  syntax Bool ::= atLeast(Int,Int) [function,total]
  rule atLeast(X,Y) => X >Int Y orElseBool X ==Int Y
  syntax Int ::= packed(Bool,Bool,Bool,Bool) [function,total]
  rule packed(Z,N,H,C) => 128 *Int flag(Z) +Int 64 *Int flag(N) +Int 32 *Int flag(H) +Int 16 *Int flag(C)
  syntax Int ::= signedByte(Int) [function,total]
  rule signedByte(X) => X requires X <Int 128
  rule signedByte(X) => X -Int 256 requires X >=Int 128
  syntax Int ::= erase(Int,Bool) [function,total]
  rule erase(_,true) => 0
  rule erase(_,false) => 0
endmodule
module SCALAR-HELPERS-SPEC
  imports SCALAR-HELPERS
  claim [computed-flag]: <k> .K </k> <v> flag((X:Int |Int Y:Int) ==Int 0) => (#if X ==Int 0 andBool Y ==Int 0 #then 1 #else 0 #fi) </v>
    requires (X >=Int 0 andThenBool X <Int 256) andThenBool (Y >=Int 0 andThenBool Y <Int 256)
  claim [packed-add]: <k> .K </k>
    <v> packed(((X:Int +Int Y:Int) modInt 256) ==Int 0,false,((X &Int 15) +Int (Y &Int 15)) >Int 15,atLeast(X +Int Y,256))
      => (#if ((X +Int Y) modInt 256) ==Int 0 #then 128 #else 0 #fi)
         +Int (#if ((X modInt 16) +Int (Y modInt 16)) >=Int 16 #then 32 #else 0 #fi)
         +Int (#if (X +Int Y) >=Int 256 #then 16 #else 0 #fi) </v>
    requires X >=Int 0 andBool X <Int 256 andBool Y >=Int 0 andBool Y <Int 256
  claim [signed-branch]: <k> .K </k> <v> signedByte(X:Int) => (#if X <Int 128 #then X #else X -Int 256 #fi) </v>
    requires X >=Int 0 andBool X <Int 256
  claim [safe-unused]: <k> .K </k> <v> 0 => erase(X:Int,B:Bool) </v> <arg> X </arg> <b> B </b>
  claim [undefined-unused]: <k> .K </k> <v> 0 => erase(1 divInt 0,B:Bool) </v> <b> B </b>
  claim [wrong-packed]: <k> .K </k> <v> packed(false,false,false,true) => 0 </v>
  claim [discarded-short-or]: <k> .K </k> <v> 1 => flag(true orElseBool ((X:Int divInt 0) ==Int 1)) </v> <arg> X </arg>
  claim [undefined-short-or]: <k> .K </k> <v> 1 => flag(false orElseBool ((X:Int divInt 0) ==Int 1)) </v> <arg> X </arg>
  claim [discarded-short-and]: <k> .K </k> <v> 0 => flag(false andThenBool ((X:Int divInt 0) ==Int 1)) </v> <arg> X </arg>
  claim [undefined-short-and]: <k> .K </k> <v> 0 => flag(true andThenBool ((X:Int divInt 0) ==Int 1)) </v> <arg> X </arg>
endmodule
"#,
        "SCALAR-HELPERS-SPEC",
        "SCALAR-HELPERS",
    );
    for (label, expected) in [
        ("computed-flag", "proven"),
        ("packed-add", "proven"),
        ("signed-branch", "proven"),
        ("safe-unused", "proven"),
        ("undefined-unused", "disproved"),
        ("wrong-packed", "disproved"),
        ("discarded-short-or", "disproved"),
        ("undefined-short-or", "disproved"),
        ("discarded-short-and", "disproved"),
        ("undefined-short-and", "disproved"),
    ] {
        let result = prove(
            &kore,
            "SCALAR-HELPERS-SPEC",
            &format!("SCALAR-HELPERS-SPEC.{label}"),
            ProveRequest::default(),
        );
        assert_eq!(result.status, expected, "{label}: {:?}", leaf_text(&result));
        assert!(result.leaves.iter().all(|leaf| !leaf.vacuous), "{label}");
        if expected == "disproved" {
            assert!(result.leaves.iter().any(|leaf| leaf.certified), "{label}");
        }
    }
}

/// Sort projection contracts are statements of the compiled semantics, including their actual
/// K-sequence embedding. An image-domain precondition justifies reconstruction; a wrong sort
/// has an empty initial state, and must be identified as such.
#[test]
fn compiled_sort_projections_state_exact_domains_and_conditional_reconstruction() {
    const SOURCE: &str = r#"
module SELECTOR
  imports INT
  imports BOOL
  configuration <k> $PGM:K </k> <v> .K </v>
endmodule
module SELECTOR-SPEC
  imports SELECTOR
  claim [inverse]: <k> .K </k> <v> X:K => {X}:>Int </v>
    requires 0 <=Int {X}:>Int andBool {X}:>Int <Int 256
  claim [wrong-type]: <k> .K </k> <v> true => 7 </v>
    requires 0 <=Int {true}:>Int
  claim [valid-image]: <k> .K </k> <v> 7 => {7}:>Int </v>
  claim [wrong-inverse]: <k> .K </k> <v> X:K => {X}:>Int +Int 1 </v>
    requires {X}:>Int ==Int 7
endmodule
"#;
    let kore = compile(SOURCE, "SELECTOR-SPEC", "SELECTOR");
    assert!(kore.contains(".selector-domain"));
    assert!(kore.contains(".selector-inverse"));
    for label in ["inverse", "valid-image", "wrong-type"] {
        let result = prove(
            &kore,
            "SELECTOR-SPEC",
            &format!("SELECTOR-SPEC.{label}"),
            ProveRequest::default(),
        );
        assert_eq!(result.status, "proven", "{label}: {result:#?}");
        assert_eq!(
            result.leaves.iter().filter(|leaf| leaf.vacuous).count(),
            usize::from(label == "wrong-type")
        );
        assert!(result.leaves.iter().all(|leaf| leaf.claim_steps.is_empty()));
    }
    let wrong = prove(
        &kore,
        "SELECTOR-SPEC",
        "SELECTOR-SPEC.wrong-inverse",
        ProveRequest::default(),
    );
    assert_ne!(wrong.status, "proven", "{wrong:#?}");
    assert!(wrong.leaves.iter().all(|leaf| !leaf.vacuous));

    // An authored additional row changes this projection's implementation. It must not
    // inherit an exact compiler domain that contradicts the supplied row.
    let overridden = SOURCE.replace(
        "  configuration <k> $PGM:K </k> <v> .K </v>",
        "  configuration <k> $PGM:K </k> <v> .K </v>\n  rule {true}:>Int => 0 [simplification]",
    );
    let overridden = compile(&overridden, "SELECTOR-SPEC", "SELECTOR");
    let syntax = k_rust::kore::parser::parse_definition(&overridden).unwrap();
    assert!(
        !syntax
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .any(|sentence| {
                matches!(sentence, k_rust::kore::ast::Sentence::Axiom { pattern, attributes, .. }
            if attributes.string(k_rust::names::KoreAttribute::UniqueId).unwrap()
                .is_some_and(|id| id.ends_with(".selector-domain"))
                && pattern.to_string().contains("Lblproject'Coln'Int"))
            })
    );
}

/// Total functions whose bodies divide by a nonzero literal (`F /Int 16`, `V modInt 256`) and
/// whose equations are chosen by guards on a symbolic argument, so no equation applies to their
/// applications in a claim's final state, against a second spelling of the same function. A
/// binary-coded-decimal adjustment (`unaryResult(daa, V, F)`), after Foldiboy's SM83 `DAA`, with
/// the flags as an integer and, as Foldiboy now writes them, as a constructor of four Booleans
/// (`daaOf(V, flags(_, S, H, C))`).
const LITERAL_DIVISOR: &str = r#"
module DIVISOR-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= "runHigh" | "runDaa" | "runDaaOf"
endmodule

module DIVISOR
  imports DIVISOR-SYNTAX
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax UnaryOp ::= "daa" [symbol(unaryDaa)] | "inc" [symbol(unaryInc)]
  syntax Int ::= high(Int) [function, total, symbol(high)]
               | byte(Int) [function, total, symbol(byte)]
               | flagBit(Bool) [function, total, symbol(flagBit)]
               | daaCorrection(Int, Int) [function, total, symbol(daaCorrection)]
               | unaryResult(UnaryOp, Int, Int) [function, total, symbol(unaryResult)]
               | expectedDaaByte(Int, Int) [function, total, symbol(expectedDaaByte)]
               | expectedDaaCorrection(Int, Int) [function, total, symbol(expectedDaaCorrection)]
               | expectedDaaHigh(Int, Int) [function, total, symbol(expectedDaaHigh)]
               | expectedDaaLow(Int, Int) [function, total, symbol(expectedDaaLow)]
  syntax Bool ::= subtractSet(Int) [function, total, symbol(subtractSet)]
                | halfCarrySet(Int) [function, total, symbol(halfCarrySet)]
                | carrySet(Int) [function, total, symbol(carrySet)]
                | daaHigh(Int, Int) [function, total, symbol(daaHigh)]
                | daaLow(Int, Int) [function, total, symbol(daaLow)]
  rule high(F) => F /Int 16 requires F >=Int 0
  rule high(F) => 0 requires F <Int 0
  rule byte(V) => V modInt 256
  rule flagBit(true) => 1
  rule flagBit(false) => 0
  rule subtractSet(F) => (F &Int 64) =/=Int 0
  rule halfCarrySet(F) => (F &Int 32) =/=Int 0
  rule carrySet(F) => (F &Int 16) =/=Int 0
  rule daaHigh(_, F) => carrySet(F) requires subtractSet(F)
  rule daaHigh(V, F) => carrySet(F) orElseBool V >Int 153 requires notBool subtractSet(F)
  rule daaLow(_, F) => halfCarrySet(F) requires subtractSet(F)
  rule daaLow(V, F) => halfCarrySet(F) orElseBool (V &Int 15) >Int 9 requires notBool subtractSet(F)
  rule daaCorrection(V, F) => flagBit(daaHigh(V, F)) *Int 96 +Int flagBit(daaLow(V, F)) *Int 6
  rule unaryResult(daa, V, F) => byte(V +Int daaCorrection(V, F)) requires notBool subtractSet(F)
  rule unaryResult(daa, V, F) => byte(V -Int daaCorrection(V, F)) requires subtractSet(F)
  rule unaryResult(inc, V, _) => byte(V +Int 1)
  rule expectedDaaHigh(A, F) => #if (((F /Int 16) %Int 2) ==Int 1) orElseBool ((((F /Int 64) %Int 2) ==Int 0) andThenBool (A >Int 153)) #then 96 #else 0 #fi
  rule expectedDaaLow(A, F) => #if (((F /Int 32) %Int 2) ==Int 1) orElseBool ((((F /Int 64) %Int 2) ==Int 0) andThenBool ((A %Int 16) >Int 9)) #then 6 #else 0 #fi
  rule expectedDaaCorrection(A, F) => #if (((F /Int 64) %Int 2) ==Int 0) #then (expectedDaaHigh(A, F) +Int expectedDaaLow(A, F)) #else (0 -Int (expectedDaaHigh(A, F) +Int expectedDaaLow(A, F))) #fi
  rule expectedDaaByte(A, F) => ((A +Int 256) +Int expectedDaaCorrection(A, F)) %Int 256
  syntax FlagSet ::= flags(Bool, Bool, Bool, Bool) [symbol(flags)]
  syntax Bool ::= subtractOf(FlagSet) [function, total, symbol(subtractOf)]
                | halfCarryOf(FlagSet) [function, total, symbol(halfCarryOf)]
                | carryOf(FlagSet) [function, total, symbol(carryOf)]
                | daaHighOf(Int, FlagSet) [function, total, symbol(daaHighOf)]
                | daaLowOf(Int, FlagSet) [function, total, symbol(daaLowOf)]
  syntax Int ::= daaCorrectionOf(Int, FlagSet) [function, total, symbol(daaCorrectionOf)]
               | daaOf(Int, FlagSet) [function, total, symbol(daaOf)]
               | expectedByteOf(Int, Bool, Bool, Bool) [function, total, symbol(expectedByteOf)]
               | expectedCorrectionOf(Int, Bool, Bool, Bool) [function, total, symbol(expectedCorrectionOf)]
               | expectedHighOf(Int, Bool, Bool) [function, total, symbol(expectedHighOf)]
               | expectedLowOf(Int, Bool, Bool) [function, total, symbol(expectedLowOf)]
  rule subtractOf(flags(_, N, _, _)) => N
  rule halfCarryOf(flags(_, _, H, _)) => H
  rule carryOf(flags(_, _, _, C)) => C
  rule daaHighOf(_, F) => carryOf(F) requires subtractOf(F)
  rule daaHighOf(V, F) => carryOf(F) orElseBool V >Int 153 requires notBool subtractOf(F)
  rule daaLowOf(_, F) => halfCarryOf(F) requires subtractOf(F)
  rule daaLowOf(V, F) => halfCarryOf(F) orElseBool (V &Int 15) >Int 9 requires notBool subtractOf(F)
  rule daaCorrectionOf(V, F) => flagBit(daaHighOf(V, F)) *Int 96 +Int flagBit(daaLowOf(V, F)) *Int 6
  rule daaOf(V, F) => byte(V +Int daaCorrectionOf(V, F)) requires notBool subtractOf(F)
  rule daaOf(V, F) => byte(V -Int daaCorrectionOf(V, F)) requires subtractOf(F)
  rule expectedHighOf(A, S, C) => #if C orElseBool ((notBool S) andThenBool (A >Int 153)) #then 96 #else 0 #fi
  rule expectedLowOf(A, S, H) => #if H orElseBool ((notBool S) andThenBool ((A %Int 16) >Int 9)) #then 6 #else 0 #fi
  rule expectedCorrectionOf(A, S, H, C) => #if notBool S #then expectedHighOf(A, S, C) +Int expectedLowOf(A, S, H) #else 0 -Int (expectedHighOf(A, S, C) +Int expectedLowOf(A, S, H)) #fi
  rule expectedByteOf(A, S, H, C) => ((A +Int 256) +Int expectedCorrectionOf(A, S, H, C)) %Int 256
  configuration <k> $PGM:Pgm </k> <z> 0 </z> <f> 0 </f> <g> flags(false, false, false, false) </g>
  rule <k> runDaaOf => .K ... </k> <z> V => daaOf(V, F) </z>
    <g> F => flags(daaOf(V, F) ==Int 0, subtractOf(F), false, daaHighOf(V, F)) </g>
  rule <k> runHigh => .K ... </k> <z> _ => high(F) </z> <f> F </f>
  rule <k> runDaa => .K ... </k> <z> V => unaryResult(daa, V, F) </z> <f> F </f>
endmodule

module DIVISOR-SPEC
  imports DIVISOR
  claim [high]: <k> runHigh => .K </k> <z> _ => maxInt(F, 0) /Int 16 </z> <f> F </f>
  claim [high-wrong]: <k> runHigh => .K </k> <z> _ => maxInt(F, 0) /Int 8 </z> <f> F </f>
  claim [daa]: <k> runDaa => .K </k> <z> A => expectedDaaByte(A, F) </z> <f> F </f>
    requires 0 <=Int A andBool A <Int 256 andBool 0 <=Int F andBool F <Int 256
     andBool F %Int 16 ==Int 0
  claim [daa-flags]: <k> runDaaOf => .K </k> <z> A => expectedByteOf(A, S, H, C) </z>
    <g> flags(_, S, H, C)
     => flags(expectedByteOf(A, S, H, C) ==Int 0, S, false, expectedHighOf(A, S, C) =/=Int 0) </g>
    requires 0 <=Int A andBool A <Int 256
  claim [daa-flags-wrong]: <k> runDaaOf => .K </k> <z> A => expectedByteOf(A, S, C, H) </z>
    <g> flags(_, S, H, C) => ?_ </g>
    requires 0 <=Int A andBool A <Int 256
endmodule
"#;

/// A claim relating two spellings of a total function is decided by the solver's summaries of
/// the functions, whose admission reads ceil conditions as stated: the stated condition of
/// `F /Int 16` is `16 =/=Int 0`, `\ceil(F)` and `\ceil(16)`, each of which builtin hooks decide
/// true, so the body is defined on every input and no equation is applied to decide it. A call
/// whose argument is a constructor application with symbolic fields is read through the summary
/// at that argument's shape, the fields its parameters. `high`, `daa` and `daa-flags` are proven;
/// `high-wrong` and `daa-flags-wrong`, different functions, are not.
#[test]
fn total_functions_dividing_by_a_literal_are_compared_through_their_summaries() {
    let kore = compile(LITERAL_DIVISOR, "DIVISOR-SPEC", "DIVISOR");
    for (claim, proven) in [
        ("high", true),
        ("high-wrong", false),
        ("daa", true),
        ("daa-flags", true),
        ("daa-flags-wrong", false),
    ] {
        let result = prove(
            &kore,
            "DIVISOR-SPEC",
            &format!("DIVISOR-SPEC.{claim}"),
            ProveRequest::default(),
        );
        assert_eq!(
            result.status == "proven",
            proven,
            "{claim}: {:#?}",
            leaf_text(&result)
        );
    }
}
