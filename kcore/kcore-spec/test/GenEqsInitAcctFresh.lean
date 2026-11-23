/-
  The cell tree's initializers of a configuration with a fresh variable, on
  `f2-examples/freshcfg.kompile.kore`: functions of the semantics, with the text's equations.
  Run from the package root: `lake env lean -j1 test/GenEqsInitAcctFresh.lean`.

  The text is the construct fixture e7-freshconfig, `configuration <k> $PGM:Exp </k>
  <id> !N:Int </id>`, by K 7.1.337's kompile. The fresh variable gives `initIdCell` and
  `initGeneratedTopCell` the arguments `(Init, #Configuration)`, and the counter the initial value
  1: `initGeneratedCounterCell() = <generatedCounter>(1)`, `initIdCell(Init, #Configuration) =
  <id>(0)`, `initGeneratedTopCell(Init, #Configuration) = <generatedTop>(initKCell(Init),
  initIdCell(Init, #Configuration), initGeneratedCounterCell())`.

  None of these is an equation the presentation writes for a cell (`Parse.plainInitOf`: one
  argument `Init` at most, the counter 0), so the reader holds each initializer as a function with
  the text's equation as its clause (`Env.genFns`, `Presentation.generatedFns`), and `initKCell`,
  which the top cell's initializer applies, and the projection `project:Exp` it applies, with them.
  Until CELLS2 these initializers were no symbols of the semantics: this file showed their equations
  in one model of the theory through the account's arm (`KcoreSpec/GenEqsInitArm.lean`), while
  `emit` wrote the top cell's and `<id>`'s initializers with one argument and the counter 0. Now Γ
  states the equations (the tie's class "function equation", `test/TieE7Freshconfig.lean`), and
  `emit` writes them from the clauses.

  - `fns`: the functions of the semantics, each with its number of arguments, its `total` flag and
    its number of clauses.
  - `generated`: the four initializers are `Presentation.generatedFns`.
  - `counter_rhs`, `id_args`: the counter's clause has the right side `<generatedCounter>(1)`;
    `initIdCell`'s argument sorts are `Map` and `GeneratedTopCell`.
  - `fnHypH`: `FnHyp` under every interpretation H of the parameters, every obligation decided
    (`term_named`, `total_named`, `agree_named`, `match_named`): the counter's totality among them.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse

namespace GenEqsInitAcctFresh

kore_term kore from "f2-examples/freshcfg.kompile.kore" cut [59, 118, 177, 236, 295, 354]
definition_of defn from "f2-examples/freshcfg.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap

/-- **The functions of the semantics**: the projection the `<k>` cell's initializer applies, and the
four initializers; name, number of arguments, `total`, number of clauses. -/
theorem fns : c.fns.map (fun f => (c.symName f.label, f.args.length, f.total, f.clauses.length)) =
    [("Lblproject'Coln'Exp", 1, false, 1), ("LblinitGeneratedTopCell", 2, false, 1),
     ("LblinitIdCell", 2, false, 1), ("LblinitGeneratedCounterCell", 0, true, 1),
     ("LblinitKCell", 1, false, 1)] := by decide +kernel

/-- **The initializers are functions the text states with the cells** (`Presentation.generatedFns`):
`emit` writes no production of them, and their equations from their clauses (`Emit.initAxs`). -/
theorem generated : defn.pres.generatedFns.map c.symName =
    ["LblinitGeneratedTopCell", "LblinitIdCell", "LblinitGeneratedCounterCell", "LblinitKCell"] := by
  decide +kernel

/-- **The counter starts at 1**: the right side of its initializer's one clause. -/
theorem counter_rhs :
    ((c.fns.filter fun f => c.symName f.label == "LblinitGeneratedCounterCell").flatMap fun f =>
      f.clauses.map fun cl => Term.beq cl.rhs (.app counterLabel [.dv Srt.int (.int 1)])) = [true] := by
  decide +kernel

/-- **`initIdCell` takes `Init` and `#Configuration`**: a map and a top cell. -/
theorem id_args :
    ((c.fns.filter fun f => c.symName f.label == "LblinitIdCell").map fun f => f.args.map c.sortName) =
      [["Map", "GeneratedTopCell"]] := by
  decide +kernel

/-! ## `FnHyp` under every H -/

def callOrder : List Nat := [
390,394,392,393,
391]

theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel
theorem total_named : c.totalObligationsRP callOrder [] = [] := by decide +kernel
theorem agree_named : c.agreeObligationsI = [] := by decide +kernel
theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel

theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder [] :=
  FnObligations.of_nil
    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)
    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)
    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)
    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)

/-- **`FnHyp` for every H**: each initializer has a result at every argument list of its sorts, and
the counter's, declared total, a value. -/
theorem fnHypH (H : HookParams) : FnHyp (cH H) :=
  fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H ParamsTotal.nil (obl_nil H)

end GenEqsInitAcctFresh

/-- info: 'GenEqsInitAcctFresh.fnHypH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GenEqsInitAcctFresh.fnHypH
