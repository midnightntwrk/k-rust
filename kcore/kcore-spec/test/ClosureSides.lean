/-
  The two sides of the closure at the top cell's sort (lane L24e), measured on the catalogue's
  `t105-concrete-rule` (the tracked fixture; one rule, no competitor).

  Spec's closure at `C` (`Spec.closureAxiom?`): `\implies{C}(\next{C}(Y), ⋁ ∃x̄. \and{C}(G, \in{C,C}(Y, R)))`.
  Γ's (`Faithful.stepClosureItem`): `∀y. •y ⊆ ⋁ ∃x̄. (L ⋀ y ∈∈ R)`, over `Faithful.prioRuleK`.
  What the guards below pin, per rule:
  - (a) the binders: spec's are the text axiom's free variables (`Spec.freeEVars`), Γ's the free
    variables of `prioRuleK` (the reader's canonical names). On t105 they are in one order, sort by
    sort, so `Rename.renLe`'s pairing by position pairs them;
  - (b) the direction: spec's disjunct, its `\in` read as a membership
    (`ClosureEntail.specDisjunct`), is inside Γ's (`spec ≤ Γ`), which is what the closure needs
    (spec's guard `G` inside Γ's `L`). On t105 Γ's is inside spec's too (`Γ ≤ spec`): `G` and `L`
    have the same operands, `G` nested (`\and(\and(lhs, \top), ⌈R⌉)`) and `L` flat. Γ's item is not
    stronger than spec's;
  - (c) the competitors: none on t105 (`closureFree` is true), so the closure is `specFull`'s and
    no t03 reading is read. By definition (`applies`, Statements.lean), Γ's competitor is
    `∃x̄'. (lhs' ∧ ⌈req'⌉ ∧ pre')` with no conjunct of its right side, which is
    `kk:t03-applied-rule-blocks#applied-blocks` (`Spec.app? .appliedBlocks`); where a rule at `C`
    has a competitor, `ClosureEntail.topReadingOK` asks for that reading, and `topMatch` compares
    the negated competitors text by text (not exercised here: no tracked fixture has two
    priorities).
  The last line is the matcher's verdict (`ClosureEntail.topMatch`, sound by `topMatch_sound`).

  It reads a tracked kompiled text (`test/fixtures/check-kk.sh` checks it against kompiled.toml),
  so it is a stage 2 check. Run from the package root: `lake env lean -j1 test/ClosureSides.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.ClosureMatch

open KCore KCore.TieCheck KCore.ClosureEntail KoreAML

def keyName : VarKey → String
  | .evar n s => s!"{n}:{Kore.Printer.sort s}"
  | .svar n s => s!"@{n}:{Kore.Printer.sort s}"
  | .sortVar n => s!"sort {n}"

def sides (path : String) : IO Unit := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")
  | .ok k =>
    match Parse.parse k with
    | .error _ => throw (IO.userError s!"{path}: refused by the reader")
    | .ok d =>
      let c := d.sem
      let C := srtOf c topCellSort
      let rs := Spec.rules k
      IO.println s!"spec rules {rs.length} (axioms {rs.map (·.ad.index)}), Γ rules {c.rules.length}, closureFree {Spec.closureFree rs C}"
      match Spec.closureAxiom? rs .appliedBlocks C, Spec.closureY rs C with
      | some ax, .var (.evar Y) =>
        IO.println s!"spec's closure: {Kore.Printer.pattern ax.pattern}"
        let t := tableOf [] ax.pattern
        for r in rs.filter (Spec.reaches · C) do
          let xs := Spec.freeEVars r.ad.ax.pattern
          IO.println s!"spec rule {r.ad.index}: binders {xs.map fun x => keyName (evarKey x)}"
          match (Spec.ruleState rs r).toOption.bind (Spec.guardedLhs? .appliedBlocks r) with
          | none => IO.println "  no guard"
          | some g =>
            IO.println s!"  G = {Kore.Printer.pattern g}"
            let sd := specDisjunct t k.aliasNames xs g Y r.rhs
            let ee := [(t.ev (evarKey Y), closureVar c)]
            for D in closureDisjuncts c do
              IO.println s!"  spec ≤ Γ {Rename.renLe TieAlpha.acFuel ee [] sd D}, Γ ≤ spec {Rename.renLe TieAlpha.acFuel (Rename.sw ee) [] D sd}"
      | _, _ => IO.println "spec's closure is not formed"
      for r in c.rules do
        let p := Faithful.prioRuleK c r
        IO.println s!"Γ rule: binders {((freeOf [] p).eraseDups.filter fun | .evar .. => true | _ => false).map keyName}"
        match p with
        | .rewrites _ l rr => IO.println s!"  L = {Kore.Printer.pattern l}\n  R = {Kore.Printer.pattern rr}"
        | _ => IO.println "  not a rewrite"
      IO.println s!"gates {gates [] k c}, topMatch {topMatch k c}"

/--
info: spec rules 1 (axioms [96]), Γ rules 1, closureFree true
spec's closure: \implies{SortGeneratedTopCell{}}(\next{SortGeneratedTopCell{}}(Y:SortGeneratedTopCell{}), \exists{SortGeneratedTopCell{}}(VarX:SortExp{}, \exists{SortGeneratedTopCell{}}(Var'Unds'DotVar1:SortK{}, \exists{SortGeneratedTopCell{}}(Var'Unds'DotVar0:SortGeneratedCounterCell{}, \and{SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lbla{}(VarX:SortExp{})), Var'Unds'DotVar1:SortK{})), Var'Unds'DotVar0:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}()), \ceil{SortGeneratedTopCell{}, SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(VarX:SortExp{}), Var'Unds'DotVar1:SortK{})), Var'Unds'DotVar0:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}()))), \in{SortGeneratedTopCell{}, SortGeneratedTopCell{}}(Y:SortGeneratedTopCell{}, \and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(VarX:SortExp{}), Var'Unds'DotVar1:SortK{})), Var'Unds'DotVar0:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}())))))))
spec rule 96: binders [VarX:SortExp{}, Var'Unds'DotVar1:SortK{}, Var'Unds'DotVar0:SortGeneratedCounterCell{}]
  G = \and{SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lbla{}(VarX:SortExp{})), Var'Unds'DotVar1:SortK{})), Var'Unds'DotVar0:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}()), \ceil{SortGeneratedTopCell{}, SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(VarX:SortExp{}), Var'Unds'DotVar1:SortK{})), Var'Unds'DotVar0:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}())))
  spec ≤ Γ true, Γ ≤ spec true
Γ rule: binders [VarV0:SortExp{}, VarV1:SortK{}, VarV2:SortGeneratedCounterCell{}]
  L = \and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(Lbla{}(VarV0:SortExp{})), VarV1:SortK{})), VarV2:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}(), \ceil{SortGeneratedTopCell{}, SortGeneratedTopCell{}}(\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(VarV0:SortExp{}), VarV1:SortK{})), VarV2:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}())))
  R = \and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortExp{}, SortKItem{}}(VarV0:SortExp{}), VarV1:SortK{})), VarV2:SortGeneratedCounterCell{}), \top{SortGeneratedTopCell{}}())
gates true, topMatch true
-/
#guard_msgs in
#eval sides "test/fixtures/kk-t105-concrete-rule/definition.kore"
