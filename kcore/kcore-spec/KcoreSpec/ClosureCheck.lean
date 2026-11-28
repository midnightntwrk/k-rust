/-
  KCore. The closure family's decidable checks: what `TieCheck.tieCheck` computes of the family,
  below it. Every soundness theorem is above it, over the modules of the sorted step and of the
  sort bridge (ClosureEntail.lean, ClosureMatch.lean).

  - the gates: each declared sort's parameters distinct (`TieCheck.paramsDistinctB`), every rule of
    the text at the top cell's sort with no sort variable (`SortedStep.rulesAtSort`), the closure at
    that sort in the theory under the chosen readings (`ClosureEntail.topReadingOK`); together
    `ClosureEntail.gates`;
  - Γ's closure, its variable and its disjuncts (`closureVar`, `closureDisjuncts`);
  - spec's disjunct with its `\in` read as a membership (`specDisjunct`), and the match of spec's
    closure at the top cell's sort against Γ's disjuncts (`topMatch`; sound by
    `ClosureEntail.topMatch_sound`).
-/
import KcoreSpec.ModelStep
import KcoreSpec.SpecConv
import KcoreSpec.Rename
import KcoreSpec.TieAlphaOr
import KcoreSpec.ClosureWitness
import KcoreSpec.ClosureProjection
import KcoreSpec.ClosureRequirement

set_option autoImplicit false

namespace KCore.SortedStep

open ML KoreAML

/-! ## The gate of a closure family -/

/-- **Every rule of the text is written at the sort `C`, with no sort variable.** The gate of a
certifier of Γ's closure (`Faithful.stepClosureItem`), `C` the top cell's sort as the reader names
it (`srtOf c topCellSort`).

Why a gate (lane L24b, the (G) check; `test/StepSortG.lean` exhibits it). The reader takes a
`\rewrites{S}` axiom as a rule at any sort `S`: it checks the right side's operands against `S`
(`rhsOperandSort`) and never compares `S` with the top cell's sort. `Faithful.prioRuleK` then
writes every rule at the top cell's sort, in Γ's rule item and in the closure's disjunct. On the
catalogue's `empty-module` with the one rule `\rewrites{SortBool}(true, false)` added, as
`KoreAML.Print.item` prints the sentences:
- spec states the rule and the closure at `SortBool`: `true ∧ ⊤[Bool] … → •(false ∧ ⊤[Bool])`;
- Γ states `∀y. •y ⊆ (true ∧ ⊤[SortGeneratedTopCell] ∧ … ∧ y ∈ (false ∧ ⊤[SortGeneratedTopCell]))`.
Read off those sentences, not proved in Lean: spec's rule sentence makes `true` step to `false`,
so Γ's closure fails in every model of spec where `true` is outside the top cell's carrier. No
sentence of spec puts it inside; no such model is constructed here (main has no model of
`specFull`), and spec does not state the carriers of two sorts disjoint. On that condition Γ's item
is not entailed, the reader's Γ is wrong on such a text ((G)), and a closure family must not
certify it. Inside the gate no rule's sort differs from the sort Γ writes it at; that each disjunct
of Γ's closure is one of spec's closure at that sort is still to be shown (one axiom may be read
as several rules).

Of the 194 texts of L19's census (2026-11-25) none is outside the gate: 131 have every rule at
`SortGeneratedTopCell`, 63 have no rule, none has a rule with sort variables. -/
def rulesAtSort (k : Kore.Definition) (C : Kore.KSort) : Bool :=
  (Spec.rules k).all fun r => r.ad.ax.sortVars.isEmpty && decide (r.sort = C)

end KCore.SortedStep

namespace KCore.TieCheck

/-- Each declared sort's parameters are pairwise distinct (`SortBridge.ParamsDistinct`, decided). A
text the reader accepts passes (`ClosureEntail.paramsDistinctB_of_read`). -/
def paramsDistinctB (ds : List KoreAML.SortDecl) : Bool :=
  ds.all fun d => decide (d.params.map KoreAML.sortVarKey).Nodup

end KCore.TieCheck

namespace KCore.ClosureEntail

open ML KoreAML
open KCore.SortedStep KCore.TieCheck
open KCore.Faithful.Model (stepF tablesLen)

/-! ## The gates -/

/-- The closure at the sort `C` is in the theory under the chosen readings: no rule at `C` has a
competitor (the closure is `specFull`'s), or `kk:t03-applied-rule-blocks#applied-blocks` is chosen
(Γ's competitors are read applied: `Faithful.prioRuleK` negates `applies`, the left side with its
`requires`). -/
def topReadingOK (Cs : List Spec.ConvReading) (k : Kore.Definition) (C : Kore.KSort) : Bool :=
  Spec.closureFree (Spec.rules k) C || decide (Spec.ConvReading.appliedRuleBlocks ∈ Cs)

/-- The three gates of the family: distinct parameters, every rule at the top cell's sort with no
sort variable, and the closure at that sort in the theory. -/
def gates (Cs : List Spec.ConvReading) (k : Kore.Definition) (c : Semantics) : Bool :=
  paramsDistinctB k.sortDecls && rulesAtSort k (srtOf c topCellSort) &&
    topReadingOK Cs k (srtOf c topCellSort)

/-! ## Γ's closure, its variable and its disjuncts -/

/-- The variable `y` of Γ's closure. -/
def closureVar (c : Semantics) : EVar :=
  ⟨tablesLen (c.rules.map (Faithful.prioRuleK c)) 0 + 1⟩

/-- The disjuncts of Γ's closure, one per rule of the semantics. -/
def closureDisjuncts (c : Semantics) : List P :=
  ((c.rules.map (Faithful.prioRuleK c)).foldl (stepF (closureVar c)) ([], [], 0)).2.1

/-! ## Spec's disjunct, its `\in` read as a membership -/

/-- Spec's disjunct `∃x̄. \and{S}(G, \in{S,S}(Y, R))` under the table `t`, with `Y ∈∈ R` for the
sorted `\in`: `∃x̄:s̄. (G ⋀ Y ∈∈ R)`, the form of Γ's disjuncts. -/
def specDisjunct (t : VarTable) (aliases : List String) (xs : List Kore.EVar)
    (g : Kore.Pattern) (Y : Kore.EVar) (R : Kore.Pattern) : P :=
  xs.foldr (fun x φ => sExists (t.ev (evarKey x)) (trSort t x.sort) φ)
    (tr ⟨t, aliases⟩ g ⋀ (t.ev (evarKey Y) ∈∈ tr ⟨t, aliases⟩ R))

/-! ## The matcher -/

/-- The applied-blocks guard with the competitor disjunction terminated by sorted bottom,
as in the kernel's priority guard. Used only when the rule has competitors. -/
def guardWithBottom (r : Spec.RuleAx) (cs : List Spec.RuleAx) : Kore.Pattern :=
  let apps := cs.map fun q => Spec.existsAll r.sort (Spec.freeEVars q.lhs) q.lhs
  .and r.sort [r.lhs, .not r.sort (anyOfC r.sort apps), .ceil r.sort r.sort r.rhs]

/-- Compare whole disjuncts by renaming, or introduce a typed application result at Γ's cut. -/
def disjunctLe (k : Kore.Definition) (ee : List (EVar × EVar)) (p q : P) : Bool :=
  Rename.renLe TieAlpha.acFuel ee [] p q || cutDisjunctLe k ee p q

/-- Transport the written configuration or its successor through a connective. -/
def connectiveLe (k : Kore.Definition) (ee : List (EVar × EVar)) (p q : P) : Bool :=
  compareBranch ee p q || scopedBranch ee p q ||
    ((closureBody? q).any fun d =>
      d.membershipMatch k ee p q || d.resultMatch k ee p q || d.unblocked k ee p q) ||
    (writtenBody? p).any fun d => d.projectionMatch k ee p q

/-- An inhabited written branch has a generated disjunct. A Boolean union can select a
different disjunct at each valuation. Try the original whole-disjunct check first. -/
def disjunctsCover (k : Kore.Definition) (ee : List (EVar × EVar)) (p : P) (ds : List P) : Bool :=
  ds.any (disjunctLe k ee p) || emptyBranch k p ||
    ds.any (connectiveLe k ee p) || requirementsCover k ee p ds

/-- **The match at the top cell's sort `C`**: `C` is a ground sort of the text; spec's closure at
`C` is formed, its only free variable its `Y`, of sort `C`, and its sort `C`; and each of spec's
disjuncts, its `\in` read as a membership (`specDisjunct`), is covered by Γ's disjunction
(`closureDisjuncts`), `Y` paired with Γ's `y`. The comparison can supply a typed witness
when Γ names an application result. For an applied-blocks guard it may write the competitor list
with its sorted bottom, as Γ does under the sorted negation. -/
def topMatch (k : Kore.Definition) (c : Semantics) : Bool :=
  let C := srtOf c topCellSort
  let rs := Spec.rules k
  Spec.groundSort k.sortDecls C &&
  match Spec.closureAxiom? rs .appliedBlocks C, Spec.closureY rs C with
  | some ax, .var (.evar Y) =>
    let t := tableOf [] ax.pattern
    let ds := closureDisjuncts c
    decide ((freeOf [] ax.pattern).eraseDups = [evarKey Y]) &&
    decide (sortOf k.symbolDecls ax.pattern = some C) &&
    decide (Y.sort = C) &&
    (rs.filter (Spec.reaches · C)).all fun r =>
      match (Spec.ruleState rs r).toOption with
      | none => false
      | some cs =>
        match Spec.guardedLhs? .appliedBlocks r cs with
        | none => false
        | some g =>
          let fits := fun guard =>
            let disj := specDisjunct t k.aliasNames (Spec.freeEVars r.ad.ax.pattern) guard Y r.rhs
            disjunctsCover k [(t.ev (evarKey Y), closureVar c)] disj ds
          fits g || (!cs.isEmpty && !(trSort t r.sort).isFreeEvar topVar && fits (guardWithBottom r cs))
  | _, _ => false

end KCore.ClosureEntail
