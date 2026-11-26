import KcoreSpec.NoModelCheck

set_option autoImplicit false

namespace KCore.FreeSequenceConflict
open ML KoreAML

/-- A Boolean predicate on sequences, and a binary constructor of the tested sort. -/
structure Overlap where
  predicate : String
  sort : String
  constructor : String

abbrev pairGen (r : Overlap) : KoreAML.Gen := .ctor ⟨r.constructor, [r.sort, r.sort], r.sort⟩
abbrev seqGen : KoreAML.Gen := .ctor ⟨"kseq", ["KItem", "K"], "K"⟩
abbrev nilGen : KoreAML.Gen := .ctor ⟨"dotk", [], "K"⟩
abbrev X (i : Nat) : P := .evar ⟨i⟩
abbrev boolDV (b : Bool) := ClosedEntail.dvPat (Lit.bool b).text "Bool"

def input (r : Overlap) (positive : Bool) : P :=
  let term := if positive then X 3 else Cons.genPat r.sort (pairGen r) [X 3, X 4]
  Cons.genPat "K" seqGen [Cons.genPat "KItem" (.inj r.sort) [term], Cons.genPat "K" nilGen []]

/-- The translated predicate equation, including its sequence membership premise. -/
def law (r : Overlap) (positive : Bool) : P :=
  let R := X 1
  let vars := if positive then [3] else [3,4]
  let guards := [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf (sortP "K")] ++
    vars.map fun i => (⟨i⟩ : EVar) ∈∈ inhOf (sortP r.sort)
  let pre := sAnd (sTop R) (sAnd (sIn (sortP "K") R (X 2) (input r positive)) (sTop R))
  let lhs := sym (.symbol r.predicate) ⬝ X 2
  guarded guards (sImp R pre (sEquals (sortP "Bool") R lhs (sAnd (boolDV positive) (sTop (sortP "Bool")))) ≡ inhOf R)

private def candidate? (ax : Kore.Axiom) : Option Overlap := do
  let .implies _ (.and _ [_, .and _ [.«in» _ _ _ (.app _ _ [.app _ [.ctor s [], _] [.app c _ [_,_]], _]), _]])
      (.equals _ _ (.app f _ [_]) (.and _ [.dv _ "false", _])) := ax.pattern | none
  return ⟨f.ident.name, (← s.ident.name.dropPrefix? "Sort").toString, c.ident.name⟩

def premises (r : Overlap) : List P :=
  [ConsEntail.nonemptyPat r.sort, ConsEntail.sortConstPat "Bool"] ++
    ConsEntail.funPremises r.sort (pairGen r) ++ ConsEntail.funPremises "KItem" (.inj r.sort) ++
    ConsEntail.funPremises "K" nilGen ++ ConsEntail.funPremises "K" seqGen

private def predicateValue? (ax : Kore.Axiom) : Option (String × String) := do
  let .implies _ _ (.equals _ _ (.app f _ _) (.and _ [.dv _ v, _])) := ax.pattern | none
  return (f.ident.name, v)

def matchesLaw (k : Kore.Definition) (r : Overlap) (b : Bool) (row : Nat × Kore.Axiom) : Bool :=
  predicateValue? row.2 == some (r.predicate, (Lit.bool b).text) &&
    decide (ConstructorEquationConflict.eqPat k row = law r b)

/-- Look for opposite resolved equations at the injected element and constructor image.
Read the functionality of dotk and kseq from the functional-attribute reading and the other premises from the text. -/
def check (k : Kore.Definition) : Bool :=
  k.axiomDecls.any fun ad => (candidate? ad.ax).any fun r =>
    let rows := Spec.eqSpec k
    rows.any (matchesLaw k r false) && rows.any (matchesLaw k r true) &&
    (Spec.hookedSorts k "BOOL.Bool").any (fun s => decide (s = srt "Bool")) &&
    (let spec := Spec.specSentences k
     let functional := Spec.readings k .functionalAttr
     (premises r).all fun p =>
       let items := if p = ConsEntail.funPrem "K" nilGen ∨ p = ConsEntail.funPrem "K" seqGen then functional else spec
       items.any fun it => decide (it.pat = p))

end KCore.FreeSequenceConflict

namespace KCore.NoModelCheck

/-- The part of the chosen theory in which the checker found a contradiction. -/
inductive ConflictScope where
  | specFull
  | reading (C : Spec.ConvReading)
  | specReading (R : Spec.ReadingId)
  deriving DecidableEq

def conflictScope? (Rs : List Spec.ReadingId) (_Cs : List Spec.ConvReading) (k : Kore.Definition) : Option ConflictScope :=
  if contradiction k then some .specFull
  else if Rs.contains .functionalAttr && FreeSequenceConflict.check k then some (.specReading .functionalAttr)
  else none

end KCore.NoModelCheck
