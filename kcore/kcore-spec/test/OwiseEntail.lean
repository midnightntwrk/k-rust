import KcoreSpec.OwiseEntail
import KcoreSpec.FaithfulTr
import KcoreSpec.Kore.Build

namespace OwiseEntailTest

open KCore KoreAML ML

/-- Two numeric priorities can have identical written premises, even when both equations
agree on their result. The competitor applies at the only argument tuple of the constant. -/
private def text : Kore.Definition :=
  let eqn := equationAx "f" [] "S" (premise [] []) (ap "v" []) (.top (srt "S"))
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩, symbolDecl "v" [] "S" [],
      symbolDecl "f" [] "S" [attr "function"], eqn [attrStr "priority" "40"], eqn []], []⟩]⟩

/-- Read the priority-50 equation's written premise and the premise of its settled sentence. -/
private def guards? : Option (Kore.Pattern × Kore.Pattern) := do
  let es := Spec.eqns text
  let [_, r] := es | none
  guard (Spec.eqSettled es r)
  let [c] ← (Spec.eqState es r).toOption | none
  guard (c.ad.index == 1 && r.ad.index == 2)
  let ax ← Spec.eqAxiom? es r
  let .implies _ restricted _ := ax.pattern | none
  return (r.prem, restricted)

private def written := premise [] []
private def restricted := Kore.Pattern.and R [written, .not R (.and R [written])]

#guard guards? == some (written, restricted)

/-- At every inhabitant of the result sort, the written premise holds and the restricted
premise fails. In particular, the written premise cannot entail the added exclusion. -/
theorem numericPremisesOverlap {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (e : Valuation M) (m : M) (hm : (inhOf (.evar ⟨1⟩)).interpret I e m) :
    (tr ⟨[sortVarKey Rv], []⟩ written).interpret I e m ∧
    ¬ (tr ⟨[sortVarKey Rv], []⟩ restricted).interpret I e m := by
  let s : P := .evar ⟨1⟩
  have ht : (sTop s).interpret I e m := (interp_sTop hD (by rfl) m).mpr hm
  have hw := interp_sAnd.mpr (And.intro ht ht)
  exact ⟨hw, fun h => (interp_sNot.mp (interp_sAnd.mp h).2).1 hw⟩

#print axioms numericPremisesOverlap

#check OwiseEntail.owiseEntailed_sound
#print axioms OwiseEntail.owiseEntailed_sound

private def conditional (predicate varName : String) : Kore.Pattern :=
  let x := ev varName (srt "S")
  .and R [.equals (srt "Bool") R (ap predicate [x]) (dv "Bool" "true"), argsConj 0 [("S", x)]]

private def exclusionOf (predicate varName : String) : Kore.Pattern :=
  .exist R (evar varName (srt "S")) (conditional predicate varName)

/-- Two smaller clauses have different requires. In the owise case their exclusions
are also in the written premise. Γ always generates them using its own binders. -/
private def priorityText (owise : Bool) : Kore.Definition :=
  let eqn := fun p attrs => equationAx "f" ["S"] "S" p (ap "v" []) (.top (srt "S")) attrs
  let own := conditional "eligible" "X"
  let xs := ["p", "q"].map fun pred => exclusionOf pred "Y"
  let prem := if owise then .and R [.not R (anyOf xs), own] else own
  let decl := fun n => symbolDecl n ["S"] "Bool" []
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩, .sort ⟨⟨⟨"SortBool"⟩⟩, [], []⟩,
    symbolDecl "v" [] "S" [], symbolDecl "f" ["S"] "S" [attr "function"],
    decl "p", decl "q", decl "eligible",
    eqn (conditional "p" "X") [attrStr "priority" "40"],
    eqn (conditional "q" "X") [attrStr "priority" "40"],
    eqn prem (if owise then [attr "owise"] else [])], []⟩]⟩

private def clauseItem (competitors : List String) : Item :=
  let guard := Kore.Pattern.not R (anyOf (competitors.map fun pred => exclusionOf pred "V"))
  let prem := Kore.Pattern.and R [guard, conditional "eligible" "V"]
  match equationAx "f" ["S"] "S" prem (ap "v" []) (.top (srt "S")) [] with
  | .axiom ax => trAxiom [] [] ⟨0, "kernel", ax⟩
  | _ => ⟨"", "", [], .bottom⟩

#eval show IO Unit from do
  for owise in [true, false] do
    let k := priorityText owise
    unless OwiseEntail.owiseEntailed k (clauseItem ["q", "p"]) do
      throw (IO.userError s!"missing certificate for owise={owise}")
    if OwiseEntail.owiseEntailed k (clauseItem ["p"]) then
      throw (IO.userError s!"accepted an exclusion missing q for owise={owise}")

end OwiseEntailTest
