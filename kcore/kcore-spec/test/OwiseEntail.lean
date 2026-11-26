import KcoreSpec.SpecConv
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

end OwiseEntailTest
