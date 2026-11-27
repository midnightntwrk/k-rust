import KcoreSpec.ConsEntail

set_option autoImplicit false

namespace KCore
namespace ConsEntail

open ML Faithful
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP genPat memGuards)

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat
private def dC : Spec.SymDecl := ⟨"c", [], [ks "A", ks "B"], ks "N", false, []⟩
private def dD : Spec.SymDecl := ⟨"d", [], [ks "B"], ks "N", false, []⟩
private def d0 : Spec.SymDecl := ⟨"z", [], [], ks "N", false, []⟩
private def gC : KoreAML.Gen := .ctor ⟨"c", ["A", "B"], "N"⟩
private def gD : KoreAML.Gen := .ctor ⟨"d", ["B"], "N"⟩
private def g0 : KoreAML.Gen := .ctor ⟨"z", [], "N"⟩

example : Rename.renEqB (img (Spec.oneValueAx dC)) (funPrem "N" gC) = true := by decide
example : Rename.renEqB (img (Spec.oneValueAx d0)) (funPrem "N" g0) = true := by decide
example : Rename.renEqB (img (Spec.functionalAxiom dC)) (funPrem "N" gC) = true := by decide
/-- The written `[subsort]` one-value sentence of an injection (`KoreAML.subsortAx`). -/
example : (match KoreAML.subsortAx "A" "N" with
      | .axiom ax => Rename.renEqB (img ax) (funPrem "N" (.inj "A"))
      | _ => false) = true := by decide
example : Rename.renEqB (img (Spec.noConfusionSelf dC)) (injPrem "N" gC) = true := by decide
example : Rename.renEqB (img (Spec.noConfusionPair dC dD)) (distPrem "N" gC gD) = true := by decide
example : Rename.renEqB (img (Spec.injectiveAx "inj" (ks "A") (ks "N"))) (injPrem "N" (.inj "A")) = true := by
  decide
example : Rename.renEqB (img (Spec.injApartAx "inj" (ks "A") (ks "B") (ks "N")))
    (distPrem "N" (.inj "A") (.inj "B")) = true := by decide
example : Rename.renEqB (img (Spec.ctorApartAx "inj" dC (ks "B") (ks "N"))) (distPrem "N" gC (.inj "B")) = true := by
  decide
example : Rename.renEqB (img (Spec.triangleAx "inj" (ks "A") (ks "B") (ks "C"))) (cohPrem "A" "B" "C") = true := by
  decide
example : Rename.renEqB (KoreAML.arityItem ⟨"inj", [⟨⟨⟨"From"⟩⟩⟩, ⟨⟨⟨"To"⟩⟩⟩],
    [.var ⟨⟨⟨"From"⟩⟩⟩], .var ⟨⟨⟨"To"⟩⟩⟩, false, []⟩).pat injArityPat = true := by decide
example : Rename.renEqB (KoreAML.arityItem ⟨"c", [], [ks "A", ks "B"], ks "N", false, []⟩).pat (arityPat "N" gC) = true := by
  decide

end Tests

end ConsEntail
end KCore
