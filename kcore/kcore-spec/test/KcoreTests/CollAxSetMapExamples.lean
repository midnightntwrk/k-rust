import KcoreSpec.CollAxSetMap

set_option autoImplicit false

namespace KCore
namespace CollAxSetMap

open ML Faithful CollDistinctSem CollTerms
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC)
open ConsEntail (sortConstPat arityPat funPrem)

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 3 default))
    (commPrem "Set" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 3 default))
    (commPrem "Map" "c") = true := by decide
example : Rename.renEqB (img (Spec.setDisjointAx ⟨"SET.Set", ks "Set", "u", "e", "c"⟩))
    (setDisjointPrem "Set" "KItem" "e" "c") = true := by decide
example : Rename.renEqB (img (Spec.mapSharedKeyAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩))
    (mapSharedKeyPrem "Map" "KItem" "KItem" "e" "c") = true := by decide
example : Rename.renEqB (img (Spec.mapDisjointAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩))
    (mapDisjointPrem "Map" "KItem" "KItem" "e" "c") = true := by decide

end Tests

end CollAxSetMap
end KCore
