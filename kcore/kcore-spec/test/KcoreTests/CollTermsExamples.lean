import KcoreSpec.CollTerms

set_option autoImplicit false

namespace KCore
namespace CollTerms

open ML Faithful CollDistinctSem
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC muPrem muStep)
open ConsEntail (sortConstPat arityPat funPrem)

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "List" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "Set" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "Map" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "List" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "Set" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "Map" "c") = true := by decide

end Tests

end CollTerms
end KCore
