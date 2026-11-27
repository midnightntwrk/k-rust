import KcoreSpec.CollAxEntail

set_option autoImplicit false

namespace KCore
namespace CollAxEntail

open ML Faithful CollDistinctSem
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC)
open ConsEntail (sortConstPat arityPat)

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "List" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "Set" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "Map" "u" "c") = true := by decide

end Tests

end CollAxEntail
end KCore
