import KcoreSpec.CollEntail

set_option autoImplicit false

namespace KCore
namespace CollEntail

open ML Faithful
open KoreAML (DefOK)
open KoreAML.Cons (sortP)

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : img (Spec.collMuAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩) = muPrem true "Map" "KItem" "KItem" "u" "e" "c" := by
  decide
example : img (Spec.collMuAx ⟨"SET.Set", ks "Set", "u", "e", "c"⟩) = muPrem false "Set" "KItem" "" "u" "e" "c" := by
  decide
example : img (Spec.collMuAx ⟨"LIST.List", ks "List", "u", "e", "c"⟩) = muPrem false "List" "KItem" "" "u" "e" "c" := by
  decide

end Tests

end CollEntail
end KCore
