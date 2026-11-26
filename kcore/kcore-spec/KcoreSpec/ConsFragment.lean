import KcoreSpec.ModelSatOff
import KcoreSpec.Spec
import KcoreSpec.TieCons

set_option autoImplicit false

namespace KCore.Faithful

open ML

/-- A written constructor or subsort sentence has a constructor certificate, and its
translation with the text's declarations and aliases is the pattern that certificate proves. -/
def consImageB (c : Semantics) (k : Kore.Definition) (ad : KoreAML.AxiomDecl) : Bool :=
  tieConsB c ad.ax && decide ((Spec.axiomItem k ad).pat = (KoreAML.trAxiom [] [] ad).pat)

/-- The actual images of the kept sentences accepted by `consImageB`, together with
definedness at every variable and domain-value arity at every literal spelling. -/
def consFragment (c : Semantics) (k : Kore.Definition) : Premises KoreAML.Sym :=
  KoreAML.itemsPremises (((Spec.keptAxioms k).filter (consImageB c k)).map (Spec.axiomItem k)) ∪
    KoreAML.dvArityAll

end KCore.Faithful
