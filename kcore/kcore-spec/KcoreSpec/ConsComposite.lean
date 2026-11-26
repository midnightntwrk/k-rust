import KcoreSpec.ConsEntail

set_option autoImplicit false

namespace KCore.ConsEntail

open ML Faithful

/-- The two written one-value sentences along a chain and the t399 triangle,
with the signature premises needed to interpret each at its declared sorts. -/
def composedFunPremises (A B C : String) : List KoreAML.P :=
  funPremises B (.inj A) ++ funPremises C (.inj B) ++ cohPremises A B C

end KCore.ConsEntail
