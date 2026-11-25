import KcoreSpec.Kore.KoreTerm
import KcoreSpec.NoModel

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.NoModelTexts
open ML

kore_term totalEnsures from "test/fixtures/kk-t190-eq-ens-total/definition.kore"

theorem totalEnsures_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP Spec.specFull totalEnsures) :=
  TotalEnsuresConflict.check_noModel (by decide +kernel)

kore_term unboundInt from "test/fixtures/kk-t191-eq-rhs-unbound-var/definition.kore"

theorem unboundInt_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP Spec.specFull unboundInt) :=
  ConstructorEquationConflict.check_noModel (by decide +kernel)

kore_term hookEquation from "test/fixtures/kk-t340-hook-eq-values/definition.kore"

theorem hookEquation_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP Spec.specFull hookEquation) :=
  HookEquationConflict.check_noModel (by decide +kernel)

kore_term distinctConstructors from "test/fixtures/kk-t351-unbound-empty-sort/definition.kore"

theorem distinctConstructors_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP Spec.specFull distinctConstructors) :=
  ConstructorEquationConflict.check_noModel (by decide +kernel)

end KCore.NoModelTexts
