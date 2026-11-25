import KcoreSpec.Kore.KoreTerm
import KcoreSpec.FreeSequenceNoModel

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.NoModelTexts
open ML TieCheck

kore_term predicateSequence from "test/fixtures/kk-t344-pred-user-equation-false/definition.kore"

/-- The tracked predicate equations have no model under kk:t104-kseq-attributes#free-sequences. -/
theorem predicateSequence_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M)
    {Rs Cs Hs} (hC : Spec.ConvReading.kFreeSequences ∈ Cs) :
    ¬ (I ⊧ᴵP theory Rs Cs Hs predicateSequence) :=
  FreeSequenceConflict.check_noModel hC (by decide +kernel)

end KCore.NoModelTexts
