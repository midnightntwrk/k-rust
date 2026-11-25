import KcoreSpec.Kore.KoreTerm
import KcoreSpec.FreeSequenceNoModel

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.NoModelTexts
open ML TieCheck

kore_term predicateSequence from "test/fixtures/kk-t344-pred-user-equation-false/definition.kore"

/-- The tracked predicate equations have no model under kk:t397-functional-attribute-alone#functional-axiom. -/
theorem predicateSequence_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M)
    {Rs Cs Hs} (hR : Spec.ReadingId.functionalAttr ∈ Rs) :
    ¬ (I ⊧ᴵP theory Rs Cs Hs predicateSequence) :=
  FreeSequenceConflict.check_noModel hR (by decide +kernel)

/- The same text has a reading-specific refusal only when the functional attribute supplies the two witnesses. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "test/fixtures/kk-t344-pred-user-equation-false/definition.kore"))
  for Rs in ([[], [.functionalAttr]] : List (List Spec.ReadingId)) do
    for Cs in ([[], [.kFreeSequences]] : List (List Spec.ConvReading)) do
      let expected : Option NoModelCheck.ConflictScope :=
        if Rs.contains .functionalAttr then some (.specReading .functionalAttr) else none
      unless NoModelCheck.conflictScope? Rs Cs k == expected do
        throw (IO.userError "unexpected scope for the sequence predicate conflict")

end KCore.NoModelTexts
