import KcoreSpec.Kore.KoreTerm
import KcoreSpec.ParseCmd
import KcoreSpec.TieCheck

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.BottomRisk

open ML KoreAML TieCheck

kore_term fixture from "test/fixtures/kk-t105-concrete-rule/definition.kore"
definition_of original from "test/fixtures/kk-t105-concrete-rule/definition.kore"

/-- The closed bottom pattern at the fixture's top-cell sort. -/
def bottomAx : Kore.Axiom := ⟨[], .bottom (srt "GeneratedTopCell"), []⟩

/-- Append one sentence to the last (main) module of the parsed fixture. -/
noncomputable def modified : Kore.Definition :=
  { fixture with
    modules := fixture.modules.modify (fixture.modules.length - 1)
      (fun m => { m with sentences := m.sentences ++ [.axiom bottomAx] }) }

/-- The reader's classifier refuses the added sentence. -/
theorem bottom_shape_refused :
    Parse.classify (Parse.namesOf modified) (.axiom bottomAx) = .refused .axiomShape := by
  decide +kernel

end KCore.BottomRisk
