import KcoreSpec.Kore.SelectedScope

/-! Selected scopes and source positions in hand-built module graphs. -/

namespace SelectedScopeTest

open Kore

private def mod (name : String) (ss : List Sentence) : Module := ⟨⟨⟨name⟩⟩, ss, []⟩
private def uses (name : String) : Sentence := .import ⟨⟨⟨name⟩⟩, []⟩
private def sortDecl (name : String) : Sentence := .sort ⟨⟨⟨name⟩⟩, [], []⟩

private def diamond : Definition := ⟨[], [
  mod "Base" [sortDecl "S"],
  mod "Sibling" [sortDecl "U", sortDecl "V"],
  mod "Left" [uses "Base"],
  mod "Empty" [],
  mod "Right" [uses "Base", uses "Empty"],
  mod "Root" [uses "Right", uses "Left", uses "Right", sortDecl "R"],
  mod "After" [uses "Root"]]⟩

-- The selected module need not be last. Keep the empty module and the diamond join once.
example : ((diamond.selectedModules 5).map Prod.snd) = [0, 2, 3, 4, 5] := by decide +kernel

-- Keep both occurrences of a repeated import. The two unreachable sentences still take file
-- positions 1 and 2, and each reachable module starts its own sentence index at zero.
example : diamond.selectedSentences 5 = [
    ⟨0, 0, 0, sortDecl "S"⟩,
    ⟨2, 0, 3, uses "Base"⟩,
    ⟨4, 0, 4, uses "Base"⟩, ⟨4, 1, 5, uses "Empty"⟩,
    ⟨5, 0, 6, uses "Right"⟩, ⟨5, 1, 7, uses "Left"⟩,
    ⟨5, 2, 8, uses "Right"⟩, ⟨5, 3, 9, sortDecl "R"⟩] := by decide +kernel

example : diamond.selectedModules 1 = [(mod "Sibling" [sortDecl "U", sortDecl "V"], 1)] := by
  decide +kernel

-- Scope can also be computed before validity rejects a forward import or self-import.
private def cycle : Definition := ⟨[], [mod "A" [uses "B"], mod "B" [uses "A", uses "B"]]⟩

example : ((cycle.selectedModules 1).map Prod.snd) = [0, 1] := by decide +kernel

end SelectedScopeTest
