import KcoreSpec.Parse
import KcoreSpec.EquationGuard

namespace KCore.EquationGuard

open Parse KoreAML

private def names := { Names.empty with eqUnstated := [(kEq, "missing equality law")] }
private def B := srt "Bool"
private def varB (s : String) := ev ("Var" ++ s) B

-- Reflexive literal tests disappear. The surviving variables retain their order across nested conjunctions.
example : eqnReqCut names [] (.and B [dv "Bool" "true", .and B [varB "X", varB "Y"]]) =
    .ok (some (.var 0), [isTrueC (.var 1)], [⟨"X", "Bool"⟩, ⟨"Y", "Bool"⟩]) := by rfl

example : eqnReqCut names [] (.and B [varB "X", dv "Bool" "true"]) =
    .ok (some (.var 0), [], [⟨"X", "Bool"⟩]) := by rfl

-- An application without a functional sentence may contain both true and another element.
-- Intersecting it with true cannot be replaced by demanding it equal true.
private def unbounded := { names with syms := ["Lblp"] }
example : (eqnReqCut unbounded [] (.and B [ap "Lblp" [], dv "Bool" "true"])) =
    fail .patternConnective "\\and" := by rfl

end KCore.EquationGuard
