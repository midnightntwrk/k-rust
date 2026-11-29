import KcoreSpec.ReadSingleton

/-! The two rules in the catalogue text have ranks 40 and 50 under priority-smaller. -/

open KCore

#eval show IO Unit from do
  let path := "../../krs/semantics/kore/texts/t410-two-priority-attributes/t410-two-priority-attributes.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let [r, c] := Spec.rules k | throw (IO.userError "expected two rewrite axioms")
  let rs := [r, c]
  let competitors := fun a => ((Spec.ruleState rs a Spec.Num.prioritySmaller).toOption.map (·.map (·.ad.index)))
  unless competitors r == some [] && competitors c == some [r.ad.index] &&
      (Spec.closureAxiom? rs .appliedBlocks r.sort Spec.Num.prioritySmaller).isSome do
    throw (IO.userError "unexpected competitors or missing step closure")
  let [m] := k.modules | throw (IO.userError "expected a singleton module")
  unless (Parse.priorityGuard m).isOk do throw (IO.userError "reader refused a decided rank")
  if let .error problem := Parse.readDefinition k then
    if problem.reason == .priorityConflict then throw (IO.userError problem.detail)
