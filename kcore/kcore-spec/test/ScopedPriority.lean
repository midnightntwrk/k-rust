import KcoreSpec.ReadSingleton

/-! The competing rewrite priorities in the tracked native text, through the public reader. -/

open KCore

#eval show IO Unit from do
  let path := "../../krs/semantics/kore/texts/t410-two-priority-attributes/t410-two-priority-attributes.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .error r := Parse.readDefinition k | throw (IO.userError "expected a priority conflict")
  let .error configured := Parse.parse k | throw (IO.userError "unexpected configured semantics")
  unless r.reason == configured.reason && r.index == configured.index && r.detail == configured.detail do
    throw (IO.userError "the two readers disagree on priority")
  let some i := r.index | throw (IO.userError "missing priority sentence index")
  let some (.axiom ax) := k.sentencesFlat[i]? | throw (IO.userError "priority index is not an axiom")
  unless r.reason == .priorityConflict && r.detail.contains "kk:t410-two-priority-attributes" &&
      Spec.numOf ax.attributes == .clash [40, 60] false && r.detail.contains "50" do
    throw (IO.userError s!"unexpected priority classification: {repr r}")
