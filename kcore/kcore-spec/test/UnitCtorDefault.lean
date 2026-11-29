import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.Spec

/- The tracked kompile output of the construct fixture from which kk:t100-ctor-unit was taken.
Check what the default readings add independently of what kompile wrote in the fixture. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (← Kore.parseFile "f2-examples/c3-ctor-unit.kompile.kore")
  let decl := fun (n : String) => do
    let some d := (symDecls k).find? (·.name == n)
      | throw (IO.userError s!"missing declaration {n}")
    pure d
  let e ← decl "Lbl'Stop'E"
  let plus ← decl "Lblplus"
  let x ← decl "Lblx"
  -- The constructor, functional and injective readings selected by TieCount.defaultKeys.
  let rs := [ReadingId.ctorNoConfusion, .functionalAttr, .injectiveAttr, .ctorsForSort]
  let cs := [ConvReading.appliedRuleBlocks]
  let selected := rs.flatMap (readingAxioms k) ++
    cs.flatMap (fun c => (convReadingAxioms k c).map (·.2))
  for ax in [noConfusionSelf plus, noConfusionPair e plus, noConfusionPair plus e,
      noConfusionPair plus x, noConfusionPair x plus] do
    if selected.contains ax then throw (IO.userError "default readings add no-confusion at plus")
  for ax in [noConfusionSelf e, noConfusionSelf x, noConfusionPair e x, functionalAxiom plus] do
    unless selected.contains ax do throw (IO.userError "missing a retained default sentence")
  -- tieCheck also has non-model-related rejection paths. This is its no-model gate.
  let .ok _ := Parse.parse k | throw (IO.userError "unexpected reader refusal")
  unless (NoModelCheck.conflictScope? rs cs k).isNone do
    throw (IO.userError "tieCheck reports a model conflict under the default readings")
