import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck

#check key_eq_of_eqK
#check certifyGIdx_eq
#check witnessIdx_eq
#check premiseSourcesIdx_eq
#check witnessItemIdx_eq
#check itemOK_eq_scan

#print axioms key_eq_of_eqK
#print axioms certifyGIdx_eq
#print axioms witnessIdx_eq
#print axioms premiseSourcesIdx_eq
#print axioms witnessItemIdx_eq
#print axioms itemOK_eq_scan
#print axioms index_groupAt
#print axioms detSyms_eq_byName

/-- Compare every item under the census readings, including detached and closure items. -/
private def compareItems (path : String) : IO Unit := do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .ok d := Parse.parse k | throw (IO.userError s!"reader refused {path}")
  let c := d.sem
  let Cs := [Spec.ConvReading.appliedRuleBlocks]
  let G := kgroups (groups [.ctorNoConfusion, .functionalAttr, .ctorsForSort] Cs k)
  let I := index G
  let X := consIndex c
  let isOwn := DetachedB.clean c (detSorts k) (detSyms k)
  for (part, its) in parts c do
    for it in its do
      let q := kp it.pat
      unless certifyGIdx I q == certifyG G q && witnessIdx I q == witness G q do
        throw (IO.userError s!"{path} {part} {it.label}: family-1 result differs")
      let scanned := witnessItemScan G X k c it
      let indexed := witnessItemIdx I X k c it
      unless indexed == scanned && itemOKIdx I X k c isOwn it == (!isOwn it.pat || scanned.isSome) do
        throw (IO.userError s!"{path} {part} {it.label}: item verdict or witness differs")
      if part == "closure" then
        let expected := scanned.orElse fun _ =>
          if closureEntailed k then some ("spec", Checker.closureEntailed)
          else if closureMatched Cs k c then some (closureSource k c, Checker.closureMatched)
          else none
        unless closureWitnessIdx I X Cs k c == expected do
          throw (IO.userError s!"{path} {part} {it.label}: closure witness differs")

#eval compareItems "test/fixtures/kk-empty-module/definition.kore"
#eval compareItems "test/fixtures/kk-t190-eq-ens-total/definition.kore"
