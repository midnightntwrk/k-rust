/-
  Every catalogue id KCore emits or stores as data, for test/kk-ids.sh, which checks each `kk:` id
  against the catalogue's entry directories and their `[[reading]]` names (test/kkids.py):
  - the refusal tickets and the entries the open and invalid kinds name (`RefusalReason.all`,
    complete by `RefusalReason.mem_all`);
  - the reading keys of `ReadingId`, `HookReadingId`, `ConvReading` and `DomainCondition`, each
    listed whole (`*_complete` below);
  - the held-open forms' entries and the readings that hold them (`heldOpen`), the errata's rulings
    (`errata`);
  - `clashKeys` and `eqClashKeys` over the clashes of SpecConv's examples (owise beside one number,
    and two numbers with and without owise), `unreadKeys`,
    `nonExecKeys` and `setVarKeys`.
  The ids a definition's items carry (`dropOf?`, `domainAxioms`, `paramOpen`, `convSentences`'
  labels) are literals in the sources, which test/kkids.py reads too.
  `--run` prints one line per id: the place it comes from, a tab, the id.
  Run from kcore/kcore-spec: `lake env lean -j1 --run test/KkIds.lean`, or test/kk-ids.sh.
-/
import KcoreSpec.RefusalKind
import KcoreSpec.SpecConv

open KCore.Parse KCore.Spec

/-- Every finite reading of `Spec.lean`. -/
def readingIds : List ReadingId :=
  [.ctorNoConfusion, .ctorsForSort, .functionalAttr, .totalAttr, .injectiveAttr, .freeSequences, .cellSetDedup, .tokenDistinctElements]

theorem readingIds_complete (r : ReadingId) : r ∈ readingIds := by cases r <;> decide

/-- Every hook reading. -/
def hookReadingIds : List HookReadingId := [.cellCollHookCarries]

theorem hookReadingIds_complete (r : HookReadingId) : r ∈ hookReadingIds := by cases r <;> decide

/-- Every conventions' reading. -/
def convReadings : List ConvReading :=
  [.appliedRuleBlocks, .undefinedRhsDoesNotBlock, .ctorOneValue, .ctorDefined, .prioritySmaller,
   .rulePriorityAttribute, .rulePriorityOwise, .unstatedPriority, .predicateRequires,
   .overloadEqual, .overloadEqualCoveredOnly, .overloadDistinct, .overloadAsWritten,
   .eqNonExecInOrder, .eqNonExecOutsideOrder, .oneCellCollection, .cellCollectionApart]

theorem convReadings_complete (r : ConvReading) : r ∈ convReadings := by cases r <;> decide

/-- Every domain condition of t405 D. -/
def domainConditions : List DomainCondition :=
  [.intNoOther, .floatNoOther, .stringCodePoints, .stringNoOther, .bytesDomain]

theorem domainConditions_complete (r : DomainCondition) : r ∈ domainConditions := by
  cases r <;> decide

/-- The clashes SpecConv's examples state: owise with `priority{}("40")`, and two priorities. -/
def clashExamples : List (List Nat × Bool) := [([40], true), ([10, 20], false), ([10, 20], true)]

/-- Every id, with the place it comes from. -/
def emitted : List (String × String) :=
  (RefusalReason.all.filterMap fun r =>
      if r.ticket.startsWith "kk:" then some ("RefusalReason.ticket", r.ticket) else none) ++
  (RefusalReason.all.filterMap fun r => match r.kind with
    | .openPoint e => some ("RefusalKind.openPoint", "kk:" ++ e)
    | .invalid e => some ("RefusalKind.invalid", "kk:" ++ e)
    | _ => none) ++
  readingIds.map (("ReadingId.key", ·.key)) ++
  hookReadingIds.map (("HookReadingId.key", ·.key)) ++
  convReadings.map (("ConvReading.key", ·.key)) ++
  domainConditions.map (("DomainCondition.key", ·.key)) ++
  heldOpen.map (("heldOpen.entry", ·.entry)) ++
  heldOpen.flatMap (fun h => h.heldBy.map ("heldOpen.heldBy", ·)) ++
  errata.map (("errata.ruling", ·.ruling)) ++
  clashExamples.flatMap (fun (ns, ow) => (clashKeys ns ow).map ("clashKeys", ·)) ++
  clashExamples.flatMap (fun (ns, ow) => (eqClashKeys ns ow).map ("eqClashKeys", ·)) ++
  nonExecKeys.map ("nonExecKeys", ·) ++
  unreadKeys.map ("unreadKeys", ·) ++
  setVarKeys.map ("setVarKeys", ·)

#guard emitted.all fun (_, i) => i.startsWith "kk:"

def main : IO UInt32 := do
  for (w, i) in emitted.eraseDups do IO.println s!"{w}\t{i}"
  return 0
