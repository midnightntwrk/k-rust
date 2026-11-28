import KcoreTests.GenEqsNodirRdrConfigDeepCore
import KcoreSpec.GenEqsNodirTbl

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse KCore.GenEqs

namespace GenEqsNodirRdrConfigDeep

/-! ## Names by their codes -/

/-- The registry and definition supply the code at each symbol number. -/
noncomputable def gSymCodes : List Nat :=
  (Faithful.kernelSyms c).map fun k => (Faithful.symCodesCD c).getD k.name 1

theorem gSymCodes_eq : (Faithful.kernelSyms c).map
    (fun k => KoreAML.Distinct.strCode (c.symName k.name)) = gSymCodes :=
  Faithful.symCodesOf_regCD c

private theorem gSymCodes_cached : gSymCodes = (Faithful.kernelSyms c).map (fun k =>
    (Faithful.regSymCodesCD ++ c.symNames.map KoreAML.Distinct.strCode).getD k.name 1) := by
  rw [gSymCodes, symCodes_eq]

private theorem decodedHeads :
    ((Faithful.kernelSyms c).filterMap fun k => (instDecode? (c.symName k.name)).map Prod.fst) =
      ([] : List String) := by
  apply List.filterMap_eq_nil_iff.mpr
  intro k _
  cases hd : instDecode? (c.symName k.name) with
  | none => rfl
  | some p =>
    have hm : k.name ∈ Faithful.instIdx (Faithful.symCodesCD c) :=
      Faithful.mem_instIdx (Faithful.symCodesCD_eq c) (by rw [hd]; exact Option.some_ne_none p)
    rw [Faithful.instIdx_symCodesCD, noInstanceCandidates] at hm
    exact (List.not_mem_nil hm).elim

/-- Membership counts both numbered names and decoded heads of sorted instances. -/
theorem lacked_codes (n : String) :
    nodLackedB c n = (n != "inj" && n != "Lblite" && !gSymCodes.contains (KoreAML.Distinct.strCode n)) := by
  rw [nodLackedB_codes, decodedHeads]
  simp [gSymCodes]

/-- **Each name is borne by no symbol of the semantics**, so no premise of the theory names it. -/
theorem names_ok : names.all (nodLackedB c) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes, gSymCodes_cached]
  decide +kernel

/-- **The hooked map functions are none of the names, and each is borne by no symbol of the
semantics.** -/
theorem fs_ok : nodFunsLackedB c names fs fv = true := by
  unfold nodFunsLackedB
  rw [show nodLackedB c = _ from funext lacked_codes, gSymCodes_cached]
  decide +kernel

theorem rank : armRankB order eqsN = true := by decide +kernel
theorem hord : order.all names.contains = true := by decide +kernel
theorem fixed_ok : nodFixedB c = true := by decide +kernel

/-- **The table gives each initializer its right side's sort read through the table.** -/
theorem tbl_ok : nodTblB c names eqsN order tf = true := by
  unfold nodTblB; decide_all_blocks 22 2
/-- **The names' sorts are the table's.** -/
theorem nodR_eq : nodR c names eqsN order = nodRTbl c eqsN order tf := nodR_eq_tbl rank tbl_ok

/-- **The right sides are of the names' sorts** (`nodR`, read from the text). -/
theorem sorts_ok : nodOrderB c names eqsN order = true := by
  unfold nodOrderB; rw [nodR_eq]; decide_all_blocks 22 2

set_option maxHeartbeats 4000000 in
/-- The 67 initializer and getter equations use the checked table of initializer sorts. -/
theorem initEqs_ok : eqIdxInit.all (nodSentEqB E.N E.src eqsN c cells names order sents) = true := by
  unfold nodSentEqB nodEqB
  rw [nodR_eq]
  decide_all_blocks 10 6

end GenEqsNodirRdrConfigDeep
