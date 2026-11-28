import KcoreTests.GenEqsNodirRdrConfigDeepData
import KcoreSpec.GenEqsNodirChecks
import KcoreSpec.GenEqsNodirFunLacked

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Faithful KoreAML.Distinct

namespace GenEqsNodirRdrConfigDeep

/-- Disjoint name codes suffice to use the cached registry spellings. -/
private theorem numberedCodes_of_disjoint {own canonical : List String} {cached : List Nat}
    (hc : canonical.map strCode = cached)
    (hd : (own.map strCode).all (fun x => !cached.contains x) = true) :
    numberedCodes own canonical cached = cached ++ own.map strCode := by
  have unshadowed : own.any canonical.contains = false := by
    apply List.any_eq_false.mpr
    intro n hn
    intro hr
    have absent := List.all_eq_true.mp hd _ (List.mem_map_of_mem (f := strCode) hn)
    have present : strCode n ∈ cached := hc ▸ List.mem_map_of_mem (List.contains_iff_mem.mp hr)
    exact (by simpa using absent : strCode n ∉ cached) present
  simp [numberedCodes, unshadowed]

theorem symCodes_eq : symCodesCD c = regSymCodesCD ++ c.symNames.map strCode :=
  numberedCodes_of_disjoint regSymCodesCD_eq (by decide +kernel)

theorem sortCodes_eq : sortCodesCD c = regSortCodesCD ++ c.sortNames.map strCode :=
  numberedCodes_of_disjoint regSortCodesCD_eq (by decide +kernel)

/-- Neither the registry nor the fixture declares a sorted-instance spelling. -/
theorem noInstanceCandidates : instIdxCD c = [] := by
  rw [instIdxCD, symCodes_eq, instIdx, idxWhere_append, regInstIdxCD, List.nil_append]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by
  apply Semantics.coreOK_of_partsCD
  case h1 => apply namesNumbered_of_codesCD; rw [noInstanceCandidates]; decide +kernel
  case h6 => apply namesApartK_of_codesCD; rw [symCodes_eq, sortCodes_eq]; decide +kernel
  case h10 =>
    apply itesApart_of_codesCD
    rw [noInstanceCandidates, symCodes_eq, sortCodes_eq]
    decide +kernel
  all_goals decide_leafCD

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

/-! ## `FnHyp` under every H, as the tie has it -/

def callOrder : List Nat := []

theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel
theorem total_named : c.totalObligationsRP callOrder [] = [] := by decide +kernel
theorem agree_named : c.agreeObligationsI = [] := by decide +kernel
theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel

theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder [] :=
  FnObligations.of_nil
    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)
    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)
    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)
    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)

theorem fnHypH (H : HookParams) : FnHyp (cH H) := fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H
  ParamsTotal.nil (obl_nil H)

end GenEqsNodirRdrConfigDeep
