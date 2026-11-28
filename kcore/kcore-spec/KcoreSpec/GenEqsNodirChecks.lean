import KcoreSpec.GenEqsNodirLacked
import KcoreSpec.NameCodesReg

namespace KCore.GenEqs

open Parse Faithful

/-- Equations from the selected segments occur in the account's scan, in order.
Classification of every selected sentence uses the context of the whole module. -/
theorem selectedEqs_sublist (segs : List (List Kore.Sentence)) (keep : Nat → Bool) :
    (((segs.zipIdx.filter (fun p => keep p.2)).map Prod.fst).flatMap
      (fun ss => (scanWith (scanCtx segs.flatten) ss).eqs)).Sublist (scan segs.flatten).eqs := by
  have hs := (List.filter_sublist (l := segs.zipIdx) (p := fun p => keep p.2)).map Prod.fst
  rw [List.zipIdx_map_fst] at hs
  unfold scan
  generalize scanCtx segs.flatten = ctx
  suffices sub : ∀ {small large : List (List Kore.Sentence)}, small.Sublist large →
      (small.flatMap (fun ss => (scanWith ctx ss).eqs)).Sublist (scanWith ctx large.flatten).eqs from sub hs
  intro small large sub
  induction sub with
  | slnil => exact .slnil
  | cons a _ ih =>
    rw [List.flatten_cons, scanWith_append]
    exact List.sublist_append_of_sublist_right ih
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatten_cons, scanWith_append]
    exact (List.Sublist.refl _).append ih

/-- Raw names and decoded instance heads must both be absent for the model to assign a name. -/
theorem nodLackedB_codes (c : Semantics) (n : String) :
    nodLackedB c n = (n != "inj" && n != "Lblite" &&
      !((kernelSyms c).map fun k => (symCodesCD c).getD k.name 1).contains (KoreAML.Distinct.strCode n) &&
      !((kernelSyms c).filterMap fun k => (instDecode? (c.symName k.name)).map Prod.fst).contains n) := by
  rw [← anySymName_regCD]
  apply Bool.eq_iff_iff.mpr
  simp only [nodLackedB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_true,
    Bool.eq_false_iff, ne_eq, not_exists, not_and, List.contains_iff_mem, List.mem_filterMap, Option.map_eq_some_iff, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨h, ?_⟩
    intro k hk p hp he
    simpa [hp, he] using hd k hk
  · rintro ⟨h, hd⟩
    refine ⟨h, fun k hk => ?_⟩
    cases he : instDecode? (c.symName k.name) with
    | none => rfl
    | some p => exact bne_iff_ne.mpr fun h => hd k hk p he h

/-- A head whose name the model may assign cannot be a head of the theory, at any sorts. -/
theorem gammaHasHead_of_lacked {c : Semantics} {h : String × List Kore.KSort}
    (hl : nodLackedB c h.1 = true) : gammaHasHead c h = false := by
  simp only [nodLackedB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hl
  obtain ⟨⟨⟨hinj, _⟩, hn⟩, hd⟩ := hl
  apply List.any_eq_false.mpr
  intro g hg
  change ¬ decide (g = h) = true
  rw [decide_eq_true_eq]
  intro he
  subst g
  rcases List.mem_append.mp hg with hm | hm
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    specialize hd k hk
    unfold gammaHead at *
    cases he : instDecode? (c.symName k.name) with
    | none => exact hn k hk (by simp [he])
    | some p => simp [he] at hd
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact hinj rfl

/-- Each listed sentence has an absent head if it applies a name the model may assign. -/
theorem listed_absent_of_lacked {c : Semantics} {sents : List KoreAML.AxiomDecl}
    (hl : sents.all (fun ad => (appHeadsOf ad.ax.pattern).any (fun h => nodLackedB c h.1)) = true) :
    sents.all (fun ad => !(appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  apply List.all_eq_true.mpr
  intro ad ha
  obtain ⟨h, hh, hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp hl ad ha)
  simp only [Bool.not_eq_true', List.all_eq_false]
  exact ⟨h, hh, Bool.eq_false_iff.mp (gammaHasHead_of_lacked hl)⟩

end KCore.GenEqs
