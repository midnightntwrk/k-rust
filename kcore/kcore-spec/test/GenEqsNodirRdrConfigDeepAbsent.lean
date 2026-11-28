import KcoreTests.GenEqsNodirRdrConfigDeepTree

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse KCore.GenEqs

namespace GenEqsNodirRdrConfigDeep

/-- A head among the model's assigned names is absent from the theory. -/
private theorem absent_of_assigned {c : Semantics} {sents : List KoreAML.AxiomDecl}
    {names : List String} {fs : List (String × Nat)} {fv : List (String × Nat × GroundTerm)}
    (hn : names.all (nodLackedB c) = true) (hf : nodFunsLackedB c names fs fv = true)
    (hits : sents.all (fun ad => (appHeadsOf ad.ax.pattern).any (fun h =>
      (names ++ (fs.map Prod.fst ++ fv.map Prod.fst)).contains h.1)) = true) :
    sents.all (fun ad => !(appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  simp only [nodFunsLackedB, Bool.and_eq_true, List.all_eq_true] at hf
  apply listed_absent_of_lacked
  apply List.all_eq_true.mpr
  intro ad ha
  obtain ⟨h, hh, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hits ad ha)
  refine List.any_eq_true.mpr ⟨h, hh, ?_⟩
  rcases List.mem_append.mp (List.contains_iff_mem.mp hm) with hname | hfun
  · exact List.all_eq_true.mp hn _ hname
  · rcases List.mem_append.mp hfun with hs | hv
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hs
      exact he ▸ (hf.1 p hp).2
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hv
      exact he ▸ (hf.2 p hp).2

set_option maxHeartbeats 4000000 in
/-- Every listed sentence applies a name the model may assign. -/
theorem listed_absent : sents.all (fun ad => !(appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  apply absent_of_assigned names_ok fs_ok
  decide_all_blocks 20 13

end GenEqsNodirRdrConfigDeep
