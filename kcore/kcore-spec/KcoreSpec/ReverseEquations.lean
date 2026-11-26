import KcoreSpec.ReverseIndex

set_option autoImplicit false

namespace KCore.Reverse

open ML Faithful TieCheck

/-- The kernel premises that give a single paired equation or rewrite its reverse direction. -/
def equationRuleItems (c : Semantics) : List KoreAML.Item := fnItems c ++ ruleItems c

theorem equationRuleItems_sound {c : Semantics} {it : KoreAML.Item}
    (h : it ∈ equationRuleItems c) : Γ c ⊧ it.pat := by
  intro M _ I hI
  rcases List.mem_append.mp h with h | h
  · exact hI _ (.inl (.inl (.inr (.inl ⟨it, h, rfl⟩))))
  · exact hI _ (.inl (.inr (.inl ⟨it, h, rfl⟩)))

/-- Pair an emitted image with a whole Γ item up to checked renaming and inclusion.
The inclusion check runs from the kernel sentence to the actual selected sentence. -/
def pairedImages (c : Semantics) (rows : List Occurrence) : List KoreAML.P :=
  let idx := index (kgroups [("equations and rules", equationRuleItems c)])
  (rows.filter fun x => (x.origin.family == "equation" || x.origin.family == "rewrite") &&
    certifyGIdx idx (kp x.item.pat)).map fun x => x.item.pat

theorem pairedImages_sound {c : Semantics} {rows : List Occurrence} {φ : KoreAML.P}
    (h : φ ∈ pairedImages c rows) : Γ c ⊧ φ := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have hc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
  simp only [certifyGIdx_eq, certifyG_kgroups, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hc
  intro M _ I hI
  exact certify1_sound hc fun _ hi => equationRuleItems_sound hi hI

end KCore.Reverse
