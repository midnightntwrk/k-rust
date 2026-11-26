import KcoreSpec.ReverseIndex
import KcoreSpec.ReverseGuarded
import KcoreSpec.ReverseRuleGuard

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

private def ruleSources (c : Semantics) : List KoreAML.Item :=
  equationRuleItems c ++ (if overloadsChecked c then builtRuleItems c else [])

private theorem ruleSources_sound {c : Semantics} {it : KoreAML.Item} (h : it ∈ ruleSources c) : Γ c ⊧ it.pat := by
  intro M _ I hI
  rcases List.mem_append.mp h with h | h
  · exact equationRuleItems_sound h hI
  · split at h
    next hov =>
      haveI := overloadsChecked_sound hov
      exact builtRuleItems_sound h hI
    next => contradiction

/-- A candidate is indexed by the symbols in its conclusion. Only the subsequent
comparison can discharge a guard or transport a conclusion. -/
private def candidates (items : List KoreAML.Item) : List (Nat × GuardedImage) :=
  items.filterMap fun it => (guardedImage? it.pat).map fun q => (symMask q.conclusion, q)

private def pairB (gs : List (Nat × GuardedImage)) (p : KoreAML.P) : Bool :=
  (guardedImage? p).any fun t =>
    let mask := symMask t.conclusion
    gs.any fun (key, g) => key == mask &&
      (Rename.renEqB g.pat p || g.covers t || excludedByText g.pat p || Rename.renLeB g.pat p)

/-- Pair each emitted equation or rewrite in the selected theory with a full kernel consequence. -/
def pairedImages (c : Semantics) (rows : List Occurrence) : List KoreAML.P :=
  let gs := candidates (ruleSources c)
  (rows.filter fun x => (x.origin.family == "equation" || x.origin.family == "rewrite") &&
    pairB gs x.item.pat).map fun x => x.item.pat

theorem pairedImages_sound {c : Semantics} {rows : List Occurrence} {φ : KoreAML.P}
    (h : φ ∈ pairedImages c rows) : Γ c ⊧ φ := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have hc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
  simp only [pairB, Option.any_eq_true, List.any_eq_true, Prod.exists, Bool.and_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨t, ht, mask, g, hgs, _, hmatch⟩ := hc
  obtain ⟨it, hi, hq⟩ := List.mem_filterMap.mp hgs
  obtain ⟨q, hread, he⟩ := Option.map_eq_some_iff.mp hq
  have heq := congrArg Prod.snd he
  change q = g at heq
  subst q
  intro M _ I hI
  have hg : I ⊧ᴵ g.pat := by rw [guardedImage?_pat hread]; exact ruleSources_sound hi hI
  rcases hmatch with ((h | h) | h) | h
  · exact (Rename.renEqB_sat h).mp hg
  · rw [← guardedImage?_pat ht]
    exact GuardedImage.covers_sound h (defOK hI) hg
  · exact excludedByText_sound h (defOK hI) hg
  · exact Rename.renLeB_sat h hg

end KCore.Reverse
