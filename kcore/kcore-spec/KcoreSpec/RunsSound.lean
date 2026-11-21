/-
  A run of the step relation read in matching logic: soundness (`SoundC`) entails each step,
  `⟦x⟧ → •⟦y⟧`; this lifts it to a run. `eventually φ` is the least fixpoint `μX. φ ∨ •X`, X a set
  variable not free in φ, the states with a finite path of `•` to φ (one-path reachability); a run
  from x to z gives `Γ c ⊧ ⟦x⟧ → eventually ⟦z⟧`, and a run of n steps gives `Γ c ⊧ ⟦x⟧ → •ⁿ⟦z⟧`.
-/
import KcoreSpec.Sound
import KcoreSpec.Runs

set_option autoImplicit false

namespace KCore

open ML Faithful

/-- The set variable `eventually φ` binds: one above the index of every set variable occurring in
φ (free, bound or binding), so not free in φ (`evVar_not_free`). -/
def evVar : KoreAML.P → SVar
  | .svar X => ⟨X.val + 1⟩
  | .mu X p => ⟨max (X.val + 1) (evVar p).val⟩
  | .existential _ p => evVar p
  | .application p q => ⟨max (evVar p).val (evVar q).val⟩
  | .implication p q => ⟨max (evVar p).val (evVar q).val⟩
  | _ => ⟨0⟩

/-- `eventually φ := μX. φ ∨ •X`, X = `evVar φ`: φ, or a successor in `eventually φ`. -/
def eventually (φ : KoreAML.P) : KoreAML.P := .mu (evVar φ) (φ ⋁ KoreAML.sNext (.svar (evVar φ)))

/-- n applications of `•`. -/
def nextN : Nat → KoreAML.P → KoreAML.P
  | 0, φ => φ
  | n + 1, φ => KoreAML.sNext (nextN n φ)

/-- A set variable free in φ has an index below `evVar φ`'s. -/
theorem lt_evVar_of_free : ∀ {φ : KoreAML.P} {X : SVar}, φ.isFreeSvar X = true → X.val < (evVar φ).val
  | .svar Y, X, h => by
    simp only [Pattern.isFreeSvar] at h
    split at h
    · subst X; simp [evVar]
    · cases h
  | .mu Y p, X, h => by
    simp only [Pattern.isFreeSvar] at h
    split at h
    · cases h
    · have := lt_evVar_of_free (φ := p) h; simp only [evVar]; omega
  | .existential _ p, X, h => by
    simp only [Pattern.isFreeSvar] at h
    exact lt_evVar_of_free (φ := p) h
  | .application p q, X, h => by
    simp only [Pattern.isFreeSvar, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true] at h
    simp only [evVar]
    rcases h with h | h
    · have := lt_evVar_of_free (φ := p) h; omega
    · have := lt_evVar_of_free (φ := q) h; omega
  | .implication p q, X, h => by
    simp only [Pattern.isFreeSvar, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true] at h
    simp only [evVar]
    rcases h with h | h
    · have := lt_evVar_of_free (φ := p) h; omega
    · have := lt_evVar_of_free (φ := q) h; omega
  | .evar _, _, h | .bottom, _, h | .symbol _, _, h => by simp at h

/-- The set variable `eventually φ` binds is not free in φ. -/
theorem evVar_not_free (φ : KoreAML.P) : φ.isFreeSvar (evVar φ) = false := by
  cases h : φ.isFreeSvar (evVar φ)
  · rfl
  · exact absurd (lt_evVar_of_free h) (Nat.lt_irrefl _)

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- φ lies in `eventually φ`. -/
theorem eventually_base {φ : KoreAML.P} (e : Valuation M) (m : M)
    (h : φ.interpret I e m) : (eventually φ).interpret I e m := by
  intro B hB
  refine hB m ?_
  simp only [Pattern.interpret]
  intro hn
  refine absurd ((@only_free_var_relevant KoreAML.Sym M I φ e.evalEvar e.evalEvar e.evalSvar
    (Function.update e.evalSvar (evVar φ) B) (fun _ _ => rfl) (fun X hX => ?_) m).mp h) hn
  have hne : X ≠ evVar φ := fun hX' => by rw [hX', evVar_not_free] at hX; cases hX
  rw [Function.update_noteq hne]

/-- A successor of an element of `eventually φ` lies in it. -/
theorem eventually_step {φ : KoreAML.P} (e : Valuation M) (m a b : M)
    (ha : I.evalSymb .next a) (hb : (eventually φ).interpret I e b) (hab : I.evalApp a b m) :
    (eventually φ).interpret I e m := by
  intro B hB
  refine hB m ?_
  simp only [Pattern.interpret]
  intro _
  refine ⟨a, b, ha, ?_, hab⟩
  show Function.update e.evalSvar (evVar φ) B (evVar φ) b
  rw [Function.update_same]
  exact hb B hB

end

/-- **A run is entailed, one-path**: for a semantics `coreOK` accepts that reads no confined sort,
a run from x to z makes `Γ c` entail that x reaches z, `⟦x⟧ → eventually ⟦z⟧` (each step by
`sound_at_step`). -/
theorem star_entails {c : Semantics} (hs : c.coreOK = true) (hrc : c.readsConfined = false)
    {x z : Config c} (h : Star (Step c) x z) :
    Γ c ⊧ (den c x.val ⇒ eventually (den c z.val)) := by
  induction h with
  | refl =>
    intro M _ I _ e m hm
    exact eventually_base e m hm
  | @cons x y z hxy _ ih =>
    intro M _ I hI e m hm
    obtain ⟨a, b, ha, hb, hab⟩ := KoreAML.interp_app.mp (sound_at_step c hs hrc x y hxy hI e m hm)
    exact eventually_step e m a b ha (ih hI e b hb) hab

/-- **A run of n steps is entailed**: `⟦x⟧ → •ⁿ⟦z⟧`. -/
theorem star_entails_nextN {c : Semantics} (hs : c.coreOK = true) (hrc : c.readsConfined = false)
    {x z : Config c} (h : Star (Step c) x z) :
    ∃ n, Γ c ⊧ (den c x.val ⇒ nextN n (den c z.val)) := by
  induction h with
  | refl => exact ⟨0, by intro M _ I _ e m hm; exact hm⟩
  | @cons x y z hxy _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    intro M _ I hI e m hm
    obtain ⟨a, b, ha, hb, hab⟩ := KoreAML.interp_app.mp (sound_at_step c hs hrc x y hxy hI e m hm)
    exact KoreAML.interp_app.mpr ⟨a, b, ha, hn hI e b hb, hab⟩

end KCore
