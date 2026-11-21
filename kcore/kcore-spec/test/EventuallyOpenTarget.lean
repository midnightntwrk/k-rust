/-
  `eventually φ` (KcoreSpec/RunsSound.lean) binds `evVar φ`, a set variable not free in φ, so φ lies
  in `eventually φ` for every φ, open or closed (`eventually_base`, no hypothesis on φ).
  - An open target: `.svar ⟨0⟩` (set variable zero free) lies in its own `eventually`, in every
    interpretation, at every element the valuation puts in the variable; at one state with no
    transitions, where the variable holds that state, target and `eventually` both hold.
  - The binder: `evVar` is above every set variable of φ, and for `.svar ⟨0⟩` it is `⟨1⟩`.
  - A closed target: `eventually φ` is the least fixpoint with binder zero, `μX₀. φ ∨ •X₀`, for a
    closed φ, and the corollary `star_entails` has its statement as before.
-/
import KcoreSpec.RunsSound

set_option autoImplicit false

namespace EventuallyOpenTargetTest

open ML KCore Faithful

/-- The binder for the open target `X₀` is `X₁`. -/
example : evVar (.svar ⟨0⟩) = ⟨1⟩ := rfl

example : eventually (.svar ⟨0⟩) =
    .mu ⟨1⟩ ((.svar ⟨0⟩ : KoreAML.P) ⋁ KoreAML.sNext (.svar ⟨1⟩)) := rfl

/-- The binder is above every set variable of the pattern, bound ones included. -/
example : evVar (.mu ⟨4⟩ (.svar ⟨2⟩ ⬝ .svar ⟨7⟩) : KoreAML.P) = ⟨8⟩ := rfl

example : (Pattern.svar ⟨3⟩ : KoreAML.P).isFreeSvar (evVar (.svar ⟨3⟩)) = false := rfl

section
variable {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M) (m : M)

/-- **The open target lies in its own `eventually`**: in every interpretation, at every element the
valuation puts in `X₀`. -/
example (h : e.evalSvar ⟨0⟩ m) : (eventually (.svar ⟨0⟩)).interpret I e m :=
  eventually_base e m h

/-- The same for any set variable. -/
example (X : SVar) (h : e.evalSvar X m) : (eventually (.svar X)).interpret I e m :=
  eventually_base e m h

/-- **The closed-target form**, as `star_entails` uses it. -/
example (φ : KoreAML.P) (_ : KoreAML.Closed φ) (h : φ.interpret I e m) :
    (eventually φ).interpret I e m :=
  eventually_base e m h

/-- The body of a reachability fixpoint at binder X read with X as B: φ, or a `•`-predecessor of
an element of B (φ closed). -/
private theorem body_iff {φ : KoreAML.P} (hφ : KoreAML.Closed φ) (X : SVar) (B : Set M) (a : M) :
    (φ ⋁ KoreAML.sNext (.svar X)).interpret I ⟨e.evalEvar, Function.update e.evalSvar X B⟩ a ↔
      (φ.interpret I e a ∨ ∃ p q, I.evalSymb .next p ∧ B q ∧ I.evalApp p q a) := by
  rw [interpret_disj, hφ.interp _ e a]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨p, q, hp, hq, hpq⟩ => ?_⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := KoreAML.interp_app.mp h
    refine ⟨p, q, hp, ?_, hpq⟩
    simpa [Pattern.interpret, Function.update_same] using hq
  · refine KoreAML.interp_app.mpr ⟨p, q, hp, ?_, hpq⟩
    simpa [Pattern.interpret, Function.update_same] using hq

/-- **A closed target's `eventually` is `μX₀. φ ∨ •X₀`**: for a closed φ the binder `evVar φ` and
set variable zero give the same set. -/
theorem eventually_closed_iff_zero {φ : KoreAML.P} (hφ : KoreAML.Closed φ) :
    (eventually φ).interpret I e m ↔
      (Pattern.mu ⟨0⟩ (φ ⋁ KoreAML.sNext (.svar ⟨0⟩)) : KoreAML.P).interpret I e m :=
  ⟨fun h B hB => h B fun a ha =>
      hB a ((body_iff I e hφ _ B a).mpr ((body_iff I e hφ (evVar φ) B a).mp ha)),
   fun h B hB => h B fun a ha =>
      hB a ((body_iff I e hφ (evVar φ) B a).mpr ((body_iff I e hφ _ B a).mp ha))⟩

end

/-- The review's one-state world: no transitions, `X₀` holds the state. -/
private def world : Interpretation KoreAML.Sym Unit := ⟨fun _ _ => False, fun _ _ _ => False⟩
private def env : Valuation Unit := ⟨fun _ => (), fun _ _ => True⟩

/-- **There, the target holds and so does its `eventually`** (zero steps). -/
example : (Pattern.svar ⟨0⟩ : KoreAML.P).interpret world env () ∧
    (eventually (.svar ⟨0⟩)).interpret world env () :=
  ⟨True.intro, eventually_base env () True.intro⟩

/-- **The closed-target corollary, unchanged**: a run is entailed, `⟦x⟧ → eventually ⟦z⟧`. -/
example : ∀ {c : Semantics}, c.coreOK = true → c.readsConfined = false →
    ∀ {x z : Config c}, Star (Step c) x z → Γ c ⊧ (den c x.val ⇒ eventually (den c z.val)) :=
  @star_entails

#check @eventually_base
#check @eventually_step
#check @eventually_closed_iff_zero

end EventuallyOpenTargetTest
