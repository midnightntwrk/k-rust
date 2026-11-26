import KcoreSpec.ConsEntail

set_option autoImplicit false

namespace KCore.ConsEntail

open ML Faithful

/-- The two written one-value sentences along a chain and the t399 triangle,
with the signature premises needed to interpret each at its declared sorts. -/
def composedFunPremises (A B C : String) : List KoreAML.P :=
  funPremises B (.inj A) ++ funPremises C (.inj B) ++ cohPremises A B C

variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

private theorem singletonSorted {A : String} {x : M} (hx : InS I A x) :
    ∀ (i : Nat) y s, [x][i]? = some y → [A][i]? = some s → InS I s y := by
  intro i y s hy hs
  cases i <;> simp_all

/-- The value of the injection at a sorted argument, from its one-value premises. -/
theorem injectionValue (hD : KoreAML.DefOK I) {A B : String}
    (h : ∀ φ ∈ funPremises B (.inj A), I ⊧ᴵ φ) {x : M} (hx : InS I A x) :
    ∃ y, InS I B y ∧ ∀ m, GS I B (.inj A) [x] m ↔ m = y :=
  fun_at hD (funItem_entailed hD h) rfl (singletonSorted hx)

/-- At each sorted input, the triangle identifies the direct image with the relational composite. -/
theorem triangleAt (hD : KoreAML.DefOK I) {A B C : String}
    (h : ∀ φ ∈ cohPremises A B C, I ⊧ᴵ φ) {x : M} (hx : InS I A x) (m : M) :
    GS I C (.inj A) [x] m ↔ ∃ y, GS I B (.inj A) [x] y ∧ GS I C (.inj B) [y] m := by
  let e := listVal [x]
  have he : e.evalEvar ⟨1⟩ = x := listVal_one [] x
  have law := cohItem_entailed hD h e m
  unfold KoreAML.Cons.cohItem at law
  dsimp only at law
  have eqn := KoreAML.interp_guarded law (by
    intro w hw
    rw [mem_one hw, KoreAML.interp_member hD, he, inS_iff e]
    exact hx)
  have both := ((KoreAML.interp_equal hD).mp eqn m).symm
  change (injAp A C (.evar ⟨1⟩)).interpret I e m ↔
    (injAp B C (injAp A B (.evar ⟨1⟩))).interpret I e m at both
  simpa only [interp_injAp, KoreAML.interp_evar, he, exists_eq_left] using both

/-- Two one-value edges and their triangle entail one value on the composite edge. -/
theorem composedFun_entailed (hD : KoreAML.DefOK I) {A B C : String}
    (h : ∀ φ ∈ composedFunPremises A B C, I ⊧ᴵ φ) :
    I ⊧ᴵ (KoreAML.Cons.funItem C (.inj A)).pat := by
  apply funItem_of hD
  intro xs hl hs
  match xs, hl with
  | [x], _ =>
    have hx := hs 0 x A rfl rfl
    obtain ⟨y, hy, hab⟩ := injectionValue (B := B) hD
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp))) hx
    obtain ⟨z, hz, hbc⟩ := injectionValue hD
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp))) hy
    refine ⟨z, hz, fun m => (triangleAt hD (B := B) (fun p hp => h p (List.mem_append_right _ hp)) hx m).trans ?_⟩
    simpa only [hab, exists_eq_left] using hbc m

end KCore.ConsEntail
