import KcoreSpec.TieCheck

set_option autoImplicit false

namespace KCore.FunctionBound
open ML KoreAML Faithful TieCheck

private theorem ceil_law {k : Kore.Definition} : Spec.specFull k ceilDefItem.pat := by
  apply specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ ?_))
  simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact .inl (.inl (.inr (.inr trivial)))

/-- Eliminate the declaration's sorted bound at a valuation. The result witnesses may be any two
elements of the result carrier. The tuple comprises the declaration's sort instance and the
values of the formal argument variables, irrespective of which fallback row reached this point. -/
theorem atMostOne_of_function {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {d : Spec.SymDecl}
    (hd : d ∈ Spec.symDecls k) (hf : Spec.hasFunctionBound d = true) (e : Valuation M) :
    let ax := Spec.functionBoundAxiom d
    let t := tableOf ax.sortVars ax.pattern
    let R := t.ev (sortVarKey (Spec.freshR d.params))
    let y₁ := t.ev (.evar "Y1" d.result)
    let y₂ := t.ev (.evar "Y2" d.result)
    let app := tr ⟨t, k.aliasNames⟩ (Spec.appD d (Spec.argVars "X" d.args))
    ∀ σ, IsSort I σ → (∀ b, (trSort t d.result).interpret I e b ↔ b = σ) →
      IsSort I (e.evalEvar R) → ∀ z, Inh I (e.evalEvar R) z →
      (∀ v ∈ ax.sortVars.map sortVarKey ++ freeOf [] ax.pattern, (guardOf t v).interpret I e z) →
      Inh I σ (e.evalEvar y₁) → Inh I σ (e.evalEvar y₂) →
      app.interpret I e (e.evalEvar y₁) → app.interpret I e (e.evalEvar y₂) →
      e.evalEvar y₁ = e.evalEvar y₂ := by
  dsimp only
  intro σ hσ hS hρ z hz guards h₁ h₂ a₁ a₂
  let ax := Spec.functionBoundAxiom d
  let t := tableOf ax.sortVars ax.pattern
  let S := trSort t d.result
  let R : P := .evar (t.ev (sortVarKey (Spec.freshR d.params)))
  let y₁ : P := .evar (t.ev (.evar "Y1" d.result))
  let y₂ : P := .evar (t.ev (.evar "Y2" d.result))
  let app := tr ⟨t, k.aliasNames⟩ (Spec.appD d (Spec.argVars "X" d.args))
  have hD := defOK_of (fun x => hI _ (specFull_definedness k x))
  have hc := hI _ ceil_law
  have law := hI _ (Spec.specFull_functionBound hd hf) e z
  have guardOK := interp_conjList (ws := ((ax.sortVars.map sortVarKey ++ freeOf [] ax.pattern).eraseDups.map (guardOf t)))
    (fun g hg => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
      exact guards v (List.mem_eraseDups.mp hv))
  have eqv := (interp_equal hD).mp (law guardOK)
  have imp : (sImp R (sAnd (sIn S R y₁ app) (sIn S R y₂ app)) (sEquals S R y₁ y₂)).interpret I e z :=
    (eqv z).mpr ((interp_inhOf_of (fun _ => Iff.rfl)).mpr hz)
  have mem {y : EVar} (hy : Inh I σ (e.evalEvar y)) (ha : app.interpret I e (e.evalEvar y)) :
      (sIn S R (.evar y) app).interpret I e z :=
    (interp_sIn hD hc hS (fun _ => Iff.rfl) hσ hρ (fun _ h => (interp_evar.mp h) ▸ hy) z).mpr
      ⟨⟨_, rfl, ha⟩, hz⟩
  have eq := (interp_sImp.mp imp).2 (interp_sAnd.mpr ⟨mem h₁ a₁, mem h₂ a₂⟩)
  exact ((interp_sEquals hD hc hS (fun _ => Iff.rfl) hσ hρ z).mp eq).2 _ h₁ |>.mp rfl

end KCore.FunctionBound
