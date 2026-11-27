import KcoreSpec.SetVarIn

set_option autoImplicit false

namespace KCore
open ML KoreAML

/-- A bound element variable matched directly against an argument has exactly the
argument's value. The remaining predicate may mention the binder, as a sibling's
requires does. This eliminates one variable membership of a written exclusion. -/
theorem exclusionVariableWitness {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {e : Valuation M} {S R Q : P}
    {s r : M} {x g : EVar} (hxg : x ≠ g) (hSg : S.isFreeEvar g = false)
    (hRg : R.isFreeEvar g = false) (hS : ∀ a, S.interpret I e a ↔ a = s)
    (hR : ∀ a, R.interpret I e a ↔ a = r) (hs : IsSort I s) (hr : IsSort I r)
    (hx : Inh I s (e.evalEvar x)) (m : M) :
    (sExists g S (sAnd Q (sIn S R (.evar x) (.evar g)))).interpret I e m ↔
      Q.interpret I ⟨Function.update e.evalEvar g (e.evalEvar x), e.evalSvar⟩ m ∧ Inh I r m := by
  rw [interp_sExists]
  have witness (a : M) :
      ((g ∈∈ inhOf S : P).interpret I ⟨Function.update e.evalEvar g a, e.evalSvar⟩ m ∧
        (sAnd Q (sIn S R (.evar x) (.evar g))).interpret I ⟨Function.update e.evalEvar g a, e.evalSvar⟩ m) ↔
      Inh I s a ∧ Q.interpret I ⟨Function.update e.evalEvar g a, e.evalSvar⟩ m ∧
        e.evalEvar x = a ∧ Inh I r m := by
    have hS' := fun b => (interp_evarAt_svin (I := I) (e := e) (a := a) hSg b).trans (hS b)
    have hR' := fun b => (interp_evarAt_svin (I := I) (e := e) (a := a) hRg b).trans (hR b)
    have hfix := Function.update_noteq hxg a e.evalEvar
    rw [interp_member hD, interp_inhOf_of hS', interp_sAnd,
      interp_sIn_evar_svin hD hc hS' hR' hs hr (by simpa only [hfix] using hx)]
    simp only [Function.update_same, hfix]
  simp only [witness]
  exact ⟨fun ⟨_, _, hq, rfl, hm⟩ => ⟨hq, hm⟩, fun ⟨hq, hm⟩ => ⟨_, hx, hq, rfl, hm⟩⟩

end KCore

namespace KCore.EquationGuard

/-- The direction of conjunct-wise equality that introduces the written intersection.
It only needs agreement of every operand with the right side on the operand carrier. -/
theorem intersection_eq_of_each {M A : Type} {first : A} {rest : List A}
    {carrier rhs : M → Prop} {operand : A → M → Prop}
    (h : ∀ q ∈ first :: rest, ∀ a, carrier a → (operand q a ↔ rhs a)) :
    ∀ a, carrier a → ((∀ q ∈ first :: rest, operand q a) ↔ rhs a) := by
  intro a ha
  exact ⟨fun all => (h first (.head _) a ha).mp (all first (.head _)),
    fun hr q hq => (h q hq a ha).mpr hr⟩

end KCore.EquationGuard
