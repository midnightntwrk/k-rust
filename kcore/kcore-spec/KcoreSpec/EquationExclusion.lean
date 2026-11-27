import KcoreSpec.Parse
import KcoreSpec.SetVarIn

set_option autoImplicit false

namespace KCore.Parse

variable {c : Semantics} {n : Nat} {σ : Subst}

private theorem or_false {p q : Cond} :
    Holds c n σ (.or p q) false ↔ Holds c n σ p false ∧ Holds c n σ q false := by
  constructor
  · intro h
    generalize hb : false = b at h
    cases h with
    | or hp hq =>
      obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.mp hb.symm
      exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    exact Holds.or hp hq

private theorem disjC_false (ds : List Cond) :
    Holds c n σ (disjC ds) false ↔ ∀ d ∈ ds, Holds c n σ d false := by
  induction ds with
  | nil => simp [disjC, Holds.bot]
  | cons d ds ih =>
    cases ds with
    | nil => simp [disjC]
    | cons e es =>
      change Holds c n σ (.or d (disjC (e :: es))) false ↔ _
      simp only [or_false, ih, List.forall_mem_cons]

private theorem guarded_true (p q : Cond) :
    Holds c n σ (preConj p (.not q)) true ↔ Holds c n σ p true ∧ Holds c n σ q false := by
  have hnot : Holds c n σ (.not q) true ↔ Holds c n σ q false := by
    constructor
    · intro h
      generalize hb : true = b at h
      cases h with
      | not h =>
        rename_i b
        cases b
        · exact h
        · contradiction
    · exact fun h => Holds.not h
  by_cases hp : p = .top
  · subst p
    simpa only [preConj, Holds.top, true_and] using hnot
  · have he : preConj p (.not q) = .and p (.not q) := by cases p <;> first | rfl | contradiction
    rw [he]
    constructor
    · intro h
      generalize hb : true = b at h
      cases h with
      | and h₁ h₂ =>
        obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp hb.symm
        exact ⟨h₁, hnot.mp h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact Holds.and h₁ (hnot.mpr h₂)

/-- The guarded clause's premise holds exactly when its original premise holds
and every translated disjunct of the written exclusion is false. -/
theorem writtenExclusion_holds {N : Names} {ds : List Kore.Pattern} {cl cl' : Clause}
    {cp cp' : ClausePres} {qs : List Cond}
    (hr : ds.mapM (excludedAt N cl) = .ok qs)
    (hw : withWrittenExclusion N ds (cl, cp) = .ok (cl', cp')) :
    Holds c n σ cl'.pre true ↔ Holds c n σ cl.pre true ∧ ∀ q ∈ qs, Holds c n σ q false := by
  have hpre : cl'.pre = preConj cl.pre (.not (disjC qs)) := by
    simp only [withWrittenExclusion, hr, Bind.bind, Except.bind] at hw
    cases hg : canonBinderNameGuard cl.vars.length [preConj cl.pre (.not (disjC qs))]
        (cp.names ++ cp.exclNames) <;> simp [hg, Pure.pure, Except.pure] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rfl
  rw [hpre, guarded_true, disjC_false]

end KCore.Parse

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
