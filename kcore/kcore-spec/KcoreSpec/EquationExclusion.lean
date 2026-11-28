import KcoreSpec.Parse
import KcoreSpec.EquationPremiseLaws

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
