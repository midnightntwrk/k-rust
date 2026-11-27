import KcoreSpec.AgreeInst

/-! # Function determinism from clause results

A requires-only variable can change whether an equation applies. Once two matches
apply, agreement needs only the variables of the right side and the ensures.
-/

set_option autoImplicit false

namespace KCore.Det

/-- The variables read by the result of an ordinary clause. Its premise was
already established by both applications in `Coherent`. -/
def resultVars (cl : Clause) : List Nat :=
  varOccs cl.rhs ++ cl.ens.toList.flatMap varOccs

/-- An ordinary clause has match-independent results when each result variable
is a whole argument. Other variables may occur freely in its requires. -/
def resultFixed (cl : Clause) : Bool :=
  cl.exs.isEmpty && (resultVars cl).all fun i => cl.pats.any (Term.beq (.var i))

theorem resultFixed_sound {c : Semantics} {cl : Clause} (h : resultFixed cl = true) :
    MatchIndependent c cl := by
  simp only [resultFixed, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    List.any_eq_true] at h
  refine (matchIndependent_iff_noExs h.1).mpr ?_
  intro vs σ τ ha hb _ _ _ _ _
  have fixed (i : Nat) (hi : i ∈ resultVars cl) : σ.lookup i = τ.lookup i := by
    obtain ⟨p, hp, eq⟩ := h.2 i hi
    obtain ⟨_, hv, hw⟩ := patVals_pairs ha.2.1 hb.2.1 (.var i) ((Term.beq_sound eq).symm ▸ hp)
    exact (PatVal.var_inv hv).trans (PatVal.var_inv hw).symm
  refine .inl ⟨h.1, h.1, rfl, rfl, fun i hi => fixed i (List.mem_append_left _ hi), ?_⟩
  intro t ht i hi
  apply fixed
  simp [resultVars, ht, hi]

end KCore.Det
