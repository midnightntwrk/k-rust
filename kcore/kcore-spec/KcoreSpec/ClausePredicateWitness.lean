import KcoreSpec.EvalLemmas
import KcoreSpec.WitnessedGivers

set_option autoImplicit false

namespace KCore

/-- A value of the condition variable witnesses a unary predicate guard if the predicate at
that value evaluates to true and every evaluation there gives true. -/
theorem Clause.witnessed_of_unaryPredicate {c : Semantics} {cl : Clause} {f : Sym} {i : Nat}
    {v : GroundTerm} {s : Srt} (hreq : cl.req = some (.app f [.var i])) (hpre : cl.pre = .top)
    (hi : cl.vars[i]? = some s) (hv : c.sortOf v = some s)
    (hc : c.isCtor f = false) (hh : isHook f = false) (hp : c.isParam f = false)
    {fn : Fn} (hf : c.lookupFn f = some fn)
    (he : Eval c f [v] (some (bool true))) (hu : ∀ r, Eval c f [v] r → r = some (bool true)) :
    cl.Witnessed c := by
  let σ : Subst := [(i, v)]
  have hlookup : σ.lookup i = some v := by simp [σ, List.lookup]
  apply Clause.witnessed_of_top hpre (σ := σ)
  · intro j hj t ht
    have hvars : cl.condVars = [i] := by
      simp [Clause.condVars, hreq, hpre, varOccs, varOccsList, varOccsCond]
    rw [hvars, List.mem_singleton] at hj
    subst j
    rw [hi] at ht
    cases ht
    exact ⟨v, hlookup, hv⟩
  · intro t ht
    rw [hreq] at ht
    cases ht
    refine ⟨.call hc hh (.cons .var .nil) (by rw [hlookup]; rfl) he hp, ?_⟩
    intro r hr
    obtain ⟨rs, hts, hr⟩ := hr.call_inv hc hh hp (c.isOvl_of_lookupFn hf)
    obtain ⟨_, _, rfl, ha, hnil⟩ := hts.cons_inv
    rw [ha.var_inv, hlookup, hnil.nil_inv] at hr
    rcases hr with ⟨vs, hvs, h⟩ | ⟨hnone, _⟩
    · cases hvs
      exact hu _ h
    · cases hnone

end KCore
