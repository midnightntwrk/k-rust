import KcoreSpec.CollExecFinal

/-! # Witnesses against function determinism

A candidate at the first priority can witness a result even when another match
of the same clause gives a different result. Enumerate those candidates using
the collection matcher, whose soundness does not assume function determinism.
-/

set_option autoImplicit false

namespace KCore.CExec

open Exec

/-- Results witnessed at the supplied argument list, with fuel for evaluating
each candidate. Only clauses with no potentially blocking earlier priority are
used. Out-of-fuel candidates contribute no witness. -/
def unblockedResults (c : Semantics) (fuel : Nat) (f : Sym) (vs : List GroundTerm) : List (Option GroundTerm) :=
  match c.lookupFn f with
  | none => []
  | some fn =>
    let cls := fn.clauses.filter fun cl => fn.clauses.all fun other => other.aside || cl.prio ≤ other.prio
    (candidates c fuel vs cls).filterMap (candResult c fuel)

theorem eval_of_unblockedResult {c : Semantics} (ready : execReady c = true) {fuel : Nat} {f : Sym}
    {vs : List GroundTerm} {r : Option GroundTerm} (observed : r ∈ unblockedResults c fuel f vs) :
    Eval c f vs r := by
  unfold unblockedResults at observed
  split at observed
  · cases observed
  · rename_i fn lookup
    obtain ⟨⟨cl, σ, b⟩, hm, hres⟩ := List.mem_filterMap.mp observed
    obtain ⟨hc, hmatch, rfl⟩ := mem_candidates.mp hm
    obtain ⟨mem, first⟩ := List.mem_filter.mp hc
    obtain ⟨hw, pats⟩ := cmatch_sound hmatch
    obtain ⟨_, sc, cc, cm, _⟩ := execReady_parts ready
    obtain ⟨L, heads, ctx⟩ := cc fn (lookupFn_spec lookup).1
    obtain ⟨reqSort, rhsSort, ensSort, pre, exs, post⟩ := ctx cl mem
    have prio : ∀ other ∈ fn.clauses, other.aside = false → other.prio < cl.prio → Fails c vs other := by
      intro other ho ha lt
      have h := List.all_eq_true.mp first other ho
      simp [ha, Nat.not_le_of_gt lt] at h
    unfold candResult at hres
    split at hres
    · rename_i guard
      have guard' : clauseReq c fuel cl σ = some true := by simpa using guard
      have req : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)) := by
        intro t ht
        unfold clauseReq at guard'
        rw [ht] at guard' reqSort
        obtain ⟨w, ev, hw'⟩ := Option.map_eq_some_iff.mp guard'
        rw [← isTrue_iff.mp hw']
        exact evalT_sound sc cc cm fuel ev heads hw (reqOK_some reqSort)
      unfold candBody at hres
      split at hres
      · rename_i ens
        apply Eval.clause lookup mem hw pats req (Clause.holds_preTop pre σ) prio exs
          (evalT_sound sc cc cm fuel hres heads hw rhsSort) _ (Clause.holds_postTop post σ)
        intro t ht
        unfold clauseEns at ens
        rw [ht] at ens ensSort
        obtain ⟨w, ev, hw'⟩ := Option.map_eq_some_iff.mp ens
        rw [← isTrue_iff.mp hw']
        exact evalT_sound sc cc cm fuel ev heads hw (reqOK_some ensSort)
      · rename_i ens
        cases hres
        unfold clauseEns at ens
        split at ens
        · cases ens
        · rename_i t ht
          rw [ht] at ensSort
          obtain ⟨w, ev, hw'⟩ := Option.map_eq_some_iff.mp ens
          exact Eval.ensFails lookup mem hw pats req (Clause.holds_preTop pre σ) prio exs ht
            (evalT_sound sc cc cm fuel ev heads hw (reqOK_some ensSort))
            (fun h => by rw [isTrue_iff.mpr h] at hw'; cases hw')
      · cases hres
    · cases hres

/-- Two distinct witnessed results at one call contradict the universal
uniqueness in `FnDet`. -/
theorem not_fnDet_of_unblockedResults {c : Semantics} (ready : execReady c = true) {fuel : Nat} {f : Sym}
    {vs : List GroundTerm} {r r' : Option GroundTerm} (h : r ∈ unblockedResults c fuel f vs)
    (h' : r' ∈ unblockedResults c fuel f vs) (hne : r ≠ r') : ¬ FnDet c :=
  fun hd => hne (hd f vs r r' (eval_of_unblockedResult ready h) (eval_of_unblockedResult ready h'))

end KCore.CExec
