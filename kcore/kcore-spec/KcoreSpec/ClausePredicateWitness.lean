import KcoreSpec.FnObligations
import KcoreSpec.DetSound
import KcoreSpec.EvalLemmas
import KcoreSpec.WitnessedGivers

set_option autoImplicit false

namespace KCore

private theorem eval_unaryGuard_iff {c : Semantics} {σ : Subst} {f : Sym} {fn : Fn}
    {i : Nat} {v : GroundTerm} {r : Option GroundTerm} (hv : σ.lookup i = some v)
    (hc : c.isCtor f = false) (hh : isHook f = false) (hp : c.isParam f = false)
    (hf : c.lookupFn f = some fn) : EvalTerm c σ (.app f [.var i]) r ↔ Eval c f [v] r := by
  constructor
  · intro h
    obtain ⟨rs, hts, hr⟩ := h.call_inv hc hh hp (c.isOvl_of_lookupFn hf)
    obtain ⟨_, _, rfl, ha, hnil⟩ := hts.cons_inv
    rw [ha.var_inv, hv, hnil.nil_inv] at hr
    rcases hr with ⟨vs, hvs, he⟩ | ⟨hnone, _⟩
    · cases hvs; exact he
    · cases hnone
  · exact fun he => .call hc hh (.cons .var .nil) (by rw [hv]; rfl) he hp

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
    simpa only [eval_unaryGuard_iff hlookup hc hh hp hf] using And.intro he hu

/-- A unary predicate guard has no ground witness if the predicate evaluates to true at
no value of the variable's sort. Refutation still requires an entailment in every model. -/
theorem Clause.not_witnessed_of_unaryPredicate {c : Semantics} {cl : Clause} {f : Sym} {i : Nat}
    {s : Srt} (hreq : cl.req = some (.app f [.var i])) (hi : cl.vars[i]? = some s)
    (hc : c.isCtor f = false) (hh : isHook f = false) (hp : c.isParam f = false)
    {fn : Fn} (hf : c.lookupFn f = some fn)
    (hu : ∀ v, c.sortOf v = some s → ¬ Eval c f [v] (some (bool true))) :
    ¬ cl.Witnessed c := by
  intro hw
  obtain ⟨σ, hσ, hr, _⟩ := hw.conds
  obtain ⟨v, hv, hs⟩ := hσ i (Clause.req_condVars hreq i (by simp [varOccs, varOccsList])) _ hi
  exact hu v hs ((eval_unaryGuard_iff hv hc hh hp hf).mp (hr _ hreq).1)

private def plainTrue (cl : Clause) : Bool :=
  cl.exs.isEmpty && cl.ens.isNone && cl.post.isTop && Term.beq cl.rhs (.dv Srt.bool (.bool true))

private theorem plainTrue_spec {cl : Clause} (h : plainTrue cl = true) :
    cl.exs = [] ∧ cl.ens = none ∧ cl.post = .top ∧ cl.rhs = .dv Srt.bool (.bool true) := by
  simp only [plainTrue, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, Cond.eq_top_of_isTop h.1.2, Det.Term.beq_sound h.2⟩

/-- A plain true clause matches a constructor constant. It blocks all later priorities,
and every clause that can compete at its priority also returns true. -/
private def constantCase (c : Semantics) (s : Srt) (fn : Fn) (arm : Clause) : Bool :=
  match arm.pats with
  | [.app k []] =>
    (lookupSig c.ctorSigs k).any (fun sig => sig.args.isEmpty && sig.result == s) &&
    arm.vars.isEmpty && arm.req.isNone && arm.pre.isTop && !arm.aside && plainTrue arm &&
    fn.clauses.all fun other =>
      decide (arm.prio ≤ other.prio) && (decide (arm.prio < other.prio) || plainTrue other)
  | _ => false

private theorem constantCase_sound {c : Semantics} {s : Srt} {f : Sym} {fn : Fn} {arm : Clause}
    (hf : c.lookupFn f = some fn) (hm : arm ∈ fn.clauses) (h : constantCase c s fn arm = true) :
    ∃ v, c.sortOf v = some s ∧ Eval c f [v] (some (bool true)) ∧
      ∀ r, Eval c f [v] r → r = some (bool true) := by
  unfold constantCase at h
  split at h <;> try contradiction
  rename_i k hpat
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
    Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hsig, hvars⟩, hreq⟩, hpre⟩, ha⟩, htrue⟩, hall⟩ := h
  simp only [Option.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsig
  obtain ⟨sig, hk, hargs, hsort⟩ := hsig
  have hs : c.sortOf (.ctor k []) = some s := c.sortOf_ctor_iff.mpr
    (.inl ⟨sig, hk, by rw [hargs]; rfl, hsort.symm⟩)
  have ht := Cond.eq_top_of_isTop hpre
  obtain ⟨hex, hen, hpost, hrhs⟩ := plainTrue_spec htrue
  have hws : c.WellSorted arm.vars [] := by simp [Semantics.WellSorted, hvars]
  have hmatch : PatVals c [] arm.pats [.ctor k []] := by
    rw [hpat]
    exact .cons (.ctor (by simp [Semantics.isCtor, hk]) .nil) .nil
  have hnf : ¬ Fails c [.ctor k []] arm := by
    rintro ⟨fails⟩
    cases fails [] (fun i _ => hws i) hmatch with
    | intro ht' _ _ => rw [hreq] at ht'; cases ht'
    | pre hp => rw [ht] at hp; exact absurd hp.top_eq (by decide)
  refine ⟨.ctor k [], hs, .clause hf hm hws hmatch (by simp [hreq]) (ht ▸ .top)
    (fun cl hc _ hlt => absurd hlt (Nat.not_lt_of_ge (hall cl hc).1)) hex
    (hrhs ▸ .dv) (by simp [hen]) (hpost ▸ .top), ?_⟩
  have winning : ∀ cl ∈ fn.clauses,
      (∀ other ∈ fn.clauses, other.aside = false → other.prio < cl.prio → Fails c [.ctor k []] other) →
      plainTrue cl = true := by
    intro cl hc hprio
    exact (hall cl hc).2.resolve_left fun hlt => hnf (hprio arm hm ha hlt)
  intro r he
  cases he with
  | clause hfn hmem _ _ _ _ hprio _ hr _ _ =>
    rw [hf] at hfn; cases hfn
    rw [(plainTrue_spec (winning _ hmem hprio)).2.2.2] at hr
    cases hr; rfl
  | rest hfn hnone =>
    rw [hf] at hfn; cases hfn
    exact (hnf (hnone arm hm)).elim
  | ensFails hfn hmem _ _ _ _ hprio _ hsome _ _ =>
    rw [hf] at hfn; cases hfn
    rw [(plainTrue_spec (winning _ hmem hprio)).2.1] at hsome; cases hsome
  | clauseEx hfn hmem _ _ _ _ hprio hne =>
    rw [hf] at hfn; cases hfn
    exact (hne (plainTrue_spec (winning _ hmem hprio)).1).elim
  | exNone hfn hmem hne _ _ _ _ hprio =>
    rw [hf] at hfn; cases hfn
    exact (hne (plainTrue_spec (winning _ hmem hprio)).1).elim

/-- Check a unary predicate guard for a constructor constant at which a first-priority
equation gives true and excludes every other result. A failed search leaves the guard owed. -/
def Clause.hasPredicateWitness (c : Semantics) (cl : Clause) : Bool :=
  match cl.req with
  | some (.app f [.var i]) =>
    match c.lookupFn f, cl.vars[i]? with
    | some fn, some s =>
      cl.pre.isTop && !c.isCtor f && !isHook f && !c.isParam f && fn.clauses.any (constantCase c s fn)
    | _, _ => false
  | _ => false

/-- A successful constructor search gives the positive disjunct of the owed clause decision. -/
theorem Clause.witnessed_of_hasPredicateWitness {c : Semantics} {cl : Clause}
    (h : cl.hasPredicateWitness c = true) : cl.Witnessed c := by
  unfold hasPredicateWitness at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨ht, hc⟩, hh⟩, hp⟩, arm, hm, hcase⟩ := h
  obtain ⟨v, hv, he, hu⟩ := constantCase_sound (by assumption) hm hcase
  exact witnessed_of_unaryPredicate (by assumption) (Cond.eq_top_of_isTop ht) (by assumption)
    hv hc hh hp (by assumption) he hu

/-- The positions from `owedClauses` that still require a decision after checking unary guards
for a constructor witness. -/
def Semantics.remainingOwedClauses (c : Semantics) : List (Nat × Nat) :=
  c.owedClauses.filter fun (i, j) =>
    !((c.fns[i]? >>= fun fn => fn.clauses[j]?).any (Clause.hasPredicateWitness c))

/-- Constructor signatures and clause syntax suffice to reuse the same residual positions
at every interpretation of the hook parameters. -/
theorem Semantics.remainingOwedClauses_withHooks (c : Semantics) (H : HookParams) :
    (c.withHooks H).remainingOwedClauses = c.remainingOwedClauses := by
  unfold remainingOwedClauses
  rw [Semantics.owedClauses_withHooks]
  rfl

/-- Supply decisions for the remaining positions to obtain the clause premise of `OpenDecided`. -/
theorem openClauses_of_remainingOwed {c : Semantics}
    (h : ∀ p ∈ c.remainingOwedClauses, ∀ fn, c.fns[p.1]? = some fn →
      ∀ cl, fn.clauses[p.2]? = some cl → cl.CondDecided c) :
    ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c := by
  apply openClauses_of_owed
  intro p hp fn hf cl hc
  cases hw : cl.hasPredicateWitness c with
  | true => exact .inl (cl.witnessed_of_hasPredicateWitness hw)
  | false =>
    exact h p (List.mem_filter.mpr ⟨hp, by simp [hf, hc, hw]⟩) fn hf cl hc

end KCore
