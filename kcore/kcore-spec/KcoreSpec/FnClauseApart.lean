import KcoreSpec.AgreeInst

/-! # Incompatible function clauses

Apartness here excludes a common argument list for two applications. It is
independent of the clauses' results and of the order of the equations.
-/

set_option autoImplicit false

namespace KCore.Det

open Exec GroundTerm

/-- If the second injection carries a non-injection from B, its normalized
source tag is B. An injection from A can have that tag only if A = B or
B is a subsort of A. -/
private def injectionApart (c : Semantics) (vars : List Srt) : Term → Term → Bool
  | .inj a _ (.var i), .inj b _ q =>
    vars[i]? == some a && a != b && !c.subsorts.contains (b,a) && c.ovlFree q && !injable q
  | _, _ => false

private theorem injectionApart_sound {c : Semantics} {vars : List Srt} {p q : Term} {σ τ : Subst}
    {v : GroundTerm} (ws : c.WellSorted vars σ) (check : injectionApart c vars p q = true)
    (hp : PatVal c σ p v) (hq : PatVal c τ q v) : False := by
  unfold injectionApart at check
  split at check
  · rename_i a _ i b _ inner
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at check
    obtain ⟨⟨⟨⟨hi, hne⟩, hsub⟩, hfree⟩, hni⟩ := check
    obtain ⟨w, hw, rfl⟩ := PatVal.inj_inv hp
    obtain ⟨u, hu, eq⟩ := PatVal.inj_inv hq
    have hut : u.isInj = false := Bool.eq_false_iff.mpr fun h => by
      rw [injable_of_isInj hfree hu h] at hni
      cases hni
    rw [injNormal_of_not_inj hut] at eq
    obtain ⟨z, hz, hsort⟩ := ws i a hi
    obtain rfl := Option.some.inj (hz.symm.trans (PatVal.var_inv hw))
    cases hw' : z.isInj with
    | false =>
      rw [injNormal_of_not_inj hw'] at eq
      simp only [GroundTerm.inj.injEq] at eq
      exact hne eq.1
    | true =>
      obtain ⟨src, v', rfl, edge⟩ := isInj_sorted hsort hw'
      simp only [injNormal, GroundTerm.inj.injEq] at eq
      obtain rfl := eq.1
      rw [List.contains_iff_mem.mpr edge] at hsub
      cases hsub
  · cases check

private theorem sharedArgument {c : Semantics} {σ τ : Subst} {p q : Term} :
    ∀ {ps qs vs}, PatVals c σ ps vs → PatVals c τ qs vs → (p,q) ∈ ps.zip qs →
      ∃ v, PatVal c σ p v ∧ PatVal c τ q v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, _, hp, hq, h => by
    obtain ⟨v, vs, rfl, h₁, ht₁⟩ := PatVals.cons_inv hp
    obtain ⟨_, _, he, h₂, ht₂⟩ := PatVals.cons_inv hq
    cases he
    rcases List.mem_cons.mp h with he | h
    · cases he; exact ⟨v, h₁, h₂⟩
    · exact sharedArgument ht₁ ht₂ h

private def injectionsExclude (c : Semantics) (a b : Clause) : Bool :=
  a.exs.isEmpty && (a.pats.zip b.pats).any fun (p,q) => injectionApart c a.vars p q

private theorem injectionsExclude_sound {c : Semantics} {a b : Clause} {vs : List GroundTerm} {σ τ : Subst}
    (h : injectionsExclude c a b = true) (ha : a.AppliesAt c σ vs) (hb : b.AppliesAt c τ vs) : False := by
  obtain ⟨hx, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨p,q⟩, hp, hc⟩ := List.any_eq_true.mp h
  obtain ⟨_, h₁, h₂⟩ := sharedArgument ha.2.1 hb.2.1 hp
  exact injectionApart_sound ((wellSortedAt_univ (List.isEmpty_iff.mp hx)).mp ha.1) hc h₁ h₂

/-- A plain term, or a registry hook on plain arguments, has at most one
result under a substitution, even when other functions are nondeterministic. -/
private def deterministicTerm (c : Semantics) (t : Term) : Bool :=
  c.plainTerm t || match t with
    | .app f ts => !c.isCtor f && isHook f && c.plainTermList ts
    | _ => false

private theorem hookResults {c : Semantics} {σ : Subst} {f : Sym} {ts : List Term}
    {r : Option GroundTerm} (hc : c.isCtor f = false) (hh : isHook f = true)
    (h : EvalTerm c σ (.app f ts) r) :
    ∃ rs, EvalTerms c σ ts rs ∧ (∀ vs, allSome rs = some vs → c.hookRes f vs = some r) ∧
      (allSome rs = none → r = none) := by
  generalize ht : Term.app f ts = t at h
  cases h with
  | hook _ _ ev val undef => cases ht; exact ⟨_, ev, val, undef⟩
  | ctor h _ => cases ht; rw [hc] at h; cases h
  | param _ h _ _ _ | call _ h _ _ _ _ | callUndef _ h _ _ _ => cases ht; rw [hh] at h; cases h
  | ovl _ ho _ _ | ovlFn _ ho _ _ _ _ _ => cases ht; rw [(c.isOvl_parts ho).2.1] at hh; cases hh
  | _ => cases ht

private theorem deterministicTerm_sound {c : Semantics} {t : Term} {σ : Subst}
    (h : deterministicTerm c t = true) : Fun c σ t := by
  obtain plain | h := Bool.or_eq_true_iff.mp h
  · exact plain_fun plain
  cases t <;> try cases h
  case app f ts =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro r r' e e'
    obtain ⟨rs, es, value, undef⟩ := hookResults h.1.1 h.1.2 e
    obtain ⟨rs', es', value', undef'⟩ := hookResults h.1.1 h.1.2 e'
    obtain rfl := plainList_fun h.2 es es'
    cases hv : allSome rs with
    | none => exact (undef hv).trans (undef' hv).symm
    | some vs => exact Option.some.inj ((value vs hv).symm.trans (value' vs hv))

/-- The literal value required by a conjunct of the premise. -/
private def requiredValue? : Cond → Option (GroundTerm × Term)
  | .and _ (.equals _ (.dv s l) t) => some (.dv s l, t)
  | _ => none

private theorem requiredValue_sound {c : Semantics} {n : Nat} {σ : Subst} {p : Cond} {v : GroundTerm} {t : Term}
    (h : requiredValue? p = some (v,t)) (hp : Holds c n σ p true) : EvalTerm c σ t (some v) := by
  unfold requiredValue? at h
  split at h
  · cases h
    generalize hyes : true = yes at hp
    cases hp with
    | and _ he =>
      cases he with
      | equals hl hr =>
        rename_i _ r
        have eq := (Bool.and_eq_true_iff.mp hyes.symm).2
        rw [EvalTerm.dv_inv hl] at eq
        cases r with
        | none => cases eq
        | some w =>
          simp only [sameResult, beq_iff_eq, cmp_eq_iff] at eq
          exact eq ▸ hr
  · cases h

/-- A negated existential excludes any value of the binder's sort that the
same term denotes. Its free variables must be outside the new binder. -/
private def excludesValue? (n : Nat) : Cond → Option (Srt × Term)
  | .not (.ex s (.and (.ceil _ (.var i)) (.equals _ (.var j) t))) =>
    if i == n && j == n && (varOccs t).all (· < n) then some (s,t) else none
  | _ => none

private theorem excludesValue_sound {c : Semantics} {n : Nat} {σ : Subst} {p : Cond} {s : Srt}
    {v : GroundTerm} {t : Term} (h : excludesValue? n p = some (s,t)) (hv : c.sortOf v = some s)
    (ht : Fun c σ t) (ev : EvalTerm c σ t (some v)) (hp : Holds c n σ p true) : False := by
  unfold excludesValue? at h
  split at h
  · split at h <;> try cases h
    rename_i check
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨hi, hj⟩, bound⟩ := check
    cases hi.symm
    cases hj.symm
    let τ : Subst := (n,v) :: σ
    have keep (i : Nat) (hi : i < n) : τ.lookup i = σ.lookup i := by simp [τ, List.lookup, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hi)]
    have bind : τ.lookup n = some v := by simp [τ, List.lookup]
    have ext : Extends c n [s] σ τ := by
      refine ⟨keep, ?_⟩
      intro j y hj
      cases j with
      | zero => cases hj; simpa using (show ∃ w, τ.lookup n = some w ∧ c.sortOf w = some s from ⟨v, bind, hv⟩)
      | succ => simp at hj
    generalize hyes : true = yes at hp
    cases hp with
    | not hex =>
      cases hex with
      | ex g body iff =>
        have positive : g τ = true := by
          have instanceBody := body τ ext
          generalize g τ = b at instanceBody ⊢
          cases instanceBody with
          | and ceil eq =>
            cases ceil with
            | ceil e =>
              cases eq with
              | equals left right =>
                have he := ht _ _ (EvalTerm.congr right (fun i hi => keep i (bound i hi))) ev
                rw [EvalTerm.var_inv e, EvalTerm.var_inv left, he, bind]
                simp [sameResult, cmp_eq_iff]
        have pos := iff.mpr ⟨τ, ext, positive⟩
        rw [pos] at hyes
        cases hyes
  · cases h

private def guardsExclude (c : Semantics) (a b : Clause) : Bool :=
  match requiredValue? a.pre with
  | none => false
  | some (v,t) =>
    deterministicTerm c t &&
    (varOccs t).all (fun i => (a.pats.zip b.pats).any fun (p,q) => Term.beq p (.var i) && Term.beq q (.var i)) &&
    ((requiredValue? b.pre).any (fun (w,u) => Term.beq t u && v.cmp w != .eq) ||
     (excludesValue? b.vars.length b.pre).any (fun (s,u) => Term.beq t u && c.sortOf v == some s))

private theorem guardsExclude_sound {c : Semantics} {a b : Clause} {vs : List GroundTerm} {σ τ : Subst}
    (h : guardsExclude c a b = true) (ha : a.AppliesAt c σ vs) (hb : b.AppliesAt c τ vs) : False := by
  unfold guardsExclude at h
  split at h
  · cases h
  · rename_i v t req
    obtain ⟨⟨det, fixed⟩, clash⟩ := (by simpa only [Bool.and_eq_true] using h)
    have ev := requiredValue_sound req ha.2.2.2
    have ev' : EvalTerm c τ t (some v) := EvalTerm.congr ev fun i hi => by
      obtain ⟨⟨p,q⟩, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fixed i hi)
      obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true_iff.mp he).imp Term.beq_sound Term.beq_sound
      obtain ⟨_, h₁, h₂⟩ := sharedArgument ha.2.1 hb.2.1 hm
      exact (PatVal.var_inv h₁).trans (PatVal.var_inv h₂).symm
    rcases Bool.or_eq_true_iff.mp clash with other | absent
    · cases hr : requiredValue? b.pre with
      | none => rw [hr] at other; cases other
      | some pair =>
        obtain ⟨w,u⟩ := pair
        rw [hr] at other
        obtain ⟨he, hne⟩ := Bool.and_eq_true_iff.mp other
        obtain rfl := Term.beq_sound he
        have eq := deterministicTerm_sound det _ _ ev' (requiredValue_sound hr hb.2.2.2)
        exact (bne_iff_ne.mp hne) (cmp_eq_iff.mpr (Option.some.inj eq))
    · cases hr : excludesValue? b.vars.length b.pre with
      | none => rw [hr] at absent; cases absent
      | some pair =>
        obtain ⟨s,u⟩ := pair
        rw [hr] at absent
        obtain ⟨he, hs⟩ := Bool.and_eq_true_iff.mp absent
        obtain rfl := Term.beq_sound he
        exact excludesValue_sound hr (beq_iff_eq.mp hs) (deterministicTerm_sound det) ev' hb.2.2.2

/-- A successful map union containing a singleton excludes the empty map,
independently of the key, the value and the frame. -/
private def emptyMapApart (c : Semantics) : Term → Term → Bool
  | .app u [], .app cat [.app elem _, _] =>
    u == mapUnit && cat == mapConcat && elem == mapElem &&
      !c.isCtor u && !c.isCtor cat && !c.isCtor elem
  | _, _ => false

private theorem emptyMapApart_sound {c : Semantics} {p q : Term} {v : GroundTerm} {σ τ : Subst}
    (h : emptyMapApart c p q = true) (hu : PatVal c σ p v) (hn : PatVal c τ q v) : False := by
  unfold emptyMapApart at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hunit⟩, hcat⟩, helem⟩ := h
    obtain ⟨_, _, h⟩ := PatVal.hook_inv hunit (by decide) hu
    obtain ⟨_, hv⟩ := hook_unit_inv h
    obtain ⟨_, ps, h⟩ := PatVal.hook_inv hcat (by decide) hn
    obtain ⟨_, _, _, _, _, rfl, un, hm⟩ := hook_concat_inv h
    rw [hv] at hm
    cases hm
    obtain ⟨_, _, eq, pe, _⟩ := PatVals.cons_inv ps
    cases eq
    obtain ⟨_, _, h⟩ := PatVal.hook_inv helem (by decide) pe
    obtain ⟨k, w, _, eq⟩ := hook_elem_inv h
    cases eq
    exact List.not_mem_nil ((union_spec un).1 (k,w) |>.mpr (.inl (List.mem_singleton_self _)))
  · cases h

private def mapsExclude (c : Semantics) (a b : Clause) : Bool :=
  (a.pats.zip b.pats).any fun (p,q) => emptyMapApart c p q

private theorem mapsExclude_sound {c : Semantics} {a b : Clause} {σ τ : Subst} {vs : List GroundTerm}
    (h : mapsExclude c a b = true) (ha : a.AppliesAt c σ vs) (hb : b.AppliesAt c τ vs) : False := by
  obtain ⟨⟨p,q⟩, hm, h⟩ := List.any_eq_true.mp h
  obtain ⟨_, hp, hq⟩ := sharedArgument ha.2.1 hb.2.1 hm
  exact emptyMapApart_sound h hp hq

/-- Two clauses have no common application if an argument's normalized
injection tags or map shapes exclude a match, or their premises require incompatible values
of the same deterministic term. Test both orientations. -/
def applicationsApart (c : Semantics) (a b : Clause) : Bool :=
  injectionsExclude c a b || injectionsExclude c b a || guardsExclude c a b || guardsExclude c b a ||
  mapsExclude c a b || mapsExclude c b a

theorem applicationsApart_sound {c : Semantics} {a b : Clause} (h : applicationsApart c a b = true)
    {vs : List GroundTerm} {σ τ : Subst} (ha : a.AppliesAt c σ vs) (hb : b.AppliesAt c τ vs) : False := by
  simp only [applicationsApart, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact injectionsExclude_sound h ha hb
  · exact injectionsExclude_sound h hb ha
  · exact guardsExclude_sound h ha hb
  · exact guardsExclude_sound h hb ha
  · exact mapsExclude_sound h ha hb
  · exact mapsExclude_sound h hb ha

end KCore.Det
