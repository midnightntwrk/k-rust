import KcoreSpec.ModelEmptyInhabited
import KcoreSpec.SymbolicLemmas

/-! Coverage of unary scalar clauses at well-sorted values. -/
set_option autoImplicit false

namespace KCore.FallbackScalar

variable {c : Semantics}

private theorem sortedSingle {s : Srt} {v : GroundTerm} (hv : c.sortOf v = some s) :
    c.WellSorted [s] [(0, v)] := by
  intro i t ht
  cases i with
  | zero => cases ht; exact ⟨v, rfl, hv⟩
  | succ => simp at ht

private def comparisons : List Sym := [intLt, intLe, intGt, intGe, intEq, intNe]

private def rel (f : Sym) (o : Ordering) : Bool :=
  (f == intLt && o == .lt) || (f == intLe && o != .gt) ||
  (f == intGt && o == .gt) || (f == intGe && o != .lt) ||
  (f == intEq && o == .eq) || (f == intNe && o != .eq)

private theorem cmp_true {f : Sym} {x n : Int} (hf : f ∈ comparisons)
    (h : rel f (compare x n) = true) : hook f [int x, int n] = some (some (bool true)) := by
  simp only [comparisons, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases ho : compare x n <;> simp (config := {decide := true}) [rel, ho] at h
    all_goals first
      | rw [Int.compare_eq_lt] at ho
      | rw [Int.compare_eq_gt] at ho
      | rw [Int.compare_eq_eq] at ho
    all_goals simp only [Det.hook_intLt, Det.hook_intLe, Det.hook_intGt, Det.hook_intGe,
      Det.hook_intEq, Det.hook_intNe, int2, asInt, int, beq_self_eq_true, ite_true,
      Option.bind_some, Option.some.injEq, bool, GroundTerm.dv.injEq, Lit.bool.injEq,
      true_and, decide_eq_true_eq] <;> omega

private def intGuard (n : Int) (f : Sym) : Term := .app f [.var 0, .dv Srt.int (.int n)]

private theorem intGuard_result {f : Sym} {x n : Int} (hf : f ∈ comparisons)
    (hc : c.isCtor f = false) (hr : rel f (compare x n) = true) {r : Option GroundTerm}
    (he : EvalTerm c [(0, int x)] (intGuard n f) r) : r = some (bool true) := by
  have hh : isHook f = true := by
    have table : comparisons.all isHook = true := by decide
    exact List.all_eq_true.mp table f hf
  obtain ⟨rs, hs, hres, _⟩ := (EvalTerm.hook_iff hc hh).mp he
  obtain ⟨_, _, rfl, hx, ht⟩ := hs.cons_inv
  obtain ⟨_, _, rfl, hn, hnil⟩ := ht.cons_inv
  rw [EvalTerm.var_inv hx, EvalTerm.dv_inv hn, hnil.nil_inv] at hres
  exact Option.some.inj ((hres [int x, int n] rfl).symm.trans
    (c.hookRes_of_value (cmp_true hf hr)))

/-- A comparison with the pivot covers a whole side of it. An unconditional literal
or literal alias covers the pivot itself. -/
private def intRow (c : Semantics) (n : Int) (o : Ordering) (cl : Clause) : Bool :=
  cl.pre.isTop && (match cl.req with
    | some g => cl.vars == [Srt.int] && Term.beqList cl.pats [.var 0] &&
        comparisons.any fun f => !c.isCtor f && rel f o && Term.beq g (intGuard n f)
    | none => o == .eq &&
        ((cl.vars == [] && Term.beqList cl.pats [.dv Srt.int (.int n)]) ||
         (cl.vars == [Srt.int] && Term.beqList cl.pats [.as (.dv Srt.int (.int n)) 0])))

private theorem intRow_sound {cl : Clause} {n x : Int} (hv : c.sortOf (int x) = some Srt.int)
    (h : intRow c n (compare x n) cl = true) : ¬ Fails c [int x] cl := by
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  have ht := Cond.eq_top_of_isTop hp
  cases hreq : cl.req with
  | some g =>
    simp only [hreq, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hvars, hpat⟩, f, hf, ⟨hc, hr⟩, he⟩ := h
    have hs := (sortedSingle hv).at cl.leftVars
    have hm : PatVals c [(0, int x)] cl.pats [int x] := by
      rw [Det.Term.beqList_sound hpat]; exact .cons (.var rfl) .nil
    rintro ⟨fail⟩
    cases fail _ (hvars ▸ hs) hm with
    | intro hq ev bad =>
      rw [hreq] at hq
      cases hq
      rw [Det.Term.beq_sound he] at ev
      exact bad (intGuard_result hf hc hr ev)
    | pre p => rw [ht] at p; cases Holds.top_eq p
  | none =>
    simp only [hreq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Int.compare_eq_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · refine EmptyInh.not_fails_of (σ := []) hreq ht ?_ ?_
      · rw [h.1]; intro i _ s hi; simp at hi
      · rw [Det.Term.beqList_sound h.2]; exact .cons .dv .nil
    · refine EmptyInh.not_fails_of (σ := [(0, int x)]) hreq ht (h.1 ▸ (sortedSingle hv).at _) ?_
      rw [Det.Term.beqList_sound h.2]; exact .cons (.as .dv rfl) .nil

/-- Comparison constants are the candidate partitions of Int. -/
private def pivot? (cl : Clause) : Option Int := do
  let .app _ [.var 0, .dv Srt.int (.int n)] ← cl.req | none
  return n

/-- All three order cases at a common pivot have a clause that cannot fail. -/
def intCovered (c : Semantics) (fn : Fn) : Bool :=
  fn.args == [Srt.int] && c.shapesOK && (fn.clauses.filterMap pivot?).any fun n =>
    [Ordering.lt, .eq, .gt].all fun o => fn.clauses.any (intRow c n o)

theorem intCovered_sound {fn : Fn} (h : intCovered c fn = true)
    {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  simp only [intCovered, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hs⟩, n, _, hall⟩ := h
  rw [ha] at hvs
  obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
  obtain ⟨x, rfl⟩ := shape_int hs hv
  have hm : compare x n ∈ [Ordering.lt, .eq, .gt] := by cases compare x n <;> simp
  obtain ⟨cl, hc, hr⟩ := hall _ hm
  exact ⟨cl, hc, intRow_sound hv hr⟩

/-- Evaluate a Boolean literal, the sole argument, or its Boolean negations. -/
private def boolTerm (c : Semantics) (x : Bool) : Term → Option Bool
  | .dv Srt.bool (.bool b) => some b
  | .var 0 => some x
  | .app boolNot [t] => if c.isCtor boolNot then none else (!·) <$> boolTerm c x t
  | _ => none

private theorem boolTerm_sound {x b : Bool} {t : Term} {r : Option GroundTerm}
    (h : boolTerm c x t = some b) (he : EvalTerm c [(0, bool x)] t r) : r = some (bool b) := by
  unfold boolTerm at h
  split at h
  · cases h; exact he.dv_inv
  · cases h; exact he.var_inv
  · split at h
    · contradiction
    · obtain ⟨b', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rename_i hc
      obtain ⟨_, hs, hres, _⟩ := (EvalTerm.hook_iff (Bool.eq_false_iff.mpr hc) (by decide)).mp he
      obtain ⟨_, _, rfl, ht', hnil⟩ := hs.cons_inv
      rw [boolTerm_sound ht ht', hnil.nil_inv] at hres
      exact Option.some.inj ((hres [bool b'] rfl).symm.trans (c.hookRes_of_value (by cases b' <;> rfl)))
  · contradiction
termination_by t

/-- Evaluate quantifier-free Boolean premises at one argument. Unknown subformulas leave
the row unchecked. -/
private def boolPre (c : Semantics) (x : Bool) : Cond → Option Bool
  | .top => some true
  | .ceil _ t => (boolTerm c x t).map fun _ => true
  | .equals _ t u => (boolTerm c x t).bind fun a => (boolTerm c x u).map fun b => a == b
  | .and p q => (boolPre c x p).bind fun a => (boolPre c x q).map fun b => a && b
  | _ => none

private theorem boolPre_sound {x b : Bool} {p : Cond} {n : Nat} {r : Bool}
    (h : boolPre c x p = some b) (he : Holds c n [(0, bool x)] p r) : r = b := by
  cases he <;> simp only [boolPre, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at h
  case top => exact Option.some.inj h
  case ceil ev =>
    obtain ⟨b', ht, rfl⟩ := h
    rw [boolTerm_sound ht ev]; rfl
  case equals ev eu =>
    obtain ⟨a, ht, d, hu, eq⟩ := h
    rw [boolTerm_sound ht ev, boolTerm_sound hu eu]
    cases eq; cases a <;> cases d <;> rfl
  case and h₁ h₂ =>
    obtain ⟨a, hp, d, hq, eq⟩ := h
    rw [boolPre_sound hp h₁, boolPre_sound hq h₂]
    exact eq
termination_by p

private def boolRow (c : Semantics) (x : Bool) (cl : Clause) : Bool :=
  cl.vars == [Srt.bool] && Term.beqList cl.pats [.var 0] &&
    cl.req.all (fun t => boolTerm c x t == some true) && boolPre c x cl.pre == some true

private theorem boolRow_sound {cl : Clause} {x : Bool} (hv : c.sortOf (bool x) = some Srt.bool)
    (h : boolRow c x cl = true) : ¬ Fails c [bool x] cl := by
  simp only [boolRow, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true] at h
  obtain ⟨⟨⟨hs, hp⟩, hr⟩, hpre⟩ := h
  have hm : PatVals c [(0, bool x)] cl.pats [bool x] := by
    rw [Det.Term.beqList_sound hp]; exact .cons (.var rfl) .nil
  rintro ⟨fail⟩
  cases fail _ (hs ▸ (sortedSingle hv).at _) hm with
  | intro hreq ev bad => exact bad (boolTerm_sound (hr _ hreq) ev)
  | pre p => cases boolPre_sound hpre p

/-- Both Boolean arguments have a matching clause whose guard holds. -/
def boolCovered (c : Semantics) (fn : Fn) : Bool :=
  fn.args == [Srt.bool] && c.shapesOK && [false, true].all fun x => fn.clauses.any (boolRow c x)

theorem boolCovered_sound {fn : Fn} (h : boolCovered c fn = true)
    {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  obtain ⟨⟨ha, hs⟩, hall⟩ := (by simpa only [boolCovered, Bool.and_eq_true, beq_iff_eq] using h)
  rw [ha] at hvs
  obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
  obtain ⟨x, rfl⟩ := shape_bool hs hv
  obtain ⟨cl, hc, hrow⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x (by cases x <;> simp))
  exact ⟨cl, hc, boolRow_sound hv hrow⟩

end KCore.FallbackScalar
