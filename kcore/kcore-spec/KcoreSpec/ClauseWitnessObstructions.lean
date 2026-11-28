import KcoreSpec.ModelCons
import KcoreSpec.LazySound
import KcoreSpec.WitnessedGivers
import KcoreSpec.SortedCl

set_option autoImplicit false

namespace KCore

open Faithful

/-- A constructor sort without a generator has no ground value.
Sorted matching logic can still quantify over an element of that sort. -/
theorem no_ground_of_no_generators {c : Semantics} {s : Srt} (hg : genWf c = true)
    (hs : s ∈ consSorts c) (hempty : c.gens s = []) {v : GroundTerm} (hv : c.sortOf v = some s) :
    False := by
  have noGen : ∀ g, g ∈ c.gens s → False := by simp [hempty]
  rcases consSort_shape hg hs hv with ⟨f, vs, rfl⟩ | ⟨a, b, w, rfl⟩
  · rcases c.sortOf_ctor_iff.mp hv with ⟨k, hk, _, rfl⟩ | ⟨_, o, ho, _, _, rfl⟩ |
        ⟨_, _, k, hk, _, _, rfl⟩
    · exact noGen _ (gens_ctor (lookupSig_spec hk).1)
    · exact noGen _ (gens_of_ovl (List.mem_of_find?_eq_some ho))
    · obtain ⟨hm, hraw, _, _⟩ := c.lookupOpen_spec hk
      exact noGen _ (Model.gens_open hm hraw)
  · obtain ⟨hab, _, _, rfl⟩ := sortOf_inj.mp hv
    exact noGen _ (gens_inj hab)

/-- If every clause of a predicate either needs a value of an unrepresented sort or returns
literal false, only the rest could return true. A matching unconditional clause excludes it. -/
theorem predicate_not_true_of_no_ground {c : Semantics} {f : Sym} {fn : Fn} {vs : List GroundTerm}
    {s : Srt} (hfn : c.lookupFn f = some fn) (hempty : ∀ v, c.sortOf v ≠ some s)
    (hrows : ∀ cl ∈ fn.clauses, s ∈ cl.vars ∨ cl.rhs = .dv Srt.bool (.bool false))
    (hcover : ∃ cl ∈ fn.clauses, ¬ Fails c vs cl) :
    ¬ Eval c f vs (some (bool true)) := by
  have impossible : ∀ cl ∈ fn.clauses, ∀ σ, c.WellSorted cl.vars σ →
      ¬ EvalTerm c σ cl.rhs (some (bool true)) := by
    intro cl hm σ hσ hr
    rcases hrows cl hm with hs | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨v, _, hv⟩ := hσ j s hj
      exact hempty v hv
    · rw [he] at hr; cases hr
  intro he
  generalize hrval : some (bool true) = r at he
  cases he with
  | clause hf hm hσ _ _ _ _ _ hr _ _ | clauseEx hf hm hσ _ _ _ _ _ hr _ _ _ =>
    rw [hfn] at hf; cases hf
    exact impossible _ hm _ hσ (hrval ▸ hr)
  | ensFails | exNone => cases hrval
  | rest hf hnone =>
    rw [hfn] at hf; cases hf
    obtain ⟨cl, hm, ha⟩ := hcover
    exact ha (hnone _ hm)

/-- A guard `a ==Int b *Int H` has no ground witness when `b` does not divide `a`
and Int values have the integer literal shape.
`Clause.Refuted` would additionally require an entailment over all model elements of Int. -/
theorem Clause.not_witnessed_of_not_dvd {c : Semantics} {cl : Clause} {i : Nat} {a b : Int}
    (hr : cl.req = some (.app intEq [.dv Srt.int (.int a),
      .app intMul [.dv Srt.int (.int b), .var i]]))
    (hi : cl.vars[i]? = some Srt.int) (hs : c.shapesOK = true)
    (heq : c.isCtor intEq = false) (hmul : c.isCtor intMul = false) (hdiv : ¬ b ∣ a) :
    ¬ cl.Witnessed c := by
  intro hw
  obtain ⟨σ, hσ, hreq, _⟩ := hw.conds
  obtain ⟨v, hv, hsort⟩ := hσ i (Clause.req_condVars hr i (by simp [varOccs, varOccsList])) _ hi
  obtain ⟨n, rfl⟩ := shape_int hs hsort
  have hm : EvalTerm c σ (.app intMul [.dv Srt.int (.int b), .var i]) (some (int (b * n))) :=
    .hook hmul (by decide) (.cons .dv (.cons .var .nil))
      (fun vs h => by rw [hv] at h; cases h; exact Semantics.hookRes_of_value rfl)
      (fun h => by rw [hv] at h; cases h)
  have hne : a ≠ b * n := fun h => hdiv ⟨n, h⟩
  have he : EvalTerm c σ (.app intEq [.dv Srt.int (.int a),
      .app intMul [.dv Srt.int (.int b), .var i]]) (some (bool false)) := by
    refine .hook heq (by decide) (.cons .dv (.cons hm .nil)) (fun vs h => ?_) (fun h => by cases h)
    cases h
    apply Semantics.hookRes_of_value
    change some (some (bool (decide (a = b * n)))) = some (some (bool false))
    simp [hne]
  cases (hreq _ hr).2 _ he

end KCore
