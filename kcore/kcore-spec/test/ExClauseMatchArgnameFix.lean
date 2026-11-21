/-
  The fixture e3-eq-exists-argname-fix-ml (`rule p(X) => #Exists X:Bool. (X #And {X #Equals true})`,
  p `[function]` over Bool, not `total`; e3-eq-exists-argname-ml with a body that fixes the binder):
  the owed fact its account names for p's clause, `MatchIndependent`, holds for every hook
  interpretation. Run from the package root: `lake env lean -j1 test/ExClauseMatchArgnameFix.lean`.

  The text is `f2-examples/e3-eq-exists-argname-fix-ml.kompile.kore`; its account prints
  `sentence 278: existentialClause, existsRenamedApart` and `function p, clause 0 at
  e3-eq-exists-argname-fix-ml.k:4: MatchIndependent open, existential VarX':Bool`. The argument X is
  outside the binder's scope, so the binder is another variable; from the sentence: p(x) is {true}
  at every x.

  The statements are on `defn`, the definition the reader gives for the text, each for every H:
  - `read`: the binder renamed apart from the argument, one clause `[X:Bool, X':Bool]`, `exs [1]`,
    `rhs X'`, `post X' = true`; `plainEx`: `clausePlainEx` admits it (Bool is confined).
  - `matchIndependent`: at every match, `post` at X' := w has the truth value `w = true`, so the
    instance at X' := true gives true and the other instance gives nothing: true is the clause's one
    result there (`resEx_some`, `resEx_true`), whatever X's value. The clause applies no symbol, so
    the same under every H.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 100000

open KCore KCore.Parse

/-! ## The clause's shape -/

namespace ExClauseMatch.ArgnameFixShape

open GroundTerm

variable {d : Semantics} {σ : Subst}

theorem lkSelf (i : Nat) (v : GroundTerm) (σ : Subst) : ((i, v) :: σ : Subst).lookup i = some v := by
  simp [List.lookup]

theorem lkNe {i j : Nat} (v : GroundTerm) (σ : Subst) (h : i ≠ j) :
    ((j, v) :: σ : Subst).lookup i = σ.lookup i := by
  have hb : (i == j) = false := by simp [h]
  simp [List.lookup, hb]

theorem sameResult_some {v w : GroundTerm} : sameResult (some v) (some w) = true ↔ v = w := by
  simp [sameResult, cmp_eq_iff]

theorem sameResult_self (v : GroundTerm) : sameResult (some v) (some v) = true := sameResult_some.mpr rfl

theorem holds_cast {n : Nat} {p : Cond} {b b' : Bool} (h : Holds d n σ p b) (e : b = b') : Holds d n σ p b' :=
  e ▸ h

theorem agree_set1 (σ : Subst) (w : GroundTerm) : AgreeOff [1] σ ((1, w) :: σ) := fun i hi =>
  lkNe w σ (fun h => hi (by rw [h]; exact List.mem_singleton_self _))

theorem sorted2 {a b : Srt} {x w : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some a)
    (h1 : σ.lookup 1 = some w) (hw : d.sortOf w = some b) : d.WellSorted [a, b] σ := by
  intro i s hs
  match i, hs with
  | 0, hs => cases hs; exact ⟨x, h0, hx⟩
  | 1, hs => cases hs; exact ⟨w, h1, hw⟩
  | i + 2, hs => simp at hs

/-- `p(X) => X'` with `exs = [X']` and `post := X' = true`, X and X' of Bool. -/
def clT : Clause :=
  { vars := [Srt.bool, Srt.bool], pats := [.var 0], req := none, rhs := .var 1, ens := none, exs := [1],
    post := .equals Srt.bool (.var 1) (.dv Srt.bool (.bool true)) }

def fnT (f : Sym) : Fn := { label := f, args := [Srt.bool], result := Srt.bool, clauses := [clT] }

/-- **`post` at X' := w has the truth value `w = true`.** -/
theorem post_holds {w : GroundTerm} (h1 : σ.lookup 1 = some w) :
    Holds d 2 σ clT.post (sameResult (some w) (some (bool true))) :=
  holds_cast (Holds.equals .var .dv) (by rw [h1]; rfl)

theorem post_inv {w : GroundTerm} (h1 : σ.lookup 1 = some w) {b : Bool} (h : Holds d 2 σ clT.post b) :
    b = sameResult (some w) (some (bool true)) := by
  cases h with
  | equals e1 e2 =>
    obtain rfl := EvalTerm.var_inv e1
    obtain rfl := EvalTerm.dv_inv e2
    rw [h1]; rfl

theorem exsFree_clT : clT.exsFree = [1] := rfl
theorem exs_clT : clT.exs ≠ [] := List.cons_ne_nil 1 []
theorem univ_clT : clT.univ = [0] := rfl

/-- **Every instance is decided and gives true or nothing.** -/
theorem inst_all (hw : d.WellSorted clT.vars σ) : InstIs d σ clT (some (bool true)) := by
  obtain ⟨w, h1, -⟩ := hw 1 Srt.bool rfl
  cases hb : sameResult (some w) (some (bool true)) with
  | true =>
    obtain rfl := sameResult_some.mp hb
    exact .gives (h1 ▸ .var) (fun _ ht => nomatch ht) (holds_cast (post_holds h1) hb)
  | false => exact .fails (post_holds h1) (.post (holds_cast (post_holds h1) hb))

/-- **true is a result of the clause at a match giving X a value of Bool.** -/
theorem resEx_some {x : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some Srt.bool) :
    clT.ResEx d σ (some (bool true)) :=
  .inl ⟨(1, bool true) :: σ, bool true, agree_set1 σ _,
    sorted2 ((lkNe _ _ (by decide)).trans h0) hx (lkSelf _ _ _) (rmS_sortOf_bool d true),
    ⟨lkSelf 1 (bool true) σ ▸ .var, (fun _ ht => nomatch ht),
      holds_cast (post_holds (lkSelf _ _ _)) (sameResult_self _)⟩,
    fun _ _ hw => inst_all hw, rfl⟩

/-- **A result of the clause at a match giving X a value of Bool is true**: the instance at
X' := true has `post` true and gives true alone, and a result agrees with every instance. -/
theorem resEx_true {x : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some Srt.bool)
    {r : Option GroundTerm} (h : clT.ResEx d σ r) : r = some (bool true) := by
  have hws := sorted2 (d := d) ((lkNe _ _ (by decide)).trans h0) hx (lkSelf 1 (bool true) σ)
    (rmS_sortOf_bool d true)
  have key : ∀ r, InstIs d ((1, bool true) :: σ) clT r → r = some (bool true) := fun r hi => by
    cases hi with
    | fails _ hf =>
      cases hf with
      | ens ht _ _ => cases ht
      | post hp =>
        have e := post_inv (lkSelf _ _ _) hp
        rw [sameResult_self] at e; cases e
      | rhs h => have e := EvalTerm.var_inv h; rw [lkSelf] at e; cases e
    | gives hrhs _ _ => have e := EvalTerm.var_inv hrhs; rw [lkSelf] at e; exact e
  rcases h with ⟨σ₁, v, -, -, -, hall, rfl⟩ | ⟨rfl, -, hall⟩
  · exact key _ (hall _ (agree_set1 σ _) hws)
  · exact absurd (key _ (hall _ (agree_set1 σ _) hws)) (by simp)

/-- The value of X at a match of the clause. -/
theorem match0 {vs : List GroundTerm} (ha : clT.AppliesAt d σ vs) :
    ∃ x, vs = [x] ∧ σ.lookup 0 = some x ∧ d.sortOf x = some Srt.bool := by
  obtain ⟨x, vs', rfl, hx, hs⟩ := PatVals.cons_inv ha.2.1
  obtain rfl : vs' = [] := by cases hs; rfl
  obtain ⟨v, hv0, hvs⟩ := ha.1 0 (by rw [univ_clT]; exact List.mem_singleton_self _) Srt.bool rfl
  obtain rfl := Option.some.inj (hv0.symm.trans (PatVal.var_inv hx))
  exact ⟨v, rfl, hv0, hvs⟩

/-- **The clause is match independent, in every semantics.** -/
theorem mi : MatchIndependent d clT := by
  refine ⟨fun vs σ σ' ha ha' _ _ _ _ _ => ?_, fun _ f fn vs σ _ _ hdec => ?_⟩
  · obtain ⟨x, rfl, h0, hx⟩ := match0 ha
    obtain ⟨x', hx', h0', -⟩ := match0 ha'
    cases hx'
    refine .inr fun r r' hr hr' => ?_
    rcases hr with ⟨he, -⟩ | ⟨-, hr⟩
    · exact absurd he exs_clT
    rcases hr' with ⟨he, -⟩ | ⟨-, hr'⟩
    · exact absurd he exs_clT
    rw [resEx_true h0 hx hr, resEx_true h0' hx hr']
  · obtain ⟨x, rfl, h0, hx⟩ := match0 hdec.1
    exact ⟨_, .inr ⟨exs_clT, resEx_some h0 hx⟩⟩

end ExClauseMatch.ArgnameFixShape

namespace ExClauseMatch.ArgnameFix

open GroundTerm ExClauseMatch.ArgnameFixShape

definition_of defn from "f2-examples/e3-eq-exists-argname-fix-ml.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

def fP : Sym := 384

/-- **The reading**: the text's one function is p, not `total`, with the one clause
`[X:Bool, X':Bool]`, `exs [1]`, `rhs X'`, `post X' = true`: the binder renamed apart from the
argument X. -/
theorem read : c.fns = [fnT fP] := by kernel_rfl

theorem names : c.symName fP = "Lblp" ∧ c.sortName Srt.bool = "Bool" := by decide +kernel

/-- Bool is confined: `clausePlainEx` admits the clause. -/
theorem plainEx : c.confined Srt.bool = true ∧ c.clausePlainEx clT = true := by decide +kernel

/-- The clauses whose match independence no decider confirms: p's, the one this file proves. -/
theorem match_named : c.matchObligationsL = [(fP, 0)] := by decide +kernel

/-- **The owed fact the package names for p's clause, `MatchIndependent`, holds, for every H.** -/
theorem matchIndependent (H : HookParams) : MatchIndependent (cH H) clT := mi

end ExClauseMatch.ArgnameFix
