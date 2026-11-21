/-
  The fixture e3-eq-exists-ml-in-or-fx (`rule fx(X) => X #Or (#Exists B:Bool. (B #And {B #Equals X}))`,
  fx `[function]` over Bool, not `total`; e3-eq-exists-ml-in-or's fx without its f): the owed fact
  its account names for fx's clause, `MatchIndependent`, holds for every hook interpretation. Run
  from the package root: `lake env lean -j1 test/ExClauseMatchInOrFx.lean`.

  The text is `f2-examples/e3-eq-exists-ml-in-or-fx.kompile.kore`; its account prints
  `function fx, clause 0 at e3-eq-exists-ml-in-or-fx.k:4: MatchIndependent open, existential VarB:Bool,
  Var'Hash'Or0:Bool`. From the sentence: fx(x) is {x}, by either alternative.

  The statements are on `defn`, the definition the reader gives for the text, each for every H:
  - `read`: the binder, of the confined Bool, moved over the `\or`, and the disjunction a fresh
    variable: `[X:Bool, B:Bool, #Or0:Bool]`, `exs [1, 2]`, `rhs #Or0`,
    `post (#Or0 ∈ X) ∨ ((#Or0 ∈ B) ∧ (B = X))`; `plainEx`: `clausePlainEx` admits it.
  - `matchIndependent`: two matches at one argument give X one value x, and every result of the
    clause there is x: the instance at B, #Or0 := x has `post` true and gives x alone, and a result
    agrees with every instance (`resEx_x`); at a match where the clause decides, x is a result: that
    instance gives x and every other instance has `post` false (it gives nothing), so every
    instance gives x or nothing (`inst_all`). The clause applies no symbol, so the same under every H.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 100000

open KCore KCore.Parse

/-! ## The clause's shape -/

namespace ExClauseMatch.InOrFxShape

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

theorem agree_set12 (σ : Subst) (w1 w2 : GroundTerm) : AgreeOff [1, 2] σ ((2, w2) :: (1, w1) :: σ) := fun i hi => by
  have h1 : i ≠ 1 := fun h => hi (by rw [h]; decide)
  have h2 : i ≠ 2 := fun h => hi (by rw [h]; decide)
  rw [lkNe _ _ h2, lkNe _ _ h1]

theorem sorted3 {a b e : Srt} {x w1 w2 : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some a)
    (h1 : σ.lookup 1 = some w1) (hw1 : d.sortOf w1 = some b) (h2 : σ.lookup 2 = some w2)
    (hw2 : d.sortOf w2 = some e) : d.WellSorted [a, b, e] σ := by
  intro i s hs
  match i, hs with
  | 0, hs => cases hs; exact ⟨x, h0, hx⟩
  | 1, hs => cases hs; exact ⟨w1, h1, hw1⟩
  | 2, hs => cases hs; exact ⟨w2, h2, hw2⟩
  | i + 3, hs => simp at hs

/-- `f(X) => Z` with `exs = [B, Z]` and `post := (Z ∈ X) ∨ ((Z ∈ B) ∧ (B = X))`, the three
variables of the sort s. -/
def clX (s : Srt) : Clause :=
  { vars := [s, s, s], pats := [.var 0], req := none, rhs := .var 2, ens := none, exs := [1, 2],
    post := .or (.mem s (.var 2) (.var 0)) (.and (.mem s (.var 2) (.var 1)) (.equals s (.var 1) (.var 0))) }

def fnX (f : Sym) (s : Srt) : Fn := { label := f, args := [s], result := s, clauses := [clX s] }

section Shape

variable {s : Srt} {x : GroundTerm}

/-- The truth value of `post` where X has the value x, B the value w1 and Z the value w2. -/
def postVal (x w1 w2 : GroundTerm) : Bool :=
  sameResult (some w2) (some x) || (sameResult (some w2) (some w1) && sameResult (some w1) (some x))

theorem post_holds {w1 w2 : GroundTerm} (h0 : σ.lookup 0 = some x) (h1 : σ.lookup 1 = some w1)
    (h2 : σ.lookup 2 = some w2) : Holds d 3 σ (clX s).post (postVal x w1 w2) :=
  holds_cast (Holds.or (Holds.mem .var .var) (Holds.and (Holds.mem .var .var) (Holds.equals .var .var)))
    (by rw [h0, h1, h2]; rfl)

theorem post_inv {w1 w2 : GroundTerm} (h0 : σ.lookup 0 = some x) (h1 : σ.lookup 1 = some w1)
    (h2 : σ.lookup 2 = some w2) {b : Bool} (h : Holds d 3 σ (clX s).post b) : b = postVal x w1 w2 := by
  cases h with
  | or h h' =>
    cases h with
    | mem a2 a0 =>
      cases h' with
      | and hm he =>
        cases hm with
        | mem c2 c1 =>
          cases he with
          | equals e1 e0 =>
            obtain rfl := EvalTerm.var_inv a2
            obtain rfl := EvalTerm.var_inv a0
            obtain rfl := EvalTerm.var_inv c2
            obtain rfl := EvalTerm.var_inv c1
            obtain rfl := EvalTerm.var_inv e1
            obtain rfl := EvalTerm.var_inv e0
            rw [h0, h1, h2]; rfl

theorem postVal_x (x w1 : GroundTerm) : postVal x w1 x = true := by simp [postVal, sameResult_self]

/-- `post` is true exactly where Z is x. -/
theorem postVal_same {x w1 w2 : GroundTerm} (h : postVal x w1 w2 = true) : w2 = x := by
  simp only [postVal, Bool.or_eq_true, Bool.and_eq_true, sameResult_some] at h
  rcases h with h | ⟨h, h'⟩
  · exact h
  · exact h.trans h'

theorem exsFree_clX : (clX s).exsFree = [1, 2] := rfl
theorem exs_clX : (clX s).exs ≠ [] := List.cons_ne_nil 1 [2]
theorem univ_clX : (clX s).univ = [0] := rfl

theorem agree_x {σ' : Subst} (h : AgreeOff (clX s).exsFree σ σ') : σ'.lookup 0 = σ.lookup 0 :=
  h 0 (by rw [exsFree_clX]; decide)

/-- σ with B and Z given the value w. -/
def set12 (σ : Subst) (w : GroundTerm) : Subst := (2, w) :: (1, w) :: σ

theorem set12_0 (h0 : σ.lookup 0 = some x) (w : GroundTerm) : (set12 σ w).lookup 0 = some x :=
  (lkNe _ _ (by decide)).trans ((lkNe _ _ (by decide)).trans h0)
theorem set12_1 (σ : Subst) (w : GroundTerm) : (set12 σ w).lookup 1 = some w :=
  (lkNe _ _ (by decide)).trans (lkSelf _ _ _)
theorem set12_2 (σ : Subst) (w : GroundTerm) : (set12 σ w).lookup 2 = some w := lkSelf _ _ _
theorem set12_sorted (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some s) {w : GroundTerm}
    (hw : d.sortOf w = some s) : d.WellSorted (clX s).vars (set12 σ w) :=
  sorted3 (set12_0 h0 w) hx (set12_1 σ w) hw (set12_2 σ w) hw

/-- An instance at which Z has the value w2 and `post` is true gives w2. -/
theorem inst_eq {σ' : Subst} {w1 w2 : GroundTerm} {r : Option GroundTerm}
    (h0 : σ'.lookup 0 = some x) (h1 : σ'.lookup 1 = some w1) (h2 : σ'.lookup 2 = some w2)
    (hv : postVal x w1 w2 = true) (h : InstIs d σ' (clX s) r) : r = some w2 := by
  cases h with
  | fails _ hf =>
    cases hf with
    | ens ht' _ _ => cases ht'
    | post hp =>
      have e := post_inv h0 h1 h2 hp
      rw [hv] at e; cases e
    | rhs h => have e := EvalTerm.var_inv h; rw [h2] at e; cases e
  | gives hrhs _ _ =>
    have e := EvalTerm.var_inv hrhs
    rw [h2] at e; exact e

/-- **Every instance is decided and gives x or nothing.** -/
theorem inst_all (h0 : σ.lookup 0 = some x) (hw : d.WellSorted (clX s).vars σ) :
    InstIs d σ (clX s) (some x) := by
  obtain ⟨w1, h1, -⟩ := hw 1 s rfl
  obtain ⟨w2, h2, -⟩ := hw 2 s rfl
  cases hb : postVal x w1 w2 with
  | true =>
    obtain rfl := postVal_same hb
    exact .gives (h2 ▸ .var) (fun _ ht => nomatch ht) (holds_cast (post_holds h0 h1 h2) hb)
  | false => exact .fails (post_holds h0 h1 h2) (.post (holds_cast (post_holds h0 h1 h2) hb))

/-- **x is a result of the clause at a match giving X the value x.** -/
theorem resEx_some (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some s) : (clX s).ResEx d σ (some x) :=
  .inl ⟨set12 σ x, x, agree_set12 σ x x, set12_sorted h0 hx hx,
    ⟨set12_2 σ x ▸ .var, (fun _ ht => nomatch ht),
      holds_cast (post_holds (set12_0 h0 x) (set12_1 σ x) (set12_2 σ x)) (postVal_x x x)⟩,
    fun _ ha hw => inst_all ((agree_x ha).trans h0) hw, rfl⟩

/-- **A result of the clause at a match giving X the value x is x.** -/
theorem resEx_x (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some s) {r : Option GroundTerm}
    (h : (clX s).ResEx d σ r) : r = some x := by
  have key : ∀ r, InstIs d (set12 σ x) (clX s) r → r = some x := fun r hi =>
    inst_eq (set12_0 h0 x) (set12_1 σ x) (set12_2 σ x) (postVal_x x x) hi
  rcases h with ⟨σ₁, v, -, -, -, hall, rfl⟩ | ⟨rfl, -, hall⟩
  · exact key _ (hall _ (agree_set12 σ x x) (set12_sorted h0 hx hx))
  · exact absurd (key _ (hall _ (agree_set12 σ x x) (set12_sorted h0 hx hx))) (by simp)

/-- The value of X at a match of the clause. -/
theorem match0 {vs : List GroundTerm} (ha : (clX s).AppliesAt d σ vs) :
    ∃ x, vs = [x] ∧ σ.lookup 0 = some x ∧ d.sortOf x = some s := by
  obtain ⟨x, vs', rfl, hx, hs⟩ := PatVals.cons_inv ha.2.1
  obtain rfl : vs' = [] := by cases hs; rfl
  obtain ⟨v, hv0, hvs⟩ := ha.1 0 (by rw [univ_clX]; exact List.mem_singleton_self _) s rfl
  obtain rfl := Option.some.inj (hv0.symm.trans (PatVal.var_inv hx))
  exact ⟨v, rfl, hv0, hvs⟩

/-- **The clause is match independent, in every semantics.** -/
theorem mi : MatchIndependent d (clX s) := by
  refine ⟨fun vs σ σ' ha ha' _ _ _ _ _ => ?_, fun _ f fn vs σ _ _ hdec => ?_⟩
  · obtain ⟨x, rfl, h0, hx⟩ := match0 ha
    obtain ⟨x', hx', h0', -⟩ := match0 ha'
    cases hx'
    refine .inr fun r r' hr hr' => ?_
    rcases hr with ⟨he, -⟩ | ⟨-, hr⟩
    · exact absurd he exs_clX
    rcases hr' with ⟨he, -⟩ | ⟨-, hr'⟩
    · exact absurd he exs_clX
    rw [resEx_x h0 hx hr, resEx_x h0' hx hr']
  · obtain ⟨x, rfl, h0, hx⟩ := match0 hdec.1
    exact ⟨_, .inr ⟨exs_clX, resEx_some h0 hx⟩⟩

end Shape

end ExClauseMatch.InOrFxShape

namespace ExClauseMatch.InOrFx

open GroundTerm ExClauseMatch.InOrFxShape

definition_of defn from "f2-examples/e3-eq-exists-ml-in-or-fx.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

def fX : Sym := 384

/-- **The reading**: the text's one function is fx, not `total`, with the one clause
`[X:Bool, B:Bool, #Or0:Bool]`, `exs [1, 2]`, `rhs #Or0`, `post (#Or0 ∈ X) ∨ ((#Or0 ∈ B) ∧ (B = X))`:
the binder moved over the `\or`. -/
theorem read : c.fns = [fnX fX Srt.bool] := by kernel_rfl

theorem names : c.symName fX = "Lblfx" ∧ c.sortName Srt.bool = "Bool" := by decide +kernel

/-- Bool is confined: `clausePlainEx` admits the clause. -/
theorem plainEx : c.confined Srt.bool = true ∧ c.clausePlainEx (clX Srt.bool) = true := by decide +kernel

/-- The clauses whose match independence no decider confirms: fx's, the one this file proves. -/
theorem match_named : c.matchObligationsL = [(fX, 0)] := by decide +kernel

/-- **The owed fact the package names for fx's clause, `MatchIndependent`, holds, for every H.** -/
theorem matchIndependent (H : HookParams) : MatchIndependent (cH H) (clX Srt.bool) := mi

end ExClauseMatch.InOrFx
