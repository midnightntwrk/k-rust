/-
  The fixture e3-eq-exists-ml-in-or-int-zero
  (`rule f(X) => X #Or (#Exists B:Int. (B #And {B #Equals X +Int 0}))`, f `[function]` over Int, not
  `total`; e3-eq-exists-ml-in-or-int with `X +Int 0` for `X +Int 1`): the owed fact its account names
  for f's clause, `MatchIndependent`, holds for every hook interpretation. Run from the package root:
  `lake env lean -j1 test/ExClauseMatchInOrIntZero.lean`.

  The text is `f2-examples/e3-eq-exists-ml-in-or-int-zero.kompile.kore`; its account prints
  `function f, clause 0 at e3-eq-exists-ml-in-or-int-zero.k:4: MatchIndependent open, existential
  Var'Hash'Or0:Int`. From the sentence: f(n) is {n}, by either alternative, n +Int 0 being n.

  The statements are on `defn`, the definition the reader gives for the text, each for every H:
  - `read`: the binder, of Int (not confined), kept in its alternative and read as `Cond.ex`, the
    disjunction a fresh variable: `[X:Int, #Or0:Int]`, `exs [1]`, `rhs #Or0`,
    `post (#Or0 ∈ X) ∨ ∃B:Int. ((#Or0 ∈ B) ∧ (B = X +Int 0))`; `plainEx`: `clausePlainEx` admits it.
    (A term that is the variable X itself would be read otherwise: the reader takes `∃B. (B ∧ B = X)`
    to be X's element, and the binder is gone; `X +Int 0` keeps it.)
  - `matchIndependent`: at a match giving X the value n, `post` at #Or0 := w has the truth value
    `w = n` (the first alternative; the second holds at B := n +Int 0, the registry's value of `_+Int_`
    at two values of Int, which is no silent point, so the same under every H, and only there), so
    the instance at #Or0 := n gives n and every other instance gives nothing: n is the clause's one
    result there (`resEx_some`, `resEx_n`), and two matches at one argument give X one value.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 100000

open KCore KCore.Parse

/-! ## The clause's shape -/

namespace ExClauseMatch.InOrIntZeroShape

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

/-- The term the binder is equated with, `X +Int 0`. -/
def tZ : Term := .app intAdd [.var 0, .dv Srt.int (.int 0)]

/-- `f(X) => Z` with `exs = [Z]` and `post := (Z ∈ X) ∨ ∃B:Int. ((Z ∈ B) ∧ (B = X +Int 0))`; the
binder B is the index 2, bound in its alternative. -/
def clZ : Clause :=
  { vars := [Srt.int, Srt.int], pats := [.var 0], req := none, rhs := .var 1, ens := none, exs := [1],
    post := .or (.mem Srt.int (.var 1) (.var 0))
      (.ex Srt.int (.and (.mem Srt.int (.var 1) (.var 2)) (.equals Srt.int (.var 2) tZ))) }

def fnZ (f : Sym) : Fn := { label := f, args := [Srt.int], result := Srt.int, clauses := [clZ] }

theorem addHook : isHook intAdd = true := by decide +kernel

/-- `_+Int_` at two values of Int, under every interpretation (the sum of the two integers). -/
theorem hookZ (n : Int) : d.hookRes intAdd [int n, int 0] = some (some (int (n + 0))) :=
  Semantics.hookRes_of_value rfl

/-- `X +Int 0` where X is n: n + 0. -/
theorem tZ_ev (hc : d.isCtor intAdd = false) {n : Int} (h0 : σ.lookup 0 = some (int n)) :
    EvalTerm d σ tZ (some (int (n + 0))) :=
  .hook hc addHook (rs := [σ.lookup 0, some (int 0)]) (.cons .var (.cons .dv .nil))
    (fun vs hvs => by rw [h0] at hvs; cases hvs; exact hookZ n)
    (fun hn => by rw [h0] at hn; cases hn)

/-- σ with the binder's index given the value y of Int. -/
theorem extends_y (σ : Subst) {y : GroundTerm} (hy : d.sortOf y = some Srt.int) :
    Extends d 2 [Srt.int] σ ((2, y) :: σ) :=
  ⟨fun _ hi => lkNe y σ (Nat.ne_of_lt hi), fun j s' hj => by
    match j, hj with
    | 0, hj => cases hj; exact ⟨y, lkSelf _ _ _, hy⟩
    | j + 1, hj => simp at hj⟩

/-- The truth value of the second alternative's body at σ'. -/
def gZ (n : Int) (σ' : Subst) : Bool :=
  ((σ'.lookup 1).isSome && sameResult (σ'.lookup 1) (σ'.lookup 2)) && sameResult (σ'.lookup 2) (some (int (n + 0)))

/-- **`post` at X := n and #Or0 := w has the truth value `w = n`** (each alternative's). -/
theorem post_holds (hc : d.isCtor intAdd = false) {n : Int} {w : GroundTerm} (h0 : σ.lookup 0 = some (int n))
    (h1 : σ.lookup 1 = some w) :
    Holds d 2 σ clZ.post (sameResult (some w) (some (int n)) || sameResult (some w) (some (int n))) := by
  have hex : Holds d 2 σ (.ex Srt.int (.and (.mem Srt.int (.var 1) (.var 2)) (.equals Srt.int (.var 2) tZ)))
      (sameResult (some w) (some (int n))) := by
    refine Holds.ex (gZ n) (fun σ' he => holds_cast (Holds.and (Holds.mem .var .var)
      (Holds.equals .var (tZ_ev hc ((he.1 0 (by decide)).trans h0)))) rfl) ⟨fun h => ?_, fun ⟨σ', he, hg⟩ => ?_⟩
    · have hw : w = int n := sameResult_some.mp h
      refine ⟨(2, int n) :: σ, extends_y σ (rmS_sortOf_int d n), ?_⟩
      unfold gZ
      rw [lkNe _ _ (by decide : (1 : Nat) ≠ 2), lkSelf, h1, hw, Int.add_zero]
      simp [sameResult_self]
    · have l1 : σ'.lookup 1 = some w := (he.1 1 (by decide)).trans h1
      unfold gZ at hg
      rw [l1, Int.add_zero] at hg
      cases h2 : σ'.lookup 2 with
      | none => rw [h2] at hg; simp [sameResult] at hg
      | some v =>
        rw [h2] at hg
        simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, sameResult_some] at hg
        exact sameResult_some.mpr (hg.1.trans hg.2)
  exact holds_cast (Holds.or (Holds.mem .var .var) hex) (by rw [h0, h1]; rfl)

/-- Where #Or0 is X's value, `post` has no truth value but true: its first alternative holds. -/
theorem post_at_x {x : GroundTerm} (h0 : σ.lookup 0 = some x) (h1 : σ.lookup 1 = some x) {b : Bool}
    (h : Holds d 2 σ clZ.post b) : b = true := by
  cases h with
  | or h h' =>
    cases h with
    | mem a1 a0 =>
      obtain rfl := EvalTerm.var_inv a1
      obtain rfl := EvalTerm.var_inv a0
      rw [h0, h1]; simp [sameResult_self]

theorem exsFree_clZ : clZ.exsFree = [1] := rfl
theorem exs_clZ : clZ.exs ≠ [] := List.cons_ne_nil 1 []
theorem univ_clZ : clZ.univ = [0] := rfl

/-- **Every instance is decided and gives n or nothing.** -/
theorem inst_all (hc : d.isCtor intAdd = false) {n : Int} (h0 : σ.lookup 0 = some (int n))
    (hw : d.WellSorted clZ.vars σ) : InstIs d σ clZ (some (int n)) := by
  obtain ⟨w, h1, -⟩ := hw 1 Srt.int rfl
  cases hb : sameResult (some w) (some (int n)) with
  | true =>
    obtain rfl := sameResult_some.mp hb
    exact .gives (h1 ▸ .var) (fun _ ht => nomatch ht) (holds_cast (post_holds hc h0 h1) (by rw [hb]; rfl))
  | false => exact .fails (post_holds hc h0 h1) (.post (holds_cast (post_holds hc h0 h1) (by rw [hb]; rfl)))

/-- **n is a result of the clause at a match giving X the value n.** -/
theorem resEx_some (hc : d.isCtor intAdd = false) {n : Int} (h0 : σ.lookup 0 = some (int n)) :
    clZ.ResEx d σ (some (int n)) :=
  have h0' : ((1, int n) :: σ : Subst).lookup 0 = some (int n) := (lkNe _ _ (by decide)).trans h0
  .inl ⟨(1, int n) :: σ, int n, agree_set1 σ _,
    sorted2 h0' (rmS_sortOf_int d n) (lkSelf _ _ _) (rmS_sortOf_int d n),
    ⟨lkSelf 1 (int n) σ ▸ .var, (fun _ ht => nomatch ht),
      holds_cast (post_holds hc h0' (lkSelf _ _ _)) (by simp [sameResult_self])⟩,
    fun _ ha hw => inst_all hc ((ha 0 (by rw [exsFree_clZ]; decide)).trans h0) hw, rfl⟩

/-- **A result of the clause at a match giving X the value n is n**: the instance at #Or0 := n has
`post` true and gives n alone, and a result agrees with every instance. -/
theorem resEx_n {n : Int} (h0 : σ.lookup 0 = some (int n)) {r : Option GroundTerm} (h : clZ.ResEx d σ r) :
    r = some (int n) := by
  have h0' : ((1, int n) :: σ : Subst).lookup 0 = some (int n) := (lkNe _ _ (by decide)).trans h0
  have hws := sorted2 (d := d) h0' (rmS_sortOf_int d n) (lkSelf _ _ _) (rmS_sortOf_int d n)
  have key : ∀ r, InstIs d ((1, int n) :: σ) clZ r → r = some (int n) := fun r hi => by
    cases hi with
    | fails _ hf =>
      cases hf with
      | ens ht _ _ => cases ht
      | post hp => cases post_at_x h0' (lkSelf _ _ _) hp
      | rhs h => have e := EvalTerm.var_inv h; rw [lkSelf] at e; cases e
    | gives hrhs _ _ => have e := EvalTerm.var_inv hrhs; rw [lkSelf] at e; exact e
  rcases h with ⟨σ₁, v, -, -, -, hall, rfl⟩ | ⟨rfl, -, hall⟩
  · exact key _ (hall _ (agree_set1 σ _) hws)
  · exact absurd (key _ (hall _ (agree_set1 σ _) hws)) (by simp)

/-- The value of X at a match of the clause. -/
theorem match0 {vs : List GroundTerm} (ha : clZ.AppliesAt d σ vs) :
    ∃ x, vs = [x] ∧ σ.lookup 0 = some x ∧ d.sortOf x = some Srt.int := by
  obtain ⟨x, vs', rfl, hx, hs⟩ := PatVals.cons_inv ha.2.1
  obtain rfl : vs' = [] := by cases hs; rfl
  obtain ⟨v, hv0, hvs⟩ := ha.1 0 (by rw [univ_clZ]; exact List.mem_singleton_self _) Srt.int rfl
  obtain rfl := Option.some.inj (hv0.symm.trans (PatVal.var_inv hx))
  exact ⟨v, rfl, hv0, hvs⟩

/-- **The clause is match independent**, in a semantics where `_+Int_` is the hook and each value of
Int is an integer literal. -/
theorem mi (hc : d.isCtor intAdd = false) (hshape : ∀ {v : GroundTerm}, d.sortOf v = some Srt.int → ∃ n, v = int n) :
    MatchIndependent d clZ := by
  refine ⟨fun vs σ σ' ha ha' _ _ _ _ _ => ?_, fun _ f fn vs σ _ _ hdec => ?_⟩
  · obtain ⟨x, rfl, h0, hx⟩ := match0 ha
    obtain ⟨x', hx', h0', -⟩ := match0 ha'
    cases hx'
    obtain ⟨n, rfl⟩ := hshape hx
    refine .inr fun r r' hr hr' => ?_
    rcases hr with ⟨he, -⟩ | ⟨-, hr⟩
    · exact absurd he exs_clZ
    rcases hr' with ⟨he, -⟩ | ⟨-, hr'⟩
    · exact absurd he exs_clZ
    rw [resEx_n h0 hr, resEx_n h0' hr']
  · obtain ⟨x, rfl, h0, hx⟩ := match0 hdec.1
    obtain ⟨n, rfl⟩ := hshape hx
    exact ⟨_, .inr ⟨exs_clZ, resEx_some hc h0⟩⟩

end ExClauseMatch.InOrIntZeroShape

namespace ExClauseMatch.InOrIntZero

open GroundTerm ExClauseMatch.InOrIntZeroShape

definition_of defn from "f2-examples/e3-eq-exists-ml-in-or-int-zero.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

def fF : Sym := 384

/-- **The reading**: the text's one function is f, not `total`, with the one clause
`[X:Int, #Or0:Int]`, `exs [1]`, `rhs #Or0`, `post (#Or0 ∈ X) ∨ ∃B:Int. ((#Or0 ∈ B) ∧ (B = X +Int 0))`:
the binder kept in its alternative. -/
theorem read : c.fns = [fnZ fF] := by kernel_rfl

theorem names : c.symName fF = "Lblf" ∧ c.symName intAdd = "Lbl'UndsPlus'Int'Unds'" ∧
    c.sortName Srt.int = "Int" := by decide +kernel

/-- Int is not confined; each alternative fixes #Or0 (the second by the binder, which its body
equates with a term over X): `clausePlainEx` admits the clause. -/
theorem plainEx : c.confined Srt.int = false ∧ c.clausePlainEx clZ = true := by decide +kernel

/-- The clauses whose match independence no decider confirms: f's, the one this file proves. -/
theorem match_named : c.matchObligationsL = [(fF, 0)] := by decide +kernel

theorem notCtor : c.isCtor intAdd = false := by decide +kernel
theorem shapes : c.shapesOK = true := by decide_cheap

/-- **The owed fact the package names for f's clause, `MatchIndependent`, holds, for every H.** -/
theorem matchIndependent (H : HookParams) : MatchIndependent (cH H) clZ :=
  mi (d := cH H) notCtor (fun h => shape_int (c := cH H) shapes h)

end ExClauseMatch.InOrIntZero
