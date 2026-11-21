/-
  The fixture e3-eq-exists-nested-fix-ml
  (`rule f(X) => #Exists B:Bool. (notBool(#Exists C:Bool. (C #And {C #Equals B})) #And {B #Equals X})`,
  f `[function]` over Bool, not `total`; e3-eq-exists-nested-ml with the conjunct `{B #Equals X}`):
  the owed fact its account names for f's clause, `MatchIndependent`, holds for every hook
  interpretation. Run from the package root: `lake env lean -j1 test/ExClauseMatchNestedFix.lean`.

  The text is `f2-examples/e3-eq-exists-nested-fix-ml.kompile.kore`; its account prints
  `sentence 245: existentialClause` and `function f, clause 0 at e3-eq-exists-nested-fix-ml.k:4:
  MatchIndependent open, existential VarB:Bool`. The inner binder is, at every valuation, the one
  element B denotes, so the right side is `∃B:Bool. (notBool(B) ∧ {B = X})`; from the sentence:
  f(x) is {notBool x}.

  The statements are on `defn`, the definition the reader gives for the text, each for every H:
  - `read`: one clause `[X:Bool, B:Bool]`, `exs [1]`, `rhs notBool(B)`, `post B = X`; `plainEx`:
    `clausePlainEx` admits it (Bool is confined).
  - `matchIndependent`: at a match giving X the value b, `post` at B := w has the truth value
    `w = b`, so the instance at B := b gives `notBool b` (the registry's value at a value of Bool,
    which is no silent point, so the same under every H) and the other instance gives nothing:
    `notBool b` is the clause's one result there (`resEx_some`, `resEx_not`).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 100000

open KCore KCore.Parse

/-! ## The clause's shape -/

namespace ExClauseMatch.NestedFixShape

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

/-- An application of an interpreted hooked symbol has the value `hookRes` gives at its arguments'
results, and none where an argument has none. -/
theorem hook_inv {f : Sym} {ts : List Term} {r : Option GroundTerm} (hc : d.isCtor f = false)
    (hk : isHook f = true) (h : EvalTerm d σ (.app f ts) r) :
    ∃ rs, EvalTerms d σ ts rs ∧ (∀ vs, allSome rs = some vs → d.hookRes f vs = some r) ∧
      (allSome rs = none → r = none) := by
  generalize ht : Term.app f ts = t at h
  cases h with
  | hook _ _ hts hh hund => cases ht; exact ⟨_, hts, hh, hund⟩
  | ctor h _ => cases ht; rw [hc] at h; cases h
  | param _ h _ _ _ => cases ht; rw [hk] at h; cases h
  | call _ h _ _ _ _ => cases ht; rw [hk] at h; cases h
  | callUndef _ h _ _ _ => cases ht; rw [hk] at h; cases h
  | ovl _ ho _ _ => cases ht; rw [(d.isOvl_parts ho).2.1] at hk; cases hk
  | ovlFn _ ho _ _ _ _ _ => cases ht; rw [(d.isOvl_parts ho).2.1] at hk; cases hk
  | _ => cases ht

/-- `f(X) => notBool(B)` with `exs = [B]` and `post := B = X`, X and B of Bool. -/
def clN : Clause :=
  { vars := [Srt.bool, Srt.bool], pats := [.var 0], req := none, rhs := .app boolNot [.var 1], ens := none,
    exs := [1], post := .equals Srt.bool (.var 1) (.var 0) }

def fnN (f : Sym) : Fn := { label := f, args := [Srt.bool], result := Srt.bool, clauses := [clN] }

theorem notHook : isHook boolNot = true := by decide +kernel

/-- `notBool` at a value of Bool, under every interpretation. -/
theorem hookNot (b : Bool) : d.hookRes boolNot [bool b] = some (some (bool (!b))) :=
  Semantics.hookRes_of_value (by cases b <;> decide +kernel)

/-- `notBool(B)` where B is b: `!b`. -/
theorem rhs_ev (hc : d.isCtor boolNot = false) {b : Bool} (h1 : σ.lookup 1 = some (bool b)) :
    EvalTerm d σ clN.rhs (some (bool (!b))) :=
  .hook hc notHook (rs := [σ.lookup 1]) (.cons .var .nil)
    (fun vs hvs => by rw [h1] at hvs; cases hvs; exact hookNot b)
    (fun hn => by rw [h1] at hn; cases hn)

/-- `notBool(B)` where B is b has no other result. -/
theorem rhs_inv (hc : d.isCtor boolNot = false) {b : Bool} (h1 : σ.lookup 1 = some (bool b))
    {r : Option GroundTerm} (h : EvalTerm d σ clN.rhs r) : r = some (bool (!b)) := by
  obtain ⟨rs, hts, hh, -⟩ := hook_inv hc notHook h
  obtain ⟨r0, rs', rfl, h1', hs⟩ := EvalTerms.cons_inv hts
  obtain rfl := EvalTerms.nil_inv hs
  obtain rfl := EvalTerm.var_inv h1'
  have := hh [bool b] (by rw [h1]; rfl)
  rw [hookNot] at this
  exact (Option.some.inj this).symm

/-- **`post` at X := x and B := w has the truth value `w = x`.** -/
theorem post_holds {x w : GroundTerm} (h0 : σ.lookup 0 = some x) (h1 : σ.lookup 1 = some w) :
    Holds d 2 σ clN.post (sameResult (some w) (some x)) :=
  holds_cast (Holds.equals .var .var) (by rw [h0, h1])

theorem post_inv {x w : GroundTerm} (h0 : σ.lookup 0 = some x) (h1 : σ.lookup 1 = some w) {b : Bool}
    (h : Holds d 2 σ clN.post b) : b = sameResult (some w) (some x) := by
  cases h with
  | equals e1 e0 =>
    obtain rfl := EvalTerm.var_inv e1
    obtain rfl := EvalTerm.var_inv e0
    rw [h0, h1]

theorem exsFree_clN : clN.exsFree = [1] := rfl
theorem exs_clN : clN.exs ≠ [] := List.cons_ne_nil 1 []
theorem univ_clN : clN.univ = [0] := rfl

/-- **Every instance is decided and gives `notBool b` or nothing**, X being b. -/
theorem inst_all (hc : d.isCtor boolNot = false) {b : Bool} (h0 : σ.lookup 0 = some (bool b))
    (hw : d.WellSorted clN.vars σ) : InstIs d σ clN (some (bool (!b))) := by
  obtain ⟨w, h1, -⟩ := hw 1 Srt.bool rfl
  cases hb : sameResult (some w) (some (bool b)) with
  | true =>
    obtain rfl := sameResult_some.mp hb
    exact .gives (rhs_ev hc h1) (fun _ ht => nomatch ht) (holds_cast (post_holds h0 h1) hb)
  | false => exact .fails (post_holds h0 h1) (.post (holds_cast (post_holds h0 h1) hb))

/-- **`notBool b` is a result of the clause at a match giving X the value b.** -/
theorem resEx_some (hc : d.isCtor boolNot = false) {b : Bool} (h0 : σ.lookup 0 = some (bool b)) :
    clN.ResEx d σ (some (bool (!b))) :=
  have h0' : ((1, bool b) :: σ : Subst).lookup 0 = some (bool b) := (lkNe _ _ (by decide)).trans h0
  .inl ⟨(1, bool b) :: σ, bool (!b), agree_set1 σ _,
    sorted2 h0' (rmS_sortOf_bool d b) (lkSelf _ _ _) (rmS_sortOf_bool d b),
    ⟨rhs_ev hc (lkSelf _ _ _), (fun _ ht => nomatch ht),
      holds_cast (post_holds h0' (lkSelf _ _ _)) (sameResult_self _)⟩,
    fun _ ha hw => inst_all hc ((ha 0 (by rw [exsFree_clN]; decide)).trans h0) hw, rfl⟩

/-- **A result of the clause at a match giving X the value b is `notBool b`**: the instance at
B := b has `post` true and gives `notBool b` alone, and a result agrees with every instance. -/
theorem resEx_not (hc : d.isCtor boolNot = false) {b : Bool} (h0 : σ.lookup 0 = some (bool b))
    {r : Option GroundTerm} (h : clN.ResEx d σ r) : r = some (bool (!b)) := by
  have h0' : ((1, bool b) :: σ : Subst).lookup 0 = some (bool b) := (lkNe _ _ (by decide)).trans h0
  have hws := sorted2 (d := d) h0' (rmS_sortOf_bool d b) (lkSelf 1 (bool b) σ) (rmS_sortOf_bool d b)
  have key : ∀ r, InstIs d ((1, bool b) :: σ) clN r → r = some (bool (!b)) := fun r hi => by
    cases hi with
    | fails _ hf =>
      cases hf with
      | ens ht _ _ => cases ht
      | post hp =>
        have e := post_inv h0' (lkSelf _ _ _) hp
        rw [sameResult_self] at e; cases e
      | rhs h => cases rhs_inv hc (lkSelf _ _ _) h
    | gives hrhs _ _ => exact rhs_inv hc (lkSelf _ _ _) hrhs
  rcases h with ⟨σ₁, v, -, -, -, hall, rfl⟩ | ⟨rfl, -, hall⟩
  · exact key _ (hall _ (agree_set1 σ _) hws)
  · exact absurd (key _ (hall _ (agree_set1 σ _) hws)) (by simp)

/-- The value of X at a match of the clause. -/
theorem match0 {vs : List GroundTerm} (ha : clN.AppliesAt d σ vs) :
    ∃ x, vs = [x] ∧ σ.lookup 0 = some x ∧ d.sortOf x = some Srt.bool := by
  obtain ⟨x, vs', rfl, hx, hs⟩ := PatVals.cons_inv ha.2.1
  obtain rfl : vs' = [] := by cases hs; rfl
  obtain ⟨v, hv0, hvs⟩ := ha.1 0 (by rw [univ_clN]; exact List.mem_singleton_self _) Srt.bool rfl
  obtain rfl := Option.some.inj (hv0.symm.trans (PatVal.var_inv hx))
  exact ⟨v, rfl, hv0, hvs⟩

/-- **The clause is match independent**, in a semantics where `notBool` is the hook and each value
of Bool is a Bool literal. -/
theorem mi (hc : d.isCtor boolNot = false)
    (hshape : ∀ {v : GroundTerm}, d.sortOf v = some Srt.bool → ∃ b, v = bool b) : MatchIndependent d clN := by
  refine ⟨fun vs σ σ' ha ha' _ _ _ _ _ => ?_, fun _ f fn vs σ _ _ hdec => ?_⟩
  · obtain ⟨x, rfl, h0, hx⟩ := match0 ha
    obtain ⟨x', hx', h0', -⟩ := match0 ha'
    cases hx'
    obtain ⟨b, rfl⟩ := hshape hx
    refine .inr fun r r' hr hr' => ?_
    rcases hr with ⟨he, -⟩ | ⟨-, hr⟩
    · exact absurd he exs_clN
    rcases hr' with ⟨he, -⟩ | ⟨-, hr'⟩
    · exact absurd he exs_clN
    rw [resEx_not hc h0 hr, resEx_not hc h0' hr']
  · obtain ⟨x, rfl, h0, hx⟩ := match0 hdec.1
    obtain ⟨b, rfl⟩ := hshape hx
    exact ⟨_, .inr ⟨exs_clN, resEx_some hc h0⟩⟩

end ExClauseMatch.NestedFixShape

namespace ExClauseMatch.NestedFix

open GroundTerm ExClauseMatch.NestedFixShape

definition_of defn from "f2-examples/e3-eq-exists-nested-fix-ml.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

def fF : Sym := 384

/-- **The reading**: the text's one function is f, not `total`, with the one clause
`[X:Bool, B:Bool]`, `exs [1]`, `rhs notBool(B)`, `post B = X`: the inner binder read as the element
of B. -/
theorem read : c.fns = [fnN fF] := by kernel_rfl

theorem names : c.symName fF = "Lblf" ∧ c.symName boolNot = "LblnotBool'Unds'" ∧
    c.sortName Srt.bool = "Bool" := by decide +kernel

/-- Bool is confined: `clausePlainEx` admits the clause. -/
theorem plainEx : c.confined Srt.bool = true ∧ c.clausePlainEx clN = true := by decide +kernel

/-- The clauses whose match independence no decider confirms: f's, the one this file proves. -/
theorem match_named : c.matchObligationsL = [(fF, 0)] := by decide +kernel

theorem notCtor : c.isCtor boolNot = false := by decide +kernel
theorem shapes : c.shapesOK = true := by decide_cheap

/-- **The owed fact the package names for f's clause, `MatchIndependent`, holds, for every H.** -/
theorem matchIndependent (H : HookParams) : MatchIndependent (cH H) clN :=
  mi (d := cH H) notCtor (fun h => shape_bool (c := cH H) shapes h)

end ExClauseMatch.NestedFix
