/-
  The fixture e3-eq-exists-noens-one-ml (`syntax One ::= "one"`, `rule f(_) => #Exists B:One. B`,
  f `[function]` from Bool to One, not `total`; e3-eq-exists-noens-ml at a sort of one value): the
  owed fact its account names for f's clause, `MatchIndependent`, holds for every hook
  interpretation. Run from the package root: `lake env lean -j1 test/ExClauseMatchNoensOne.lean`.

  The text is `f2-examples/e3-eq-exists-noens-one-ml.kompile.kore`; its account prints
  `sentence 253: existentialClause` and `function f, clause 0 at e3-eq-exists-noens-one-ml.k:5:
  MatchIndependent open, existential VarB:One`. From the sentence: f(x) is every element of One,
  which its no-junk sentence makes the element of `one` alone: f(x) is {one}.

  The statements are on `defn`, the definition the reader gives for the text, each for every H:
  - `read`: one clause `[X:Bool, B:One]`, `exs [1]`, `rhs B`, no ensures, `post ⊤`; `plainEx`: One is
    confined and `clausePlainEx` admits the clause.
  - `one_values`: the values of One are `one` alone (no subsort, collection or literal reaches One,
    and its one constructor is nullary).
  - `matchIndependent`: every instance is at B := one and gives one, so one is the clause's one
    result at every match (`resEx_some`, `resEx_one`). The clause applies no symbol, so the same
    under every H. At a sort of two values or more (e3-eq-exists-noens-ml, Bool) the instances give
    two values and the fact is false; one value is what this text differs in.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 100000

open KCore KCore.Parse

/-! ## The clause's shape -/

namespace ExClauseMatch.NoensOneShape

open GroundTerm

variable {d : Semantics} {σ : Subst}

theorem lkSelf (i : Nat) (v : GroundTerm) (σ : Subst) : ((i, v) :: σ : Subst).lookup i = some v := by
  simp [List.lookup]

theorem lkNe {i j : Nat} (v : GroundTerm) (σ : Subst) (h : i ≠ j) :
    ((j, v) :: σ : Subst).lookup i = σ.lookup i := by
  have hb : (i == j) = false := by simp [h]
  simp [List.lookup, hb]

theorem agree_set1 (σ : Subst) (w : GroundTerm) : AgreeOff [1] σ ((1, w) :: σ) := fun i hi =>
  lkNe w σ (fun h => hi (by rw [h]; exact List.mem_singleton_self _))

theorem sorted2 {a b : Srt} {x w : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some a)
    (h1 : σ.lookup 1 = some w) (hw : d.sortOf w = some b) : d.WellSorted [a, b] σ := by
  intro i s hs
  match i, hs with
  | 0, hs => cases hs; exact ⟨x, h0, hx⟩
  | 1, hs => cases hs; exact ⟨w, h1, hw⟩
  | i + 2, hs => simp at hs

/-- `f(X) => B` with `exs = [B]`, X of Bool and B of the sort s; no ensures, `post ⊤`. -/
def clO (s : Srt) : Clause :=
  { vars := [Srt.bool, s], pats := [.var 0], req := none, rhs := .var 1, ens := none, exs := [1] }

def fnO (f : Sym) (s : Srt) : Fn := { label := f, args := [Srt.bool], result := s, clauses := [clO s] }

section Shape

variable {s : Srt} {o : GroundTerm}

theorem exsFree_clO : (clO s).exsFree = [1] := rfl
theorem exs_clO : (clO s).exs ≠ [] := List.cons_ne_nil 1 []
theorem univ_clO : (clO s).univ = [0] := rfl

/-- **Every instance gives o**, o being the one value of s. -/
theorem inst_all (hvals : ∀ {v : GroundTerm}, d.sortOf v = some s → v = o) (hw : d.WellSorted (clO s).vars σ) :
    InstIs d σ (clO s) (some o) := by
  obtain ⟨w, h1, hw1⟩ := hw 1 s rfl
  obtain rfl := hvals hw1
  exact .gives (h1 ▸ .var) (fun _ ht => nomatch ht) Holds.top

/-- **o is a result of the clause at a match giving X a value of Bool.** -/
theorem resEx_some (hvals : ∀ {v : GroundTerm}, d.sortOf v = some s → v = o) (ho : d.sortOf o = some s)
    {x : GroundTerm} (h0 : σ.lookup 0 = some x) (hx : d.sortOf x = some Srt.bool) :
    (clO s).ResEx d σ (some o) :=
  .inl ⟨(1, o) :: σ, o, agree_set1 σ _, sorted2 ((lkNe _ _ (by decide)).trans h0) hx (lkSelf _ _ _) ho,
    ⟨lkSelf 1 o σ ▸ .var, (fun _ ht => nomatch ht), Holds.top⟩, fun _ _ hw => inst_all hvals hw, rfl⟩

/-- **A result of the clause at a match giving X a value of Bool is o**: the instance at B := o
gives o alone, and a result agrees with every instance. -/
theorem resEx_one (ho : d.sortOf o = some s) {x : GroundTerm} (h0 : σ.lookup 0 = some x)
    (hx : d.sortOf x = some Srt.bool) {r : Option GroundTerm} (h : (clO s).ResEx d σ r) : r = some o := by
  have hws := sorted2 (d := d) ((lkNe _ _ (by decide)).trans h0) hx (lkSelf 1 o σ) ho
  have key : ∀ r, InstIs d ((1, o) :: σ) (clO s) r → r = some o := fun r hi => by
    cases hi with
    | fails _ hf =>
      cases hf with
      | ens ht _ _ => cases ht
      | post hp => cases hp
      | rhs h => have e := EvalTerm.var_inv h; rw [lkSelf] at e; cases e
    | gives hrhs _ _ => have e := EvalTerm.var_inv hrhs; rw [lkSelf] at e; exact e
  rcases h with ⟨σ₁, v, -, -, -, hall, rfl⟩ | ⟨rfl, -, hall⟩
  · exact key _ (hall _ (agree_set1 σ _) hws)
  · exact absurd (key _ (hall _ (agree_set1 σ _) hws)) (by simp)

/-- The value of X at a match of the clause. -/
theorem match0 {vs : List GroundTerm} (ha : (clO s).AppliesAt d σ vs) :
    ∃ x, vs = [x] ∧ σ.lookup 0 = some x ∧ d.sortOf x = some Srt.bool := by
  obtain ⟨x, vs', rfl, hx, hs⟩ := PatVals.cons_inv ha.2.1
  obtain rfl : vs' = [] := by cases hs; rfl
  obtain ⟨v, hv0, hvs⟩ := ha.1 0 (by rw [univ_clO]; exact List.mem_singleton_self _) Srt.bool rfl
  obtain rfl := Option.some.inj (hv0.symm.trans (PatVal.var_inv hx))
  exact ⟨v, rfl, hv0, hvs⟩

/-- **The clause is match independent**, in a semantics where o is the one value of s. -/
theorem mi (hvals : ∀ {v : GroundTerm}, d.sortOf v = some s → v = o) (ho : d.sortOf o = some s) :
    MatchIndependent d (clO s) := by
  refine ⟨fun vs σ σ' ha ha' _ _ _ _ _ => ?_, fun _ f fn vs σ _ _ hdec => ?_⟩
  · obtain ⟨x, rfl, h0, hx⟩ := match0 ha
    obtain ⟨x', hx', h0', -⟩ := match0 ha'
    cases hx'
    refine .inr fun r r' hr hr' => ?_
    rcases hr with ⟨he, -⟩ | ⟨-, hr⟩
    · exact absurd he exs_clO
    rcases hr' with ⟨he, -⟩ | ⟨-, hr'⟩
    · exact absurd he exs_clO
    rw [resEx_one ho h0 hx hr, resEx_one ho h0' hx hr']
  · obtain ⟨x, rfl, h0, hx⟩ := match0 hdec.1
    exact ⟨_, .inr ⟨exs_clO, resEx_some hvals ho h0 hx⟩⟩

end Shape

/-- A value of a sort that no subsort, collection or literal reaches is a constructor's term, in a
semantics without overloading symbols and open generators. -/
theorem ctor_of_sort (hno : d.ovls = []) (hraw : ∀ k ∈ d.params, k.raw = false)
    {v : GroundTerm} {s : Srt} (h : d.sortOf v = some s)
    (hsub : ∀ p ∈ d.subsorts, p.2 ≠ s) (hcoll : d.collOf s = none) (hdv : ∀ lit, dvOK d.lib s lit = false) :
    ∃ f ts k, v = .ctor f ts ∧ lookupSig d.ctorSigs f = some k ∧ d.sortsOf ts = some k.args ∧
      s = k.result := by
  cases v with
  | ctor f ts =>
    obtain ⟨k, hk, hs, he⟩ := (d.sortOf_ctor_of_none hno hraw).mp h
    exact ⟨f, ts, k, rfl, hk, hs, he⟩
  | inj a b t =>
    simp only [Semantics.sortOf] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      exact absurd rfl (hsub _ hc.1.1)
    · cases h
  | dv s' lit =>
    simp only [Semantics.sortOf] at h
    split at h
    · rename_i hd; cases h; rw [hdv] at hd; cases hd
    · cases h
  | map s' es =>
    obtain ⟨k, -, hk, -, -, -, rfl⟩ := d.sortOf_map_inv h
    rw [hcoll] at hk; cases hk
  | set s' es =>
    simp only [Semantics.sortOf] at h
    split at h
    · rename_i k ss hk _
      split at h
      · cases h; rw [hcoll] at hk; cases hk
      · cases h
    · cases h
  | list s' es =>
    simp only [Semantics.sortOf] at h
    split at h
    · rename_i k ss hk _
      split at h
      · cases h; rw [hcoll] at hk; cases hk
      · cases h
    · cases h

/-- A sort whose carrier is no literal sort has no literal. -/
theorem dv_none {l : Lib} {s : Srt} (hi : (l.carrier s == Srt.int) = false)
    (hb : (l.carrier s == Srt.bool) = false) (hk : (l.carrier s == Srt.kconfigVar) = false)
    (hs : (l.carrier s == Srt.string) = false) (ht : l.tokenSorts.contains (l.carrier s) = false)
    (hy : (l.carrier s == Srt.bytes) = false) (hys : l.byteSorts.contains (l.carrier s) = false)
    (hf : (l.carrier s == Srt.float) = false) (lit : Lit) : dvOK l s lit = false := by
  cases lit <;> simp only [dvOK, hi, hb, hk, hs, ht, hy, hys, hf, Bool.or_false, Bool.false_and]

end ExClauseMatch.NoensOneShape

namespace ExClauseMatch.NoensOne

open GroundTerm ExClauseMatch.NoensOneShape

definition_of defn from "f2-examples/e3-eq-exists-noens-one-ml.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

def fF : Sym := 386
def oneS : Sym := 385
def one : Srt := 32

/-- The value of One, `one`. -/
def oneV : GroundTerm := .ctor oneS []

/-- **The reading**: the text's one function is f, not `total`, with the one clause
`[X:Bool, B:One]`, `exs [1]`, `rhs B`, `post ⊤`. -/
theorem read : c.fns = [fnO fF one] := by kernel_rfl

theorem names : c.symName fF = "Lblf" ∧ c.symName oneS = "Lblone" ∧ c.sortName one = "One" := by decide +kernel

/-- One is confined: `clausePlainEx` admits the clause. -/
theorem plainEx : c.confined one = true ∧ c.clausePlainEx (clO one) = true := by decide +kernel

/-- The clauses whose match independence no decider confirms: f's, the one this file proves. -/
theorem match_named : c.matchObligationsL = [(fF, 0)] := by decide +kernel

theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
theorem noOvls : c.ovls = [] := by decide +kernel

theorem one_sort : c.sortOf oneV = some one := by decide +kernel

theorem one_dv : ∀ lit, dvOK c.lib one lit = false :=
  dv_none (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem one_facts : (∀ p ∈ c.subsorts, p.2 ≠ one) ∧ c.collOf one = none ∧
    ∀ k ∈ c.ctorSigs, k.result = one → k.name = oneS ∧ k.args = [] := by decide +kernel

/-- **The values of One are `one` alone.** -/
theorem one_values {v : GroundTerm} (h : c.sortOf v = some one) : v = oneV := by
  obtain ⟨f, ts, k, rfl, hk, hs, he⟩ := ctor_of_sort noOvls noRaw h one_facts.1 one_facts.2.1 one_dv
  have hfk : k ∈ c.ctorSigs ∧ k.name = f := by
    rw [lookupSig_eq] at hk
    exact ⟨List.mem_of_find?_eq_some hk, by simpa using List.find?_some hk⟩
  obtain ⟨hn, ha⟩ := one_facts.2.2 k hfk.1 he.symm
  rw [ha] at hs
  obtain rfl := sortsOf_inv_nil hs
  rw [hfk.2] at hn
  rw [hn]; rfl

/-- **The owed fact the package names for f's clause, `MatchIndependent`, holds, for every H.** -/
theorem matchIndependent (H : HookParams) : MatchIndependent (cH H) (clO one) :=
  mi (d := cH H) (o := oneV) (fun h => one_values (by rw [Semantics.sortOf_withHooks c H noRaw] at h; exact h))
    (by rw [Semantics.sortOf_withHooks c H noRaw]; exact one_sort)

end ExClauseMatch.NoensOne
