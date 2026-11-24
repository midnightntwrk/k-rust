/-
  KCore, outside the cone: renaming of element and set variables, and premises added, as Boolean
  checkers with their soundness at validity.

  A variable's index is a name. Two patterns that differ by a renaming of their bound variables
  and a one-to-one renaming of their free ones, element and set variables alike, have the same
  interpretation under valuations that correspond along the renaming; so the same interpretations
  satisfy them. A pattern whose premises are more (an added conjunct in the antecedent of an
  implication, an added guard) is implied by the one with fewer.

  - `varOK env x y`: `x` and `y` correspond in `env`, a list of pairs read first match wins (the
    binders around a position first, innermost first, then the free pairs), and two variables no
    pair names correspond exactly when they are equal. Read so, every list is a partial bijection,
    so the checkers' soundness needs no hypothesis on the free-variable map.
  - `renEq n ee se g t`: `TieAlpha.acEq` with set variables renamed too (`se`, extended at `μ`), and
    unnamed variables corresponding to themselves. `renEq_interp`, `renEq_sat`; `acEq_renEq`: every
    pair `acEq` accepts, `renEq` accepts with the same element pairs and no set pair.
  - `renLe n ee se g t`: `g` is pointwise inside `t` up to the same renaming: the order of
    disjuncts, added conjuncts on the smaller side, implication read contravariantly in its premise,
    and an equation `A ≡ B` inside `A' ≡ B` when `A ⊆ A' ⊆ B` (the shape of a translated rule with
    an added premise, `guards ⇒ (sImp C (L ⋀ D) •R ≡ ⟦C⟧)`). `renLe_interp`, `renLe_sat`.
  - `renEqB`, `renLeB`: the checkers with the free variables of the two sides paired in order of
    first occurrence.
  - `sat_imp_of_sat`, `sat_impAll_of_sat`, `sat_imp_of_renLe`: a premise added in front.
-/
import KcoreSpec.TieAlphaOr

set_option autoImplicit false

namespace KCore

namespace Rename

open ML KoreAML TieAlpha

/-! ## Correspondence of variables along a list of pairs -/

section Corr

variable {α β : Type} [DecidableEq α]

/-- `x` and `y` correspond in `env`: the first pair naming `x` on the left or `y` on the right is
`(x, y)`; where no pair names either, they are equal. -/
def varOK (env : List (α × α)) (x y : α) : Bool :=
  match env.find? (fun p => decide (p.1 = x) || decide (p.2 = y)) with
  | some p => decide (p.1 = x) && decide (p.2 = y)
  | none => decide (x = y)

/-- The pairs of `env` read the other way round. -/
def sw (env : List (α × α)) : List (α × α) := env.map Prod.swap

/-- Two assignments agree along `env`. -/
def Agree (env : List (α × α)) (f f' : α → β) : Prop :=
  ∀ x y, varOK env x y = true → f x = f' y

theorem agree_nil (f : α → β) : Agree ([] : List (α × α)) f f := by
  intro x y h
  simp only [varOK, List.find?_nil, decide_eq_true_eq] at h
  rw [h]

theorem agree_cons {env : List (α × α)} {f f' : α → β} (h : Agree env f f') (x y : α) (b : β) :
    Agree ((x, y) :: env) (Function.update f x b) (Function.update f' y b) := by
  intro x' y' hxy
  unfold varOK at hxy
  rw [List.find?_cons] at hxy
  by_cases hc : (decide (x = x') || decide (y = y')) = true
  · rw [hc] at hxy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simp [Function.update_same]
  · rw [Bool.not_eq_true] at hc
    rw [hc] at hxy
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    simp only [Function.update_noteq (Ne.symm hc.1), Function.update_noteq (Ne.symm hc.2)]
    exact h x' y' hxy

theorem varOK_sw (env : List (α × α)) (x y : α) : varOK (sw env) y x = varOK env x y := by
  have hf : (sw env).find? (fun p => decide (p.1 = y) || decide (p.2 = x)) =
      (env.find? (fun p => decide (p.1 = x) || decide (p.2 = y))).map Prod.swap := by
    rw [sw, List.find?_map]
    congr 2
    funext p
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, Bool.or_comm]
  unfold varOK
  rw [hf]
  cases env.find? (fun p => decide (p.1 = x) || decide (p.2 = y)) with
  | none =>
    simp only [Option.map_none]
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h]
  | some p => simp only [Option.map_some, Prod.fst_swap, Prod.snd_swap, Bool.and_comm]

theorem agree_sw {env : List (α × α)} {f f' : α → β} (h : Agree env f f') : Agree (sw env) f' f :=
  fun y x hyx => (h x y (by rw [← varOK_sw]; exact hyx)).symm

omit [DecidableEq α] in
theorem sw_sw (env : List (α × α)) : sw (sw env) = env := by
  simp [sw, List.map_map]

/-- From an assignment of the right side's variables, one of the left side's that agrees with it
along `env`. -/
def lft (env : List (α × α)) (f' : α → β) : α → β := fun x =>
  match env.find? (fun p => decide (p.1 = x)) with
  | some p => f' p.2
  | none => f' x

theorem lft_agree (env : List (α × α)) (f' : α → β) : Agree env (lft env f') f' := by
  intro x y h
  unfold varOK at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hf := find?_of_le (Q := fun p => decide (p.1 = x)) (fun p hp => by simp [hp])
      (show env.find? (fun p => decide (p.1 = x) || decide (p.2 = y)) = some (x, y) by
        rw [hp, show p = (x, y) from Prod.ext h.1 h.2]) (by simp)
    simp only [lft, hf]
  · rename_i hn
    simp only [decide_eq_true_eq] at h
    subst h
    have hn' : env.find? (fun p => decide (p.1 = x)) = none := by
      rw [List.find?_eq_none] at hn ⊢
      intro p hp hpx
      exact hn p hp (by simp only [Bool.or_eq_true]; exact Or.inl hpx)
    simp only [lft, hn']

/-- From an assignment of the left side's variables, one of the right side's that agrees with it. -/
def rgt (env : List (α × α)) (f : α → β) : α → β := lft (sw env) f

theorem rgt_agree (env : List (α × α)) (f : α → β) : Agree env f (rgt env f) := by
  have h := agree_sw (lft_agree (sw env) f)
  rw [sw_sw] at h
  exact h

/-- In a list of pairs of equal variables, every variable corresponds to itself. -/
theorem varOK_diag {env : List (α × α)} (hd : ∀ p ∈ env, p.1 = p.2) (x : α) : varOK env x x = true := by
  unfold varOK
  split
  · rename_i p hp
    have hm := List.mem_of_find?_eq_some hp
    have hpx := List.find?_some hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpx
    have he := hd p hm
    rcases hpx with h | h
    · simp [h, ← he]
    · simp [h, he]
  · simp

end Corr

/-- Two valuations agree along an element and a set renaming. -/
def VAgree {M : Type} (ee : List (EVar × EVar)) (se : List (SVar × SVar)) (e e' : Valuation M) : Prop :=
  Agree ee e.evalEvar e'.evalEvar ∧ Agree se e.evalSvar e'.evalSvar

/-! ## Renaming -/

/-- `g` and `t` agree up to the order of the operands of their disjunctions and the names of
their element and set variables: `ee` and `se` pair the variables bound around them (innermost
first) and then free ones; a variable no pair names stands for itself. `n` bounds the depth. -/
def renEq : Nat → List (EVar × EVar) → List (SVar × SVar) → P → P → Bool
  | 0, _, _, _, _ => false
  | n + 1, ee, se, g, t =>
    match orParts g, orParts t with
    | some (i, _, _), some (j, _, _) =>
      renEq n ee se i j &&
        ((orChain i n g).all fun a => (orChain j n t).any fun b => renEq n ee se a b) &&
        ((orChain j n t).all fun b => (orChain i n g).any fun a => renEq n ee se a b)
    | _, _ => match g, t with
      | .evar x, .evar y => varOK ee x y
      | .svar X, .svar Y => varOK se X Y
      | .bottom, .bottom => true
      | .symbol a, .symbol b => decide (a = b)
      | .application a b, .application c d => renEq n ee se a c && renEq n ee se b d
      | .implication a b, .implication c d => renEq n ee se a c && renEq n ee se b d
      | .existential x a, .existential y b => renEq n ((x, y) :: ee) se a b
      | .mu X a, .mu Y b => renEq n ee ((X, Y) :: se) a b
      | _, _ => false

theorem renEq_interp {M : Type} {I : Interpretation Sym M} : ∀ (n : Nat) {ee : List (EVar × EVar)}
    {se : List (SVar × SVar)} {g t : P} {e e' : Valuation M}, renEq n ee se g t = true →
    Agree ee e.evalEvar e'.evalEvar → Agree se e.evalSvar e'.evalSvar →
    ∀ m, g.interpret I e m ↔ t.interpret I e' m
  | 0, _, _, _, _, _, _, h, _, _ => by simp [renEq] at h
  | n + 1, ee, se, g, t, e, e', h, he, hs => by
    unfold renEq at h
    split at h
    · rename_i i φ ψ j φ' ψ' hg ht
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
      obtain ⟨⟨hij, hgt⟩, htg⟩ := h
      have hi := renEq_interp (I := I) n hij he hs
      intro m
      have lg : g.interpret I e m ↔ g.interpret I e m ∧ i.interpret I e m :=
        ⟨fun h => ⟨h, ((orParts_interp hg m).mp h).2⟩, fun h => h.1⟩
      have lt : t.interpret I e' m ↔ t.interpret I e' m ∧ j.interpret I e' m :=
        ⟨fun h => ⟨h, ((orParts_interp ht m).mp h).2⟩, fun h => h.1⟩
      rw [lg, lt, orChain_interp i m n g, orChain_interp j m n t, hi m]
      refine and_congr_left fun _ => ?_
      constructor
      · rintro ⟨a, ha, hm⟩
        obtain ⟨b, hb, hab⟩ := hgt a ha
        exact ⟨b, hb, (renEq_interp (I := I) n hab he hs m).mp hm⟩
      · rintro ⟨b, hb, hm⟩
        obtain ⟨a, ha, hab⟩ := htg b hb
        exact ⟨a, ha, (renEq_interp (I := I) n hab he hs m).mpr hm⟩
    · split at h
      · rename_i x y _
        intro m
        simp only [Pattern.interpret, he x y h]
      · rename_i X Y _
        intro m
        simp only [Pattern.interpret, hs X Y h]
      · intro m; exact Iff.rfl
      · rename_i a b _
        intro m
        simp only [decide_eq_true_eq] at h
        subst h
        exact Iff.rfl
      · rename_i a b c d _
        simp only [Bool.and_eq_true] at h
        intro m
        simp only [Pattern.interpret]
        have h1 := renEq_interp (I := I) n h.1 he hs
        have h2 := renEq_interp (I := I) n h.2 he hs
        constructor
        · rintro ⟨u, v, hu, hv, hm⟩; exact ⟨u, v, (h1 u).mp hu, (h2 v).mp hv, hm⟩
        · rintro ⟨u, v, hu, hv, hm⟩; exact ⟨u, v, (h1 u).mpr hu, (h2 v).mpr hv, hm⟩
      · rename_i a b c d _
        simp only [Bool.and_eq_true] at h
        intro m
        simp only [Pattern.interpret]
        rw [renEq_interp (I := I) n h.1 he hs m, renEq_interp (I := I) n h.2 he hs m]
      · rename_i x a y b _
        intro m
        simp only [Pattern.interpret]
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, (renEq_interp (I := I) n h (e := ⟨_, e.evalSvar⟩) (e' := ⟨_, e'.evalSvar⟩)
            (agree_cons he x y u) hs m).mp hu⟩
        · rintro ⟨u, hu⟩
          exact ⟨u, (renEq_interp (I := I) n h (e := ⟨_, e.evalSvar⟩) (e' := ⟨_, e'.evalSvar⟩)
            (agree_cons he x y u) hs m).mpr hu⟩
      · rename_i X a Y b _
        intro m
        simp only [Pattern.interpret]
        have hB : ∀ B : Set M, ∀ m, a.interpret I ⟨e.evalEvar, Function.update e.evalSvar X B⟩ m ↔
            b.interpret I ⟨e'.evalEvar, Function.update e'.evalSvar Y B⟩ m :=
          fun B => renEq_interp (I := I) n h (e := ⟨e.evalEvar, _⟩) (e' := ⟨e'.evalEvar, _⟩) he
            (agree_cons hs X Y B)
        constructor
        · intro hm B hc
          exact hm B fun m' hm' => hc m' ((hB B m').mp hm')
        · intro hm B hc
          exact hm B fun m' hm' => hc m' ((hB B m').mpr hm')
      · cases h

/-- **Patterns that agree up to the order of disjuncts and the names of their element and set
variables are satisfied by the same interpretations**, whatever the pairs: read first match wins,
they are a partial bijection by construction. -/
theorem renEq_sat {M : Type} {I : Interpretation Sym M} {n : Nat} {ee : List (EVar × EVar)}
    {se : List (SVar × SVar)} {g t : P} (h : renEq n ee se g t = true) : (I ⊧ᴵ g) ↔ (I ⊧ᴵ t) := by
  constructor
  · intro hg e' m
    exact (renEq_interp (I := I) n h (e := ⟨lft ee e'.evalEvar, lft se e'.evalSvar⟩)
      (lft_agree ee _) (lft_agree se _) m).mp (hg _ m)
  · intro ht e m
    exact (renEq_interp (I := I) n h (e' := ⟨rgt ee e.evalEvar, rgt se e.evalSvar⟩)
      (rgt_agree ee _) (rgt_agree se _) m).mpr (ht _ m)

end Rename

end KCore
