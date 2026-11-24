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
    and an equation `A ≡ B` inside `A' ≡ B` when `A ⊆ A'` and `A' ⊆ B` or `A' ⊆ A` (the shape of a rule with
    an added premise, `guards ⇒ (sImp C (L ⋀ D) •R ≡ ⟦C⟧)`). `renLe_interp`, `renLe_sat`.
  - `renEqB`, `renLeB`: the checkers with the free variables of the two sides paired in order of
    first occurrence.
  - `sat_imp_of_sat`, `sat_impAll_of_sat`, and their `renEq` and `renLe` uses: premises added in
    front, `h₁ ⇒ … ⇒ q`. Γ adds its premises inside instead (a rule's `⌈rhs⌉`, the last operand of
    the left side's conjunction): `renLe` reads that shape.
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

/-! ## `renEq` generalises `acEq` -/

theorem envOK_varOK {env : List (EVar × EVar)} {x y : EVar} (h : envOK env x y = true) :
    varOK env x y = true := by
  unfold envOK at h
  unfold varOK
  split at h
  · rename_i p hp
    rw [hp]
    exact h
  · cases h

/-- Every pair `acEq` accepts, `renEq` accepts with the same element pairs and set pairs that are
each a variable with itself (none, in particular). -/
theorem acEq_renEq : ∀ (n : Nat) {env : List (EVar × EVar)} {se : List (SVar × SVar)} {g t : P},
    (∀ p ∈ se, p.1 = p.2) → acEq n env g t = true → renEq n env se g t = true
  | 0, _, _, _, _, _, h => by simp [acEq] at h
  | n + 1, env, se, g, t, hd, h => by
    unfold acEq at h
    unfold renEq
    split at h
    · rename_i i φ ψ j φ' ψ' hg ht
      rw [hg, ht]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h ⊢
      obtain ⟨⟨hij, hgt⟩, htg⟩ := h
      refine ⟨⟨acEq_renEq n hd hij, fun a ha => ?_⟩, fun b hb => ?_⟩
      · obtain ⟨b, hb, hab⟩ := hgt a ha
        exact ⟨b, hb, acEq_renEq n hd hab⟩
      · obtain ⟨a, ha, hab⟩ := htg b hb
        exact ⟨a, ha, acEq_renEq n hd hab⟩
    · rename_i hno
      split
      · rename_i i φ ψ j φ' ψ' hg ht
        exact absurd (hno i φ ψ j φ' ψ' hg ht) id
      · split at h
        · exact envOK_varOK h
        · simp only [decide_eq_true_eq] at h
          subst h
          exact varOK_diag hd _
        · rfl
        · exact h
        · simp only [Bool.and_eq_true] at h ⊢
          exact ⟨acEq_renEq n hd h.1, acEq_renEq n hd h.2⟩
        · simp only [Bool.and_eq_true] at h ⊢
          exact ⟨acEq_renEq n hd h.1, acEq_renEq n hd h.2⟩
        · exact acEq_renEq n hd h
        · rename_i X a Y b
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          refine acEq_renEq n ?_ h
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rfl
          · exact hd p hp
        · cases h

/-! ## Inclusion up to renaming: premises added -/

/-- The operands of a conjunction, whatever its nesting (conjunction is associative): those of
both operands, to the depth `n`. None is a conjunction unless the depth ran out. -/
def conjChain : Nat → P → List P
  | 0, p => [p]
  | n + 1, p => match conjParts p with
    | some (a, b) => conjChain n a ++ conjChain n b
    | none => [p]

/-- `(∼φ) ⋀ ⟦s⟧`: a sorted negation, so a sorted disjunction too. (`notParts` alone also reads a
conjunction nested on the left, `(a ⋀ b) ⋀ c`, as one: a conjunction is a negation.) -/
def sortedNot (p : P) : Bool :=
  match notParts p with
  | some (_, .application (.symbol .inh) _) => true
  | _ => false

/-- The operands of a conjunction whatever its nesting, a sorted negation `(∼φ) ⋀ ⟦s⟧` below the top
kept whole (so a sorted disjunction too: its operands are compared as a chain, and a sorted
negation within its sort, by `renLe`). -/
def conjOps : Nat → P → List P
  | 0, p => [p]
  | n + 1, p => match conjParts p with
    | some (a, b) =>
      (if sortedNot a then [a] else conjOps n a) ++ (if sortedNot b then [b] else conjOps n b)
    | none => [p]

/-- What a conjunction offers: its operands (`conjOps`), and the operands of those kept whole. -/
def conjOffers (n : Nat) (p : P) : List P :=
  conjOps n p ++ (conjOps n p).flatMap fun q => if (conjParts q).isSome then conjChain n q else []

/-- `a ≡ b`. -/
def eqParts (p : P) : Option (P × P) :=
  match p with
  | .implication (.application (.symbol .defined) (.implication q .bottom)) .bottom =>
    match conjParts q with
    | some (.implication a b, .implication c d) => if c = b ∧ d = a then some (a, b) else none
    | _ => none
  | _ => none

section Interp

variable {M : Type} {I : Interpretation Sym M}

theorem conjChain_interp {e : Valuation M} (m : M) : ∀ (n : Nat) (p : P),
    p.interpret I e m ↔ ∀ a ∈ conjChain n p, a.interpret I e m
  | 0, p => by simp [conjChain]
  | n + 1, p => by
    unfold conjChain
    split
    · rename_i a b hp
      rw [conjParts_eq hp, interpret_conj, conjChain_interp m n a, conjChain_interp m n b]
      simp only [List.mem_append]
      exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
    · simp

theorem conjOps_interp {e : Valuation M} (m : M) : ∀ (n : Nat) (p : P),
    p.interpret I e m ↔ ∀ a ∈ conjOps n p, a.interpret I e m
  | 0, p => by simp [conjOps]
  | n + 1, p => by
    unfold conjOps
    split
    · rename_i a b hp
      have part : ∀ q : P, q.interpret I e m ↔
          ∀ x ∈ (if sortedNot q then [q] else conjOps n q), x.interpret I e m := by
        intro q
        split
        · simp
        · exact conjOps_interp m n q
      rw [conjParts_eq hp, interpret_conj, part a, part b]
      simp only [List.mem_append]
      exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
    · simp

/-- A conjunction is inside each thing it offers. -/
theorem conjOffers_interp {e : Valuation M} {m : M} {n : Nat} {p : P} (hp : p.interpret I e m) :
    ∀ a ∈ conjOffers n p, a.interpret I e m := by
  intro a ha
  have ho := (conjOps_interp (I := I) (e := e) m n p).mp hp
  rcases List.mem_append.mp ha with ha | ha
  · exact ho a ha
  · obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp ha
    split at haq
    · exact (conjChain_interp m n q).mp (ho q hq) a haq
    · cases haq

theorem eqParts_eq {p a b : P} (h : eqParts p = some (a, b)) : p = (a ≡ b) := by
  unfold eqParts at h
  split at h
  · rename_i q
    split at h
    · rename_i a' b' c d hq
      split at h
      · rename_i hcd
        cases h
        obtain ⟨rfl, rfl⟩ := hcd
        rw [conjParts_eq hq]
        rfl
      · cases h
    · cases h
  · cases h

/-- An equation grows with its left side, up to the right side: where `a ⊆ a'`, `b` and `b'` agree,
and `a'` is inside `b'` or inside `a` (pointwise, one or the other), `a ≡ b` is inside `a' ≡ b'`. No definedness axiom is read:
`⌈_⌉` is monotone as every application is. -/
theorem interpret_equal_mono {e e' : Valuation M} {a b a' b' : P}
    (hA : ∀ m, a.interpret I e m → a'.interpret I e' m)
    (hAB : ∀ m, a'.interpret I e' m → b'.interpret I e' m ∨ a.interpret I e m)
    (hB : ∀ m, b.interpret I e m ↔ b'.interpret I e' m) :
    ∀ m, (a ≡ b).interpret I e m → (a' ≡ b').interpret I e' m := by
  have key : ∀ v, (a ⇔ b).interpret I e v → (a' ⇔ b').interpret I e' v := by
    intro v hv
    rw [show (a ⇔ b) = ((a ⇒ b) ⋀ (b ⇒ a)) from rfl, interpret_conj] at hv
    rw [show (a' ⇔ b') = ((a' ⇒ b') ⋀ (b' ⇒ a')) from rfl, interpret_conj]
    simp only [interpret_impl] at hv ⊢
    refine ⟨fun ha' => ?_, fun hb' => hA v (hv.2 ((hB v).mpr hb'))⟩
    rcases hAB v ha' with hb' | ha
    · exact hb'
    · exact (hB v).mp (hv.1 ha)
  intro m hm
  rw [show (a ≡ b) = ∼(⌈∼(a ⇔ b)⌉) from rfl, interpret_neg] at hm
  rw [show (a' ≡ b') = ∼(⌈∼(a' ⇔ b')⌉) from rfl, interpret_neg]
  intro hc
  apply hm
  rw [interpret_app] at hc ⊢
  obtain ⟨u, v, hu, hv, huv⟩ := hc
  refine ⟨u, v, hu, ?_, huv⟩
  rw [interpret_neg] at hv ⊢
  exact fun h => hv (key v h)

end Interp

/-- `g` is inside `t` up to the renaming `ee`, `se` (read as in `renEq`):
- an equation `a ≡ b` is inside `a' ≡ b'` where `a` is inside `a'`, `b`, `b'` agree (`renEq`), and
  `a'` is inside `b'` (on `t`'s side alone: the shape of a sorted left side within its sort) or
  inside `a` (a renamed equation);
- a sorted disjunction within `i` is inside one within `j` where `i` is inside `j` and each of its
  operands is inside one of the other's;
- a pattern is inside a sorted disjunction within `j` where it is inside `j` and inside one of
  the operands (so `a` within `j` is inside `a ∨[j] ⊥[j]`; `a` alone is not, the disjunction
  being within its sort);
- a sorted negation `(∼x) ⋀ i` is inside `(∼y) ⋀ j` where `i` is inside `j` and `y ⋀ j` inside `x`
  (the pairs read the other way round): the negated operand is compared within the sort;
- a conjunction is inside another where each operand of the other (`conjOps`, whatever the
  nesting on either side: conjunction is associative), or each of its operands in turn where it
  is a sorted negation kept whole, contains something the first offers (`conjOffers`), so the
  smaller side may have more (a premise added); a sorted negation is also inside what offers one
  that contains it;
- an implication is contravariant in its premise: `a → b` is inside `c → d` where `c` is inside `a`
  (the pairs read the other way round) and `b` inside `d`;
- elsewhere the patterns have one shape, as in `renEq`. -/
def renLe : Nat → List (EVar × EVar) → List (SVar × SVar) → P → P → Bool
  | 0, _, _, _, _ => false
  | n + 1, ee, se, g, t =>
    match eqParts g, eqParts t with
    | some (a, b), some (a', b') =>
      renLe n ee se a a' && (renLe n [] [] a' b' || renLe n (sw ee) (sw se) a' a) && renEq n ee se b b'
    | _, _ => match orParts g, orParts t with
      | some (i, _, _), some (j, _, _) =>
        renLe n ee se i j && (orChain i n g).all fun a => (orChain j n t).any fun b => renLe n ee se a b
      | _, _ =>
        (match orParts t with
          | some (j, _, _) => renLe n ee se g j && (orChain j n t).any fun b => renLe n ee se g b
          | none => false) ||
        (match notParts g, notParts t with
          | some (x, i), some (y, j) => renLe n ee se i j && renLe n (sw ee) (sw se) (y ⋀ j) x
          | _, _ => false) ||
        match conjParts g, conjParts t with
        | none, none => match g, t with
          | .evar x, .evar y => varOK ee x y
          | .svar X, .svar Y => varOK se X Y
          | .bottom, .bottom => true
          | .symbol a, .symbol b => decide (a = b)
          | .application a b, .application c d => renLe n ee se a c && renLe n ee se b d
          | .implication a b, .implication c d => renLe n (sw ee) (sw se) c a && renLe n ee se b d
          | .existential x a, .existential y b => renLe n ((x, y) :: ee) se a b
          | .mu X a, .mu Y b => renLe n ee ((X, Y) :: se) a b
          | _, _ => false
        | _, _ => (sortedNot t && (conjOffers n g).any fun a => renLe n ee se a t) ||
          (conjOps n t).all fun b =>
            ((conjOffers n g).any fun a => renLe n ee se a b) ||
              ((conjParts b).isSome && (conjChain n b).all fun b' =>
                (conjOffers n g).any fun a => renLe n ee se a b')

theorem renLe_interp {M : Type} {I : Interpretation Sym M} : ∀ (n : Nat) {ee : List (EVar × EVar)}
    {se : List (SVar × SVar)} {g t : P} {e e' : Valuation M}, renLe n ee se g t = true →
    Agree ee e.evalEvar e'.evalEvar → Agree se e.evalSvar e'.evalSvar →
    ∀ m, g.interpret I e m → t.interpret I e' m
  | 0, _, _, _, _, _, _, h, _, _ => by simp [renLe] at h
  | n + 1, ee, se, g, t, e, e', h, he, hs => by
    unfold renLe at h
    split at h
    · rename_i a b a' b' hg ht
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hA, hAB⟩, hB⟩ := h
      rw [eqParts_eq hg, eqParts_eq ht]
      refine interpret_equal_mono (renLe_interp n hA he hs) (fun m ha' => ?_) (renEq_interp n hB he hs)
      rcases hAB with hAB | hAB
      · exact Or.inl (renLe_interp n hAB (agree_nil _) (agree_nil _) m ha')
      · exact Or.inr (renLe_interp n hAB (agree_sw he) (agree_sw hs) m ha')
    · split at h
      · rename_i i φ ψ j φ' ψ' hg ht
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
        obtain ⟨hij, hgt⟩ := h
        intro m hm
        have hi := ((orParts_interp hg m).mp hm).2
        obtain ⟨⟨a, ha, ham⟩, _⟩ := (orChain_interp (I := I) (e := e) i m n g).mp ⟨hm, hi⟩
        obtain ⟨b, hb, hab⟩ := hgt a ha
        exact ((orChain_interp (I := I) (e := e') j m n t).mpr
          ⟨⟨b, hb, renLe_interp n hab he hs m ham⟩, renLe_interp n hij he hs m hi⟩).1
      · simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · split at h
          · rename_i j φ' ψ' ht
            simp only [Bool.and_eq_true, List.any_eq_true] at h
            obtain ⟨hj, b, hb, hgb⟩ := h
            intro m hm
            exact ((orChain_interp (I := I) (e := e') j m n t).mpr
              ⟨⟨b, hb, renLe_interp n hgb he hs m hm⟩, renLe_interp n hj he hs m hm⟩).1
          · cases h
        · split at h
          · rename_i x i y j hg ht
            simp only [Bool.and_eq_true] at h
            intro m hm
            rw [notParts_eq hg, interpret_conj, interpret_neg] at hm
            rw [notParts_eq ht, interpret_conj, interpret_neg]
            have hj := renLe_interp n h.1 he hs m hm.2
            exact ⟨fun hy => hm.1 (renLe_interp n h.2 (agree_sw he) (agree_sw hs) m
              (interpret_conj.mpr ⟨hy, hj⟩)), hj⟩
          · cases h
        · split at h
          · split at h
            · intro m
              simp only [Pattern.interpret, he _ _ h]
              exact id
            · intro m
              simp only [Pattern.interpret, hs _ _ h]
              exact id
            · intro m; exact id
            · rename_i a b _
              intro m
              simp only [decide_eq_true_eq] at h
              subst h
              exact id
            · rename_i a b c d _
              simp only [Bool.and_eq_true] at h
              intro m
              simp only [Pattern.interpret]
              rintro ⟨u, v, hu, hv, hm⟩
              exact ⟨u, v, renLe_interp n h.1 he hs u hu, renLe_interp n h.2 he hs v hv, hm⟩
            · rename_i a b c d _
              simp only [Bool.and_eq_true] at h
              intro m
              simp only [Pattern.interpret]
              intro hm hc
              exact renLe_interp n h.2 he hs m (hm (renLe_interp n h.1 (agree_sw he) (agree_sw hs) m hc))
            · intro m
              simp only [Pattern.interpret]
              rintro ⟨u, hu⟩
              exact ⟨u, renLe_interp n h (e := ⟨_, e.evalSvar⟩) (e' := ⟨_, e'.evalSvar⟩)
                (agree_cons he _ _ u) hs m hu⟩
            · intro m
              simp only [Pattern.interpret]
              intro hm B hc
              exact hm B fun m' hm' => hc m' (renLe_interp n h
                (e := ⟨e.evalEvar, Function.update e.evalSvar _ B⟩)
                (e' := ⟨e'.evalEvar, Function.update e'.evalSvar _ B⟩) he (agree_cons hs _ _ B) m' hm')
            · cases h
          · simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
            intro m hm
            have hg := conjOffers_interp (I := I) (n := n) hm
            rcases h with ⟨_, a, ha, hab⟩ | h
            · exact renLe_interp n hab he hs m (hg a ha)
            rw [conjOps_interp m n t]
            intro b hb
            rcases h b hb with ⟨a, ha, hab⟩ | ⟨_, hall⟩
            · exact renLe_interp n hab he hs m (hg a ha)
            · rw [conjChain_interp m n b]
              intro b' hb'
              obtain ⟨a, ha, hab⟩ := hall b' hb'
              exact renLe_interp n hab he hs m (hg a ha)

/-- **A pattern inside another up to renaming implies it at validity**, whatever the pairs. -/
theorem renLe_sat {M : Type} {I : Interpretation Sym M} {n : Nat} {ee : List (EVar × EVar)}
    {se : List (SVar × SVar)} {g t : P} (h : renLe n ee se g t = true) : (I ⊧ᴵ g) → (I ⊧ᴵ t) :=
  fun hg e' m => renLe_interp (I := I) n h (e := ⟨lft ee e'.evalEvar, lft se e'.evalSvar⟩)
    (lft_agree ee _) (lft_agree se _) m (hg _ m)

/-! ## The checkers with the free variables paired -/

/-- The free set variables of a pattern in order of occurrence, `bound` the binders around it. -/
def freeOccS (bound : List SVar) : P → List SVar
  | .svar X => if bound.contains X then [] else [X]
  | .application a b | .implication a b => freeOccS bound a ++ freeOccS bound b
  | .existential _ a => freeOccS bound a
  | .mu X a => freeOccS (X :: bound) a
  | _ => []

/-- The free set variables of `g` and of `t`, paired in order of first occurrence. -/
def freeSEnv (g t : P) : List (SVar × SVar) :=
  ((freeOccS [] g).eraseDups).zip ((freeOccS [] t).eraseDups)

/-- `renEq` with the free element and set variables paired in order of first occurrence, and
then with the free set variables standing for themselves. -/
def renEqB (g t : P) : Bool :=
  renEq acFuel (freeEnv g t) (freeSEnv g t) g t || renEq acFuel (freeEnv g t) [] g t

/-- `renLe` with the free element and set variables paired in order of first occurrence. -/
def renLeB (g t : P) : Bool := renLe acFuel (freeEnv g t) (freeSEnv g t) g t

theorem renEqB_sat {M : Type} {I : Interpretation Sym M} {g t : P} (h : renEqB g t = true) :
    (I ⊧ᴵ g) ↔ (I ⊧ᴵ t) := by
  unfold renEqB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact renEq_sat h
  · exact renEq_sat h

theorem renLeB_sat {M : Type} {I : Interpretation Sym M} {g t : P} (h : renLeB g t = true) :
    (I ⊧ᴵ g) → (I ⊧ᴵ t) :=
  renLe_sat h

/-- `acEqB`'s callers can take `renEqB`: it accepts every pair `acEqB` does. -/
theorem acEqB_renEqB {g t : P} (h : acEqB g t = true) : renEqB g t = true := by
  unfold renEqB
  rw [Bool.or_eq_true_iff]
  exact Or.inr (acEq_renEq acFuel (by simp) h)

/-! ## A premise added in front -/

/-- `h₁ ⇒ h₂ ⇒ … ⇒ q`. -/
def impAll : List P → P → P
  | [], q => q
  | h :: hs, q => h ⇒ impAll hs q

section Premise

variable {M : Type} {I : Interpretation Sym M}

theorem sat_imp_of_sat {q : P} (h : P) (hq : I ⊧ᴵ q) : I ⊧ᴵ (h ⇒ q) := by
  intro e m
  simp only [Pattern.interpret]
  exact fun _ => hq e m

theorem sat_impAll_of_sat {q : P} (hq : I ⊧ᴵ q) : ∀ hs : List P, I ⊧ᴵ impAll hs q
  | [] => hq
  | h :: hs => sat_imp_of_sat h (sat_impAll_of_sat hq hs)

/-- An item `h₁ ⇒ … ⇒ q'` whose conclusion contains the sentence `q` up to renaming is implied
by `q`. -/
theorem sat_impAll_of_renLe {n : Nat} {ee : List (EVar × EVar)} {se : List (SVar × SVar)} {q q' : P}
    (hr : renLe n ee se q q' = true) (hq : I ⊧ᴵ q) (hs : List P) : I ⊧ᴵ impAll hs q' :=
  sat_impAll_of_sat (renLe_sat hr hq) hs

theorem sat_imp_of_renLe {n : Nat} {ee : List (EVar × EVar)} {se : List (SVar × SVar)} {q q' : P}
    (hr : renLe n ee se q q' = true) (hq : I ⊧ᴵ q) (h : P) : I ⊧ᴵ (h ⇒ q') :=
  sat_imp_of_sat h (renLe_sat hr hq)

/-- An item `h ⇒ q'` with `q'` the sentence `q` renamed is implied by `q`. -/
theorem sat_imp_of_renEq {n : Nat} {ee : List (EVar × EVar)} {se : List (SVar × SVar)} {q q' : P}
    (hr : renEq n ee se q q' = true) (hq : I ⊧ᴵ q) (h : P) : I ⊧ᴵ (h ⇒ q') :=
  sat_imp_of_sat h ((renEq_sat hr).mp hq)

theorem sat_impAll_of_renEq {n : Nat} {ee : List (EVar × EVar)} {se : List (SVar × SVar)} {q q' : P}
    (hr : renEq n ee se q q' = true) (hq : I ⊧ᴵ q) (hs : List P) : I ⊧ᴵ impAll hs q' :=
  sat_impAll_of_sat ((renEq_sat hr).mp hq) hs

end Premise

/-! ## Tests, on hand-written patterns -/

section Tests

private def ev (k : Nat) : P := .evar ⟨k⟩
private def sv (k : Nat) : P := .svar ⟨k⟩
private def f : P := sym .next
private def C : P := sym .sortSort

/-- `renEq` with the free variables paired as `renEqB` pairs them, at a small depth. -/
private def rq (g t : P) : Bool := renEq 40 (freeEnv g t) (freeSEnv g t) g t
private def rl (g t : P) : Bool := renLe 60 (freeEnv g t) (freeSEnv g t) g t

-- An exclusion over a reused name against one named apart, free names differing too:
-- `f x ⋀ ∼∃x. f x y` against `f u ⋀ ∼∃w. f w y'`.
example : rq (f ⬝ ev 1 ⋀ ∼(∃∃ ⟨1⟩ (f ⬝ ev 1 ⬝ ev 2)))
    (f ⬝ ev 5 ⋀ ∼(∃∃ ⟨7⟩ (f ⬝ ev 7 ⬝ ev 6))) = true := by
  decide
-- The binder shadows the free name on the left only: inside, `x` is the bound one.
example : rq (f ⬝ ev 1 ⋀ ∼(∃∃ ⟨1⟩ (f ⬝ ev 1))) (f ⬝ ev 5 ⋀ ∼(∃∃ ⟨7⟩ (f ⬝ ev 5))) = false := by decide
-- Capture: `∃y. x y` against `∃z. z z`.
example : rq (∃∃ ⟨2⟩ (ev 1 ⬝ ev 2)) (∃∃ ⟨3⟩ (ev 3 ⬝ ev 3)) = false := by decide
example : renEq 40 [(⟨1⟩, ⟨3⟩)] [] (∃∃ ⟨2⟩ (ev 1 ⬝ ev 2)) (∃∃ ⟨3⟩ (ev 3 ⬝ ev 3)) = false := by decide
-- Not one-to-one, either way: `x y` against `z z`.
example : rq (ev 1 ⬝ ev 2) (ev 3 ⬝ ev 3) = false := by decide
example : rq (ev 3 ⬝ ev 3) (ev 1 ⬝ ev 2) = false := by decide
example : renEq 40 [(⟨1⟩, ⟨3⟩), (⟨2⟩, ⟨3⟩)] [] (ev 1 ⬝ ev 2) (ev 3 ⬝ ev 3) = false := by decide
-- A free variable no pair names stands for itself, and only for itself.
example : renEq 40 [] [] (ev 4 ⬝ ev 4) (ev 4 ⬝ ev 4) = true := by decide
example : renEq 40 [(⟨1⟩, ⟨4⟩)] [] (ev 4) (ev 4) = false := by decide
-- Set variables: `μX. X Y` against `μZ. Z W`; capture of the free `Y` by `μY`; shadowing.
example : rq (.mu ⟨1⟩ (sv 1 ⬝ sv 2)) (.mu ⟨3⟩ (sv 3 ⬝ sv 4)) = true := by decide
example : renEq 40 [] [] (.mu ⟨1⟩ (sv 1 ⬝ sv 2)) (.mu ⟨3⟩ (sv 3 ⬝ sv 4)) = false := by decide
example : rq (.mu ⟨1⟩ (sv 1 ⬝ sv 2)) (.mu ⟨2⟩ (sv 2 ⬝ sv 2)) = false := by decide
example : rq (.mu ⟨1⟩ (.mu ⟨1⟩ (sv 1))) (.mu ⟨3⟩ (.mu ⟨4⟩ (sv 4))) = true := by decide
example : rq (.mu ⟨1⟩ (.mu ⟨1⟩ (sv 1))) (.mu ⟨3⟩ (.mu ⟨4⟩ (sv 3))) = false := by decide
-- Disjunct order, at one sort.
example : renEq 40 [(⟨1⟩, ⟨3⟩), (⟨2⟩, ⟨4⟩)] []
    (sOr C (f ⬝ ev 1) (ev 2)) (sOr C (ev 4) (f ⬝ ev 3)) = true := by
  decide

/-- A rule's translated axiom `x ∈ ⟦C⟧ ⇒ (sRewrites C (f x ⋀ ⟦C⟧ x ⋀ ds) (f x) ≡ ⟦C⟧)`, its
antecedent's operands `f x`, `⟦C⟧ x` and then `ds`, at the variable `x`. -/
private def ruleAx (x : Nat) (ds : List P) : P :=
  ((⟨x⟩ : EVar) ∈∈ inhOf C) ⇒
    (sRewrites C (conjList ([f ⬝ ev x, inhOf C ⬝ ev x] ++ ds)) (f ⬝ ev x) ≡ inhOf C)

-- The rule's item, with the premise `⌈f x⌉` added, contains the text's sentence, named apart.
example : rl (ruleAx 1 []) (ruleAx 5 [sCeil C C (f ⬝ ev 5)]) = true := by decide
-- and not the other way round,
example : rl (ruleAx 5 [sCeil C C (f ⬝ ev 5)]) (ruleAx 1 []) = false := by decide
-- and without it.
example : rl (ruleAx 1 []) (ruleAx 5 []) = true := by decide
-- An added guard: `x ∈ ⟦C⟧ ⋀ y ∈ ⟦C⟧ ⇒ q` contains `x ∈ ⟦C⟧ ⇒ q`.
example : rl (((⟨1⟩ : EVar) ∈∈ inhOf C) ⇒ (f ⬝ ev 1))
    ((((⟨3⟩ : EVar) ∈∈ inhOf C) ⋀ ((⟨4⟩ : EVar) ∈∈ inhOf C)) ⇒ (f ⬝ ev 3)) = true := by
  decide
-- A renamed equation whose left side is not within the sort: `x ∈ ⟦C⟧ ⇒ (∃y. f x y) ≡ ⟦C⟧`.
example : rl (((⟨1⟩ : EVar) ∈∈ inhOf C) ⇒ ((∃∃ ⟨2⟩ (f ⬝ ev 1 ⬝ ev 2)) ≡ inhOf C))
    (((⟨5⟩ : EVar) ∈∈ inhOf C) ⇒ ((∃∃ ⟨1⟩ (f ⬝ ev 5 ⬝ ev 1)) ≡ inhOf C)) = true := by
  decide
-- Conjunction is associative on both sides: `L ⋀ (⊤ ⋀ D)` against `(L ⋀ ⊤) ⋀ D`, either way, as a
-- rule's left side (the kernel's item against the text's guarded left side).
example : rl (ruleAx 1 []) (((⟨5⟩ : EVar) ∈∈ inhOf C) ⇒
    (sRewrites C ((f ⬝ ev 5 ⋀ inhOf C ⬝ ev 5) ⋀ sCeil C C (f ⬝ ev 5)) (f ⬝ ev 5) ≡ inhOf C)) = true := by
  decide
example : rl (((⟨5⟩ : EVar) ∈∈ inhOf C) ⇒
    (sRewrites C ((f ⬝ ev 5 ⋀ inhOf C ⬝ ev 5) ⋀ sCeil C C (f ⬝ ev 5)) (f ⬝ ev 5) ≡ inhOf C))
    (ruleAx 1 [sCeil C C (f ⬝ ev 1)]) = true := by
  decide
example : rl (ruleAx 1 [sCeil C C (f ⬝ ev 1)]) (((⟨5⟩ : EVar) ∈∈ inhOf C) ⇒
    (sRewrites C ((f ⬝ ev 5 ⋀ inhOf C ⬝ ev 5) ⋀ sCeil C C (f ⬝ ev 5)) (f ⬝ ev 5) ≡ inhOf C)) = true := by
  decide
-- and no operand is lost by it: the side with fewer operands is not inside the other's premise.
example : rl ((f ⬝ ev 1 ⋀ ev 2) ⋀ ev 3) (f ⬝ ev 1 ⋀ (ev 2 ⋀ ev 3)) = true := by decide
example : rl (f ⬝ ev 1 ⋀ ev 3) ((f ⬝ ev 1 ⋀ ev 2) ⋀ ev 3) = false := by decide
-- The unit of a sorted disjunction: within the sort, `a` is inside `a ∨[C] ⊥[C]`,
example : rl (f ⬝ ev 1 ⋀ inhOf C) (sOr C (f ⬝ ev 1) (sBot C)) = true := by decide
-- and `a` alone is not: the disjunction is within its sort.
example : rl (f ⬝ ev 1) (sOr C (f ⬝ ev 1) (sBot C)) = false := by decide
-- So under a sorted negation the unit goes: `¬[C] (a ∨[C] ⊥[C])` is inside `¬[C] a`,
example : rl (sNot C (sOr C (f ⬝ ev 1) (sBot C))) (sNot C (f ⬝ ev 1)) = true := by decide
-- as an operand of a conjunction too, whatever the nesting,
example : rl ((sNot C (sOr C (f ⬝ ev 1) (sBot C)) ⋀ ev 2) ⋀ ev 3) (sNot C (f ⬝ ev 1) ⋀ (ev 2 ⋀ ev 3)) = true := by
  decide
-- and not at another sort.
example : rl (sNot C (sOr C (f ⬝ ev 1) (sBot C))) (sNot f (f ⬝ ev 1)) = false := by decide +kernel
-- A conjunction with a sorted negation among its operands is inside one that contains it.
example : rl (sNot C (sOr C (f ⬝ ev 1) (sBot C)) ⋀ ev 2) (sNot C (f ⬝ ev 1)) = true := by decide
-- An equation does not grow on its right side: `x ≡ ⟦C⟧` is not inside `x ≡ f x`.
example : rl (ev 1 ≡ inhOf C) (ev 1 ≡ f ⬝ ev 1) = false := by decide

end Tests

end Rename

end KCore
