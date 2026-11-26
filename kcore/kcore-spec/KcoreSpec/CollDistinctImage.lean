/-
  `CollDistinctSem.CollDistinctImage`, proved (lanes L23c, L23d): the image of the schema
  kk:t34-collection-values `[ruling.kore]` (2)(c) is `CollDistinct` at the collection's names
  (`collDistinctImage`).

  - `tr_collTermFrom`: the image of a term `Tn` holds of the elements `TermHolds` gives at the
    items the valuation gives the term's variables (`itemsAt`).
  - `tr_collSame`: the image of `P` is the sort `S` where the two sides' items are `SameItems`.
    This is where `SameItems` is checked against the ruling's cases.
  - `collDistinct_image_mpr`: from the predicate to the schema; the guards give the items' sorts.
  - `collDistinct_image_mp`: from the schema to the predicate, at the valuation built from the
    items (`tblVal`, `nameVal`); the names `{side}{i}` are apart (`name_inj`, `fams_inj`).
-/
import KcoreSpec.CollDistinctSem

set_option autoImplicit false

namespace KCore
namespace CollDistinctSem

open ML Faithful
open KoreAML (VarTable)

variable {M : Type} {I : Interpretation KoreAML.Sym M}

abbrev fieldSort (K : String) := Spec.namedSort ("Sort" ++ K)

/-- The element a valuation gives the variable `n` at its declared sort of the table. -/
def varAt (t : VarTable) (ev : Valuation M) (n : String) (K : String := "KItem") : M :=
  ev.evalEvar (t.ev (.evar n (fieldSort K)))

/-- The `i`-th item of a side at a valuation: the arguments of `Spec.collItemAt c side i`. -/
def itemAt (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i : Nat) (K V : String := "KItem") : List M :=
  if c.dom = "MAP.Map" then [varAt t ev s!"{side ++ "K"}{i}" K, varAt t ev s!"{side ++ "V"}{i}" V]
  else [varAt t ev s!"{side}{i}" K]

/-- The `n` items of a side from the `i`-th on. -/
def itemsAt (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i n : Nat) (K V : String := "KItem") :
    List (List M) :=
  (List.range n).map fun j => itemAt c t ev side (i + j) K V

theorem itemsAt_succ (K V : String) (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i n : Nat) :
    itemsAt c t ev side i (n + 1) K V = itemAt c t ev side i K V :: itemsAt c t ev side (i + 1) n K V := by
  unfold itemsAt
  rw [List.range_succ_eq_map]
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem tr_app0 (t : VarTable) {al : List String} {f : String} (hf : al.contains f = false) (ps : List Kore.Pattern) :
    KoreAML.tr ⟨t, al⟩ (Spec.app0 f ps) =
      KoreAML.appList (KoreAML.sym (.symbol f)) (ps.map (KoreAML.tr ⟨t, al⟩)) := by
  have key : ∀ (ps : List Kore.Pattern) (acc : KoreAML.P),
      KoreAML.trArgs ⟨t, al⟩ acc ps = KoreAML.appList acc (ps.map (KoreAML.tr ⟨t, al⟩)) := by
    intro ps
    induction ps with
    | nil => intro acc; simp [KoreAML.trArgs, KoreAML.appList]
    | cons p ps ih => intro acc; simp [KoreAML.trArgs, KoreAML.appList, ih]
  unfold Spec.app0
  have hf' : f ∉ al := by simpa using hf
  rw [KoreAML.tr]
  simp [hf', KoreAML.trSortApp, key]

/-- The image of `ELEM{}(Ei)` (for a map `ELEM{}(Ki, Vi)`): the element symbol at the item. -/
theorem tr_collItemAt (K V : String) (c : Spec.CollAt) (t : VarTable) {al : List String} (he : al.contains c.elem = false)
    (ev : Valuation M) (side : String) (i : Nat) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (Spec.collItemAt c side i (fieldSort K) (fieldSort V))).interpret I ev m ↔ SymE I c.elem (itemAt c t ev side i K V) m := by
  unfold Spec.collItemAt itemAt
  split
  · rw [tr_app0 t he]
    exact interp_symList _ _ _ (.cons (fun _ => Iff.rfl) (.cons (fun _ => Iff.rfl) .nil)) m
  · rw [tr_app0 t he]
    exact interp_symList _ _ _ (.cons (fun _ => Iff.rfl) .nil) m

/-- **The image of a term `Tn`** from the item `i` on, at any valuation: the elements `TermHolds`
gives at the items the valuation gives the term's variables. -/
theorem tr_collTermFrom (K V : String) (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hc : al.contains c.concat = false) (ev : Valuation M) (side : String) :
    ∀ (n i : Nat) (a : M), (KoreAML.tr ⟨t, al⟩ (Spec.collTermFrom c side i n (fieldSort K) (fieldSort V))).interpret I ev a ↔
      TermHolds I c.unit c.elem c.concat (itemsAt c t ev side i n K V) a
  | 0, i, a => by
    simp only [Spec.collTermFrom, itemsAt, List.range_zero, List.map_nil, TermHolds]
    rw [tr_app0 t hu]
    exact interp_symList _ _ _ .nil a
  | n + 1, i, a => by
    rw [itemsAt_succ]
    simp only [Spec.collTermFrom, TermHolds]
    rw [tr_app0 t hc, interp_appList]
    constructor
    · rintro ⟨f, hf, bs, hbs, happ⟩
      match bs, hbs with
      | [el, b], .cons h0 (.cons h1 .nil) =>
        exact ⟨el, b, (tr_collItemAt K V c t he ev side i el).mp h0,
          (tr_collTermFrom K V c t hu he hc ev side n (i + 1) b).mp h1, f, hf, happ⟩
    · rintro ⟨el, b, h0, h1, f, hf, happ⟩
      exact ⟨f, hf, [el, b], .cons ((tr_collItemAt K V c t he ev side i el).mpr h0)
        (.cons ((tr_collTermFrom K V c t hu he hc ev side n (i + 1) b).mpr h1) .nil), happ⟩

/-- The image of `Tn(E1, ..., En)` at a side's variables. -/
theorem tr_collTerm (K V : String) (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hc : al.contains c.concat = false) (ev : Valuation M) (side : String)
    (n : Nat) (a : M) : (KoreAML.tr ⟨t, al⟩ (Spec.collTerm c side n (fieldSort K) (fieldSort V))).interpret I ev a ↔
      TermHolds I c.unit c.elem c.concat (itemsAt c t ev side 1 n K V) a :=
  tr_collTermFrom K V c t hu he hc ev side n 1 a

/-! ## The image of `Q`: two items are one -/

/-- Each element of an item is of the sort `σ`. -/
def ItemIn (I : Interpretation KoreAML.Sym M) (σ : M) (x : List M) : Prop := ∀ a ∈ x, KoreAML.Inh I σ a

/-- The declared fields of this item belong to their respective carriers. -/
def FieldsIn (I : Interpretation KoreAML.Sym M) (c : Spec.CollAt) (t : VarTable) (ev : Valuation M)
    (K V : String) (σK σV : M) (side : String) (i : Nat) : Prop :=
  if c.dom = "MAP.Map" then KoreAML.Inh I σK (varAt t ev s!"{side ++ "K"}{i}" K) ∧
    KoreAML.Inh I σV (varAt t ev s!"{side ++ "V"}{i}" V)
  else KoreAML.Inh I σK (varAt t ev s!"{side}{i}" K)

section
variable [Inhabited M] (hD : KoreAML.DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat)
include hD hc

/-- `\equals{K, S}(x, y)` at two variables of `K`, the first one's value in
the sort: the sort `S` where the values are equal, empty where they are not. -/
theorem tr_equalsVars (K : String) (t : VarTable) (al : List String) (ev : Valuation M) {S : String} {σ σK : M}
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP K).interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (x y : String) (hx : KoreAML.Inh I σK (varAt t ev x K)) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (.equals (fieldSort K) (Spec.namedSort ("Sort" ++ S)) (Spec.evP x (fieldSort K))
      (Spec.evP y (fieldSort K)))).interpret I ev m ↔ KoreAML.Inh I σ m ∧ varAt t ev x K = varAt t ev y K := by
  rw [KoreAML.tr]
  simp only [fieldSort, Spec.namedSort, KoreAML.trSort_const]
  refine (KoreAML.interp_sEquals hD hc (φ := .evar (t.ev (.evar x (fieldSort K))))
    (ψ := .evar (t.ev (.evar y (fieldSort K)))) hK hS hσK hσ m).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h
    exact ((h _ hx).mp rfl).symm ▸ rfl
  · intro h a _
    show a = varAt t ev x K ↔ a = varAt t ev y K
    rw [h]

/-! ## The image of `P`: the connectives -/

omit [Inhabited M] hc in
/-- `\top{S}()` at a sort constant: the sort. -/
theorem tr_top (t : VarTable) (al : List String) (ev : Valuation M) {S : String} {σ : M}
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (.top (Spec.namedSort ("Sort" ++ S)))).interpret I ev m ↔ KoreAML.Inh I σ m := by
  rw [KoreAML.tr]
  simp only [Spec.namedSort, KoreAML.trSort_const]
  rw [KoreAML.interp_sTop hD rfl]
  exact KoreAML.interp_inhOf_of hS

omit [Inhabited M] hc in
/-- `\bottom{S}()` at a sort constant: no element. -/
theorem tr_bottom (t : VarTable) (al : List String) (ev : Valuation M) (S : String) (m : M) :
    ¬ (KoreAML.tr ⟨t, al⟩ (.bottom (Spec.namedSort ("Sort" ++ S)))).interpret I ev m := by
  rw [KoreAML.tr]
  simp only [Spec.namedSort, KoreAML.trSort_const]
  unfold KoreAML.sBot
  rw [KoreAML.interp_sNot, KoreAML.interp_sTop hD rfl]
  exact fun h => h.1 h.2

omit [Inhabited M] hD hc in
/-- `\and{s}(φ₁,…,φₙ)` with at least one operand: each operand holds (as
`Faithful.interp_trAndList`, which this file does not import). -/
theorem interp_trAndList {ctx : KoreAML.Ctx} {s : KoreAML.P} {e : Valuation M} {m : M} :
    ∀ {ps : List Kore.Pattern}, ps ≠ [] →
      ((KoreAML.trAndList ctx s ps).interpret I e m ↔ ∀ p ∈ ps, (KoreAML.tr ctx p).interpret I e m)
  | [], h => absurd rfl h
  | [p], _ => by simp [KoreAML.trAndList]
  | p :: q :: ps, _ => by
    rw [KoreAML.trAndList, KoreAML.interp_sAnd, interp_trAndList (List.cons_ne_nil _ _)]
    simp only [List.mem_cons, forall_eq_or_imp]

omit [Inhabited M] hD hc in
/-- "A conjunction of one pattern is that pattern": `andOne` of at least one pattern holds where
each does. -/
theorem tr_andOne {ctx : KoreAML.Ctx} {S : Kore.KSort} {e : Valuation M} {m : M} :
    ∀ {ps : List Kore.Pattern}, ps ≠ [] →
      ((KoreAML.tr ctx (Spec.andOne S ps)).interpret I e m ↔ ∀ p ∈ ps, (KoreAML.tr ctx p).interpret I e m)
  | [], h => absurd rfl h
  | [p], _ => by simp [Spec.andOne]
  | p :: q :: ps, _ => by
    show (KoreAML.tr ctx (.and S (p :: q :: ps))).interpret I e m ↔ _
    rw [KoreAML.tr]
    exact interp_trAndList (List.cons_ne_nil _ _)

omit [Inhabited M] hD hc in
/-- `\or{s}(φ₁,…,φₙ)` with at least one operand, each inside the sort: one operand holds. -/
theorem interp_trOrList {ctx : KoreAML.Ctx} {s : KoreAML.P} {e : Valuation M} {m : M} :
    ∀ {ps : List Kore.Pattern}, ps ≠ [] →
      (∀ p ∈ ps, (KoreAML.tr ctx p).interpret I e m → (KoreAML.inhOf s).interpret I e m) →
      ((KoreAML.trOrList ctx s ps).interpret I e m ↔ ∃ p ∈ ps, (KoreAML.tr ctx p).interpret I e m)
  | [], h, _ => absurd rfl h
  | [p], _, _ => by simp [KoreAML.trOrList]
  | p :: q :: ps, _, hin => by
    rw [KoreAML.trOrList, KoreAML.interp_sOr,
      interp_trOrList (List.cons_ne_nil _ _) (fun r hr => hin r (List.mem_cons_of_mem _ hr))]
    constructor
    · rintro ⟨_, h | ⟨r, hr, h⟩⟩
      · exact ⟨p, List.mem_cons_self .., h⟩
      · exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · rintro ⟨r, hr, h⟩
      refine ⟨hin r hr h, ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl h
      · exact .inr ⟨r, hr, h⟩

omit [Inhabited M] hD hc in
/-- "A disjunction of one pattern is that pattern": `orOne` of at least one pattern, each inside
the sort, holds where one does. -/
theorem tr_orOne {ctx : KoreAML.Ctx} {S : Kore.KSort} {e : Valuation M} {m : M} :
    ∀ {ps : List Kore.Pattern}, ps ≠ [] →
      (∀ p ∈ ps, (KoreAML.tr ctx p).interpret I e m →
        (KoreAML.inhOf (KoreAML.trSort ctx.vars S)).interpret I e m) →
      ((KoreAML.tr ctx (Spec.orOne S ps)).interpret I e m ↔ ∃ p ∈ ps, (KoreAML.tr ctx p).interpret I e m)
  | [], h, _ => absurd rfl h
  | [p], _, _ => by simp [Spec.orOne]
  | p :: q :: ps, _, hin => by
    show (KoreAML.tr ctx (.or S (p :: q :: ps))).interpret I e m ↔ _
    rw [KoreAML.tr]
    exact interp_trOrList (List.cons_ne_nil _ _) hin

/-- **The image of `Q`** at the `i`-th item of a side and the `j`-th of another, the first one's
fields in their declared carriers: the sort `S` where the two items are equal. -/
theorem tr_collSameItem (c : Spec.CollAt) (t : VarTable) (al : List String) (ev : Valuation M) {S : String}
    {K V : String} {σ σK σV : M} (hcS : c.S = Spec.namedSort ("Sort" ++ S))
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP K).interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (hV : ∀ a, (KoreAML.Cons.sortP V).interpret I ev a ↔ a = σV) (hσV : KoreAML.IsSort I σV)
    (a : String) (i : Nat) (b : String) (j : Nat) (ha : FieldsIn I c t ev K V σK σV a i) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (Spec.collSameItem c a i b j (fieldSort K) (fieldSort V))).interpret I ev m ↔
      KoreAML.Inh I σ m ∧ itemAt c t ev a i K V = itemAt c t ev b j K V := by
  have q := fun (x y : String) hx => tr_equalsVars hD hc K t al ev hS hσ hK hσK x y hx m
  have qv := fun (x y : String) hx => tr_equalsVars hD hc V t al ev hS hσ hV hσV x y hx m
  by_cases hm : c.dom = "MAP.Map"
  · simp only [FieldsIn, itemAt, hm, ite_true] at ha ⊢
    simp only [Spec.collSameItem, hm, ite_true, hcS, Spec.collItemVar]
    rw [KoreAML.tr, interp_trAndList (by simp)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [q _ _ ha.1, qv _ _ ha.2]
    simp only [List.cons.injEq, and_true]
    constructor
    · rintro ⟨⟨h, h1⟩, _, h2⟩; exact ⟨h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨h, h1⟩, h, h2⟩
  · simp only [FieldsIn, itemAt, hm, ite_false] at ha ⊢
    simp only [Spec.collSameItem, hm, ite_false, hcS, Spec.collItemVar]
    rw [q _ _ ha]
    simp only [List.cons.injEq, and_true]

omit [Inhabited M] hD hc in
theorem itemsAt_one (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (n : Nat) (K V : String) :
    itemsAt c t ev side 1 n K V = ((List.range n).map (· + 1)).map (fun i => itemAt c t ev side i K V) := by
  simp [itemsAt, Nat.add_comm]

/-- **The image of `P`**, the fields of both sides in their declared carriers: the sort `S` where the two
sides' items are the same for the kind (`SameItems`), and no element where they are not. This is
where `SameItems` is checked against the ruling's cases. -/
theorem tr_collSame (c : Spec.CollAt) (t : VarTable) (al : List String) (ev : Valuation M) {S : String}
    {K V : String} {σ σK σV : M} (hcS : c.S = Spec.namedSort ("Sort" ++ S))
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP K).interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (hV : ∀ a, (KoreAML.Cons.sortP V).interpret I ev a ↔ a = σV) (hσV : KoreAML.IsSort I σV)
    (n m : Nat) (hE : ∀ i ∈ (List.range n).map (· + 1), FieldsIn I c t ev K V σK σV "E" i)
    (hF : ∀ j ∈ (List.range m).map (· + 1), FieldsIn I c t ev K V σK σV "F" j) (a : M) :
    (KoreAML.tr ⟨t, al⟩ (Spec.collSame c n m (fieldSort K) (fieldSort V))).interpret I ev a ↔
      KoreAML.Inh I σ a ∧ SameItems (decide (c.dom = "LIST.List")) (itemsAt c t ev "E" 1 n K V) (itemsAt c t ev "F" 1 m K V) := by
  have Q := fun (x : String) i (y : String) j hx => tr_collSameItem hD hc c t al ev hcS hS hσ hK hσK hV hσV x i y j hx a
  have hinh : (KoreAML.inhOf (KoreAML.trSort t c.S)).interpret I ev a ↔ KoreAML.Inh I σ a := by
    rw [hcS]
    simp only [Spec.namedSort, KoreAML.trSort_const]
    exact KoreAML.interp_inhOf_of hS
  have hR : ∀ (A B : String) (LA LB : List Nat), LB ≠ [] → (∀ i ∈ LA, FieldsIn I c t ev K V σK σV A i) →
      ∀ i ∈ LA, ((KoreAML.tr ⟨t, al⟩ (Spec.orOne c.S (LB.map fun j => Spec.collSameItem c A i B j (fieldSort K) (fieldSort V)))).interpret I ev a ↔
        KoreAML.Inh I σ a ∧ ∃ j ∈ LB, itemAt c t ev A i K V = itemAt c t ev B j K V) := by
    intro A B LA LB hLB hA i hi
    rw [tr_orOne (by simpa using hLB) (fun p hp h => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact hinh.mpr ((Q A i B j (hA i hi)).mp h).1)]
    constructor
    · rintro ⟨_, hp, h⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have := (Q A i B j (hA i hi)).mp h
      exact ⟨this.1, j, hj, this.2⟩
    · rintro ⟨h, j, hj, e⟩
      exact ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, (Q A i B j (hA i hi)).mpr ⟨h, e⟩⟩
  have hnil : ∀ k : Nat, (List.range k).map (· + 1) = [] ↔ k = 0 := fun k => by simp
  rw [itemsAt_one, itemsAt_one]
  unfold Spec.collSame
  simp only []
  generalize hLn : (List.range n).map (· + 1) = L at hE ⊢
  generalize hLm : (List.range m).map (· + 1) = L' at hF ⊢
  have hn : L = [] ↔ n = 0 := hLn ▸ hnil n
  have hm : L' = [] ↔ m = 0 := hLm ▸ hnil m
  have hlen : n = m → L = L' := fun h => by rw [← hLn, ← hLm, h]
  have hlen' : L.length = L'.length → n = m := fun h => by simpa [← hLn, ← hLm] using h
  by_cases h0 : n = 0 ∧ m = 0
  · rw [if_pos h0, hcS, tr_top hD t al ev hS, hn.mpr h0.1, hm.mpr h0.2]
    simp [SameItems]
  rw [if_neg h0]
  by_cases h1 : n = 0 ∨ m = 0
  · rw [if_pos h1, hcS]
    refine iff_of_false (tr_bottom hD t al ev S a) ?_
    rintro ⟨_, hs⟩
    unfold SameItems at hs
    split at hs
    · exact h0 (by have := hlen' (by simpa using congrArg List.length hs); omega)
    · rcases h1 with h1 | h1
      · rw [hn.mpr h1] at hs
        cases L' with
        | nil => exact h0 ⟨h1, hm.mp rfl⟩
        | cons j _ => simpa using hs.2 _ (List.mem_map.mpr ⟨j, List.mem_cons_self .., rfl⟩)
      · rw [hm.mpr h1] at hs
        cases L with
        | nil => exact h0 ⟨hn.mp rfl, h1⟩
        | cons i _ => simpa using hs.1 _ (List.mem_map.mpr ⟨i, List.mem_cons_self .., rfl⟩)
  rw [if_neg h1]
  have hL : L ≠ [] := fun h => h1 (.inl (hn.mp h))
  have hL' : L' ≠ [] := fun h => h1 (.inr (hm.mp h))
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil L hL
  by_cases hl : c.dom = "LIST.List"
  · rw [if_pos hl]
    have hs : ∀ X Y : List (List M), SameItems (decide (c.dom = "LIST.List")) X Y ↔ X = Y := fun X Y => by
      simp [SameItems, hl]
    rw [hs]
    by_cases hnm : n = m
    · rw [if_pos hnm, ← hlen hnm, tr_andOne (by simpa using hL)]
      rw [← hlen hnm] at hF
      constructor
      · intro h
        have h1 := fun i hi => (Q "E" i "F" i (hE i hi)).mp (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        exact ⟨(h1 i0 hi0).1, List.map_congr_left fun i hi => (h1 i hi).2⟩
      · rintro ⟨hin, he⟩ p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact (Q "E" i "F" i (hE i hi)).mpr ⟨hin, List.map_inj_left.mp he i hi⟩
    · rw [if_neg hnm, hcS]
      exact iff_of_false (tr_bottom hD t al ev S a)
        (fun h => hnm (hlen' (by simpa using congrArg List.length h.2)))
  · rw [if_neg hl]
    have hs : ∀ X Y : List (List M), SameItems (decide (c.dom = "LIST.List")) X Y ↔
        ((∀ x ∈ X, x ∈ Y) ∧ ∀ y ∈ Y, y ∈ X) := fun X Y => by simp [SameItems, hl]
    rw [hs, tr_andOne (by simpa using fun h : L = [] => (hL h).elim)]
    constructor
    · intro h
      have h1 := fun i hi => (hR "E" "F" L L' hL' hE i hi).mp
        (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))
      have h2 := fun j hj => (hR "F" "E" L' L hL hF j hj).mp
        (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))
      refine ⟨(h1 i0 hi0).1, fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, j, hj, e⟩ := h1 i hi
        exact List.mem_map.mpr ⟨j, hj, e.symm⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        obtain ⟨_, i, hi, e⟩ := h2 j hj
        exact List.mem_map.mpr ⟨i, hi, e.symm⟩
    · rintro ⟨hin, h1, h2⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        obtain ⟨j, hj, e⟩ := List.mem_map.mp (h1 _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        exact (hR "E" "F" L L' hL' hE i hi).mpr ⟨hin, j, hj, e.symm⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        obtain ⟨i, hi, e⟩ := List.mem_map.mp (h2 _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
        exact (hR "F" "E" L' L hL hF j hj).mpr ⟨hin, i, hi, e.symm⟩

/-- **The image of the sentence's pattern at a valuation**, the fields of both sides in
their declared carriers: the pattern is the whole sort `S` exactly when each element of `S` that both terms
hold has the two sides' items the same. -/
theorem tr_collDistinct_typed (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hcc : al.contains c.concat = false) (ev : Valuation M) {S : String}
    {K V : String} {σ σK σV : M} (hcS : c.S = Spec.namedSort ("Sort" ++ S))
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP K).interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (hV : ∀ a, (KoreAML.Cons.sortP V).interpret I ev a ↔ a = σV) (hσV : KoreAML.IsSort I σV)
    (n m : Nat) (hE : ∀ i ∈ (List.range n).map (· + 1), FieldsIn I c t ev K V σK σV "E" i)
    (hF : ∀ j ∈ (List.range m).map (· + 1), FieldsIn I c t ev K V σK σV "F" j) :
    (∀ a, (KoreAML.tr ⟨t, al⟩ (Spec.collDistinctAxAt c n m (fieldSort K) (fieldSort V)).pattern).interpret I ev a ↔
        (KoreAML.inhOf (KoreAML.trSort t c.S)).interpret I ev a) ↔
      ∀ a, KoreAML.Inh I σ a → TermHolds I c.unit c.elem c.concat (itemsAt c t ev "E" 1 n K V) a →
        TermHolds I c.unit c.elem c.concat (itemsAt c t ev "F" 1 m K V) a →
        SameItems (decide (c.dom = "LIST.List")) (itemsAt c t ev "E" 1 n K V) (itemsAt c t ev "F" 1 m K V) := by
  refine forall_congr' fun a => ?_
  have hinh : (KoreAML.inhOf (KoreAML.trSort t c.S)).interpret I ev a ↔ KoreAML.Inh I σ a := by
    rw [hcS]
    simp only [Spec.namedSort, KoreAML.trSort_const]
    exact KoreAML.interp_inhOf_of hS
  have hand : (KoreAML.tr ⟨t, al⟩ (.and c.S [Spec.collTerm c "E" n (fieldSort K) (fieldSort V), Spec.collTerm c "F" m (fieldSort K) (fieldSort V)])).interpret I ev a ↔
      TermHolds I c.unit c.elem c.concat (itemsAt c t ev "E" 1 n K V) a ∧
        TermHolds I c.unit c.elem c.concat (itemsAt c t ev "F" 1 m K V) a := by
    rw [KoreAML.tr, interp_trAndList (by simp)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [tr_collTerm K V c t hu he hcc, tr_collTerm K V c t hu he hcc]
  show ((KoreAML.tr ⟨t, al⟩ (.implies c.S (.and c.S [Spec.collTerm c "E" n (fieldSort K) (fieldSort V), Spec.collTerm c "F" m (fieldSort K) (fieldSort V)])
    (Spec.collSame c n m (fieldSort K) (fieldSort V)))).interpret I ev a ↔ _) ↔ _
  rw [KoreAML.tr, KoreAML.interp_sImp, hinh, hand, tr_collSame hD hc c t al ev hcS hS hσ hK hσK hV hσV n m hE hF]
  constructor
  · intro h hi h1 h2
    exact ((h.mpr hi).2 ⟨h1, h2⟩).2
  · intro h
    exact ⟨fun x => x.1, fun hi => ⟨hi, fun ⟨h1, h2⟩ => ⟨hi, h hi h1 h2⟩⟩⟩

theorem tr_collDistinct_at (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hcc : al.contains c.concat = false) (ev : Valuation M) {S : String}
    {σ σK : M} (hcS : c.S = Spec.namedSort ("Sort" ++ S))
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP "KItem").interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (n m : Nat) (hE : ∀ i ∈ (List.range n).map (· + 1), ItemIn I σK (itemAt c t ev "E" i))
    (hF : ∀ j ∈ (List.range m).map (· + 1), ItemIn I σK (itemAt c t ev "F" j)) :
    (∀ a, (KoreAML.tr ⟨t, al⟩ (Spec.collDistinctAx c n m).pattern).interpret I ev a ↔
        (KoreAML.inhOf (KoreAML.trSort t c.S)).interpret I ev a) ↔
      ∀ a, KoreAML.Inh I σ a → TermHolds I c.unit c.elem c.concat (itemsAt c t ev "E" 1 n) a →
        TermHolds I c.unit c.elem c.concat (itemsAt c t ev "F" 1 m) a →
        SameItems (decide (c.dom = "LIST.List")) (itemsAt c t ev "E" 1 n) (itemsAt c t ev "F" 1 m) := by
  have fields (side : String) (i : Nat) (hi : ItemIn I σK (itemAt c t ev side i)) :
      FieldsIn I c t ev "KItem" "KItem" σK σK side i := by
    by_cases hm : c.dom = "MAP.Map"
    · simp only [itemAt, FieldsIn, hm, ite_true] at hi ⊢
      exact ⟨hi _ (.head _), hi _ (.tail _ (.head _))⟩
    · simp only [itemAt, FieldsIn, hm, ite_false] at hi ⊢
      exact hi _ (.head _)
  exact tr_collDistinct_typed hD hc c t hu he hcc ev hcS hS hσ hK hσK hK hσK n m
    (fun i hi => fields _ _ (hE i hi)) (fun i hi => fields _ _ (hF i hi))

end

/-! ## The sentence's variables -/

/-- The keys of the `i`-th item's variables of a side. -/
def itemKeys (c : Spec.CollAt) (side : String) (i : Nat) (K V : String := "KItem") : List KoreAML.VarKey :=
  if c.dom = "MAP.Map" then [.evar s!"{side ++ "K"}{i}" (fieldSort K), .evar s!"{side ++ "V"}{i}" (fieldSort V)]
  else [.evar s!"{side}{i}" (fieldSort K)]

/-- The keys of the variables of `n` items of a side from the `i`-th on. -/
def keysFromAt (K V : String) (c : Spec.CollAt) (side : String) : Nat → Nat → List KoreAML.VarKey
  | _, 0 => []
  | i, n + 1 => itemKeys c side i K V ++ keysFromAt K V c side (i + 1) n

abbrev keysFrom := keysFromAt "KItem" "KItem"

theorem mem_keysFrom {K V : String} {c : Spec.CollAt} {side : String} {k : KoreAML.VarKey} :
    ∀ {n i j : Nat}, j < n → k ∈ itemKeys c side (i + j) K V → k ∈ keysFromAt K V c side i n
  | n + 1, i, 0, _, h => List.mem_append_left _ h
  | n + 1, i, j + 1, hj, h =>
    List.mem_append_right _ (mem_keysFrom (n := n) (i := i + 1) (j := j) (by omega) (by
      rwa [show i + 1 + j = i + (j + 1) by omega]))

theorem keysFrom_all {K V : String} {c : Spec.CollAt} {side : String} {P : KoreAML.VarKey → Prop} :
    ∀ {n i}, (∀ j < n, ∀ k ∈ itemKeys c side (i + j) K V, P k) →
      ∀ k ∈ keysFromAt K V c side i n, P k
  | 0, _, _, _, h => nomatch h
  | n + 1, i, h, k, hk => by
    rcases List.mem_append.mp hk with hk | hk
    · exact h 0 (by omega) k hk
    · exact keysFrom_all (i := i + 1) (fun j hj => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) (by omega)) k hk

theorem freeOf_collItemAt (K V : String) (c : Spec.CollAt) (side : String) (i : Nat) :
    KoreAML.freeOf [] (Spec.collItemAt c side i (fieldSort K) (fieldSort V)) = itemKeys c side i K V ∧
      KoreAML.varsOf (Spec.collItemAt c side i (fieldSort K) (fieldSort V)) = itemKeys c side i K V := by
  unfold Spec.collItemAt itemKeys
  split <;> simp [Spec.app0, Spec.collItemVar, Spec.evP, Spec.evarK, fieldSort, Spec.namedSort,
    KoreAML.freeOf, KoreAML.freeOfList, KoreAML.varsOf, KoreAML.varsOfList, KoreAML.sortVarsOf,
    KoreAML.sortVarsOfList, KoreAML.evarKey]

/-- The free variables, and the variables, of a term `Tn`: its items' keys. -/
theorem freeOf_collTermFrom (K V : String) (c : Spec.CollAt) (side : String) : ∀ (n i : Nat),
    KoreAML.freeOf [] (Spec.collTermFrom c side i n (fieldSort K) (fieldSort V)) = keysFromAt K V c side i n ∧
      KoreAML.varsOf (Spec.collTermFrom c side i n (fieldSort K) (fieldSort V)) = keysFromAt K V c side i n
  | 0, i => by
    simp [Spec.collTermFrom, Spec.app0, keysFromAt, KoreAML.freeOf, KoreAML.freeOfList, KoreAML.varsOf,
      KoreAML.varsOfList, KoreAML.sortVarsOfList]
  | n + 1, i => by
    have h1 := freeOf_collItemAt K V c side i
    have h2 := freeOf_collTermFrom K V c side n (i + 1)
    simp [Spec.collTermFrom, Spec.app0, keysFromAt, KoreAML.freeOf, KoreAML.freeOfList, KoreAML.varsOf,
      KoreAML.varsOfList, KoreAML.sortVarsOfList, h1.1, h1.2, h2.1, h2.2]

theorem itemAt_eq (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i : Nat) :
    itemAt c t ev side i = (itemKeys c side i).map fun k => ev.evalEvar (t.ev k) := by
  unfold itemAt itemKeys
  split <;> rfl

theorem interp_conjList_mem {e : Valuation M} : ∀ {ws : List KoreAML.P} {m : M},
    (KoreAML.conjList ws).interpret I e m → ∀ w ∈ ws, w.interpret I e m
  | [], _, _ => by simp
  | [w], _, h => by simpa [KoreAML.conjList] using h
  | w :: w' :: ws, m, h => by
    have h' : (w ⋀ KoreAML.conjList (w' :: ws)).interpret I e m := h
    rw [interpret_conj] at h'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact interp_conjList_mem h'.2 x hx

/-- The guards of a side's variables give its items in `SortKItem{}`. -/
theorem items_of_guards (hD : KoreAML.DefOK I) (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) {σK : M}
    (hK : ∀ a, (KoreAML.Cons.sortP "KItem").interpret I ev a ↔ a = σK) (side : String) (n : Nat)
    {free : List KoreAML.VarKey} (hfree : ∀ k ∈ keysFrom c side 1 n, k ∈ free)
    {m0 : M} (hg : ∀ k ∈ free, (KoreAML.guardOf t k).interpret I ev m0) :
    ∀ i ∈ (List.range n).map (· + 1), ItemIn I σK (itemAt c t ev side i) := by
  intro i hi a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rw [itemAt_eq] at ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  have hkf := mem_keysFrom (n := n) (i := 1) (List.mem_range.mp hj) (by rwa [Nat.add_comm])
  obtain ⟨nm, rfl⟩ : ∃ nm, k = KoreAML.VarKey.evar nm Spec.kItemSort := by
    unfold itemKeys at hk
    split at hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    · rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
    · exact ⟨_, hk⟩
  have := (KoreAML.interp_guard_evar hD).mp (hg _ (hfree _ hkf))
  simp only [Spec.kItemSort, Spec.namedSort, KoreAML.trSort_const] at this
  exact (KoreAML.interp_inhOf_of hK).mp this

/-- A side's items in `SortKItem{}` are items of the ruled sentence's sorts. -/
theorem itemsOf_itemsAt [Inhabited M] (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) {σK : M}
    (hK : ∀ a, (KoreAML.Cons.sortP "KItem").interpret I ev a ↔ a = σK) (side : String) (n : Nat)
    (h : ∀ i ∈ (List.range n).map (· + 1), ItemIn I σK (itemAt c t ev side i)) :
    ItemsOf I (itemSorts c) (itemsAt c t ev side 1 n) := by
  intro x hx
  rw [itemsAt_one] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hI := h i hi
  have conv : ∀ a, KoreAML.Inh I σK a → InS I "KItem" a := fun a ha =>
    (inS_iff ev).mp ((KoreAML.interp_inhOf_of hK).mpr ha)
  by_cases hm : c.dom = "MAP.Map"
  · simp only [itemAt, itemSorts, hm, ite_true] at hI ⊢
    exact .cons (conv _ (hI _ (by simp))) (.cons (conv _ (hI _ (by simp))) .nil)
  · simp only [itemAt, itemSorts, hm, ite_false] at hI ⊢
    exact .cons (conv _ (hI _ (by simp))) .nil

/-- The free variables of the sentence's pattern contain each side's item keys. -/
theorem keys_free (c : Spec.CollAt) (n m : Nat) {k : KoreAML.VarKey}
    (hk : k ∈ keysFrom c "E" 1 n ∨ k ∈ keysFrom c "F" 1 m) :
    k ∈ (((Spec.collDistinctAx c n m).sortVars.map KoreAML.sortVarKey ++
      KoreAML.freeOf [] (Spec.collDistinctAx c n m).pattern).eraseDups) := by
  rw [List.mem_eraseDups]
  refine List.mem_append_right _ ?_
  show k ∈ KoreAML.freeOf [] (.implies c.S (.and c.S [Spec.collTerm c "E" n, Spec.collTerm c "F" m])
    (Spec.collSame c n m))
  simp only [KoreAML.freeOf, KoreAML.freeOfList, Spec.collTerm, show Spec.kItemSort = fieldSort "KItem" from rfl, (freeOf_collTermFrom "KItem" "KItem" c "E" n 1).1,
    (freeOf_collTermFrom "KItem" "KItem" c "F" m 1).1, List.mem_append, List.append_nil]
  exact .inl hk

/-- **The image, from the predicate to the schema**: where `CollDistinct` holds at the
collection's names, the image of `Spec.collDistinctAx c n m` holds, for every `n` and `m`. -/
theorem collDistinct_image_mpr [Inhabited M] (hD : KoreAML.DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat)
    (decls : List KoreAML.SymbolDecl) (aliases : List String) (key : String) (c : Spec.CollAt) (S : String)
    (hcS : c.S = Spec.namedSort ("Sort" ++ S)) (hSN : SortNamed I S) (hKN : SortNamed I "KItem")
    (hu : aliases.contains c.unit = false) (he : aliases.contains c.elem = false)
    (hcc : aliases.contains c.concat = false)
    (h : CollDistinct I (decide (c.dom = "LIST.List")) S (itemSorts c) c.unit c.elem c.concat) (n m : Nat) :
    I ⊧ᴵ (KoreAML.trAxiom decls aliases ⟨0, key, Spec.collDistinctAx c n m⟩).pat := by
  obtain ⟨σ, hσ, hS⟩ := hSN
  obtain ⟨σK, hσK, hK⟩ := hKN
  intro ev m0
  unfold KoreAML.trAxiom
  dsimp only
  rw [interpret_impl]
  intro hg
  rw [KoreAML.interp_equal hD]
  have hg' : ∀ k ∈ ((Spec.collDistinctAx c n m).sortVars.map KoreAML.sortVarKey ++
      KoreAML.freeOf [] (Spec.collDistinctAx c n m).pattern).eraseDups,
      (KoreAML.guardOf (KoreAML.tableOf (Spec.collDistinctAx c n m).sortVars
        (Spec.collDistinctAx c n m).pattern) k).interpret I ev m0 := fun k hk =>
    interp_conjList_mem hg _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  have hE := items_of_guards hD c _ ev (hK ev) "E" n (fun k hk => keys_free c n m (.inl hk)) hg'
  have hF := items_of_guards hD c _ ev (hK ev) "F" m (fun k hk => keys_free c n m (.inr hk)) hg'
  exact (tr_collDistinct_at hD hc c _ hu he hcc ev hcS (hS ev) hσ (hK ev) hσK n m hE hF).mpr fun a ha h1 h2 =>
    h _ _ (itemsOf_itemsAt c _ ev (hK ev) "E" n hE) (itemsOf_itemsAt c _ ev (hK ev) "F" m hF) a
      ((inS_iff ev).mp ((KoreAML.interp_inhOf_of (hS ev)).mpr ha)) h1 h2

/-! ## From the schema to the predicate: the valuation built from items -/

theorem name_inj {p q : String} {i j : Nat} (hl : p.toList.length = q.toList.length) (h : s!"{p}{i}" = s!"{q}{j}") :
    p = q ∧ i = j := by
  have h' : p ++ Nat.repr i = q ++ Nat.repr j := h
  have := congrArg String.toList h'
  simp only [String.toList_append] at this
  obtain ⟨h1, h2⟩ := List.append_inj this hl
  exact ⟨String.toList_inj.mp h1, Nat.repr_injective (String.toList_inj.mp h2)⟩

open Classical in
/-- The value of a variable name `{p}{i}` among families `(p, f)`: `f i`; of another name, `d`. -/
noncomputable def nameVal (fams : List (String × (Nat → M))) (d : M) (nm : String) : M :=
  if h : ∃ f ∈ fams, ∃ i : Nat, nm = s!"{f.1}{i}" then (choose h).2 (choose (choose_spec h).2) else d

theorem nameVal_eq {fams : List (String × (Nat → M))} {d : M} {f : String × (Nat → M)} (hf : f ∈ fams) (i : Nat)
    (hinj : ∀ g ∈ fams, ∀ j, s!"{f.1}{i}" = s!"{g.1}{j}" → g.2 j = f.2 i) :
    nameVal fams d s!"{f.1}{i}" = f.2 i := by
  have h : ∃ g ∈ fams, ∃ j : Nat, s!"{f.1}{i}" = s!"{g.1}{j}" := ⟨f, hf, i, rfl⟩
  unfold nameVal
  rw [dif_pos h]
  exact hinj _ (Classical.choose_spec h).1 _ (Classical.choose_spec (Classical.choose_spec h).2)

/-- The valuation that reads a variable's name in the table and gives it `g`'s value. -/
def tblVal (t : VarTable) (g : String → M) (d : M) : Valuation M :=
  ⟨fun x => match t[x.val - 1]? with
    | some (.evar nm _) => g nm
    | _ => d, fun _ _ => False⟩

theorem tblVal_ev {K : String} {t : VarTable} {g : String → M} {d : M} {nm : String}
    (hk : KoreAML.VarKey.evar nm (fieldSort K) ∈ t) : varAt t (tblVal t g d) nm K = g nm := by
  have hlt := List.idxOf_lt_length_of_mem hk
  simp only [varAt, tblVal, VarTable.ev, VarTable.index, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- The `p`-th element of the `i`-th item (from 1), `d` where there is none. -/
def comp (zs : List (List M)) (d : M) (p i : Nat) : M := ((zs[i - 1]?).bind (·[p]?)).getD d

/-- The families of the two sides' variables at the items `xs` and `ys`. -/
def fams (c : Spec.CollAt) (xs ys : List (List M)) (d : M) : List (String × (Nat → M)) :=
  if c.dom = "MAP.Map" then
    [("E" ++ "K", comp xs d 0), ("E" ++ "V", comp xs d 1), ("F" ++ "K", comp ys d 0), ("F" ++ "V", comp ys d 1)]
  else [("E", comp xs d 0), ("F", comp ys d 0)]

theorem fams_inj (c : Spec.CollAt) (xs ys : List (List M)) (d : M) : ∀ f ∈ fams c xs ys d, ∀ g ∈ fams c xs ys d,
    ∀ i j : Nat, s!"{f.1}{i}" = s!"{g.1}{j}" → g.2 j = f.2 i := by
  unfold fams
  split
  all_goals
    intro f hf g hg i j hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
    rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
      obtain ⟨hp, rfl⟩ := name_inj (by simp) hn <;>
      first | rfl | (simp at hp)

/-- The sentence's table has each side's item keys. -/
theorem keys_table {K V : String} (c : Spec.CollAt) (n m : Nat) {k : KoreAML.VarKey}
    (hk : k ∈ keysFromAt K V c "E" 1 n ∨ k ∈ keysFromAt K V c "F" 1 m) :
    k ∈ KoreAML.tableOf (Spec.collDistinctAxAt c n m (fieldSort K) (fieldSort V)).sortVars (Spec.collDistinctAxAt c n m (fieldSort K) (fieldSort V)).pattern := by
  unfold KoreAML.tableOf
  rw [List.mem_eraseDups]
  refine List.mem_append_right _ ?_
  show k ∈ KoreAML.varsOf (.implies c.S (.and c.S [Spec.collTerm c "E" n (fieldSort K) (fieldSort V), Spec.collTerm c "F" m (fieldSort K) (fieldSort V)])
    (Spec.collSame c n m (fieldSort K) (fieldSort V)))
  simp only [KoreAML.varsOf, KoreAML.varsOfList, Spec.collTerm, (freeOf_collTermFrom K V c "E" n 1).2,
    (freeOf_collTermFrom K V c "F" m 1).2, List.mem_append, List.append_nil]
  exact .inl (.inr (.inr hk))

theorem freeOfList_all {P : KoreAML.VarKey → Prop} : ∀ {ps : List Kore.Pattern},
    (∀ p ∈ ps, ∀ k ∈ KoreAML.freeOf [] p, P k) →
    ∀ k ∈ KoreAML.freeOfList [] ps, P k
  | [], _, k, hk => by simp [KoreAML.freeOfList] at hk
  | p :: ps, h, k, hk => by
    rw [KoreAML.freeOfList] at hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h p (List.mem_cons_self ..) k hk
    · exact freeOfList_all (fun q hq => h q (List.mem_cons_of_mem _ hq)) k hk

/-- Every free guard refers to a field in one of the two terms. -/
theorem free_fields (K V : String) (c : Spec.CollAt) (n m : Nat) (P : KoreAML.VarKey → Prop)
    (hE : ∀ j < n, ∀ k ∈ itemKeys c "E" (1+j) K V, P k)
    (hF : ∀ j < m, ∀ k ∈ itemKeys c "F" (1+j) K V, P k) :
    ∀ k ∈ KoreAML.freeOf [] (Spec.collDistinctAxAt c n m (fieldSort K) (fieldSort V)).pattern, P k := by
  have hand : ∀ (S : Kore.KSort) (ps : List Kore.Pattern),
      (∀ p ∈ ps, ∀ k ∈ KoreAML.freeOf [] p, P k) →
      (∀ k ∈ KoreAML.freeOf [] (Spec.andOne S ps), P k) ∧
      ∀ k ∈ KoreAML.freeOf [] (Spec.orOne S ps), P k := by
    intro S ps h
    match ps, h with
    | [], _ =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp [Spec.andOne, Spec.orOne, KoreAML.freeOf, KoreAML.freeOfList] at hk
    | [p], h => exact ⟨h p (List.mem_cons_self ..), h p (List.mem_cons_self ..)⟩
    | p :: q :: ps, h =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
        exact freeOfList_all h k (by simpa [Spec.andOne, Spec.orOne, KoreAML.freeOf] using hk)
  have hq (a : String) (i : Nat) (b : String) (j : Nat)
      (ha : ∀ k ∈ itemKeys c a i K V, P k) (hb : ∀ k ∈ itemKeys c b j K V, P k) :
      ∀ k ∈ KoreAML.freeOf [] (Spec.collSameItem c a i b j (fieldSort K) (fieldSort V)), P k := by
    by_cases hm : c.dom = "MAP.Map" <;>
      simp only [Spec.collSameItem, itemKeys, hm, Spec.collItemVar, Spec.evP, KoreAML.freeOf,
        KoreAML.freeOfList, KoreAML.evarKey, List.contains_nil, Bool.false_eq_true,
        ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha hb ⊢
    · exact ⟨ha.1, hb.1, ha.2, hb.2⟩
    · exact ⟨ha, hb⟩
  have fromSide {l : Nat} {side : String}
      (h : ∀ j < l, ∀ k ∈ itemKeys c side (1+j) K V, P k) {i} (hi : i ∈ (List.range l).map (·+1)) :
      ∀ k ∈ itemKeys c side i K V, P k := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    simpa only [Nat.add_comm j 1] using h j (List.mem_range.mp hj)
  have hsame : ∀ k ∈ KoreAML.freeOf [] (Spec.collSame c n m (fieldSort K) (fieldSort V)), P k := by
    unfold Spec.collSame
    simp only []
    split
    · intro k hk; simp [KoreAML.freeOf] at hk
    split
    · intro k hk; simp [KoreAML.freeOf] at hk
    split
    · split
      · exact (hand _ _ fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          exact hq _ _ _ _ (fromSide hE hi) (fromSide hF (by simpa only [‹n = m›] using hi))).1
      · intro k hk; simp [KoreAML.freeOf] at hk
    · refine (hand _ _ fun p hp => ?_).1
      rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      · exact (hand _ _ fun p hp => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          exact hq _ _ _ _ (fromSide hE hi) (fromSide hF hj)).2
      · exact (hand _ _ fun p hp => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          exact hq _ _ _ _ (fromSide hF hi) (fromSide hE hj)).2
  intro k hk
  have hk' : k ∈ KoreAML.freeOf [] (.implies c.S (.and c.S [Spec.collTerm c "E" n (fieldSort K) (fieldSort V), Spec.collTerm c "F" m (fieldSort K) (fieldSort V)])
    (Spec.collSame c n m (fieldSort K) (fieldSort V))) := hk
  simp only [KoreAML.freeOf, KoreAML.freeOfList, Spec.collTerm, (freeOf_collTermFrom K V c "E" n 1).1,
    (freeOf_collTermFrom K V c "F" m 1).1, List.mem_append, List.append_nil] at hk'
  rcases hk' with (hk' | hk') | hk'
  · exact keysFrom_all hE k hk'
  · exact keysFrom_all hF k hk'
  · exact hsame k hk'

theorem itemsAt_of_comp {K V : String} (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (zs : List (List M))
    (d : M) (hval : ∀ j < zs.length, itemAt c t ev side (j + 1) K V =
      if c.dom = "MAP.Map" then [comp zs d 0 (j + 1), comp zs d 1 (j + 1)] else [comp zs d 0 (j + 1)])
    (hz : ∀ x ∈ zs, x = (if c.dom = "MAP.Map" then [(x[0]?).getD d, (x[1]?).getD d] else [(x[0]?).getD d])) :
    itemsAt c t ev side 1 zs.length K V = zs := by
  refine List.ext_getElem (by simp [itemsAt]) fun j h1 h2 => ?_
  simp only [itemsAt, List.getElem_map, List.getElem_range]
  rw [Nat.add_comm, hval j h2]
  simpa [comp, List.getElem?_eq_getElem h2] using (hz _ (List.getElem_mem h2)).symm

/-- An item of a side at the valuation built from the items `xs` and `ys`, its keys in the table:
the item's elements. Here the names `{side}{i}` are read as apart (`fams_inj`). -/
theorem itemAt_tblVal {K V : String} (c : Spec.CollAt) (t : VarTable) (xs ys : List (List M)) (d : M) (side : String)
    (zs : List (List M)) (hside : (side = "E" ∧ zs = xs) ∨ (side = "F" ∧ zs = ys)) (i : Nat)
    (hk : ∀ k ∈ itemKeys c side i K V, k ∈ t) :
    itemAt c t (tblVal t (nameVal (fams c xs ys d) d) d) side i K V =
      if c.dom = "MAP.Map" then [comp zs d 0 i, comp zs d 1 i] else [comp zs d 0 i] := by
  have hvar : ∀ {T : String}, ∀ f ∈ fams c xs ys d, KoreAML.VarKey.evar s!"{f.1}{i}" (fieldSort T) ∈ t →
      varAt t (tblVal t (nameVal (fams c xs ys d) d) d) s!"{f.1}{i}" T = f.2 i := fun f hf hk => by
    rw [tblVal_ev hk]
    exact nameVal_eq hf i (fun g hg j hn => fams_inj c xs ys d f hf g hg i j hn)
  by_cases hm : c.dom = "MAP.Map"
  · have hfm : fams c xs ys d = _ := if_pos hm
    have hik : ∀ sd : String, itemKeys c sd i K V = _ := fun sd => if_pos hm
    simp only [itemAt, hm, ite_true]
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.cons_eq_cons.mpr
        ⟨hvar ("E" ++ "K", comp zs d 0) (hfm ▸ .head _) (hk _ (hik "E" ▸ .head _)),
          List.cons_eq_cons.mpr
            ⟨hvar ("E" ++ "V", comp zs d 1) (hfm ▸ .tail _ (.head _)) (hk _ (hik "E" ▸ .tail _ (.head _))), rfl⟩⟩
    · exact List.cons_eq_cons.mpr
        ⟨hvar ("F" ++ "K", comp zs d 0) (hfm ▸ .tail _ (.tail _ (.head _))) (hk _ (hik "F" ▸ .head _)),
          List.cons_eq_cons.mpr
            ⟨hvar ("F" ++ "V", comp zs d 1) (hfm ▸ .tail _ (.tail _ (.tail _ (.head _))))
              (hk _ (hik "F" ▸ .tail _ (.head _))), rfl⟩⟩
  · have hfm : fams c xs ys d = _ := if_neg hm
    have hik : ∀ sd : String, itemKeys c sd i K V = _ := fun sd => if_neg hm
    simp only [itemAt, hm, ite_false]
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.cons_eq_cons.mpr
        ⟨hvar ("E", comp zs d 0) (hfm ▸ .head _) (hk _ (hik "E" ▸ .head _)), rfl⟩
    · exact List.cons_eq_cons.mpr
        ⟨hvar ("F", comp zs d 0) (hfm ▸ .tail _ (.head _)) (hk _ (hik "F" ▸ .head _)), rfl⟩

/-- Instantiate the written schema with the actual fields on both sides. Even when a
carrier is empty, every free guard is witnessed by a field at an index in one of the terms. -/
theorem collDistinct_typed_mp [Inhabited M] (hD : KoreAML.DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat)
    (decls : List KoreAML.SymbolDecl) (aliases : List String) (key : String) (c : Spec.CollAt) (S K V : String)
    (hcS : c.S = fieldSort S) (hSN : SortNamed I S) (hKN : SortNamed I K) (hVN : SortNamed I V)
    (hu : aliases.contains c.unit = false) (he : aliases.contains c.elem = false)
    (hcc : aliases.contains c.concat = false)
    (h : ∀ n m, I ⊧ᴵ (KoreAML.trAxiom decls aliases
      ⟨0, key, Spec.collDistinctAxAt c n m (fieldSort K) (fieldSort V)⟩).pat) :
    CollDistinct I (decide (c.dom = "LIST.List")) S (if c.dom = "MAP.Map" then [K,V] else [K])
      c.unit c.elem c.concat := by
  obtain ⟨σ, hσ, hS⟩ := hSN
  obtain ⟨σK, hσK, hK⟩ := hKN
  obtain ⟨σV, hσV, hV⟩ := hVN
  intro xs ys hxs hys a ha h1 h2
  let ax := Spec.collDistinctAxAt c xs.length ys.length (fieldSort K) (fieldSort V)
  let t := KoreAML.tableOf ax.sortVars ax.pattern
  let ev := tblVal t (nameVal (fams c xs ys default) default) default
  have side (sd : String) (zs : List (List M))
      (hs : (sd = "E" ∧ zs = xs) ∨ (sd = "F" ∧ zs = ys)) :
      itemsAt c t ev sd 1 zs.length K V = zs := by
    apply itemsAt_of_comp c t ev sd zs default
    · intro j hj
      apply itemAt_tblVal c t xs ys default sd zs hs
      intro k hk
      apply keys_table
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (mem_keysFrom hj (by simpa only [Nat.add_comm 1 j] using hk))
      · exact .inr (mem_keysFrom hj (by simpa only [Nat.add_comm 1 j] using hk))
    · intro x hx
      have ht : All2 (fun T b => InS I T b) (if c.dom = "MAP.Map" then [K,V] else [K]) x :=
        hs.elim (fun hs => hxs x (hs.2 ▸ hx)) (fun hs => hys x (hs.2 ▸ hx))
      split at ht <;> rename_i hm <;> simp only [hm, ite_true, ite_false]
      · match x, ht with | [_,_], .cons _ (.cons _ .nil) => rfl
      · match x, ht with | [_], .cons _ .nil => rfl
  have hE := side "E" xs (.inl ⟨rfl,rfl⟩)
  have hF := side "F" ys (.inr ⟨rfl,rfl⟩)
  let guard (k : KoreAML.VarKey) := ∀ b, (KoreAML.guardOf t k).interpret I ev b
  have check (sd : String) (i : Nat) (ht : All2 (fun T b => InS I T b)
      (if c.dom = "MAP.Map" then [K,V] else [K]) (itemAt c t ev sd i K V)) :
      FieldsIn I c t ev K V σK σV sd i ∧ ∀ k ∈ itemKeys c sd i K V, guard k := by
    have g (nm T : String) (hin : InS I T (varAt t ev nm T)) : guard (.evar nm (fieldSort T)) := by
      intro b
      exact (KoreAML.interp_guard_evar hD).mpr ((inS_iff ev).mpr hin)
    by_cases hm : c.dom = "MAP.Map"
    · simp only [FieldsIn, itemAt, itemKeys, hm, ite_true] at ht ⊢
      cases ht with | cons hk ht =>
        cases ht with | cons hv _ =>
          refine ⟨⟨(KoreAML.interp_inhOf_of (hK _)).mp hk, (KoreAML.interp_inhOf_of (hV _)).mp hv⟩, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨g _ _ hk, g _ _ hv⟩
    · simp only [FieldsIn, itemAt, itemKeys, hm, ite_false] at ht ⊢
      cases ht with | cons hk _ =>
        exact ⟨(KoreAML.interp_inhOf_of (hK _)).mp hk, fun k h => List.mem_singleton.mp h ▸ g _ _ hk⟩
  have entry (sd : String) (zs : List (List M)) (hz : itemsAt c t ev sd 1 zs.length K V = zs)
      (ht : ItemsOf I (if c.dom = "MAP.Map" then [K,V] else [K]) zs) (j : Nat) (hj : j < zs.length) :=
    check sd (1+j) (ht _ (hz ▸ List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have guards : ∀ k ∈ (ax.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] ax.pattern).eraseDups, guard k := by
    intro k hk
    apply free_fields K V c xs.length ys.length guard (fun j hj => (entry "E" xs hE hxs j hj).2)
      (fun j hj => (entry "F" ys hF hys j hj).2)
    simpa only [ax, Spec.collDistinctAxAt, List.map_nil, List.nil_append, List.mem_eraseDups] using hk
  have atIndex (sd : String) (zs : List (List M)) (hz : itemsAt c t ev sd 1 zs.length K V = zs)
      (ht : ItemsOf I (if c.dom = "MAP.Map" then [K,V] else [K]) zs) (i : Nat)
      (hi : i ∈ (List.range zs.length).map (·+1)) : FieldsIn I c t ev K V σK σV sd i := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    simpa only [Nat.add_comm 1 j] using (entry sd zs hz ht j (List.mem_range.mp hj)).1
  have body := KoreAML.trAxiom_at hD (h xs.length ys.length) ev guards
  have eq := (tr_collDistinct_typed hD hc c t hu he hcc ev hcS (hS ev) hσ (hK ev) hσK (hV ev) hσV
    _ _ (atIndex "E" xs hE hxs) (atIndex "F" ys hF hys)).mp body
  rw [hE,hF] at eq
  exact eq a ((KoreAML.interp_inhOf_of (hS _)).mp ha) h1 h2

theorem collDistinct_image_mp [Inhabited M] (hD : KoreAML.DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat)
    (decls : List KoreAML.SymbolDecl) (aliases : List String) (key : String) (c : Spec.CollAt) (S : String)
    (hcS : c.S = Spec.namedSort ("Sort" ++ S)) (hSN : SortNamed I S) (hKN : SortNamed I "KItem")
    (hu : aliases.contains c.unit = false) (he : aliases.contains c.elem = false)
    (hcc : aliases.contains c.concat = false)
    (h : ∀ n m : Nat, I ⊧ᴵ (KoreAML.trAxiom decls aliases ⟨0, key, Spec.collDistinctAx c n m⟩).pat) :
    CollDistinct I (decide (c.dom = "LIST.List")) S (itemSorts c) c.unit c.elem c.concat :=
  collDistinct_typed_mp hD hc decls aliases key c S "KItem" "KItem" hcS hSN hKN hKN hu he hcc h

/-- **The image of the schema**, kk:t34-collection-values `[ruling.kore]` (2)(c): the statement
`CollDistinctImage` of KcoreSpec/CollDistinctSem.lean. -/
theorem collDistinctImage : CollDistinctImage := fun _ hD hc decls aliases key c S hcS hSN hKN hu he hcc =>
  ⟨collDistinct_image_mp hD hc decls aliases key c S hcS hSN hKN hu he hcc,
    fun h n m => collDistinct_image_mpr hD hc decls aliases key c S hcS hSN hKN hu he hcc h n m⟩


end CollDistinctSem
end KCore
