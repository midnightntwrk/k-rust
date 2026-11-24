/-
  Towards `CollDistinctSem.CollDistinctImage` (lane L23c): the image of a term `Tn` of
  kk:t34-collection-values `[ruling.kore]` (2)(c), read at any valuation.

  `tr_collTermFrom`: the image of `Spec.collTermFrom c side i n` holds of the elements
  `TermHolds` gives at the items the valuation gives the term's variables (`itemsAt`). It reads no
  injectivity of the variables' names, so it serves both directions of the image statement.
  **Not here yet:** the image of `Spec.collSame`, the guards, and the valuation built from items
  (which needs the names' injectivity). `CollDistinctImage` stays a proposition.
-/
import KcoreSpec.CollDistinctSem

set_option autoImplicit false

namespace KCore
namespace CollDistinctSem

open ML Faithful
open KoreAML (VarTable)

variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- The element a valuation gives the variable `n:SortKItem{}` of the table. -/
def varAt (t : VarTable) (ev : Valuation M) (n : String) : M :=
  ev.evalEvar (t.ev (.evar n Spec.kItemSort))

/-- The `i`-th item of a side at a valuation: the arguments of `Spec.collItemAt c side i`. -/
def itemAt (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i : Nat) : List M :=
  if c.dom = "MAP.Map" then [varAt t ev s!"{side ++ "K"}{i}", varAt t ev s!"{side ++ "V"}{i}"]
  else [varAt t ev s!"{side}{i}"]

/-- The `n` items of a side from the `i`-th on. -/
def itemsAt (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i n : Nat) : List (List M) :=
  (List.range n).map fun j => itemAt c t ev side (i + j)

theorem itemsAt_succ (c : Spec.CollAt) (t : VarTable) (ev : Valuation M) (side : String) (i n : Nat) :
    itemsAt c t ev side i (n + 1) = itemAt c t ev side i :: itemsAt c t ev side (i + 1) n := by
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
theorem tr_collItemAt (c : Spec.CollAt) (t : VarTable) {al : List String} (he : al.contains c.elem = false)
    (ev : Valuation M) (side : String) (i : Nat) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (Spec.collItemAt c side i)).interpret I ev m ↔ SymE I c.elem (itemAt c t ev side i) m := by
  unfold Spec.collItemAt itemAt
  split
  · rw [tr_app0 t he]
    exact interp_symList _ _ _ (.cons (fun _ => Iff.rfl) (.cons (fun _ => Iff.rfl) .nil)) m
  · rw [tr_app0 t he]
    exact interp_symList _ _ _ (.cons (fun _ => Iff.rfl) .nil) m

/-- **The image of a term `Tn`** from the item `i` on, at any valuation: the elements `TermHolds`
gives at the items the valuation gives the term's variables. -/
theorem tr_collTermFrom (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hc : al.contains c.concat = false) (ev : Valuation M) (side : String) :
    ∀ (n i : Nat) (a : M), (KoreAML.tr ⟨t, al⟩ (Spec.collTermFrom c side i n)).interpret I ev a ↔
      TermHolds I c.unit c.elem c.concat (itemsAt c t ev side i n) a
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
        exact ⟨el, b, (tr_collItemAt c t he ev side i el).mp h0,
          (tr_collTermFrom c t hu he hc ev side n (i + 1) b).mp h1, f, hf, happ⟩
    · rintro ⟨el, b, h0, h1, f, hf, happ⟩
      exact ⟨f, hf, [el, b], .cons ((tr_collItemAt c t he ev side i el).mpr h0)
        (.cons ((tr_collTermFrom c t hu he hc ev side n (i + 1) b).mpr h1) .nil), happ⟩

/-- The image of `Tn(E1, ..., En)` at a side's variables. -/
theorem tr_collTerm (c : Spec.CollAt) (t : VarTable) {al : List String} (hu : al.contains c.unit = false)
    (he : al.contains c.elem = false) (hc : al.contains c.concat = false) (ev : Valuation M) (side : String)
    (n : Nat) (a : M) : (KoreAML.tr ⟨t, al⟩ (Spec.collTerm c side n)).interpret I ev a ↔
      TermHolds I c.unit c.elem c.concat (itemsAt c t ev side 1 n) a :=
  tr_collTermFrom c t hu he hc ev side n 1 a

/-! ## The image of `Q`: two items are one -/

/-- Each element of an item is of the sort `σ`. -/
def ItemIn (I : Interpretation KoreAML.Sym M) (σ : M) (x : List M) : Prop := ∀ a ∈ x, KoreAML.Inh I σ a

section
variable [Inhabited M] (hD : KoreAML.DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat)
include hD hc

/-- `\equals{SortKItem{}, S}(x, y)` at two variables of `SortKItem{}`, the first one's value in
the sort: the sort `S` where the values are equal, empty where they are not. -/
theorem tr_equalsVars (t : VarTable) (al : List String) (ev : Valuation M) {S : String} {σ σK : M}
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP "KItem").interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (x y : String) (hx : KoreAML.Inh I σK (varAt t ev x)) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (.equals Spec.kItemSort (Spec.namedSort ("Sort" ++ S)) (Spec.evP x Spec.kItemSort)
      (Spec.evP y Spec.kItemSort))).interpret I ev m ↔ KoreAML.Inh I σ m ∧ varAt t ev x = varAt t ev y := by
  rw [KoreAML.tr]
  simp only [Spec.kItemSort, Spec.namedSort, KoreAML.trSort_const]
  refine (KoreAML.interp_sEquals hD hc (φ := .evar (t.ev (.evar x Spec.kItemSort)))
    (ψ := .evar (t.ev (.evar y Spec.kItemSort))) hK hS hσK hσ m).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h
    exact ((h _ hx).mp rfl).symm ▸ rfl
  · intro h a _
    show a = varAt t ev x ↔ a = varAt t ev y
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
elements in `SortKItem{}`: the sort `S` where the two items are equal. -/
theorem tr_collSameItem (c : Spec.CollAt) (t : VarTable) (al : List String) (ev : Valuation M) {S : String}
    {σ σK : M} (hcS : c.S = Spec.namedSort ("Sort" ++ S))
    (hS : ∀ a, (KoreAML.Cons.sortP S).interpret I ev a ↔ a = σ) (hσ : KoreAML.IsSort I σ)
    (hK : ∀ a, (KoreAML.Cons.sortP "KItem").interpret I ev a ↔ a = σK) (hσK : KoreAML.IsSort I σK)
    (a : String) (i : Nat) (b : String) (j : Nat) (ha : ItemIn I σK (itemAt c t ev a i)) (m : M) :
    (KoreAML.tr ⟨t, al⟩ (Spec.collSameItem c a i b j)).interpret I ev m ↔
      KoreAML.Inh I σ m ∧ itemAt c t ev a i = itemAt c t ev b j := by
  have q := fun (x y : String) hx => tr_equalsVars hD hc t al ev hS hσ hK hσK x y hx m
  by_cases hm : c.dom = "MAP.Map"
  · simp only [itemAt, hm, ite_true] at ha ⊢
    simp only [Spec.collSameItem, hm, ite_true, hcS, Spec.collItemVar]
    rw [KoreAML.tr, interp_trAndList (by simp)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [q _ _ (ha _ (by simp)), q _ _ (ha _ (by simp))]
    simp only [List.cons.injEq, and_true]
    constructor
    · rintro ⟨⟨h, h1⟩, _, h2⟩; exact ⟨h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨h, h1⟩, h, h2⟩
  · simp only [itemAt, hm, ite_false] at ha ⊢
    simp only [Spec.collSameItem, hm, ite_false, hcS, Spec.collItemVar]
    rw [q _ _ (ha _ (by simp))]
    simp only [List.cons.injEq, and_true]

end

end CollDistinctSem
end KCore
