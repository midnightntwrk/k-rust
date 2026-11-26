/-
  Every element of a collection sort is a term `Tn` of items, and a concatenation of two terms is
  the term of their items (lane L23i).

  kk:t34-collection-values `[ruling.kore]` (2) writes `T0` for `UNIT{}()` and `Tn(E1, ..., En)` for
  `CONCAT{}(ELEM{}(E1), T(n-1)(E2, ..., En))`; `CollDistinctSem.TermHolds` is its reading in an
  interpretation. Two facts about the terms, in every model of the ruled sentences:

  - **(a), no junk** (`noJunk_terms`): the least fixed point (a) states is the whole sort, and the
    set of the elements some `Tn` holds is closed under (a)'s body, so every element of the sort is
    held by some `Tn` of items.
  - **(b), order** (`termHolds_append`): an element of `CONCAT(a, b)`, with `a` held by `Tn(x̄)` and
    `b` by `Tm(ȳ)`, is held by `T(n+m)(x̄, ȳ)`. By induction on `n`: at 0 the left unit, and at
    `n + 1` associativity moves the first item out of the left argument.

  With (c) (`CollDistinctSem.CollDistinct`) they give Γ's unit-split item (`unitSplitPat`; Γ's
  `listUnitSplitAx`, `setUnitSplitAx`, `mapUnitSplitAx`): `∀ l₁ l₂ : S. ⌈unit ∧ concat(l₁, l₂)⌉ →
  l₁ = unit ∧ l₂ = unit`. The two arguments are held by `Tn(x̄)` and `Tm(ȳ)`, so an element of the
  concatenation by `T(n+m)(x̄, ȳ)`; if the unit, `T0`, holds it too, (c) at 0 and `n + m` leaves
  `n + m = 0`, so both arguments are the unit's elements. That the unit is one element is its
  one-value sentence, which the text writes (the symbol is declared `functional{}()`); (c) at
  `n = m = 0` is `\top` and does not state it.

  The premises are the images of the ruled sentences, over names; each is tested against the image
  of `Spec`'s sentence at List, Set and Map.
-/
import KcoreSpec.CollDistinctSem
import KcoreSpec.ConsEntail
import KcoreSpec.CollEntail

set_option autoImplicit false

namespace KCore
namespace CollTerms

open ML Faithful CollDistinctSem
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC muPrem muStep)
open ConsEntail (sortConstPat arityPat funPrem)

/-! ## The premises and the item -/

/-- The image of kk:t34-collection-values `[ruling.kore]` (2)(b)'s left unit,
`axiom{R} \equals{S, R}(CONCAT{}(UNIT{}(), A:S), A:S)`: `R` at 1, `A` at 2. -/
def unitLeftPrem (S u cc : String) : KoreAML.P :=
  KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)] ⇒
    (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (KoreAML.appList (symC cc) [symC u, .evar ⟨2⟩]) (.evar ⟨2⟩) ≡
      KoreAML.inhOf (.evar ⟨1⟩))

/-- The image of (2)(b)'s associativity,
`axiom{R} \equals{S, R}(CONCAT{}(CONCAT{}(A:S, B:S), C:S), CONCAT{}(A:S, CONCAT{}(B:S, C:S)))`:
`R` at 1, `A`, `B` and `C` at 2, 3 and 4. -/
def assocPrem (S cc : String) : KoreAML.P :=
  KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S),
      (⟨3⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S), (⟨4⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)] ⇒
    (KoreAML.sEquals (sortP S) (.evar ⟨1⟩)
        (KoreAML.appList (symC cc) [KoreAML.appList (symC cc) [.evar ⟨2⟩, .evar ⟨3⟩], .evar ⟨4⟩])
        (KoreAML.appList (symC cc) [.evar ⟨2⟩, KoreAML.appList (symC cc) [.evar ⟨3⟩, .evar ⟨4⟩]]) ≡
      KoreAML.inhOf (.evar ⟨1⟩))

/-- Γ's unit-split item of a collection sort `S` with unit `u` and concatenation `cc`:
`∀ l₁ l₂ : S. ⌈u ∧ cc(l₁, l₂)⌉ → l₁ = u ∧ l₂ = u`. -/
def unitSplitPat (S u cc : String) : KoreAML.P :=
  KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S), (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)]
    (⌈symC u ⋀ KoreAML.appList (symC cc) [.evar ⟨1⟩, .evar ⟨2⟩]⌉ ⇒
      ((.evar ⟨1⟩ ≡ symC u) ⋀ (.evar ⟨2⟩ ≡ symC u)))

/-- Γ's items are `unitSplitPat` at the semantics' names. -/
theorem listUnitSplitAx_eq (c : Semantics) (k : CollSig) :
    listUnitSplitAx c k = unitSplitPat (c.sortName k.sort) (c.symName k.unit) (c.symName k.concat) := rfl

theorem setUnitSplitAx_eq (c : Semantics) (k : CollSig) :
    setUnitSplitAx c k = unitSplitPat (c.sortName k.sort) (c.symName k.unit) (c.symName k.concat) := rfl

theorem mapUnitSplitAx_eq (c : Semantics) (k : CollSig) :
    mapUnitSplitAx c k = unitSplitPat (c.sortName k.sort) (c.symName k.unit) (c.symName k.concat) := rfl

/-! ## Shape tests: each premise is the image of the ruled sentence, at each domain -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "List" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "Set" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 0 default))
    (unitLeftPrem "Map" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "List" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "Set" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 2 default))
    (assocPrem "Map" "c") = true := by decide

end Tests

section Sem
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-! ## Reading the patterns -/

omit [Inhabited M] in
/-- The unit's elements, as `SymE` reads an application to no argument. -/
theorem symE_nil {u : String} {x : M} : SymE I u [] x ↔ I.evalSymb (.symbol u) x :=
  ⟨fun ⟨_, ha, hx⟩ => by cases hx; exact ha, fun h => ⟨x, h, rfl⟩⟩

omit [Inhabited M] in
/-- A concatenation of two patterns: the symbol's elements at an element of each. -/
theorem interp_cc {e : Valuation M} {cc : String} {φ ψ : KoreAML.P} {x : M} :
    (KoreAML.appList (symC cc) [φ, ψ]).interpret I e x ↔
      ∃ a b, φ.interpret I e a ∧ ψ.interpret I e b ∧ SymE I cc [a, b] x := by
  rw [interp_appList]
  constructor
  · rintro ⟨f, hf, bs, hbs, happ⟩
    match bs, hbs with
    | [b0, b1], .cons k0 (.cons k1 .nil) => exact ⟨b0, b1, k0, k1, f, hf, happ⟩
  · rintro ⟨a, b, ha, hb, f, hf, happ⟩
    exact ⟨f, hf, [a, b], .cons ha (.cons hb .nil), happ⟩

/-- **An equation of the sort `S` at any result sort**, read at a valuation whose variable 1 is the
sort itself and that satisfies the guards: the two sides hold the same elements of the sort. -/
theorem eqPrem_at (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {S : String} {σ : M}
    (hσ : ∀ (e : Valuation M) a, (sortP S).interpret I e a ↔ a = σ) (hs : IsSort I σ)
    {gs : List KoreAML.P} {L R : KoreAML.P}
    (h : I ⊧ᴵ (KoreAML.conjList (KoreAML.sortGuard ⟨1⟩ :: gs) ⇒
      (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) L R ≡ KoreAML.inhOf (.evar ⟨1⟩))))
    (e : Valuation M) (h1 : e.evalEvar ⟨1⟩ = σ) (hgs : ∀ w ∈ gs, ∀ m, w.interpret I e m)
    {x : M} (hx : Inh I σ x) : ∀ a, Inh I σ a → (L.interpret I e a ↔ R.interpret I e a) := by
  have h1e : ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I e a ↔ a = σ := fun a => by
    rw [KoreAML.interp_evar, h1]
  have h2 := h e x
  rw [interpret_impl] at h2
  have h3 := h2 (KoreAML.interp_conjList fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, h1]; exact hs
    · exact hgs w hw x)
  rw [KoreAML.interp_equal hD] at h3
  have h4 := (h3 x).mpr (by rw [KoreAML.interp_inhOf_of h1e]; exact hx)
  rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) h1e hs hs] at h4
  exact h4.2

/-! ## The ruled sentences in an interpretation -/

/-- What the finite sentences read below say of an interpretation, over elements: the arities of the
unit, the element and the concatenation; the unit one element; (b)'s left unit and associativity,
in the direction read; and (a), every element of the sort a `Tn` of items. -/
structure Laws (I : Interpretation KoreAML.Sym M) (S : String) (Ks : List String) (u e cc : String) : Prop where
  unitS : ∀ {x}, SymE I u [] x → InS I S x
  elemS : ∀ {xs x}, All2 (fun K a => InS I K a) Ks xs → SymE I e xs x → InS I S x
  catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x
  unitOne : ∀ {x y}, SymE I u [] x → SymE I u [] y → x = y
  unitL : ∀ {w a x}, SymE I u [] w → InS I S a → SymE I cc [w, a] x → x = a
  assocL : ∀ {a b c y x}, InS I S a → InS I S b → InS I S c → SymE I cc [a, b] y → SymE I cc [y, c] x →
    ∃ z, SymE I cc [b, c] z ∧ SymE I cc [a, z] x
  noJunk : ∀ {a}, InS I S a → ∃ xs, ItemsOf I Ks xs ∧ TermHolds I u e cc xs a

variable {S u e cc : String} {Ks : List String}

/-- A term's element is of the sort. -/
theorem Laws.termS (L : Laws I S Ks u e cc) : ∀ {xs : List (List M)} {a : M}, ItemsOf I Ks xs →
    TermHolds I u e cc xs a → InS I S a
  | [], _, _, h => L.unitS h
  | _ :: _, _, hi, ⟨_, _, hel, ht, hc⟩ =>
    L.catS (L.elemS (hi _ (.head _)) hel) (L.termS (fun y hy => hi y (.tail _ hy)) ht) hc

/-- **A concatenation of two terms is the term of their items**: an element of `cc(a, b)`, with
`a` held by `Tn(xs)` and `b` by `Tm(ys)`, is held by `T(n+m)(xs, ys)`. -/
theorem Laws.append (L : Laws I S Ks u e cc) {ys : List (List M)} {b : M} (hbS : InS I S b)
    (hb : TermHolds I u e cc ys b) : ∀ {xs : List (List M)} {a x : M}, ItemsOf I Ks xs →
    TermHolds I u e cc xs a → SymE I cc [a, b] x → TermHolds I u e cc (xs ++ ys) x
  | [], _, _, _, ha, hx => by
    rw [L.unitL ha hbS hx]; exact hb
  | _ :: _, _, _, hi, ⟨el, t, hel, ht, hc⟩, hx => by
    have hi' : ItemsOf I Ks _ := fun y hy => hi y (.tail _ hy)
    obtain ⟨z, hz, hxz⟩ := L.assocL (L.elemS (hi _ (.head _)) hel) (L.termS hi' ht) hbS hc hx
    exact ⟨el, z, hel, L.append hbS hb hi' ht hz, hxz⟩

/-- **The unit is a concatenation of units only**, with (c): the two arguments of a concatenation
that holds a unit's element are the unit's elements. -/
theorem Laws.unit_split (L : Laws I S Ks u e cc) {list : Bool} (hcd : CollDistinct I list S Ks u e cc)
    {a b x : M} (ha : InS I S a) (hb : InS I S b) (hu : SymE I u [] x) (hx : SymE I cc [a, b] x) :
    SymE I u [] a ∧ SymE I u [] b := by
  obtain ⟨xs, hxs, hta⟩ := L.noJunk ha
  obtain ⟨ys, hys, htb⟩ := L.noJunk hb
  have ht : TermHolds I u e cc (xs ++ ys) x := L.append hb htb hxs hta hx
  have hsame := hcd [] (xs ++ ys) (fun _ h => absurd h List.not_mem_nil)
    (fun y hy => (List.mem_append.mp hy).elim (hxs y) (hys y)) x (L.unitS hu) hu ht
  have hnil : xs ++ ys = [] := by
    unfold SameItems at hsame
    cases list with
    | true => simpa using hsame.symm
    | false =>
      cases hxy : xs ++ ys with
      | nil => rfl
      | cons y _ => rw [hxy] at hsame; exact absurd (hsame.2 y (.head _)) List.not_mem_nil
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
  exact ⟨hta, htb⟩

/-! ## (a): every element of the sort is a term of items -/

/-- **No junk, as terms**: in a model of (a)'s image, every element of the sort is held by some
`Tn` of items of the item sorts. -/
theorem noJunk_terms (hD : DefOK I) {map : Bool} {K V : String}
    (h : I ⊧ᴵ muPrem map S K V u e cc) {a : M} (ha : InS I S a) :
    ∃ xs, ItemsOf I (cond map [K, V] [K]) xs ∧ TermHolds I u e cc xs a := by
  have h1 := h KoreAML.val0 a
  unfold muPrem at h1
  rw [interpret_impl] at h1
  have hmu := ((KoreAML.interp_equal hD).mp (h1 ClosedEntail.interp_top) a).mpr ha
  refine hmu (fun a => ∃ xs, ItemsOf I (cond map [K, V] [K]) xs ∧ TermHolds I u e cc xs a) fun x hx => ?_
  rw [KoreAML.interp_sOr] at hx
  obtain ⟨-, hx | hx⟩ := hx
  · exact ⟨[], fun _ h => absurd h List.not_mem_nil, symE_nil.mpr hx⟩
  · cases map with
    | true =>
      simp only [muStep] at hx
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨k, hk, hx⟩ := hx
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨v, hv, hx⟩ := hx
      rw [KoreAML.interp_member hD] at hk hv
      have hkK : InS I K k := by simpa [Function.update] using (inS_iff _).mp hk
      have hvV : InS I V v := by simpa [Function.update] using (inS_iff _).mp hv
      obtain ⟨b0, b1, h0, ⟨xs, hxs, ht⟩, hcat⟩ := interp_cc.mp hx
      rw [interp_appList] at h0
      obtain ⟨g, hg, cs, hcs, happ⟩ := h0
      match cs, hcs with
      | [c0, c1], .cons k0 (.cons k1 .nil) =>
        rw [KoreAML.interp_evar] at k0 k1
        have e0 : c0 = k := by simpa [Function.update] using k0
        have e1 : c1 = v := by simpa [Function.update] using k1
        subst e0 e1
        refine ⟨[c0, c1] :: xs, fun y hy => ?_, b0, b1, ⟨g, hg, happ⟩, ht, hcat⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .cons hkK (.cons hvV .nil)
        · exact hxs y hy
    | false =>
      simp only [muStep] at hx
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨k, hk, hx⟩ := hx
      rw [KoreAML.interp_member hD] at hk
      have hkK : InS I K k := by simpa [Function.update] using (inS_iff _).mp hk
      obtain ⟨b0, b1, h0, ⟨xs, hxs, ht⟩, hcat⟩ := interp_cc.mp hx
      rw [interp_appList] at h0
      obtain ⟨g, hg, cs, hcs, happ⟩ := h0
      match cs, hcs with
      | [c0], .cons k0 .nil =>
        rw [KoreAML.interp_evar] at k0
        have e0 : c0 = k := by simpa [Function.update] using k0
        subst e0
        refine ⟨[c0] :: xs, fun y hy => ?_, b0, b1, ⟨g, hg, happ⟩, ht, hcat⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .cons hkK .nil
        · exact hxs y hy

/-! ## The laws from the premises -/

/-- The finite sentences `Laws` is read from, besides G-ceil-def and G-sort of the collection's
sort: (a)'s least fixed point, the arities of the unit and the concatenation, the unit's one-value
sentence, and (b)'s left unit and associativity. The element's arity is the datum's. -/
def lawPremises (map : Bool) (S K V u e cc : String) : List KoreAML.P :=
  [muPrem map S K V u e cc, arityPat S (.ctor ⟨u, [], S⟩), arityPat S (.ctor ⟨cc, [S, S], S⟩),
    funPrem S (.ctor ⟨u, [], S⟩), unitLeftPrem S u cc, assocPrem S cc]

/-- The collection laws apart from the separate bound on its nullary unit. -/
def structuralPremises (map : Bool) (S K V u e cc : String) : List KoreAML.P :=
  [muPrem map S K V u e cc, arityPat S (.ctor ⟨u, [], S⟩), arityPat S (.ctor ⟨cc, [S, S], S⟩),
    unitLeftPrem S u cc, assocPrem S cc]

/-- **The laws hold in a model of the premises.** -/
theorem laws_of_unit_bound (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {map : Bool} {K V : String}
    (hS : I ⊧ᴵ sortConstPat S)
    (har : I ⊧ᴵ arityPat S (.ctor ⟨e, cond map [K, V] [K], S⟩))
    (unitOne : ∀ {x y}, InS I S x → InS I S y → SymE I u [] x → SymE I u [] y → x = y)
    (h : ∀ φ ∈ structuralPremises map S K V u e cc, I ⊧ᴵ φ) : Laws I S (cond map [K, V] [K]) u e cc := by
  have hmu : I ⊧ᴵ muPrem map S K V u e cc := h _ (.head _)
  have haru : I ⊧ᴵ arityPat S (.ctor ⟨u, [], S⟩) := h _ (.tail _ (.head _))
  have harc : I ⊧ᴵ arityPat S (.ctor ⟨cc, [S, S], S⟩) := h _ (.tail _ (.tail _ (.head _)))
  have hul : I ⊧ᴵ unitLeftPrem S u cc := h _ (.tail _ (.tail _ (.tail _ (.head _))))
  have has : I ⊧ᴵ assocPrem S cc := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  -- the arities, each read at its symbol's arguments
  have arity : ∀ {f : String} {As : List String}, I ⊧ᴵ arityPat S (.ctor ⟨f, As, S⟩) → ∀ {xs : List M} {x : M},
      All2 (fun K a => InS I K a) As xs → SymE I f xs x → InS I S x := by
    intro f As hf xs x hxs hx
    have h1 := hf KoreAML.val0 x
    unfold arityPat at h1
    rw [KoreAML.interp_included hD] at h1
    refine h1 x ?_
    rw [interp_appList]
    obtain ⟨a, ha, hm⟩ := hx
    refine ⟨a, ha, xs, ?_, hm⟩
    clear hm hf h1
    induction hxs with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have unitS : ∀ {x}, SymE I u [] x → InS I S x := fun hx => arity haru .nil hx
  have catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x :=
    fun ha hb hx => arity harc (.cons ha (.cons hb .nil)) hx
  have mem : ∀ {ev : Valuation M} {v : EVar} {m : M}, InS I S (ev.evalEvar v) →
      ((v ∈∈ KoreAML.inhOf (sortP S) : KoreAML.P)).interpret I ev m := fun h => by
    rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr h
  refine ⟨unitS, fun hxs hx => arity har hxs hx, catS, ?_, ?_, ?_, fun ha => noJunk_terms hD hmu ha⟩
  · exact fun hx hy => unitOne (unitS hx) (unitS hy) hx hy
  · -- the left unit
    intro w a x hw ha hx
    have h2 : (listVal [σ, a]).evalEvar ⟨2⟩ = a := by simp [listVal]
    have h := eqPrem_at hD hc hσ hs hul (listVal [σ, a]) (by simp [listVal])
      (fun φ hφ m => by rw [List.mem_singleton.mp hφ]; exact mem (by rw [h2]; exact ha))
      (inh ha) x (inh (catS (unitS hw) ha hx))
    have h3 := h.mp (interp_cc.mpr ⟨w, a, symE_nil.mp hw, KoreAML.interp_evar.mpr h2.symm, hx⟩)
    rw [KoreAML.interp_evar, h2] at h3
    exact h3
  · -- associativity
    intro a b c y x ha hb hc' hy hx
    obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, a, b, c] := ⟨_, rfl⟩
    have h2 : ev.evalEvar ⟨2⟩ = a := by simp [hev, listVal]
    have h3 : ev.evalEvar ⟨3⟩ = b := by simp [hev, listVal]
    have h4 : ev.evalEvar ⟨4⟩ = c := by simp [hev, listVal]
    have h := eqPrem_at hD hc hσ hs has ev (by simp [hev, listVal])
      (fun φ hφ m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl
        · exact mem (by rw [h2]; exact ha)
        · exact mem (by rw [h3]; exact hb)
        · exact mem (by rw [h4]; exact hc'))
      (inh ha) x (inh (catS (catS ha hb hy) hc' hx))
    have h5 := h.mp (interp_cc.mpr ⟨y, c, interp_cc.mpr ⟨a, b, KoreAML.interp_evar.mpr h2.symm,
      KoreAML.interp_evar.mpr h3.symm, hy⟩, KoreAML.interp_evar.mpr h4.symm, hx⟩)
    obtain ⟨a', z, ha', hz, hxz⟩ := interp_cc.mp h5
    obtain ⟨b', c'', hb', hc'', hz'⟩ := interp_cc.mp hz
    rw [KoreAML.interp_evar] at ha' hb' hc''
    rw [ha', h2] at hxz
    rw [hb', hc'', h3, h4] at hz'
    exact ⟨z, hz', hxz⟩

theorem laws_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {map : Bool} {K V : String}
    (hS : I ⊧ᴵ sortConstPat S)
    (har : I ⊧ᴵ arityPat S (.ctor ⟨e, cond map [K, V] [K], S⟩))
    (h : ∀ φ ∈ lawPremises map S K V u e cc, I ⊧ᴵ φ) : Laws I S (cond map [K, V] [K]) u e cc := by
  apply laws_of_unit_bound hD hc hS har
  · intro x y hxS hyS hx hy
    obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
    have ar := h _ (show arityPat S (.ctor ⟨u, [], S⟩) ∈ lawPremises map S K V u e cc from .tail _ (.head _))
    have unitS : ∀ {m}, SymE I u [] m → InS I S m := by
      intro m hm
      exact (KoreAML.interp_included hD).mp (ar KoreAML.val0 m) m ((interp_symList _ _ [] .nil m).mpr hm)
    obtain ⟨z, -, hz⟩ := ConsEntail.fun_of_prem hD hc (g := .ctor ⟨u, [], S⟩) hS
      (fun xs hl _ m hm => by match xs, hl with | [], _ => exact unitS hm)
      (h _ (.tail _ (.tail _ (.tail _ (.head _))))) (xs := []) rfl (by simp)
      hs ((ConsEntail.inS_iff_inh hσ _).mp hxS)
    rw [(hz x).mp hx, (hz y).mp hy]
  · intro φ hφ
    apply h
    simp only [structuralPremises, lawPremises, List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
    rcases hφ with h | h | h | h <;> simp [h]

/-! ## The item -/

/-- **Γ's unit-split item**, from the laws and (c). -/
theorem unitSplit_of (hD : DefOK I) (L : Laws I S Ks u e cc) {list : Bool}
    (hcd : CollDistinct I list S Ks u e cc) : I ⊧ᴵ unitSplitPat S u cc := by
  intro ev m
  unfold unitSplitPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I S (ev.evalEvar ⟨1⟩) := by
    have := hg _ (.head _)
    rw [KoreAML.interp_member hD] at this
    exact (inS_iff _).mp this
  have hb : InS I S (ev.evalEvar ⟨2⟩) := by
    have := hg _ (.tail _ (.head _))
    rw [KoreAML.interp_member hD] at this
    exact (inS_iff _).mp this
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨a, b, ha', hb', hcat⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at ha' hb'
  subst ha' hb'
  obtain ⟨h1, h2⟩ := L.unit_split hcd ha hb (symE_nil.mpr hx.1) hcat
  rw [interpret_conj]
  refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro y <;> rw [KoreAML.interp_evar]
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp h1, fun h => L.unitOne (symE_nil.mpr h) h1⟩
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp h2, fun h => L.unitOne (symE_nil.mpr h) h2⟩

end Sem

end CollTerms
end KCore
