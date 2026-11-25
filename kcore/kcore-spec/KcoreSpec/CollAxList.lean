/-
  The list collections' atom and decomposition items of Γ, entailed by the text's sentences
  (lane L23j).

  kk:t34-collection-values `[ruling.kore]` (2) states of a sort `S` hooked to LIST.List, with unit
  `UNIT`, element `ELEM` and concatenation `CONCAT`: (a) every element is a term `Tn` of items; (b)
  the unit laws and associativity; (c) two terms that hold one element have the same items in the
  same order (`CollDistinctSem.CollDistinct` at `list = true`). `CollTerms.Laws` is what (a) and
  (b)'s left unit and associativity say of an interpretation. Three of Γ's items of a list
  (`Faithful.listCollAxioms`) follow, in every model:

  - **An item is atomic, from the front** (`elemAtomPat`; Γ's `listElemAtomAx`):
    `⌈elem(a') ∧ concat(elem(a), r)⌉ → a = a' ∧ r = unit`. By (b)'s right unit an element of
    `elem(a')` is held by `T1(a')`; with `r` held by `Tm(ȳ)` ((a)), an element of
    `concat(elem(a), r)` is held by `T(m+1)(a, ȳ)`; (c) leaves `[a'] = a :: ȳ`.
  - **An item is atomic, from the back** (`elemAtomBackPat`; Γ's `listElemAtomBackAx`): the same
    with `concat(r, elem(a))`, held by `T(m+1)(ȳ, a)` (`Laws.append`); (c) leaves `[a'] = ȳ ++ [a]`.
  - **A concatenation's first item** (`decompPat`; Γ's `listDecompAx`):
    `⌈concat(elem(a), r) ∧ concat(l₁, l₂)⌉ → (l₁ = unit ∧ l₂ = concat(elem(a), r)) ∨
    (∃y. l₁ = concat(elem(a), y) ∧ r = concat(y, l₂))`. With `r`, `l₁`, `l₂` held by `T(r̄)`, `T(x̄)`,
    `T(ȳ)`, (c) leaves `a :: r̄ = x̄ ++ ȳ`. Where `x̄` is empty, `l₁` is the unit and the left unit
    gives `l₂`. Otherwise `l₁` is `concat(elem(a), y)` with `y` held by the rest `x̄'` of `x̄`, and
    `concat(y, l₂)` has a value, held by `T(x̄' ++ ȳ)`, as `r` is. The item's equations are between
    patterns, so this reads besides that the element and the concatenation have one value at their
    arguments (`OneValue`): the text's one-value sentences of the two symbols, which make a term
    of given items one element (`term_unique`). The two atom items do not read them.

  The right unit is taken as what it says of an interpretation (`UnitRight`); CollAxEntail.lean
  reads it from the image of (b)'s sentence.
-/
import KcoreSpec.CollTerms

set_option autoImplicit false

namespace KCore
namespace CollAxList

open ML Faithful CollDistinctSem
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC)
open ConsEntail (sortConstPat funPrem)
open CollTerms (Laws interp_cc symE_nil)

/-! ## The items -/

/-- Γ's item "an item is atomic, from the front" of a list sort `S` of items of `K`, with unit
`u`, element `e` and concatenation `cc`: `∀ a a' : K, r : S. ⌈e(a') ∧ cc(e(a), r)⌉ → a = a' ∧ r = u`,
`a`, `a'` and `r` at 1, 2 and 3. -/
def elemAtomPat (K S u e cc : String) : KoreAML.P :=
  KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K), (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K),
      (⟨3⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)]
    (⌈KoreAML.appList (symC e) [.evar ⟨2⟩] ⋀
        KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨1⟩], .evar ⟨3⟩]⌉ ⇒
      ((.evar ⟨1⟩ ≡ .evar ⟨2⟩) ⋀ (.evar ⟨3⟩ ≡ symC u)))

/-- Γ's item "an item is atomic, from the back":
`∀ a a' : K, r : S. ⌈e(a') ∧ cc(r, e(a))⌉ → a = a' ∧ r = u`. -/
def elemAtomBackPat (K S u e cc : String) : KoreAML.P :=
  KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K), (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K),
      (⟨3⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)]
    (⌈KoreAML.appList (symC e) [.evar ⟨2⟩] ⋀
        KoreAML.appList (symC cc) [.evar ⟨3⟩, KoreAML.appList (symC e) [.evar ⟨1⟩]]⌉ ⇒
      ((.evar ⟨1⟩ ≡ .evar ⟨2⟩) ⋀ (.evar ⟨3⟩ ≡ symC u)))

/-- Γ's item "a concatenation's first item is the first part's, or the second's when the first is
empty": `∀ a : K, r l₁ l₂ : S. ⌈cc(e(a), r) ∧ cc(l₁, l₂)⌉ →
(l₁ = u ∧ l₂ = cc(e(a), r)) ∨ (∃y:S. l₁ = cc(e(a), y) ∧ r = cc(y, l₂))`, `a`, `r`, `l₁`, `l₂` and `y`
at 1 to 5. -/
def decompPat (K S u e cc : String) : KoreAML.P :=
  KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K), (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S),
      (⟨3⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S), (⟨4⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)]
    (⌈KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨1⟩], .evar ⟨2⟩] ⋀
        KoreAML.appList (symC cc) [.evar ⟨3⟩, .evar ⟨4⟩]⌉ ⇒
      (((.evar ⟨3⟩ ≡ symC u) ⋀
          (.evar ⟨4⟩ ≡ KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨1⟩], .evar ⟨2⟩])) ⋁
        KoreAML.sExists ⟨5⟩ (sortP S)
          ((.evar ⟨3⟩ ≡ KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨1⟩], .evar ⟨5⟩]) ⋀
            (.evar ⟨2⟩ ≡ KoreAML.appList (symC cc) [.evar ⟨5⟩, .evar ⟨4⟩]))))

/-- Γ's items are these patterns at the semantics' names. -/
theorem listElemAtomAx_eq (c : Semantics) (k : CollSig) :
    listElemAtomAx c k = elemAtomPat (c.sortName k.key) (c.sortName k.sort) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := rfl

theorem listElemAtomBackAx_eq (c : Semantics) (k : CollSig) :
    listElemAtomBackAx c k = elemAtomBackPat (c.sortName k.key) (c.sortName k.sort) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := rfl

theorem listDecompAx_eq (c : Semantics) (k : CollSig) :
    listDecompAx c k = decompPat (c.sortName k.key) (c.sortName k.sort) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := rfl

section Sem
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-! ## What the sentences say of an interpretation -/

/-- (2)(b)'s right unit, in the direction read: an element of the sort is an element of its
concatenation with a unit's element. -/
def UnitRight (I : Interpretation KoreAML.Sym M) (S u cc : String) : Prop :=
  ∀ {a : M}, InS I S a → ∃ w, SymE I u [] w ∧ SymE I cc [a, w] a

/-- The one-value sentences of the element and the concatenation, over elements: the element has
at most one value at its arguments, and the concatenation exactly one at two elements of the sort. -/
structure OneValue (I : Interpretation KoreAML.Sym M) (S : String) (Ks : List String) (e cc : String) : Prop where
  elemOne : ∀ {xs x y}, All2 (fun K a => InS I K a) Ks xs → SymE I e xs x → SymE I e xs y → x = y
  catOne : ∀ {a b x y}, InS I S a → InS I S b → SymE I cc [a, b] x → SymE I cc [a, b] y → x = y
  catSome : ∀ {a b}, InS I S a → InS I S b → ∃ x, SymE I cc [a, b] x

variable {S u e cc : String} {Ks : List String}

/-- An element's element is held by the term of its one item: the right unit. -/
theorem term_one (L : Laws I S Ks u e cc) (hR : UnitRight I S u cc) {k : List M} {el : M}
    (hk : All2 (fun K a => InS I K a) Ks k) (hel : SymE I e k el) : TermHolds I u e cc [k] el := by
  obtain ⟨w, hw, hc⟩ := hR (L.elemS hk hel)
  exact ⟨el, w, hel, hw, hc⟩

omit [Inhabited M] in
theorem sameItems_list {xs ys : List (List M)} (h : SameItems true xs ys) : xs = ys := by
  unfold SameItems at h
  simpa using h

theorem items_cons {k : List M} {ys : List (List M)} (hk : All2 (fun K a => InS I K a) Ks k)
    (hys : ItemsOf I Ks ys) : ItemsOf I Ks (k :: ys) := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hk
  · exact hys y hy

theorem items_append {xs ys : List (List M)} (hxs : ItemsOf I Ks xs) (hys : ItemsOf I Ks ys) :
    ItemsOf I Ks (xs ++ ys) := fun y hy => (List.mem_append.mp hy).elim (hxs y) (hys y)

theorem items_nil : ItemsOf I Ks [] := fun _ h => absurd h List.not_mem_nil

/-- **An item is atomic, from the front**, over elements: an element of `e(k')` that is one of
`cc(el, r)`, `el` an element of `e(k)`, has `k = k'` and `r` a unit's element. -/
theorem elem_atom (L : Laws I S Ks u e cc) (hR : UnitRight I S u cc) (hcd : CollDistinct I true S Ks u e cc)
    {k k' : List M} {r el x : M} (hk : All2 (fun K a => InS I K a) Ks k)
    (hk' : All2 (fun K a => InS I K a) Ks k') (hr : InS I S r) (hx' : SymE I e k' x) (hel : SymE I e k el)
    (hx : SymE I cc [el, r] x) : k = k' ∧ SymE I u [] r := by
  obtain ⟨ys, hys, htr⟩ := L.noJunk hr
  have h2 : TermHolds I u e cc (k :: ys) x := ⟨el, r, hel, htr, hx⟩
  have hs := sameItems_list (hcd [k'] (k :: ys) (items_cons hk' items_nil) (items_cons hk hys) x
    (L.elemS hk' hx') (term_one L hR hk' hx') h2)
  obtain ⟨h1, h3⟩ := List.cons.inj hs
  subst h3
  exact ⟨h1.symm, htr⟩

/-- **An item is atomic, from the back**, over elements. -/
theorem elem_atom_back (L : Laws I S Ks u e cc) (hR : UnitRight I S u cc)
    (hcd : CollDistinct I true S Ks u e cc) {k k' : List M} {r el x : M}
    (hk : All2 (fun K a => InS I K a) Ks k) (hk' : All2 (fun K a => InS I K a) Ks k') (hr : InS I S r)
    (hx' : SymE I e k' x) (hel : SymE I e k el) (hx : SymE I cc [r, el] x) : k = k' ∧ SymE I u [] r := by
  obtain ⟨ys, hys, htr⟩ := L.noJunk hr
  have h2 : TermHolds I u e cc (ys ++ [k]) x :=
    L.append (L.elemS hk hel) (term_one L hR hk hel) hys htr hx
  have hs := sameItems_list (hcd [k'] (ys ++ [k]) (items_cons hk' items_nil)
    (items_append hys (items_cons hk items_nil)) x (L.elemS hk' hx') (term_one L hR hk' hx') h2)
  cases ys with
  | nil => exact ⟨(List.cons.inj hs).1.symm, htr⟩
  | cons y ys =>
    have hl := congrArg List.length hs
    simp at hl

/-- **A term of given items is one element**, where the element and the concatenation have one
value. -/
theorem term_unique (L : Laws I S Ks u e cc) (O : OneValue I S Ks e cc) : ∀ {xs : List (List M)} {a b : M},
    ItemsOf I Ks xs → TermHolds I u e cc xs a → TermHolds I u e cc xs b → a = b
  | [], _, _, _, ha, hb => L.unitOne ha hb
  | _ :: _, _, _, hi, ⟨el, t, hel, ht, hc⟩, ⟨el', t', hel', ht', hc'⟩ => by
    have hi' : ItemsOf I Ks _ := fun y hy => hi y (.tail _ hy)
    have h1 := O.elemOne (hi _ (.head _)) hel hel'
    have h2 := term_unique L O hi' ht ht'
    subst h1 h2
    exact O.catOne (L.elemS (hi _ (.head _)) hel) (L.termS hi' ht) hc hc'

/-- **A concatenation's first item**, over elements: an element `x` of `cc(el, r)`, `el` the
element of `e(k)`, that is one of `cc(l₁, l₂)`: either `l₁` is a unit's element and `x` is `l₂`,
or `l₁` is an element of `cc(el, y)` and `r` one of `cc(y, l₂)`, for an element `y` of the sort. -/
theorem decomp (L : Laws I S Ks u e cc) (O : OneValue I S Ks e cc) (hcd : CollDistinct I true S Ks u e cc)
    {k : List M} {r l₁ l₂ el x : M} (hk : All2 (fun K a => InS I K a) Ks k) (hr : InS I S r)
    (h1 : InS I S l₁) (h2 : InS I S l₂) (hel : SymE I e k el) (hx : SymE I cc [el, r] x)
    (hx' : SymE I cc [l₁, l₂] x) :
    (SymE I u [] l₁ ∧ x = l₂) ∨ ∃ y, InS I S y ∧ SymE I cc [el, y] l₁ ∧ SymE I cc [y, l₂] r := by
  obtain ⟨rs, hrs, htr⟩ := L.noJunk hr
  obtain ⟨xs, hxs, ht1⟩ := L.noJunk h1
  obtain ⟨ys, hys, ht2⟩ := L.noJunk h2
  have hT : TermHolds I u e cc (k :: rs) x := ⟨el, r, hel, htr, hx⟩
  have hT' : TermHolds I u e cc (xs ++ ys) x := L.append h2 ht2 hxs ht1 hx'
  have hs := sameItems_list (hcd (k :: rs) (xs ++ ys) (items_cons hk hrs) (items_append hxs hys) x
    (L.catS (L.elemS hk hel) hr hx) hT hT')
  cases xs with
  | nil => exact .inl ⟨ht1, L.unitL ht1 h2 hx'⟩
  | cons x0 xs' =>
    have hs' : k :: rs = x0 :: (xs' ++ ys) := hs
    obtain ⟨hk0, hrs0⟩ := List.cons.inj hs'
    subst hk0 hrs0
    obtain ⟨el1, b, hel1, hb, hc1⟩ := ht1
    have hxs' : ItemsOf I Ks xs' := fun y hy => hxs y (.tail _ hy)
    have hbS : InS I S b := L.termS hxs' hb
    obtain ⟨z, hz⟩ := O.catSome hbS h2
    have hrz : r = z := term_unique L O (items_append hxs' hys) htr (L.append h2 ht2 hxs' hb hz)
    rw [O.elemOne hk hel hel1, hrz]
    exact .inr ⟨b, hbS, hc1, hz⟩

/-! ## The items entailed -/

theorem guard_inS (hD : DefOK I) {ev : Valuation M} {v : EVar} {s : String} {m : M}
    (h : ((v ∈∈ KoreAML.inhOf (sortP s) : KoreAML.P)).interpret I ev m) : InS I s (ev.evalEvar v) := by
  rw [KoreAML.interp_member hD] at h
  exact (inS_iff _).mp h

omit [Inhabited M] in
/-- The element symbol at a variable. -/
theorem interp_elem1 {ev : Valuation M} {e : String} {v : EVar} {x : M} :
    (KoreAML.appList (symC e) [.evar v]).interpret I ev x ↔ SymE I e [ev.evalEvar v] x :=
  interp_symList _ _ [ev.evalEvar v] (.cons (fun _ => KoreAML.interp_evar) .nil) x

variable {K : String}

/-- **Γ's item "an item is atomic, from the front"**, from the laws, the right unit and (c). -/
theorem elemAtom_of (hD : DefOK I) (L : Laws I S [K] u e cc) (hR : UnitRight I S u cc)
    (hcd : CollDistinct I true S [K] u e cc) : I ⊧ᴵ elemAtomPat K S u e cc := by
  intro ev m
  unfold elemAtomPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := guard_inS hD (hg _ (.head _))
  have ha' : InS I K (ev.evalEvar ⟨2⟩) := guard_inS hD (hg _ (.tail _ (.head _)))
  have hr : InS I S (ev.evalEvar ⟨3⟩) := guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr'
  subst hr'
  obtain ⟨hk, hu⟩ := elem_atom L hR hcd (.cons ha .nil) (.cons ha' .nil) hr (interp_elem1.mp hx.1)
    (interp_elem1.mp hel) hcat
  have hkk : ev.evalEvar ⟨1⟩ = ev.evalEvar ⟨2⟩ := (List.cons.inj hk).1
  rw [interpret_conj]
  refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro y <;> rw [KoreAML.interp_evar]
  · rw [KoreAML.interp_evar, hkk]
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp hu, fun h => L.unitOne (symE_nil.mpr h) hu⟩

/-- **Γ's item "an item is atomic, from the back"**, from the laws, the right unit and (c). -/
theorem elemAtomBack_of (hD : DefOK I) (L : Laws I S [K] u e cc) (hR : UnitRight I S u cc)
    (hcd : CollDistinct I true S [K] u e cc) : I ⊧ᴵ elemAtomBackPat K S u e cc := by
  intro ev m
  unfold elemAtomBackPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := guard_inS hD (hg _ (.head _))
  have ha' : InS I K (ev.evalEvar ⟨2⟩) := guard_inS hD (hg _ (.tail _ (.head _)))
  have hr : InS I S (ev.evalEvar ⟨3⟩) := guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨r, el, hr', hel, hcat⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr'
  subst hr'
  obtain ⟨hk, hu⟩ := elem_atom_back L hR hcd (.cons ha .nil) (.cons ha' .nil) hr (interp_elem1.mp hx.1)
    (interp_elem1.mp hel) hcat
  have hkk : ev.evalEvar ⟨1⟩ = ev.evalEvar ⟨2⟩ := (List.cons.inj hk).1
  rw [interpret_conj]
  refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro y <;> rw [KoreAML.interp_evar]
  · rw [KoreAML.interp_evar, hkk]
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp hu, fun h => L.unitOne (symE_nil.mpr h) hu⟩

/-- **Γ's item "a concatenation's first item"**, from the laws, (c), and the one value of the
element and the concatenation. -/
theorem decomp_of (hD : DefOK I) (L : Laws I S [K] u e cc) (O : OneValue I S [K] e cc)
    (hcd : CollDistinct I true S [K] u e cc) : I ⊧ᴵ decompPat K S u e cc := by
  intro ev m
  unfold decompPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := guard_inS hD (hg _ (.head _))
  have hr : InS I S (ev.evalEvar ⟨2⟩) := guard_inS hD (hg _ (.tail _ (.head _)))
  have h1 : InS I S (ev.evalEvar ⟨3⟩) := guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  have h2 : InS I S (ev.evalEvar ⟨4⟩) := guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hk : All2 (fun K a => InS I K a) [K] [ev.evalEvar ⟨1⟩] := .cons ha .nil
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.1
  obtain ⟨l₁, l₂, hl₁, hl₂, hcat'⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr' hl₁ hl₂
  subst hr' hl₁ hl₂
  have hel' : SymE I e [ev.evalEvar ⟨1⟩] el := interp_elem1.mp hel
  have helS : InS I S el := L.elemS hk hel'
  rw [interpret_disj]
  rcases decomp L O hcd hk hr h1 h2 hel' hcat hcat' with ⟨hu, hxl⟩ | ⟨y, hyS, hy1, hy2⟩
  · left
    rw [interpret_conj]
    refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro z <;> rw [KoreAML.interp_evar]
    · exact ⟨fun h => by rw [h]; exact symE_nil.mp hu, fun h => L.unitOne (symE_nil.mpr h) hu⟩
    · constructor
      · intro h
        rw [h, ← hxl]
        exact hx.1
      · intro h
        obtain ⟨p, q, hp, hq, hc⟩ := interp_cc.mp h
        rw [KoreAML.interp_evar] at hq
        subst hq
        have hpe := O.elemOne hk (interp_elem1.mp hp) hel'
        subst hpe
        rw [← hxl]
        exact O.catOne helS hr hc hcat
  · right
    rw [KoreAML.interp_sExists]
    obtain ⟨ev', hev'⟩ : ∃ ev' : Valuation M, ev' = ⟨Function.update ev.evalEvar ⟨5⟩ y, ev.evalSvar⟩ := ⟨_, rfl⟩
    refine ⟨y, ?_⟩
    rw [← hev']
    have e1 : ev'.evalEvar ⟨1⟩ = ev.evalEvar ⟨1⟩ := by simp [hev', Function.update]
    have e2 : ev'.evalEvar ⟨2⟩ = ev.evalEvar ⟨2⟩ := by simp [hev', Function.update]
    have e3 : ev'.evalEvar ⟨3⟩ = ev.evalEvar ⟨3⟩ := by simp [hev', Function.update]
    have e4 : ev'.evalEvar ⟨4⟩ = ev.evalEvar ⟨4⟩ := by simp [hev', Function.update]
    have e5 : ev'.evalEvar ⟨5⟩ = y := by simp [hev', Function.update]
    refine ⟨?_, ?_⟩
    · rw [KoreAML.interp_member hD, e5]
      exact (inS_iff _).mpr hyS
    · rw [interpret_conj]
      refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro z <;> rw [KoreAML.interp_evar]
      · rw [e3]
        constructor
        · intro h
          rw [h]
          exact interp_cc.mpr ⟨el, y, interp_elem1.mpr (by rw [e1]; exact hel'),
            KoreAML.interp_evar.mpr e5.symm, hy1⟩
        · intro h
          obtain ⟨p, q, hp, hq, hc⟩ := interp_cc.mp h
          rw [KoreAML.interp_evar, e5] at hq
          subst hq
          have hp' := interp_elem1.mp hp
          rw [e1] at hp'
          have hpe := O.elemOne hk hp' hel'
          subst hpe
          exact O.catOne helS hyS hc hy1
      · rw [e2]
        constructor
        · intro h
          rw [h]
          exact interp_cc.mpr ⟨y, ev.evalEvar ⟨4⟩, KoreAML.interp_evar.mpr e5.symm,
            KoreAML.interp_evar.mpr e4.symm, hy2⟩
        · intro h
          obtain ⟨p, q, hp, hq, hc⟩ := interp_cc.mp h
          rw [KoreAML.interp_evar] at hp hq
          rw [e5] at hp
          rw [e4] at hq
          subst hp hq
          exact O.catOne hyS h2 hc hy2

/-! ## The one value of the element and the concatenation, from their sentences -/

theorem all2_of_idx : ∀ (ss : List String) (xs : List M), xs.length = ss.length →
    (∀ (i : Nat) x s, xs[i]? = some x → ss[i]? = some s → InS I s x) → All2 (fun s a => InS I s a) ss xs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | s :: ss, x :: xs, hl, h =>
    .cons (h 0 x s rfl rfl) (all2_of_idx ss xs (by simpa using hl) fun i x s hx hs => h (i + 1) x s hx hs)

theorem idx_of_all2 : ∀ {ss : List String} {xs : List M}, All2 (fun s a => InS I s a) ss xs →
    ∀ (i : Nat) x s, xs[i]? = some x → ss[i]? = some s → InS I s x
  | _, _, .nil, _, _, _, hx, _ => by simp at hx
  | _, _, .cons h _, 0, x, s, hx, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hs
    subst hx hs
    exact h
  | _, _, .cons _ hr, i + 1, x, s, hx, hs => idx_of_all2 hr i x s (by simpa using hx) (by simpa using hs)

/-- **A symbol of the sort `S` is one element at its arguments**, in a model of its one-value
sentence, read at `S` itself, of which `r` is an element. -/
theorem one_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S) {f : String}
    {As : List String}
    (har : ∀ {xs : List M} {x : M}, All2 (fun K a => InS I K a) As xs → SymE I f xs x → InS I S x)
    (hp : I ⊧ᴵ funPrem S (.ctor ⟨f, As, S⟩)) {xs : List M} (hxs : All2 (fun K a => InS I K a) As xs)
    {r : M} (hr : InS I S r) : ∃ y, ∀ m, SymE I f xs m ↔ m = y := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  obtain ⟨y, -, hy⟩ := ConsEntail.fun_of_prem hD hc (g := .ctor ⟨f, As, S⟩) hS
    (fun xs hl hi m hm => har (all2_of_idx As xs hl hi) hm) hp (xs := xs) hxs.length.symm
    (idx_of_all2 hxs) hs ((ConsEntail.inS_iff_inh hσ _).mp hr)
  exact ⟨y, hy⟩

/-- The one-value sentences the decomposition item reads besides: the element's and the
concatenation's. -/
def oneValuePremises (S K e cc : String) : List KoreAML.P :=
  [funPrem S (.ctor ⟨e, [K], S⟩), funPrem S (.ctor ⟨cc, [S, S], S⟩)]

/-- **The element and the concatenation have one value in a model of the premises.** -/
theorem oneValue_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    (L : Laws I S [K] u e cc) (h : ∀ φ ∈ oneValuePremises S K e cc, I ⊧ᴵ φ) : OneValue I S [K] e cc := by
  have hfe : I ⊧ᴵ funPrem S (.ctor ⟨e, [K], S⟩) := h _ (.head _)
  have hfc : I ⊧ᴵ funPrem S (.ctor ⟨cc, [S, S], S⟩) := h _ (.tail _ (.head _))
  have harc : ∀ {xs : List M} {x : M}, All2 (fun K a => InS I K a) [S, S] xs → SymE I cc xs x → InS I S x := by
    intro xs x hxs hx
    match xs, hxs with
    | [_, _], .cons k0 (.cons k1 .nil) => exact L.catS k0 k1 hx
  refine ⟨fun hxs hx hy => ?_, fun ha hb hx hy => ?_, fun ha hb => ?_⟩
  · obtain ⟨z, hz⟩ := one_of hD hc hS (fun h1 h2 => L.elemS h1 h2) hfe hxs (L.elemS hxs hx)
    rw [(hz _).mp hx, (hz _).mp hy]
  · obtain ⟨z, hz⟩ := one_of hD hc hS harc hfc (.cons ha (.cons hb .nil)) ha
    rw [(hz _).mp hx, (hz _).mp hy]
  · obtain ⟨z, hz⟩ := one_of hD hc hS harc hfc (.cons ha (.cons hb .nil)) ha
    exact ⟨z, (hz z).mpr rfl⟩

end Sem

end CollAxList
end KCore
