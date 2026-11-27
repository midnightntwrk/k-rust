/-
  The Set and Map atom and decomposition facts, over elements (lane L23k).

  Γ's `setElemAtomAx`, `setDecompAx`, `mapElemAtomAx` and `mapDecompAx` (`Faithful.collAxioms`) do
  not follow from kk:t34-collection-values `[ruling.kore]` (2)(a)-(c) alone: an idempotent union on
  finite sets satisfies the three and fails the atom item at `r = elem(a)`. They follow with the
  sentences that rule where the concatenation has a value:

  - SET.Set: kk:t405-hook-attribute `[ruling.kore]` (4)'s two sentences, nilpotence
    (`Spec.nilpotentAxiom?`, in `Spec.hookSpec`) and the value at no common element
    (`Spec.setDisjointAx`);
  - MAP.Map: kk:t36-map-concat `[ruling.kore]` (2) and (3) (`Spec.mapSharedKeyAx`,
    `Spec.mapDisjointAx`).

  `UnionLaws` is what those sentences, (b)'s commutativity, right unit and associativity, and the
  element's one-value sentence say of an interpretation, over elements; `clash` is "the same item"
  at a set and "the same key" at a map, so one proof serves both. Each field is the reading of one
  ruled sentence (the field's docstring names it). From `CollTerms.Laws`, `UnionLaws` and (c):

  - `cons_one`: an item in front of an element has at most one value;
  - `pull`: an item of a term is moved to its front;
  - `same_items`: two terms with the same items hold the same element ((c)'s converse);
  - `concat_one`: the concatenation has at most one value at every two elements;
  - `atom`, `decomp`: the atom and the decomposition items, over elements.

  A set's two items are read from those facts in "A set's items entailed": Γ's `setElemAtomAx` is
  `CollAxList.elemAtomPat` (`setElemAtom_of`), and `setDecompAx` is `setDecompPat`
  (`setDecomp_of`). A map's two items are `mapElemAtomPat` and `mapDecompPat`, read from the same
  facts at an entry (`mapElemAtom_of`, `mapDecomp_of`); its `UnionLaws` is `unionLaws_map_of`.
-/
import KcoreSpec.CollTerms
import KcoreSpec.CollAxList
import KcoreSpec.Spec

set_option autoImplicit false

namespace KCore
namespace CollAxSetMap

open ML Faithful CollDistinctSem CollTerms
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC)
open ConsEntail (sortConstPat arityPat funPrem)

/-! ## The premises: the images of the ruled sentences, over names -/

/-- `x ∈ ⟦s⟧`, a guard of a sentence's image. -/
private abbrev mem (x : Nat) (s : String) : KoreAML.P := (⟨x⟩ : EVar) ∈∈ KoreAML.inhOf (sortP s)

/-- `cc(a, b)`. -/
private abbrev cat (cc : String) (a b : KoreAML.P) : KoreAML.P := KoreAML.appList (symC cc) [a, b]

/-- A sentence `axiom{R} φ` with the guards `gs` of its free variables: `R` at 1. -/
private def atR (gs : List KoreAML.P) (φ : KoreAML.P) : KoreAML.P :=
  KoreAML.conjList (KoreAML.sortGuard ⟨1⟩ :: gs) ⇒ (φ ≡ KoreAML.inhOf (.evar ⟨1⟩))

/-- The image of kk:t34-collection-values `[ruling.kore]` (2)(b)'s commutativity (SET.Set and
MAP.Map), `axiom{R} \equals{S, R}(CONCAT{}(A:S, B:S), CONCAT{}(B:S, A:S))`: `A`, `B` at 2, 3. -/
def commPrem (S cc : String) : KoreAML.P :=
  atR [mem 2 S, mem 3 S]
    (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (.evar ⟨3⟩)) (cat cc (.evar ⟨3⟩) (.evar ⟨2⟩)))

/-- The image of kk:t405-hook-attribute `[ruling.kore]` (4)'s nilpotence (`Spec.nilpotentAxiom?`),
`axiom{R} \forall{R}(E:K, \forall{R}(A:S, \forall{R}(B:S,
\not{R}(\ceil{S,R}(CONCAT(CONCAT(ELEM(E), A), CONCAT(ELEM(E), B)))))))`: `E`, `A`, `B` at 2, 3, 4. -/
def nilpotentPrem (S K e cc : String) : KoreAML.P :=
  let r : KoreAML.P := .evar ⟨1⟩
  let el : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨2⟩]
  atR [] (KoreAML.sForall r ⟨2⟩ (sortP K) (KoreAML.sForall r ⟨3⟩ (sortP S) (KoreAML.sForall r ⟨4⟩ (sortP S)
    (KoreAML.sNot r (KoreAML.sCeil (sortP S) r (cat cc (cat cc el (.evar ⟨3⟩)) (cat cc el (.evar ⟨4⟩))))))))

/-- The image of the same (4)'s sentence at no common element (`Spec.setDisjointAx`),
`axiom{R} \implies{R}(\not{R}(\exists{R}(B:S, \equals{S,R}(A:S, CONCAT(ELEM(E:K), B:S)))),
\exists{R}(Z:S, \equals{S,R}(Z:S, CONCAT(ELEM(E:K), A:S))))`: `A`, `E` at 2, 3; `B`, `Z` at 4, 5. -/
def setDisjointPrem (S K e cc : String) : KoreAML.P :=
  let r : KoreAML.P := .evar ⟨1⟩
  let el : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨3⟩]
  atR [mem 2 S, mem 3 K]
    (KoreAML.sImp r
      (KoreAML.sNot r (KoreAML.sExists ⟨4⟩ (sortP S)
        (KoreAML.sEquals (sortP S) r (.evar ⟨2⟩) (cat cc el (.evar ⟨4⟩)))))
      (KoreAML.sExists ⟨5⟩ (sortP S) (KoreAML.sEquals (sortP S) r (.evar ⟨5⟩) (cat cc el (.evar ⟨2⟩)))))

/-- The image of kk:t36-map-concat `[ruling.kore]` (2), no value at a key in common
(`Spec.mapSharedKeyAx`): `K`, `V1`, `A`, `V2`, `B` at 2 to 6. -/
def mapSharedKeyPrem (S K V e cc : String) : KoreAML.P :=
  let r : KoreAML.P := .evar ⟨1⟩
  let el (v : Nat) : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨2⟩, .evar ⟨v⟩]
  atR [mem 2 K, mem 3 V, mem 4 S, mem 5 V, mem 6 S]
    (KoreAML.sNot r (KoreAML.sCeil (sortP S) r (cat cc (cat cc (el 3) (.evar ⟨4⟩)) (cat cc (el 5) (.evar ⟨6⟩)))))

/-- The image of kk:t36-map-concat `[ruling.kore]` (3), a value at no key in common
(`Spec.mapDisjointAx`): `A`, `K`, `V` at 2, 3, 4; `W`, `B`, `Z` at 5, 6, 7. -/
def mapDisjointPrem (S K V e cc : String) : KoreAML.P :=
  let r : KoreAML.P := .evar ⟨1⟩
  let el (v : Nat) : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨3⟩, .evar ⟨v⟩]
  atR [mem 2 S, mem 3 K, mem 4 V]
    (KoreAML.sImp r
      (KoreAML.sNot r (KoreAML.sExists ⟨5⟩ (sortP V) (KoreAML.sExists ⟨6⟩ (sortP S)
        (KoreAML.sEquals (sortP S) r (.evar ⟨2⟩) (cat cc (el 5) (.evar ⟨6⟩))))))
      (KoreAML.sExists ⟨7⟩ (sortP S) (KoreAML.sEquals (sortP S) r (.evar ⟨7⟩) (cat cc (el 4) (.evar ⟨2⟩)))))

/-! ## Shape tests: each premise is the image of the ruled sentence -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 3 default))
    (commPrem "Set" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 3 default))
    (commPrem "Map" "c") = true := by decide
example : Rename.renEqB (img (Spec.setDisjointAx ⟨"SET.Set", ks "Set", "u", "e", "c"⟩))
    (setDisjointPrem "Set" "KItem" "e" "c") = true := by decide
example : Rename.renEqB (img (Spec.mapSharedKeyAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩))
    (mapSharedKeyPrem "Map" "KItem" "KItem" "e" "c") = true := by decide
example : Rename.renEqB (img (Spec.mapDisjointAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩))
    (mapDisjointPrem "Map" "KItem" "KItem" "e" "c") = true := by decide

end Tests

section Sem
variable {M : Type} [Inhabited M]

/-- What the sentences ruling a set's or a map's concatenation say of an interpretation, over
elements, besides `CollTerms.Laws`. `clash` relates two items the concatenation has no value at:
the same item of a set, the same key of a map. -/
structure UnionLaws (I : Interpretation KoreAML.Sym M) (S : String) (Ks : List String) (u e cc : String)
    (clash : List M → List M → Prop) : Prop where
  /-- An item clashes with itself. -/
  clashRefl : ∀ z, clash z z
  /-- kk:t34-collection-values `[ruling.kore]` (2)(b), commutativity (SET.Set and MAP.Map). -/
  comm : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → SymE I cc [b, a] x
  /-- (2)(b)'s right unit, read from right to left: an element is its concatenation with a unit. -/
  unitR : ∀ {a}, InS I S a → ∃ w, SymE I u [] w ∧ SymE I cc [a, w] a
  /-- (2)(b)'s associativity, read from right to left. -/
  assocR : ∀ {a b c z x}, InS I S a → InS I S b → InS I S c → SymE I cc [b, c] z → SymE I cc [a, z] x →
    ∃ y, SymE I cc [a, b] y ∧ SymE I cc [y, c] x
  /-- The element symbol's one-value sentence (the text's, from `functional{}()`): at most one. -/
  elemOne : ∀ {xs i j}, All2 (fun K a => InS I K a) Ks xs → SymE I e xs i → SymE I e xs j → i = j
  /-- No value at a clash: kk:t405-hook-attribute `[ruling.kore]` (4)'s nilpotence at a set,
  kk:t36-map-concat `[ruling.kore]` (2) at a map. -/
  noValue : ∀ {zi zj i j A B p q x}, All2 (fun K a => InS I K a) Ks zi → All2 (fun K a => InS I K a) Ks zj →
    clash zi zj → SymE I e zi i → SymE I e zj j → InS I S A → InS I S B →
    SymE I cc [i, A] p → SymE I cc [j, B] q → SymE I cc [p, q] x → False
  /-- One value at no clash, its at-most-one half: kk:t405-hook-attribute `[ruling.kore]` (4)'s
  sentence at no common element, kk:t36-map-concat `[ruling.kore]` (3) at a map. The ruled premise
  is "`A` is no `CONCAT(ELEM(..), B)`", an equation, which this membership's negation implies. -/
  disjOne : ∀ {zi i A x x'}, All2 (fun K a => InS I K a) Ks zi → SymE I e zi i → InS I S A →
    (¬ ∃ zj j B, All2 (fun K a => InS I K a) Ks zj ∧ clash zi zj ∧ SymE I e zj j ∧ InS I S B ∧
      SymE I cc [j, B] A) →
    SymE I cc [i, A] x → SymE I cc [i, A] x' → x = x'

variable {I : Interpretation KoreAML.Sym M} {S u e cc : String} {Ks : List String}
  {clash : List M → List M → Prop}

/-- **An item in front of an element has at most one value.** Where the element holds a clashing
item, none (no value at a clash, the item written as its concatenation with a unit); elsewhere the
disjoint sentence's one. -/
theorem cons_one (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash) {zi : List M} {i t x x' : M}
    (hz : All2 (fun K a => InS I K a) Ks zi) (hi : SymE I e zi i) (ht : InS I S t)
    (hx : SymE I cc [i, t] x) (hx' : SymE I cc [i, t] x') : x = x' := by
  by_cases h : ∃ zj j B, All2 (fun K a => InS I K a) Ks zj ∧ clash zi zj ∧ SymE I e zj j ∧ InS I S B ∧
      SymE I cc [j, B] t
  · obtain ⟨zj, j, B, hzj, hcl, hj, hB, ht'⟩ := h
    obtain ⟨w, hw, hiw⟩ := U.unitR (L.elemS hz hi)
    exact (U.noValue hz hzj hcl hi hj (L.unitS hw) hB hiw ht' hx).elim
  · exact U.disjOne hz hi ht h hx hx'

/-- **An item of a term is moved to its front**, by (b)'s associativity and commutativity. -/
theorem pull (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash) {z : List M} {l2 : List (List M)} :
    ∀ {l1 : List (List M)} {s : M}, ItemsOf I Ks (l1 ++ z :: l2) → TermHolds I u e cc (l1 ++ z :: l2) s →
      ∃ i y, SymE I e z i ∧ TermHolds I u e cc (l1 ++ l2) y ∧ SymE I cc [i, y] s
  | [], _, _, ⟨i, y, hi, hy, hc⟩ => ⟨i, y, hi, hy, hc⟩
  | w :: l1, s, hit, ⟨j, t, hj, ht, hc⟩ => by
    have hit' : ItemsOf I Ks (l1 ++ z :: l2) := fun y hy => hit y (.tail _ hy)
    obtain ⟨i, y, hi, hy, hiy⟩ := pull L U hit' ht
    have hzK : All2 (fun K a => InS I K a) Ks z := hit' z (List.mem_append_right _ (.head _))
    have hrest : ItemsOf I Ks (l1 ++ l2) := fun v hv => hit' v (by
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h))
    have hiS := L.elemS hzK hi
    have hjS := L.elemS (hit w (.head _)) hj
    have hyS := L.termS hrest hy
    obtain ⟨p, hp, hps⟩ := U.assocR hjS hiS hyS hiy hc
    obtain ⟨z', hz', hs⟩ := L.assocL hiS hjS hyS (U.comm hjS hiS hp) hps
    exact ⟨i, z', hi, ⟨j, y, hj, hy, hz'⟩, hs⟩

/-- **An item in front of a term that holds a clashing item has no value.** -/
theorem no_clash (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash) {z z' : List M}
    {rs : List (List M)} {i r x : M} (hz : All2 (fun K a => InS I K a) Ks z) (hrs : ItemsOf I Ks rs)
    (hcl : clash z z') (hmem : z' ∈ rs) (hi : SymE I e z i) (hr : TermHolds I u e cc rs r)
    (hx : SymE I cc [i, r] x) : False := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
  obtain ⟨j, y, hj, hy, hjy⟩ := pull L U hrs hr
  have hrest : ItemsOf I Ks (l1 ++ l2) := fun v hv => hrs v (by
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h))
  obtain ⟨w, hw, hiw⟩ := U.unitR (L.elemS hz hi)
  exact U.noValue hz (hrs z' (List.mem_append_right _ (.head _))) hcl hi hj (L.unitS hw) (L.termS hrest hy)
    hiw hjy hx

/-- **Two terms with the same items hold the same element**, whatever the order: (c)'s converse. -/
theorem same_items (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash) :
    ∀ {rs zs : List (List M)} {r z : M}, ItemsOf I Ks rs → ItemsOf I Ks zs → TermHolds I u e cc rs r →
      TermHolds I u e cc zs z → (∀ y ∈ rs, y ∈ zs) → (∀ y ∈ zs, y ∈ rs) → r = z
  | [], zs, r, z, _, _, hr, hz, _, h2 => by
    cases zs with
    | nil => exact L.unitOne hr hz
    | cons y _ => exact absurd (h2 y (.head _)) List.not_mem_nil
  | a0 :: rs, zs, r, z, hrs, hzs, ⟨i, r', hi, hr', hc⟩, hz, h1, h2 => by
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (h1 a0 (.head _))
    obtain ⟨i2, z', hi2, hz', hc2⟩ := pull L U hzs hz
    have ha0 : All2 (fun K a => InS I K a) Ks a0 := hrs a0 (.head _)
    have hrs' : ItemsOf I Ks rs := fun y hy => hrs y (.tail _ hy)
    have hrest : ItemsOf I Ks (l1 ++ l2) := fun v hv => hzs v (by
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h))
    rw [U.elemOne ha0 hi2 hi] at hc2
    have hn1 : a0 ∉ rs := fun h => no_clash L U ha0 hrs' (U.clashRefl a0) h hi hr' hc
    have hn2 : a0 ∉ l1 ++ l2 := fun h => no_clash L U ha0 hrest (U.clashRefl a0) h hi hz' hc2
    have e1 : r' = z' := same_items L U hrs' hrest hr' hz'
      (fun y hy => by
        rcases List.mem_append.mp (h1 y (.tail _ hy)) with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hy hn1
          · exact List.mem_append_right _ h)
      (fun y hy => by
        have hy' : y ∈ l1 ++ a0 :: l2 := by
          rcases List.mem_append.mp hy with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (.tail _ h)
        rcases List.mem_cons.mp (h2 y hy') with rfl | h
        · exact absurd hy hn2
        · exact h)
    subst e1
    exact cons_one L U ha0 hi (L.termS hrs' hr') hc hc2

/-- **The concatenation has at most one value** at every two elements of the sort. -/
theorem concat_one (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash) {a b x x' : M}
    (ha : InS I S a) (hb : InS I S b) (hx : SymE I cc [a, b] x) (hx' : SymE I cc [a, b] x') : x = x' := by
  obtain ⟨xs, hxs, hta⟩ := L.noJunk ha
  obtain ⟨ys, hys, htb⟩ := L.noJunk hb
  have hit : ItemsOf I Ks (xs ++ ys) := fun y hy => (List.mem_append.mp hy).elim (hxs y) (hys y)
  exact same_items L U hit hit (L.append hb htb hxs hta hx) (L.append hb htb hxs hta hx')
    (fun _ h => h) (fun _ h => h)

/-- **An element is atomic**, over elements: where an element of `e(za')` is one of
`cc(e(za), r)`, the items are one and `r` is the unit's. Γ's `setElemAtomAx` and `mapElemAtomAx`. -/
theorem atom (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash)
    (hcd : CollDistinct I false S Ks u e cc) {za za' : List M} {i r x : M}
    (hza : All2 (fun K a => InS I K a) Ks za) (hza' : All2 (fun K a => InS I K a) Ks za')
    (hx' : SymE I e za' x) (hi : SymE I e za i) (hr : InS I S r) (hx : SymE I cc [i, r] x) :
    za = za' ∧ SymE I u [] r := by
  obtain ⟨ys, hys, htr⟩ := L.noJunk hr
  have hxS := L.elemS hza' hx'
  obtain ⟨w, hw, hxw⟩ := U.unitR hxS
  have hsame := hcd [za'] (za :: ys) (fun y hy => by rw [List.mem_singleton.mp hy]; exact hza')
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | h
      · exact hza
      · exact hys y h)
    x hxS ⟨x, w, hx', hw, hxw⟩ ⟨i, r, hi, htr, hx⟩
  simp only [SameItems, Bool.false_eq_true, ↓reduceIte] at hsame
  have e1 : za = za' := List.mem_singleton.mp (hsame.2 za (.head _))
  refine ⟨e1, ?_⟩
  cases ys with
  | nil => exact htr
  | cons y0 ys =>
    have e2 : y0 = za' := List.mem_singleton.mp (hsame.2 y0 (.tail _ (.head _)))
    exact (no_clash L U hza hys (by rw [e2, e1]; exact U.clashRefl _) (.head _) hi htr hx).elim

/-- **An item in front is cancelled**: two elements with one concatenation behind one item are one. -/
theorem cancel (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash)
    (hcd : CollDistinct I false S Ks u e cc) {za : List M} {i r z x : M}
    (hza : All2 (fun K a => InS I K a) Ks za) (hi : SymE I e za i) (hr : InS I S r) (hz : InS I S z)
    (hxr : SymE I cc [i, r] x) (hxz : SymE I cc [i, z] x) : r = z := by
  obtain ⟨rs, hrs, htr⟩ := L.noJunk hr
  obtain ⟨zs, hzs, htz⟩ := L.noJunk hz
  have hir : ItemsOf I Ks (za :: rs) := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact hza
    · exact hrs y h
  have hiz : ItemsOf I Ks (za :: zs) := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact hza
    · exact hzs y h
  have hsame := hcd (za :: rs) (za :: zs) hir hiz x (L.catS (L.elemS hza hi) hr hxr)
    ⟨i, r, hi, htr, hxr⟩ ⟨i, z, hi, htz, hxz⟩
  simp only [SameItems, Bool.false_eq_true, ↓reduceIte] at hsame
  have hn1 : za ∉ rs := fun h => no_clash L U hza hrs (U.clashRefl za) h hi htr hxr
  have hn2 : za ∉ zs := fun h => no_clash L U hza hzs (U.clashRefl za) h hi htz hxz
  exact same_items L U hrs hzs htr htz
    (fun y hy => by
      rcases List.mem_cons.mp (hsame.1 y (.tail _ hy)) with rfl | h
      · exact absurd hy hn1
      · exact h)
    (fun y hy => by
      rcases List.mem_cons.mp (hsame.2 y (.tail _ hy)) with rfl | h
      · exact absurd hy hn2
      · exact h)

/-- **An item of a concatenation is an item of one part**, over elements: where an element of
`cc(e(za), r)` is one of `cc(s₁, s₂)`, some `y` has `s₁` in `cc(e(za), y)` and `r` in `cc(y, s₂)`,
or `s₂` in `cc(e(za), y)` and `r` in `cc(s₁, y)`. Γ's `setDecompAx` and `mapDecompAx`; that each
concatenation named is the one element is `concat_one`. -/
theorem decomp (L : Laws I S Ks u e cc) (U : UnionLaws I S Ks u e cc clash)
    (hcd : CollDistinct I false S Ks u e cc) {za : List M} {i r s₁ s₂ x : M}
    (hza : All2 (fun K a => InS I K a) Ks za) (hi : SymE I e za i) (hr : InS I S r)
    (h1 : InS I S s₁) (h2 : InS I S s₂) (hxr : SymE I cc [i, r] x) (hxs : SymE I cc [s₁, s₂] x) :
    (∃ y, InS I S y ∧ SymE I cc [i, y] s₁ ∧ SymE I cc [y, s₂] r) ∨
      (∃ y, InS I S y ∧ SymE I cc [i, y] s₂ ∧ SymE I cc [s₁, y] r) := by
  obtain ⟨rs, hrs, htr⟩ := L.noJunk hr
  obtain ⟨xs, hxsI, ht1⟩ := L.noJunk h1
  obtain ⟨ys, hysI, ht2⟩ := L.noJunk h2
  have hir : ItemsOf I Ks (za :: rs) := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact hza
    · exact hrs y h
  have hit : ItemsOf I Ks (xs ++ ys) := fun y hy => (List.mem_append.mp hy).elim (hxsI y) (hysI y)
  have hsame := hcd (za :: rs) (xs ++ ys) hir hit x (L.catS h1 h2 hxs) ⟨i, r, hi, htr, hxr⟩
    (L.append h2 ht2 hxsI ht1 hxs)
  simp only [SameItems, Bool.false_eq_true, ↓reduceIte] at hsame
  have hiS := L.elemS hza hi
  have rest : ∀ {l1 l2 : List (List M)}, ItemsOf I Ks (l1 ++ za :: l2) → ItemsOf I Ks (l1 ++ l2) :=
    fun h v hv => h v (by
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h))
  rcases List.mem_append.mp (hsame.1 za (.head _)) with hm | hm
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    obtain ⟨i', y, hi', hy, hiy⟩ := pull L U hxsI ht1
    rw [U.elemOne hza hi' hi] at hiy
    have hyS := L.termS (rest hxsI) hy
    obtain ⟨z, hz, hxz⟩ := L.assocL hiS hyS h2 hiy hxs
    have e1 : r = z := cancel L U hcd hza hi hr (L.catS hyS h2 hz) hxr hxz
    exact .inl ⟨y, hyS, hiy, e1 ▸ hz⟩
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    obtain ⟨i', y, hi', hy, hiy⟩ := pull L U hysI ht2
    rw [U.elemOne hza hi' hi] at hiy
    have hyS := L.termS (rest hysI) hy
    obtain ⟨z, hz, hxz⟩ := L.assocL hiS hyS h1 hiy (U.comm h1 h2 hxs)
    have e1 : r = z := cancel L U hcd hza hi hr (L.catS hyS h1 hz) hxr hxz
    exact .inr ⟨y, hyS, hiy, U.comm hyS h1 (e1 ▸ hz)⟩

end Sem

/-! ## The laws' fields from the premises

Each reads one premise in a model of definedness, as `CollTerms.laws_of` does: (b)'s commutativity
(`comm_of`), its associativity and right unit from right to left (`assocR_of`, `unitR_of`), the
element's one value (`elemOne_of`), a set's two sentences (`nilpotent_of`, `setDisjoint_of`) and a
map's no value at a key in common (`mapSharedKey_of`). At a set they are `UnionLaws`
(`unionLaws_set_of`). At a map, with its value at no key in common (`mapDisjoint_of`), they are
`UnionLaws` at the clash "the same key" (`unionLaws_map_of`). -/

section Read
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {S cc : String}

private theorem memI (hD : DefOK I) {ev : Valuation M} {v : Nat} {s : String} {m : M}
    (h : InS I s (ev.evalEvar ⟨v⟩)) : (mem v s).interpret I ev m := by
  rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr h

/-- **`UnionLaws.comm`**, from (b)'s commutativity. -/
theorem comm_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ commPrem S cc) {a b x : M} (ha : InS I S a) (hb : InS I S b) (hx : SymE I cc [a, b] x) :
    SymE I cc [b, a] x := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, a, b] := ⟨_, rfl⟩
  have h2 : ev.evalEvar ⟨2⟩ = a := by simp [hev, listVal]
  have h3 : ev.evalEvar ⟨3⟩ = b := by simp [hev, listVal]
  have hq := eqPrem_at hD hc hσ hs h ev (by simp [hev, listVal])
    (fun φ hφ m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact memI hD (by rw [h2]; exact ha)
      · exact memI hD (by rw [h3]; exact hb))
    (inh ha) x (inh (catS ha hb hx))
  have h5 := hq.mp (interp_cc.mpr ⟨a, b, KoreAML.interp_evar.mpr h2.symm, KoreAML.interp_evar.mpr h3.symm, hx⟩)
  obtain ⟨b', a', hb', ha', hx'⟩ := interp_cc.mp h5
  rw [KoreAML.interp_evar] at hb' ha'
  rw [hb', ha', h3, h2] at hx'
  exact hx'

/-- **`UnionLaws.assocR`**, from (b)'s associativity (`CollTerms.assocPrem`), read from right to left. -/
theorem assocR_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ assocPrem S cc) {a b c z x : M} (ha : InS I S a) (hb : InS I S b) (hc' : InS I S c)
    (hz : SymE I cc [b, c] z) (hx : SymE I cc [a, z] x) : ∃ y, SymE I cc [a, b] y ∧ SymE I cc [y, c] x := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, a, b, c] := ⟨_, rfl⟩
  have h2 : ev.evalEvar ⟨2⟩ = a := by simp [hev, listVal]
  have h3 : ev.evalEvar ⟨3⟩ = b := by simp [hev, listVal]
  have h4 : ev.evalEvar ⟨4⟩ = c := by simp [hev, listVal]
  have hq := eqPrem_at hD hc hσ hs h ev (by simp [hev, listVal])
    (fun φ hφ m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact memI hD (by rw [h2]; exact ha)
      · exact memI hD (by rw [h3]; exact hb)
      · exact memI hD (by rw [h4]; exact hc'))
    (inh ha) x (inh (catS ha (catS hb hc' hz) hx))
  have h5 := hq.mpr (interp_cc.mpr ⟨a, z, KoreAML.interp_evar.mpr h2.symm,
    interp_cc.mpr ⟨b, c, KoreAML.interp_evar.mpr h3.symm, KoreAML.interp_evar.mpr h4.symm, hz⟩, hx⟩)
  obtain ⟨y, c'', hy, hc'', hxy⟩ := interp_cc.mp h5
  obtain ⟨a', b', ha', hb', hy'⟩ := interp_cc.mp hy
  rw [KoreAML.interp_evar] at ha' hb' hc''
  rw [hc'', h4] at hxy
  rw [ha', hb', h2, h3] at hy'
  exact ⟨y, hy', hxy⟩

/-- **`UnionLaws.noValue` at a map**, from kk:t36-map-concat `[ruling.kore]` (2): two
concatenations in front of which stand entries of one key have no concatenation. -/
theorem mapSharedKey_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K V e : String}
    (elemS : ∀ {xs x}, All2 (fun K a => InS I K a) [K, V] xs → SymE I e xs x → InS I S x)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ mapSharedKeyPrem S K V e cc) {k v₁ v₂ i j A B p q x : M} (hk : InS I K k)
    (hv₁ : InS I V v₁) (hv₂ : InS I V v₂) (hi : SymE I e [k, v₁] i) (hj : SymE I e [k, v₂] j)
    (hA : InS I S A) (hB : InS I S B) (hp : SymE I cc [i, A] p) (hq : SymE I cc [j, B] q)
    (hx : SymE I cc [p, q] x) : False := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  have hiS := elemS (.cons hk (.cons hv₁ .nil)) hi
  have hjS := elemS (.cons hk (.cons hv₂ .nil)) hj
  have hpS := catS hiS hA hp
  have hqS := catS hjS hB hq
  have hxS := catS hpS hqS hx
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, k, v₁, A, v₂, B] := ⟨_, rfl⟩
  have h1 : ev.evalEvar ⟨1⟩ = σ := by simp [hev, listVal]
  have h2 : ev.evalEvar ⟨2⟩ = k := by simp [hev, listVal]
  have h3 : ev.evalEvar ⟨3⟩ = v₁ := by simp [hev, listVal]
  have h4 : ev.evalEvar ⟨4⟩ = A := by simp [hev, listVal]
  have h5 : ev.evalEvar ⟨5⟩ = v₂ := by simp [hev, listVal]
  have h6 : ev.evalEvar ⟨6⟩ = B := by simp [hev, listVal]
  have h1e : ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I ev a ↔ a = σ := fun a => by
    rw [KoreAML.interp_evar, h1]
  have hm := h ev x
  unfold mapSharedKeyPrem atR at hm
  rw [interpret_impl] at hm
  have hm2 := hm (KoreAML.interp_conjList fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, h1]; exact hs
    · exact memI hD (by rw [h2]; exact hk)
    · exact memI hD (by rw [h3]; exact hv₁)
    · exact memI hD (by rw [h4]; exact hA)
    · exact memI hD (by rw [h5]; exact hv₂)
    · exact memI hD (by rw [h6]; exact hB))
  rw [KoreAML.interp_equal hD] at hm2
  have hm3 := (hm2 x).mpr (by rw [KoreAML.interp_inhOf_of h1e]; exact inh hxS)
  rw [KoreAML.interp_sNot] at hm3
  have el : ∀ {n : Nat} {v w : M}, ev.evalEvar ⟨n⟩ = v → SymE I e [k, v] w →
      (KoreAML.appList (symC e) [.evar ⟨2⟩, .evar ⟨n⟩]).interpret I ev w := fun hn hw => by
    refine (interp_symList e _ [ev.evalEvar ⟨2⟩, ev.evalEvar ⟨_⟩]
      (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) _).mpr ?_
    rw [h2, hn]; exact hw
  refine hm3.1 ((KoreAML.interp_sCeil hD hc (hσ ev) h1e hs hs ?_ x).mpr ⟨⟨x, ?_⟩, inh hxS⟩)
  · intro a ha
    obtain ⟨p', q', hp', hq', hx'⟩ := interp_cc.mp ha
    obtain ⟨i', A', hi', hA', hp''⟩ := interp_cc.mp hp'
    obtain ⟨j', B', hj', hB', hq''⟩ := interp_cc.mp hq'
    rw [KoreAML.interp_evar] at hA' hB'
    have hi'' := (interp_symList e _ [ev.evalEvar ⟨2⟩, ev.evalEvar ⟨3⟩]
      (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) _).mp hi'
    have hj'' := (interp_symList e _ [ev.evalEvar ⟨2⟩, ev.evalEvar ⟨5⟩]
      (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) _).mp hj'
    rw [h2, h3] at hi''
    rw [h2, h5] at hj''
    rw [hA', h4] at hp''
    rw [hB', h6] at hq''
    exact inh (catS (catS (elemS (.cons hk (.cons hv₁ .nil)) hi'') hA hp'')
      (catS (elemS (.cons hk (.cons hv₂ .nil)) hj'') hB hq'') hx')
  · exact interp_cc.mpr ⟨p, q, interp_cc.mpr ⟨i, A, el h3 hi, KoreAML.interp_evar.mpr h4.symm, hp⟩,
      interp_cc.mpr ⟨j, B, el h5 hj, KoreAML.interp_evar.mpr h6.symm, hq⟩, hx⟩

/-- A valuation with one more variable set, as the quantifiers' readings write it. -/
private def upd (ev : Valuation M) (x : EVar) (a : M) : Valuation M :=
  ⟨Function.update ev.evalEvar x a, ev.evalSvar⟩

omit [Inhabited M] in
/-- A sorted `\forall`, read at one element of its variable's sort. -/
private theorem sForall_elim {ev : Valuation M} {r s' φ : KoreAML.P} {x : EVar} {m : M}
    (h : (KoreAML.sForall r x s' φ).interpret I ev m) (a : M)
    (ha : (x ∈∈ KoreAML.inhOf s' : KoreAML.P).interpret I (upd ev x a) m)
    (hr : (KoreAML.inhOf r).interpret I (upd ev x a) m) : φ.interpret I (upd ev x a) m := by
  unfold KoreAML.sForall at h
  rw [KoreAML.interp_sNot, KoreAML.interp_sExists] at h
  exact Classical.byContradiction fun hn => h.1 ⟨a, ha, KoreAML.interp_sNot.mpr ⟨hn, hr⟩⟩

/-- **`UnionLaws.noValue` at a set**, from kk:t405-hook-attribute `[ruling.kore]` (4)'s nilpotence:
two concatenations in front of which stands one item have no concatenation. -/
theorem nilpotent_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K e : String}
    (elemS : ∀ {xs x}, All2 (fun K a => InS I K a) [K] xs → SymE I e xs x → InS I S x)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ nilpotentPrem S K e cc) {k i j A B p q x : M} (hk : InS I K k)
    (hi : SymE I e [k] i) (hj : SymE I e [k] j) (hA : InS I S A) (hB : InS I S B)
    (hp : SymE I cc [i, A] p) (hq : SymE I cc [j, B] q) (hx : SymE I cc [p, q] x) : False := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  have hiS := elemS (.cons hk .nil) hi
  have hjS := elemS (.cons hk .nil) hj
  have hxS := catS (catS hiS hA hp) (catS hjS hB hq) hx
  have hm := h (listVal [σ]) x
  unfold nilpotentPrem atR at hm
  rw [interpret_impl] at hm
  have hm2 := hm (KoreAML.interp_conjList fun w hw => by
    rw [List.mem_singleton.mp hw]
    unfold KoreAML.sortGuard
    rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain]
    simpa [listVal] using hs)
  rw [KoreAML.interp_equal hD] at hm2
  have hm3 := (hm2 x).mpr (by
    rw [KoreAML.interp_inhOf_of (σ := σ) (fun a => by rw [KoreAML.interp_evar]; simp [listVal])]
    exact inh hxS)
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = upd (upd (upd (listVal [σ]) ⟨2⟩ k) ⟨3⟩ A) ⟨4⟩ B := ⟨_, rfl⟩
  have h1 : ∀ v : Valuation M, v.evalEvar ⟨1⟩ = σ → ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I v a ↔ a = σ :=
    fun v hv a => by rw [KoreAML.interp_evar, hv]
  have hr : ∀ v : Valuation M, v.evalEvar ⟨1⟩ = σ → (KoreAML.inhOf (.evar ⟨1⟩)).interpret I v x :=
    fun v hv => by rw [KoreAML.interp_inhOf_of (h1 v hv)]; exact inh hxS
  have hm4 := sForall_elim hm3 k
    (by rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr (by simpa [upd] using hk))
    (hr _ (by simp [upd, Function.update, listVal]))
  have hm5 := sForall_elim hm4 A
    (by rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr (by simpa [upd] using hA))
    (hr _ (by simp [upd, Function.update, listVal]))
  have hm6 := sForall_elim hm5 B
    (by rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr (by simpa [upd] using hB))
    (hr _ (by simp [upd, Function.update, listVal]))
  rw [← hev] at hm6
  have e1 : ev.evalEvar ⟨1⟩ = σ := by simp [hev, upd, Function.update, listVal]
  have e2 : ev.evalEvar ⟨2⟩ = k := by simp [hev, upd, Function.update]
  have e3 : ev.evalEvar ⟨3⟩ = A := by simp [hev, upd, Function.update]
  have e4 : ev.evalEvar ⟨4⟩ = B := by simp [hev, upd, Function.update]
  rw [KoreAML.interp_sNot] at hm6
  have el : ∀ {w : M}, (KoreAML.appList (symC e) [.evar ⟨2⟩]).interpret I ev w ↔ SymE I e [k] w := fun {w} => by
    have := interp_symList (I := I) (e := ev) e _ [ev.evalEvar ⟨2⟩] (.cons (fun _ => KoreAML.interp_evar) .nil) w
    rw [e2] at this; exact this
  refine hm6.1 ((KoreAML.interp_sCeil hD hc (hσ ev) (h1 ev e1) hs hs ?_ x).mpr ⟨⟨x, ?_⟩, inh hxS⟩)
  · intro a ha
    obtain ⟨p', q', hp', hq', hx'⟩ := interp_cc.mp ha
    obtain ⟨i', A', hi', hA', hp''⟩ := interp_cc.mp hp'
    obtain ⟨j', B', hj', hB', hq''⟩ := interp_cc.mp hq'
    rw [KoreAML.interp_evar] at hA' hB'
    rw [hA', e3] at hp''
    rw [hB', e4] at hq''
    exact inh (catS (catS (elemS (.cons hk .nil) (el.mp hi')) hA hp'')
      (catS (elemS (.cons hk .nil) (el.mp hj')) hB hq'') hx')
  · exact interp_cc.mpr ⟨p, q, interp_cc.mpr ⟨i, A, el.mpr hi, KoreAML.interp_evar.mpr e3.symm, hp⟩,
      interp_cc.mpr ⟨j, B, el.mpr hj, KoreAML.interp_evar.mpr e4.symm, hq⟩, hx⟩

/-- **`UnionLaws.unitR`**, from (b)'s right unit (the sentence `CollAxEntail.unitRightPrem` is),
read from right to left. -/
theorem unitR_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S) {u : String}
    (h : I ⊧ᴵ atR [mem 2 S] (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (symC u)) (.evar ⟨2⟩)))
    {a : M} (ha : InS I S a) : ∃ w, SymE I u [] w ∧ SymE I cc [a, w] a := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have hai : Inh I σ a := (ConsEntail.inS_iff_inh hσ _).mp ha
  have h2 : (listVal [σ, a]).evalEvar ⟨2⟩ = a := by simp [listVal]
  have hq := eqPrem_at hD hc hσ hs h (listVal [σ, a]) (by simp [listVal])
    (fun φ hφ m => by rw [List.mem_singleton.mp hφ]; exact memI hD (by rw [h2]; exact ha)) hai a hai
  obtain ⟨a', w, ha', hw, hx⟩ := interp_cc.mp (hq.mpr (KoreAML.interp_evar.mpr h2.symm))
  rw [KoreAML.interp_evar, h2] at ha'
  rw [ha'] at hx
  exact ⟨w, symE_nil.mpr hw, hx⟩

private theorem all2_get : ∀ {Ks : List String} {xs : List M}, All2 (fun K a => InS I K a) Ks xs →
    xs.length = Ks.length ∧ ∀ (i : Nat) x s, xs[i]? = some x → Ks[i]? = some s → InS I s x
  | _, _, .nil => ⟨rfl, fun i x s hx _ => by simp at hx⟩
  | _, _, .cons h hs => ⟨by simp [(all2_get hs).1], fun i x s hx hs' => by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hs'
        subst hx hs'; exact h
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx hs'
        exact (all2_get hs).2 n x s hx hs'⟩

private theorem all2_of_get : ∀ {Ks : List String} {xs : List M}, xs.length = Ks.length →
    (∀ (i : Nat) x s, xs[i]? = some x → Ks[i]? = some s → InS I s x) → All2 (fun K a => InS I K a) Ks xs
  | [], [], _, _ => .nil
  | K :: Ks, x :: xs, hl, h => .cons (h 0 x K rfl rfl)
      (all2_of_get (by simpa using hl) fun i y s hy hs => h (i + 1) y s (by simpa using hy) (by simpa using hs))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **`UnionLaws.elemOne`**, from the element symbol's one-value sentence (`ConsEntail.funPrem`). -/
theorem elemOne_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {Ks : List String} {e : String}
    (elemS : ∀ {xs x}, All2 (fun K a => InS I K a) Ks xs → SymE I e xs x → InS I S x)
    (h : I ⊧ᴵ funPrem S (.ctor ⟨e, Ks, S⟩)) {xs : List M} {i j : M}
    (hxs : All2 (fun K a => InS I K a) Ks xs) (hi : SymE I e xs i) (hj : SymE I e xs j) : i = j := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  obtain ⟨z, -, hz⟩ := ConsEntail.fun_of_prem hD hc (g := .ctor ⟨e, Ks, S⟩) hS
    (fun xs hl hxs m hm => elemS (all2_of_get hl hxs) hm) h (all2_get hxs).1 (all2_get hxs).2 hs
    ((ConsEntail.inS_iff_inh hσ _).mp (elemS hxs hi))
  rw [(hz i).mp hi, (hz j).mp hj]

/-- **`UnionLaws.disjOne` at a set**, from kk:t405-hook-attribute `[ruling.kore]` (4)'s sentence at
no common element: where `A` is no concatenation of the item with an element of the sort, the
item in front of `A` has at most one value. -/
theorem setDisjoint_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K e : String}
    (elemS : ∀ {xs x}, All2 (fun K a => InS I K a) [K] xs → SymE I e xs x → InS I S x)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ setDisjointPrem S K e cc) {k i A x x' : M} (hk : InS I K k) (hi : SymE I e [k] i)
    (hA : InS I S A) (hno : ¬ ∃ j B, SymE I e [k] j ∧ InS I S B ∧ SymE I cc [j, B] A)
    (hx : SymE I cc [i, A] x) (hx' : SymE I cc [i, A] x') : x = x' := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  have hiS := elemS (.cons hk .nil) hi
  have hxS := catS hiS hA hx
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, A, k] := ⟨_, rfl⟩
  have e1 : ev.evalEvar ⟨1⟩ = σ := by simp [hev, listVal]
  have e2 : ev.evalEvar ⟨2⟩ = A := by simp [hev, listVal]
  have e3 : ev.evalEvar ⟨3⟩ = k := by simp [hev, listVal]
  have h1 : ∀ v : Valuation M, v.evalEvar ⟨1⟩ = σ → ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I v a ↔ a = σ :=
    fun v hv a => by rw [KoreAML.interp_evar, hv]
  have el : ∀ (v : Valuation M), v.evalEvar ⟨3⟩ = k → ∀ w : M,
      (KoreAML.appList (symC e) [.evar ⟨3⟩]).interpret I v w ↔ SymE I e [k] w := fun v hv w => by
    have := interp_symList (I := I) (e := v) e _ [v.evalEvar ⟨3⟩] (.cons (fun _ => KoreAML.interp_evar) .nil) w
    rw [hv] at this; exact this
  have hm := h ev x
  unfold setDisjointPrem atR at hm
  rw [interpret_impl] at hm
  have hm2 := hm (KoreAML.interp_conjList fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, e1]; exact hs
    · exact memI hD (by rw [e2]; exact hA)
    · exact memI hD (by rw [e3]; exact hk))
  rw [KoreAML.interp_equal hD] at hm2
  have hr : (KoreAML.inhOf (.evar ⟨1⟩)).interpret I ev x := by
    rw [KoreAML.interp_inhOf_of (h1 ev e1)]; exact inh hxS
  have hm3 := (KoreAML.interp_sImp.mp ((hm2 x).mpr hr)).2 (KoreAML.interp_sNot.mpr ⟨fun hex => by
    obtain ⟨b, hb, hq⟩ := KoreAML.interp_sExists.mp hex
    rw [KoreAML.interp_member hD] at hb
    have hbS : InS I S b := by simpa using (inS_iff _).mp hb
    rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) (h1 _ (by simpa [Function.update] using e1)) hs hs] at hq
    have h5 := (hq.2 A (inh hA)).mp (KoreAML.interp_evar.mpr (by simpa [Function.update] using e2.symm))
    obtain ⟨j, b', hj, hb', hjb⟩ := interp_cc.mp h5
    rw [KoreAML.interp_evar] at hb'
    have hb'' : b' = b := by simpa using hb'
    rw [hb''] at hjb
    exact hno ⟨j, b, (el _ (by simpa [Function.update] using e3) j).mp hj, hbS, hjb⟩, hr⟩)
  obtain ⟨z, -, hq⟩ := KoreAML.interp_sExists.mp hm3
  rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) (h1 _ (by simpa [Function.update] using e1)) hs hs] at hq
  have key : ∀ {y : M}, SymE I cc [i, A] y → y = z := fun {y} hy => by
    have h6 := (hq.2 y (inh (catS hiS hA hy))).mpr (interp_cc.mpr ⟨i, A, (el _ (by simpa [Function.update] using e3) i).mpr hi,
      KoreAML.interp_evar.mpr (by simpa [Function.update] using e2.symm), hy⟩)
    rw [KoreAML.interp_evar] at h6
    simpa using h6
  rw [key hx, key hx']

/-- **`UnionLaws` at a set**, `clash` the same item, in a model of the premises: (b)'s
commutativity, right unit and associativity, the element's one-value sentence, and
kk:t405-hook-attribute `[ruling.kore]` (4)'s two sentences. -/
theorem unionLaws_set_of_bound (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K u e : String} (L : Laws I S [K] u e cc) (hcomm : I ⊧ᴵ commPrem S cc)
    (hur : I ⊧ᴵ atR [mem 2 S] (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (symC u)) (.evar ⟨2⟩)))
    (has : I ⊧ᴵ assocPrem S cc) (bound : ∀ {xs i j}, All2 (fun T a => InS I T a) [K] xs →
      SymE I e xs i → SymE I e xs j → i = j)
    (hn : I ⊧ᴵ nilpotentPrem S K e cc) (hd : I ⊧ᴵ setDisjointPrem S K e cc) :
    UnionLaws I S [K] u e cc (fun zi zj => zi = zj) where
  clashRefl := fun _ => rfl
  comm := comm_of hD hc hS L.catS hcomm
  unitR := unitR_of hD hc hS hur
  assocR := assocR_of hD hc hS L.catS has
  elemOne := bound
  noValue := by
    intro zi zj i j A B p q x hzi _ hcl hi hj hA hB hp hq hx
    subst hcl
    cases hzi with
    | cons hk ht =>
      cases ht
      exact nilpotent_of hD hc hS L.elemS L.catS hn hk hi hj hA hB hp hq hx
  disjOne := by
    intro zi i A x x' hzi hi hA hno hx hx'
    cases hzi with
    | cons hk ht =>
      cases ht
      exact setDisjoint_of hD hc hS L.elemS L.catS hd hk hi hA
        (fun ⟨j, B, hj, hB, hjB⟩ => hno ⟨_, j, B, .cons hk .nil, rfl, hj, hB, hjB⟩) hx hx'


theorem unionLaws_set_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K u e : String} (L : Laws I S [K] u e cc) (hcomm : I ⊧ᴵ commPrem S cc)
    (hur : I ⊧ᴵ atR [mem 2 S] (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (symC u)) (.evar ⟨2⟩)))
    (has : I ⊧ᴵ assocPrem S cc) (hf : I ⊧ᴵ funPrem S (.ctor ⟨e, [K], S⟩))
    (hn : I ⊧ᴵ nilpotentPrem S K e cc) (hd : I ⊧ᴵ setDisjointPrem S K e cc) :
    UnionLaws I S [K] u e cc (fun zi zj => zi = zj) :=
  unionLaws_set_of_bound hD hc hS L hcomm hur has (elemOne_of hD hc hS L.elemS hf) hn hd
/-- **`UnionLaws.disjOne` at a map**, from kk:t36-map-concat `[ruling.kore]` (3): where `A` is no
concatenation of an entry at the key with an element of the sort, the entry in front of `A` has
at most one value. -/
theorem mapDisjoint_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K V e : String}
    (elemS : ∀ {xs x}, All2 (fun K a => InS I K a) [K, V] xs → SymE I e xs x → InS I S x)
    (catS : ∀ {a b x}, InS I S a → InS I S b → SymE I cc [a, b] x → InS I S x)
    (h : I ⊧ᴵ mapDisjointPrem S K V e cc) {k v i A x x' : M} (hk : InS I K k) (hv : InS I V v)
    (hi : SymE I e [k, v] i) (hA : InS I S A)
    (hno : ¬ ∃ w j B, InS I V w ∧ SymE I e [k, w] j ∧ InS I S B ∧ SymE I cc [j, B] A)
    (hx : SymE I cc [i, A] x) (hx' : SymE I cc [i, A] x') : x = x' := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh : ∀ {a}, InS I S a → Inh I σ a := fun h => (ConsEntail.inS_iff_inh hσ _).mp h
  have hiS := elemS (.cons hk (.cons hv .nil)) hi
  have hxS := catS hiS hA hx
  obtain ⟨ev, hev⟩ : ∃ ev : Valuation M, ev = listVal [σ, A, k, v] := ⟨_, rfl⟩
  have e1 : ev.evalEvar ⟨1⟩ = σ := by simp [hev, listVal]
  have e2 : ev.evalEvar ⟨2⟩ = A := by simp [hev, listVal]
  have e3 : ev.evalEvar ⟨3⟩ = k := by simp [hev, listVal]
  have e4 : ev.evalEvar ⟨4⟩ = v := by simp [hev, listVal]
  have h1 : ∀ v : Valuation M, v.evalEvar ⟨1⟩ = σ → ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I v a ↔ a = σ :=
    fun v hv a => by rw [KoreAML.interp_evar, hv]
  have el : ∀ (v' : Valuation M) (n : Nat) (t : M), v'.evalEvar ⟨3⟩ = k → v'.evalEvar ⟨n⟩ = t → ∀ w : M,
      (KoreAML.appList (symC e) [.evar ⟨3⟩, .evar ⟨n⟩]).interpret I v' w ↔ SymE I e [k, t] w :=
    fun v' n t h3 hn w => by
      have := interp_symList (I := I) (e := v') e _ [v'.evalEvar ⟨3⟩, v'.evalEvar ⟨n⟩]
        (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) w
      rw [h3, hn] at this; exact this
  have hm := h ev x
  unfold mapDisjointPrem atR at hm
  rw [interpret_impl] at hm
  have hm2 := hm (KoreAML.interp_conjList fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, e1]; exact hs
    · exact memI hD (by rw [e2]; exact hA)
    · exact memI hD (by rw [e3]; exact hk)
    · exact memI hD (by rw [e4]; exact hv))
  rw [KoreAML.interp_equal hD] at hm2
  have hr : (KoreAML.inhOf (.evar ⟨1⟩)).interpret I ev x := by
    rw [KoreAML.interp_inhOf_of (h1 ev e1)]; exact inh hxS
  have hm3 := (KoreAML.interp_sImp.mp ((hm2 x).mpr hr)).2 (KoreAML.interp_sNot.mpr ⟨fun hex => by
    obtain ⟨w, hw, hex2⟩ := KoreAML.interp_sExists.mp hex
    obtain ⟨b, hb, hq⟩ := KoreAML.interp_sExists.mp hex2
    rw [KoreAML.interp_member hD] at hw hb
    have hwV : InS I V w := by simpa using (inS_iff _).mp hw
    have hbS : InS I S b := by simpa using (inS_iff _).mp hb
    rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) (h1 _ (by simpa [Function.update] using e1)) hs hs] at hq
    have h5 := (hq.2 A (inh hA)).mp (KoreAML.interp_evar.mpr (by simpa [Function.update] using e2.symm))
    obtain ⟨j, b', hj, hb', hjb⟩ := interp_cc.mp h5
    rw [KoreAML.interp_evar] at hb'
    have hb'' : b' = b := by simpa using hb'
    rw [hb''] at hjb
    exact hno ⟨w, j, b, hwV, (el _ 5 w (by simpa [Function.update] using e3) (by simp [Function.update]) j).mp hj,
      hbS, hjb⟩, hr⟩)
  obtain ⟨z, -, hq⟩ := KoreAML.interp_sExists.mp hm3
  rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) (h1 _ (by simpa [Function.update] using e1)) hs hs] at hq
  have key : ∀ {y : M}, SymE I cc [i, A] y → y = z := fun {y} hy => by
    have h6 := (hq.2 y (inh (catS hiS hA hy))).mpr (interp_cc.mpr ⟨i, A,
      (el _ 4 v (by simpa [Function.update] using e3) (by simpa [Function.update] using e4) i).mpr hi,
      KoreAML.interp_evar.mpr (by simpa [Function.update] using e2.symm), hy⟩)
    rw [KoreAML.interp_evar] at h6
    simpa using h6
  rw [key hx, key hx']

/-- **`UnionLaws` at a map**, `clash` the same key, in a model of the premises: (b)'s
commutativity, right unit and associativity, the element's one-value sentence, and
kk:t36-map-concat `[ruling.kore]` (2) and (3). -/
theorem unionLaws_map_of_bound (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K V u e : String} (L : Laws I S [K, V] u e cc) (hcomm : I ⊧ᴵ commPrem S cc)
    (hur : I ⊧ᴵ atR [mem 2 S] (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (symC u)) (.evar ⟨2⟩)))
    (has : I ⊧ᴵ assocPrem S cc) (bound : ∀ {xs i j}, All2 (fun T a => InS I T a) [K,V] xs →
      SymE I e xs i → SymE I e xs j → i = j)
    (hsk : I ⊧ᴵ mapSharedKeyPrem S K V e cc) (hd : I ⊧ᴵ mapDisjointPrem S K V e cc) :
    UnionLaws I S [K, V] u e cc (fun zi zj => zi.head? = zj.head?) where
  clashRefl := fun _ => rfl
  comm := comm_of hD hc hS L.catS hcomm
  unitR := unitR_of hD hc hS hur
  assocR := assocR_of hD hc hS L.catS has
  elemOne := bound
  noValue := by
    intro zi zj i j A B p q x hzi hzj hcl hi hj hA hB hp hq hx
    cases hzi with
    | cons hk ht =>
      cases ht with
      | cons hv ht =>
        cases ht
        cases hzj with
        | cons hk' ht' =>
          cases ht' with
          | cons hv' ht' =>
            cases ht'
            simp only [List.head?_cons, Option.some.injEq] at hcl
            subst hcl
            exact mapSharedKey_of hD hc hS L.elemS L.catS hsk hk hv hv' hi hj hA hB hp hq hx
  disjOne := by
    intro zi i A x x' hzi hi hA hno hx hx'
    cases hzi with
    | cons hk ht =>
      cases ht with
      | cons hv ht =>
        cases ht
        exact mapDisjoint_of hD hc hS L.elemS L.catS hd hk hv hi hA
          (fun ⟨w, j, B, hw, hj, hB, hjB⟩ => hno ⟨[_, w], j, B, .cons hk (.cons hw .nil), rfl, hj, hB, hjB⟩)
          hx hx'

theorem unionLaws_map_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hS : I ⊧ᴵ sortConstPat S)
    {K V u e : String} (L : Laws I S [K, V] u e cc) (hcomm : I ⊧ᴵ commPrem S cc)
    (hur : I ⊧ᴵ atR [mem 2 S] (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (cat cc (.evar ⟨2⟩) (symC u)) (.evar ⟨2⟩)))
    (has : I ⊧ᴵ assocPrem S cc) (hf : I ⊧ᴵ funPrem S (.ctor ⟨e, [K, V], S⟩))
    (hsk : I ⊧ᴵ mapSharedKeyPrem S K V e cc) (hd : I ⊧ᴵ mapDisjointPrem S K V e cc) :
    UnionLaws I S [K, V] u e cc (fun zi zj => zi.head? = zj.head?) :=
  unionLaws_map_of_bound hD hc hS L hcomm hur has (elemOne_of hD hc hS L.elemS hf) hsk hd

end Read

/-! ## A set's items entailed

Γ's atom item of a set is the pattern of a list's (`CollAxList.elemAtomPat`), read here from the
set's facts: (c) as "the same items", and `UnionLaws` for a list's order. -/

/-- Γ's item "a member of a union is a member of one part" of a set sort `S` of items of `K`, with
element `e` and concatenation `cc`: `∀ a : K, r s₁ s₂ : S. ⌈cc(e(a), r) ∧ cc(s₁, s₂)⌉ →
(∃y:S. s₁ = cc(e(a), y) ∧ r = cc(y, s₂)) ∨ (∃y:S. s₂ = cc(e(a), y) ∧ r = cc(s₁, y))`, `a`, `r`, `s₁`,
`s₂` and `y` at 1 to 5. -/
def setDecompPat (K S e cc : String) : KoreAML.P :=
  let ia : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨1⟩]
  KoreAML.guarded [mem 1 K, mem 2 S, mem 3 S, mem 4 S]
    (⌈cat cc ia (.evar ⟨2⟩) ⋀ cat cc (.evar ⟨3⟩) (.evar ⟨4⟩)⌉ ⇒
      (KoreAML.sExists ⟨5⟩ (sortP S)
          ((.evar ⟨3⟩ ≡ cat cc ia (.evar ⟨5⟩)) ⋀ (.evar ⟨2⟩ ≡ cat cc (.evar ⟨5⟩) (.evar ⟨4⟩))) ⋁
        KoreAML.sExists ⟨5⟩ (sortP S)
          ((.evar ⟨4⟩ ≡ cat cc ia (.evar ⟨5⟩)) ⋀ (.evar ⟨2⟩ ≡ cat cc (.evar ⟨3⟩) (.evar ⟨5⟩)))))

/-- Γ's items of a set are these patterns at the semantics' names. -/
theorem setElemAtomAx_eq (c : Semantics) (k : CollSig) :
    setElemAtomAx c k = CollAxList.elemAtomPat (c.sortName k.key) (c.sortName k.sort) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := rfl

theorem setDecompAx_eq (c : Semantics) (k : CollSig) :
    setDecompAx c k = setDecompPat (c.sortName k.key) (c.sortName k.sort) (c.symName k.elem)
      (c.symName k.concat) := rfl

section Items
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {S K u e cc : String}
  {clash : List M → List M → Prop}

omit [Inhabited M] in
/-- A variable is a concatenation, as patterns: where its element is the concatenation's at the
one elements `a` and `b` of the two parts, and the concatenation has at most one value there. -/
theorem equal_cat (hD : DefOK I) {ev : Valuation M} {v : EVar} {φ ψ : KoreAML.P} {a b : M}
    (one : ∀ {x x'}, SymE I cc [a, b] x → SymE I cc [a, b] x' → x = x')
    (hφ : ∀ m, φ.interpret I ev m ↔ m = a) (hψ : ∀ m, ψ.interpret I ev m ↔ m = b)
    (h : SymE I cc [a, b] (ev.evalEvar v)) (m : M) :
    ((.evar v : KoreAML.P) ≡ cat cc φ ψ).interpret I ev m := by
  rw [KoreAML.interp_equal hD]
  intro z
  rw [KoreAML.interp_evar]
  constructor
  · intro hz
    rw [hz]
    exact interp_cc.mpr ⟨a, b, (hφ a).mpr rfl, (hψ b).mpr rfl, h⟩
  · intro hz
    obtain ⟨p, q, hp, hq, hc⟩ := interp_cc.mp hz
    rw [(hφ p).mp hp, (hψ q).mp hq] at hc
    exact one hc h

/-- **Γ's item "a set's element is atomic"**, from the laws, the union's laws at whatever clash,
and (c). -/
theorem setElemAtom_of (hD : DefOK I) (L : Laws I S [K] u e cc) (U : UnionLaws I S [K] u e cc clash)
    (hcd : CollDistinct I false S [K] u e cc) : I ⊧ᴵ CollAxList.elemAtomPat K S u e cc := by
  intro ev m
  unfold CollAxList.elemAtomPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := CollAxList.guard_inS hD (hg _ (.head _))
  have ha' : InS I K (ev.evalEvar ⟨2⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.head _)))
  have hr : InS I S (ev.evalEvar ⟨3⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr'
  subst hr'
  obtain ⟨hk, hu⟩ := atom L U hcd (.cons ha .nil) (.cons ha' .nil) (CollAxList.interp_elem1.mp hx.1)
    (CollAxList.interp_elem1.mp hel) hr hcat
  have hkk : ev.evalEvar ⟨1⟩ = ev.evalEvar ⟨2⟩ := (List.cons.inj hk).1
  rw [interpret_conj]
  refine ⟨?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro y <;> rw [KoreAML.interp_evar]
  · rw [KoreAML.interp_evar, hkk]
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp hu, fun h => L.unitOne (symE_nil.mpr h) hu⟩

/-- **Γ's item "a member of a union is a member of one part"**, from the laws, the union's laws
at whatever clash, and (c). The item's equations are between patterns: the element has one value
at its argument (`UnionLaws.elemOne`) and the concatenation at most one (`concat_one`). -/
theorem setDecomp_of (hD : DefOK I) (L : Laws I S [K] u e cc) (U : UnionLaws I S [K] u e cc clash)
    (hcd : CollDistinct I false S [K] u e cc) : I ⊧ᴵ setDecompPat K S e cc := by
  intro ev m
  unfold setDecompPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := CollAxList.guard_inS hD (hg _ (.head _))
  have hr : InS I S (ev.evalEvar ⟨2⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.head _)))
  have h1 : InS I S (ev.evalEvar ⟨3⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  have h2 : InS I S (ev.evalEvar ⟨4⟩) :=
    CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hk : All2 (fun K a => InS I K a) [K] [ev.evalEvar ⟨1⟩] := .cons ha .nil
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.1
  obtain ⟨s₁, s₂, hs₁, hs₂, hcat'⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr' hs₁ hs₂
  subst hr' hs₁ hs₂
  have hel' : SymE I e [ev.evalEvar ⟨1⟩] el := CollAxList.interp_elem1.mp hel
  have helS : InS I S el := L.elemS hk hel'
  -- under the valuation with `y` at 5: the variables, and the element's one value
  have at5 : ∀ y : M, ∃ ev' : Valuation M, ev' = ⟨Function.update ev.evalEvar ⟨5⟩ y, ev.evalSvar⟩ ∧
      (∀ n : Nat, n ≠ 5 → ∀ m, (Pattern.evar ⟨n⟩ : KoreAML.P).interpret I ev' m ↔ m = ev.evalEvar ⟨n⟩) ∧
      (∀ m, (Pattern.evar ⟨5⟩ : KoreAML.P).interpret I ev' m ↔ m = y) ∧
      (∀ n : Nat, n ≠ 5 → ev'.evalEvar ⟨n⟩ = ev.evalEvar ⟨n⟩) ∧ ev'.evalEvar ⟨5⟩ = y ∧
      (∀ m, (KoreAML.appList (symC e) [.evar ⟨1⟩]).interpret I ev' m ↔ m = el) := by
    intro y
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn m
      rw [KoreAML.interp_evar]
      simp [Function.update, hn]
    · intro m
      rw [KoreAML.interp_evar]
      simp [Function.update]
    · intro n hn
      simp [Function.update, hn]
    · simp [Function.update]
    · intro m
      rw [CollAxList.interp_elem1]
      have e1 : Function.update ev.evalEvar ⟨5⟩ y ⟨1⟩ = ev.evalEvar ⟨1⟩ := by simp [Function.update]
      change SymE I e [Function.update ev.evalEvar ⟨5⟩ y ⟨1⟩] m ↔ m = el
      rw [e1]
      exact ⟨fun h => U.elemOne hk h hel', fun h => by rw [h]; exact hel'⟩
  rw [interpret_disj]
  rcases decomp L U hcd hk hel' hr h1 h2 hcat hcat' with ⟨y, hyS, hy1, hy2⟩ | ⟨y, hyS, hy1, hy2⟩
  · left
    rw [KoreAML.interp_sExists]
    obtain ⟨ev', hev', hv, h5, he, he5, hia⟩ := at5 y
    refine ⟨y, ?_⟩
    rw [← hev']
    refine ⟨?_, ?_⟩
    · rw [KoreAML.interp_member hD, he5]
      exact (inS_iff _).mpr hyS
    · rw [interpret_conj]
      exact ⟨equal_cat hD (concat_one L U helS hyS) hia h5 (by rw [he 3 (by decide)]; exact hy1) _,
        equal_cat hD (concat_one L U hyS h2) h5 (hv 4 (by decide)) (by rw [he 2 (by decide)]; exact hy2) _⟩
  · right
    rw [KoreAML.interp_sExists]
    obtain ⟨ev', hev', hv, h5, he, he5, hia⟩ := at5 y
    refine ⟨y, ?_⟩
    rw [← hev']
    refine ⟨?_, ?_⟩
    · rw [KoreAML.interp_member hD, he5]
      exact (inS_iff _).mpr hyS
    · rw [interpret_conj]
      exact ⟨equal_cat hD (concat_one L U helS hyS) hia h5 (by rw [he 4 (by decide)]; exact hy1) _,
        equal_cat hD (concat_one L U h1 hyS) (hv 3 (by decide)) h5 (by rw [he 2 (by decide)]; exact hy2) _⟩

end Items

/-! ## A map's items entailed

Γ's two items of a map are a set's with an entry `e(a, b)` for the element `e(a)`: read from the
same facts (`atom`, `decomp`, `concat_one`, at whatever clash), the entry's value besides its key
from "the same items" (`atom`'s `za = za'` is `[a, b] = [a', b']`). -/

/-- Γ's item "an entry is atomic" of a map sort `S` of keys of `K` and values of `V`, with unit
`u`, element `e` and concatenation `cc`: `∀ a a' : K, b b' : V, r : S.
⌈e(a', b') ∧ cc(e(a, b), r)⌉ → a = a' ∧ b = b' ∧ r = u`, `a`, `b`, `a'`, `b'` and `r` at 1 to 5. -/
def mapElemAtomPat (K V S u e cc : String) : KoreAML.P :=
  KoreAML.guarded [mem 1 K, mem 2 V, mem 3 K, mem 4 V, mem 5 S]
    (⌈KoreAML.appList (symC e) [.evar ⟨3⟩, .evar ⟨4⟩] ⋀
        cat cc (KoreAML.appList (symC e) [.evar ⟨1⟩, .evar ⟨2⟩]) (.evar ⟨5⟩)⌉ ⇒
      ((.evar ⟨1⟩ ≡ .evar ⟨3⟩) ⋀ (.evar ⟨2⟩ ≡ .evar ⟨4⟩) ⋀ (.evar ⟨5⟩ ≡ symC u)))

/-- Γ's item "an entry of a union is an entry of one part" of a map sort `S` of keys of `K` and
values of `V`, with element `e` and concatenation `cc`: `∀ a : K, b : V, r m₁ m₂ : S.
⌈cc(e(a, b), r) ∧ cc(m₁, m₂)⌉ → (∃y:S. m₁ = cc(e(a, b), y) ∧ r = cc(y, m₂)) ∨
(∃y:S. m₂ = cc(e(a, b), y) ∧ r = cc(m₁, y))`, `a`, `b`, `r`, `m₁`, `m₂` and `y` at 1 to 6. -/
def mapDecompPat (K V S e cc : String) : KoreAML.P :=
  let ab : KoreAML.P := KoreAML.appList (symC e) [.evar ⟨1⟩, .evar ⟨2⟩]
  KoreAML.guarded [mem 1 K, mem 2 V, mem 3 S, mem 4 S, mem 5 S]
    (⌈cat cc ab (.evar ⟨3⟩) ⋀ cat cc (.evar ⟨4⟩) (.evar ⟨5⟩)⌉ ⇒
      (KoreAML.sExists ⟨6⟩ (sortP S)
          ((.evar ⟨4⟩ ≡ cat cc ab (.evar ⟨6⟩)) ⋀ (.evar ⟨3⟩ ≡ cat cc (.evar ⟨6⟩) (.evar ⟨5⟩))) ⋁
        KoreAML.sExists ⟨6⟩ (sortP S)
          ((.evar ⟨5⟩ ≡ cat cc ab (.evar ⟨6⟩)) ⋀ (.evar ⟨3⟩ ≡ cat cc (.evar ⟨4⟩) (.evar ⟨6⟩)))))

/-- Γ's items of a map are these patterns at the semantics' names. -/
theorem mapElemAtomAx_eq (c : Semantics) (k : CollSig) :
    mapElemAtomAx c k = mapElemAtomPat (c.sortName k.key) (c.sortName (valSort k)) (c.sortName k.sort)
      (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) := rfl

theorem mapDecompAx_eq (c : Semantics) (k : CollSig) :
    mapDecompAx c k = mapDecompPat (c.sortName k.key) (c.sortName (valSort k)) (c.sortName k.sort)
      (c.symName k.elem) (c.symName k.concat) := rfl

section MapItems
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {S K V u e cc : String}
  {clash : List M → List M → Prop}

omit [Inhabited M] in
/-- The element symbol at two variables. -/
theorem interp_elem2 {ev : Valuation M} {e : String} {v w : EVar} {x : M} :
    (KoreAML.appList (symC e) [.evar v, .evar w]).interpret I ev x ↔
      SymE I e [ev.evalEvar v, ev.evalEvar w] x :=
  interp_symList _ _ [ev.evalEvar v, ev.evalEvar w]
    (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) x

/-- **Γ's item "a map's entry is atomic"**, from the laws, the union's laws at whatever clash, and
(c): the entries are one item, so one key and one value. -/
theorem mapElemAtom_of (hD : DefOK I) (L : Laws I S [K, V] u e cc) (U : UnionLaws I S [K, V] u e cc clash)
    (hcd : CollDistinct I false S [K, V] u e cc) : I ⊧ᴵ mapElemAtomPat K V S u e cc := by
  intro ev m
  unfold mapElemAtomPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := CollAxList.guard_inS hD (hg _ (.head _))
  have hb : InS I V (ev.evalEvar ⟨2⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.head _)))
  have ha' : InS I K (ev.evalEvar ⟨3⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  have hb' : InS I V (ev.evalEvar ⟨4⟩) :=
    CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hr : InS I S (ev.evalEvar ⟨5⟩) :=
    CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr'
  subst hr'
  obtain ⟨hk, hu⟩ := atom L U hcd (.cons ha (.cons hb .nil)) (.cons ha' (.cons hb' .nil))
    (interp_elem2.mp hx.1) (interp_elem2.mp hel) hr hcat
  have hkk : ev.evalEvar ⟨1⟩ = ev.evalEvar ⟨3⟩ := (List.cons.inj hk).1
  have hvv : ev.evalEvar ⟨2⟩ = ev.evalEvar ⟨4⟩ := (List.cons.inj (List.cons.inj hk).2).1
  simp only [interpret_conj, and_assoc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [KoreAML.interp_equal hD] <;> intro y <;> rw [KoreAML.interp_evar]
  · rw [KoreAML.interp_evar, hkk]
  · rw [KoreAML.interp_evar, hvv]
  · exact ⟨fun h => by rw [h]; exact symE_nil.mp hu, fun h => L.unitOne (symE_nil.mpr h) hu⟩

/-- **Γ's item "an entry of a union is an entry of one part"**, from the laws, the union's laws
at whatever clash, and (c). The item's equations are between patterns: the element has one value
at its arguments (`UnionLaws.elemOne`) and the concatenation at most one (`concat_one`). -/
theorem mapDecomp_of (hD : DefOK I) (L : Laws I S [K, V] u e cc) (U : UnionLaws I S [K, V] u e cc clash)
    (hcd : CollDistinct I false S [K, V] u e cc) : I ⊧ᴵ mapDecompPat K V S e cc := by
  intro ev m
  unfold mapDecompPat
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := CollAxList.guard_inS hD (hg _ (.head _))
  have hb : InS I V (ev.evalEvar ⟨2⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.head _)))
  have hr : InS I S (ev.evalEvar ⟨3⟩) := CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.head _))))
  have h1 : InS I S (ev.evalEvar ⟨4⟩) :=
    CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h2 : InS I S (ev.evalEvar ⟨5⟩) :=
    CollAxList.guard_inS hD (hg _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hk : All2 (fun K a => InS I K a) [K, V] [ev.evalEvar ⟨1⟩, ev.evalEvar ⟨2⟩] :=
    .cons ha (.cons hb .nil)
  rw [interpret_impl]
  intro hdef
  rw [KoreAML.interp_defined hD] at hdef
  obtain ⟨x, hx⟩ := hdef
  rw [interpret_conj] at hx
  obtain ⟨el, r, hel, hr', hcat⟩ := interp_cc.mp hx.1
  obtain ⟨s₁, s₂, hs₁, hs₂, hcat'⟩ := interp_cc.mp hx.2
  rw [KoreAML.interp_evar] at hr' hs₁ hs₂
  subst hr' hs₁ hs₂
  have hel' : SymE I e [ev.evalEvar ⟨1⟩, ev.evalEvar ⟨2⟩] el := interp_elem2.mp hel
  have helS : InS I S el := L.elemS hk hel'
  -- under the valuation with `y` at 6: the variables, and the entry's one value
  have at6 : ∀ y : M, ∃ ev' : Valuation M, ev' = ⟨Function.update ev.evalEvar ⟨6⟩ y, ev.evalSvar⟩ ∧
      (∀ n : Nat, n ≠ 6 → ∀ m, (Pattern.evar ⟨n⟩ : KoreAML.P).interpret I ev' m ↔ m = ev.evalEvar ⟨n⟩) ∧
      (∀ m, (Pattern.evar ⟨6⟩ : KoreAML.P).interpret I ev' m ↔ m = y) ∧
      (∀ n : Nat, n ≠ 6 → ev'.evalEvar ⟨n⟩ = ev.evalEvar ⟨n⟩) ∧ ev'.evalEvar ⟨6⟩ = y ∧
      (∀ m, (KoreAML.appList (symC e) [.evar ⟨1⟩, .evar ⟨2⟩]).interpret I ev' m ↔ m = el) := by
    intro y
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn m
      rw [KoreAML.interp_evar]
      simp [Function.update, hn]
    · intro m
      rw [KoreAML.interp_evar]
      simp [Function.update]
    · intro n hn
      simp [Function.update, hn]
    · simp [Function.update]
    · intro m
      rw [interp_elem2]
      have e1 : Function.update ev.evalEvar ⟨6⟩ y ⟨1⟩ = ev.evalEvar ⟨1⟩ := by simp [Function.update]
      have e2 : Function.update ev.evalEvar ⟨6⟩ y ⟨2⟩ = ev.evalEvar ⟨2⟩ := by simp [Function.update]
      change SymE I e [Function.update ev.evalEvar ⟨6⟩ y ⟨1⟩, Function.update ev.evalEvar ⟨6⟩ y ⟨2⟩] m ↔
        m = el
      rw [e1, e2]
      exact ⟨fun h => U.elemOne hk h hel', fun h => by rw [h]; exact hel'⟩
  rw [interpret_disj]
  rcases decomp L U hcd hk hel' hr h1 h2 hcat hcat' with ⟨y, hyS, hy1, hy2⟩ | ⟨y, hyS, hy1, hy2⟩
  · left
    rw [KoreAML.interp_sExists]
    obtain ⟨ev', hev', hv, h6, he, he6, hia⟩ := at6 y
    refine ⟨y, ?_⟩
    rw [← hev']
    refine ⟨?_, ?_⟩
    · rw [KoreAML.interp_member hD, he6]
      exact (inS_iff _).mpr hyS
    · rw [interpret_conj]
      exact ⟨equal_cat hD (concat_one L U helS hyS) hia h6 (by rw [he 4 (by decide)]; exact hy1) _,
        equal_cat hD (concat_one L U hyS h2) h6 (hv 5 (by decide)) (by rw [he 3 (by decide)]; exact hy2) _⟩
  · right
    rw [KoreAML.interp_sExists]
    obtain ⟨ev', hev', hv, h6, he, he6, hia⟩ := at6 y
    refine ⟨y, ?_⟩
    rw [← hev']
    refine ⟨?_, ?_⟩
    · rw [KoreAML.interp_member hD, he6]
      exact (inS_iff _).mpr hyS
    · rw [interpret_conj]
      exact ⟨equal_cat hD (concat_one L U helS hyS) hia h6 (by rw [he 5 (by decide)]; exact hy1) _,
        equal_cat hD (concat_one L U h1 hyS) (hv 4 (by decide)) h6 (by rw [he 3 (by decide)]; exact hy2) _⟩

end MapItems

end CollAxSetMap
end KCore
