/-
  The collections' axiom items of Γ, entailed by the text's sentences (lane L23h).

  Γ states of each collection sort the facts about finite sequences, sets and maps that matching
  reads (`Faithful.collAxioms`). The text's theory states kk:t34-collection-values `[ruling.kore]`
  (2)(a), (b) and (c) at every collection of the text (`Spec.collAts`): (a) and (b) are finite
  sentences, (c) a schema over `n` and `m` (`Spec.collDistinctSentences`, in `Spec.hookSpec`), whose
  image in an interpretation is `CollDistinctSem.CollDistinct` (`CollDistinctImage.collDistinctImage`).

  **An element is not the unit** (`elemNotUnitPat`; Γ's `listElemNotUnitAx`, `setElemNotUnitAx` and
  `mapElemNotUnitAx`): `∀ a : K. ¬⌈unit ∧ elem(a)⌉`. From (c) at `n = 0`, `m = 1`, whose `P` is
  `\bottom`: no element is both `T0 = UNIT()` and `T1(F) = CONCAT(ELEM(F), UNIT())`. An element `x`
  of `elem(a)` lies in the sort (the element symbol's declared arity), so (b)'s right unit,
  `CONCAT(A, UNIT()) = A` at every element `A` of the sort, makes `x` an element of
  `CONCAT(ELEM(a), UNIT())`. So `x` is not the unit's (`elemNotUnit_entailed`).

  **The unit is a concatenation of units only** (`CollTerms.unitSplitPat`; Γ's `listUnitSplitAx`,
  `setUnitSplitAx` and `mapUnitSplitAx`): from (a), (b)'s left unit and associativity, (c) at 0 and
  `n + m`, and the unit's one-value sentence (KcoreSpec/CollTerms.lean).

  **A list's atom and decomposition items** (`CollAxList.elemAtomPat`, `elemAtomBackPat` and
  `decompPat`; Γ's `listElemAtomAx`, `listElemAtomBackAx` and `listDecompAx`): the atom items from
  (a), (b)'s two units and associativity and (c); the decomposition item from (a), (b)'s left unit
  and associativity, (c), and the one-value sentences of the element and the concatenation
  (KcoreSpec/CollAxList.lean). Γ's atom item of a set is the same pattern as a list's, and is not
  entailed by a list's reading of (c): these kinds' data are of a LIST.List collection only
  (`CollAxKind.listOnly`, in the gate).

  **A set's atom and decomposition items** (`CollAxList.elemAtomPat` and `CollAxSetMap.setDecompPat`;
  Γ's `setElemAtomAx` and `setDecompAx`): (a)-(c) alone do not entail them (an idempotent union
  satisfies the three). They are read besides from (b)'s commutativity, the element's one-value
  sentence, and kk:t405-hook-attribute `[ruling.kore]` (4)'s two sentences (KcoreSpec/CollAxSetMap.lean).
  (4)'s sentence at no common element is a finite premise. Its nilpotence is a sentence of the
  text's theory that family 1 does not read (`Spec.hookSentences`, in `Spec.hookSpec`): the gate
  finds it there (`CollAxDatum.nilpotentStated`), at a SET.Set collection only (`CollAxKind.setOnly`).

  **A map's atom and decomposition items** (`CollAxSetMap.mapElemAtomPat` and `mapDecompPat`; Γ's
  `mapElemAtomAx` and `mapDecompAx`): as a set's, the concatenation's values ruled by
  kk:t36-map-concat `[ruling.kore]` (2) and (3), both finite premises (`mapUnionPremises`), at a
  MAP.Map collection only (`CollAxKind.mapOnly`).

  The datum (`CollAxDatum`) names the item, the finite premises family 1 must certify, and the
  collection of the text whose schema (c) is read (`CollAxDatum.at`, with the gate
  `CollAxDatum.gate`: it is one of `Spec.collAts k`, and no alias has one of its three names). This
  checker uses the library signature with `SortKItem{}` as its key (and value) sort:
  a collection of the semantics at another key sort gets no datum, and stays uncertified.
-/
import KcoreSpec.CollDistinctImage
import KcoreSpec.ConsEntail
import KcoreSpec.CollEntail
import KcoreSpec.CollTerms
import KcoreSpec.CollAxList
import KcoreSpec.CollAxSetMap

set_option autoImplicit false

namespace KCore
namespace CollAxEntail

open ML Faithful CollDistinctSem
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP)
open CollEntail (symC)
open ConsEntail (sortConstPat arityPat)

/-! ## The premises and the items -/

/-- The image of kk:t34-collection-values `[ruling.kore]` (2)(b)'s right unit,
`axiom{R} \equals{S, R}(CONCAT{}(A:S, UNIT{}()), A:S)`: `R` at 1, `A` at 2. -/
def unitRightPrem (S u cc : String) : KoreAML.P :=
  KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP S)] ⇒
    (KoreAML.sEquals (sortP S) (.evar ⟨1⟩) (KoreAML.appList (symC cc) [.evar ⟨2⟩, symC u]) (.evar ⟨2⟩) ≡
      KoreAML.inhOf (.evar ⟨1⟩))

/-- The declared arity of the element symbol: `elem(⟦K̄⟧) ⊆ ⟦S⟧`. -/
def elemArityPat (S : String) (Ks : List String) (e : String) : KoreAML.P :=
  arityPat S (.ctor ⟨e, Ks, S⟩)

/-- Γ's item "an element is not the unit" of a collection with unit `u` and element `e`, the
element's arguments at the variables from 1, of the sorts `Ks` (`[K]`, for a map `[K, V]`):
`∀ ā : K̄. ¬⌈u ∧ e(ā)⌉`. -/
def elemNotUnitPat (Ks : List String) (u e : String) : KoreAML.P :=
  let xs := (List.range Ks.length).map fun i => (⟨i + 1⟩ : EVar)
  KoreAML.guarded ((xs.zip Ks).map fun p => p.1 ∈∈ KoreAML.inhOf (sortP p.2))
    (∼⌈symC u ⋀ KoreAML.appList (symC e) (xs.map .evar)⌉)

/-- Γ's items are `elemNotUnitPat` at the semantics' names. -/
theorem listElemNotUnitAx_eq (c : Semantics) (k : CollSig) :
    listElemNotUnitAx c k = elemNotUnitPat [c.sortName k.key] (c.symName k.unit) (c.symName k.elem) := rfl

theorem setElemNotUnitAx_eq (c : Semantics) (k : CollSig) :
    setElemNotUnitAx c k = elemNotUnitPat [c.sortName k.key] (c.symName k.unit) (c.symName k.elem) := rfl

theorem mapElemNotUnitAx_eq (c : Semantics) (k : CollSig) :
    mapElemNotUnitAx c k =
      elemNotUnitPat [c.sortName k.key, c.sortName (valSort k)] (c.symName k.unit) (c.symName k.elem) := rfl

/-! ## Shape tests: the premise is the image of the ruled sentence, at each domain -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"LIST.List", ks "List", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "List" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"SET.Set", ks "Set", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "Set" "u" "c") = true := by decide
example : Rename.renEqB (img ((Spec.collOrderAxs ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩).getD 1 default))
    (unitRightPrem "Map" "u" "c") = true := by decide

end Tests

/-! ## The entailment -/

section Entail
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

theorem all2_inh : ∀ {Ks : List String} {xs : List M}, All2 (fun K a => InS I K a) Ks xs →
    All2 (fun (φ : KoreAML.P) b => φ.interpret I KoreAML.val0 b) (Ks.map fun s => KoreAML.inhOf (sortP s)) xs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (all2_inh hs)

omit [Inhabited M] in
/-- The unit's elements, as `SymE` reads an application to no argument. -/
theorem symE_nil {u : String} {x : M} : SymE I u [] x ↔ I.evalSymb (.symbol u) x :=
  ⟨fun ⟨_, ha, hx⟩ => by cases hx; exact ha, fun h => ⟨x, h, rfl⟩⟩

/-- **An element's element is not the unit's**, in a model of definedness where (c) holds
(`CollDistinct`), with (b)'s right unit and the element symbol's arity. -/
theorem elem_not_unit (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {list : Bool} {S u e cc : String}
    {Ks : List String} (hS : I ⊧ᴵ sortConstPat S) (har : I ⊧ᴵ elemArityPat S Ks e)
    (hur : I ⊧ᴵ unitRightPrem S u cc) (hcd : CollDistinct I list S Ks u e cc)
    {xs : List M} (hxs : All2 (fun K a => InS I K a) Ks xs) {x : M}
    (hu : I.evalSymb (.symbol u) x) (he : SymE I e xs x) : False := by
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  -- `x` lies in the sort: the element symbol's arity
  have hxS : InS I S x := by
    have h1 := har KoreAML.val0 x
    unfold elemArityPat arityPat at h1
    rw [KoreAML.interp_included hD] at h1
    refine h1 x ?_
    rw [interp_appList]
    obtain ⟨a, ha, hm⟩ := he
    exact ⟨a, ha, xs, all2_inh hxs, hm⟩
  -- `x` is an element of `cc(x, u)`: the right unit, read at the sort itself
  obtain ⟨e', he'⟩ : ∃ e' : Valuation M, e' = listVal [σ, x] := ⟨_, rfl⟩
  have h1e : ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I e' a ↔ a = σ := fun a => by
    rw [KoreAML.interp_evar, he']; simp [listVal]
  have h2e : ∀ a, (Pattern.evar ⟨2⟩ : KoreAML.P).interpret I e' a ↔ a = x := fun a => by
    rw [KoreAML.interp_evar, he']; simp [listVal]
  have h1 := hur e' x
  unfold unitRightPrem at h1
  rw [interpret_impl] at h1
  have h2 := h1 (KoreAML.interp_conjList fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, (h1e _).mp rfl]; exact hs
    · rw [KoreAML.interp_member hD, (h2e _).mp rfl]; exact (inS_iff _).mpr hxS)
  rw [KoreAML.interp_equal hD] at h2
  have hxσ : Inh I σ x := (ConsEntail.inS_iff_inh hσ x).mp hxS
  have h3 := (h2 x).mpr (by rw [KoreAML.interp_inhOf_of h1e]; exact hxσ)
  rw [KoreAML.interp_sEquals hD hc (σ := σ) (σ' := σ) (hσ _) h1e hs hs] at h3
  have h4 := (h3.2 x hxσ).mpr ((h2e x).mpr rfl)
  rw [interp_appList] at h4
  obtain ⟨f, hf, bs, hbs, happ⟩ := h4
  match bs, hbs with
  | [b0, b1], .cons k0 (.cons k1 .nil) =>
    have e0 : b0 = x := (h2e b0).mp k0
    rw [e0] at happ
    -- so `x` is an element of `T0` and of `T1(xs)`, which (c) forbids
    have hT1 : TermHolds I u e cc [xs] x := ⟨x, b1, he, symE_nil.mpr k1, f, hf, happ⟩
    have hT0 : TermHolds I u e cc [] x := symE_nil.mpr hu
    have hsame := hcd [] [xs] (fun _ h => absurd h List.not_mem_nil)
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact hxs) x hxS hT0 hT1
    unfold SameItems at hsame
    cases list with
    | true => simp at hsame
    | false => exact absurd (hsame.2 xs (List.mem_singleton_self _)) List.not_mem_nil

/-- **(b)'s right unit over elements** (`CollAxList.UnitRight`), from its image: an element of the
sort is an element of its concatenation with a unit's element. -/
theorem unitRight_of (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {S u cc : String}
    (hS : I ⊧ᴵ sortConstPat S) (hur : I ⊧ᴵ unitRightPrem S u cc) : CollAxList.UnitRight I S u cc := by
  intro a ha
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have hxσ : Inh I σ a := (ConsEntail.inS_iff_inh hσ a).mp ha
  have h2 : (listVal [σ, a]).evalEvar ⟨2⟩ = a := by simp [listVal]
  have h := CollTerms.eqPrem_at hD hc hσ hs hur (listVal [σ, a]) (by simp [listVal])
    (fun φ hφ m => by
      rw [List.mem_singleton.mp hφ, KoreAML.interp_member hD, h2]; exact (inS_iff _).mpr ha)
    hxσ a hxσ
  obtain ⟨a', w, ha', hw, hcat⟩ := CollTerms.interp_cc.mp (h.mpr (KoreAML.interp_evar.mpr h2.symm))
  rw [KoreAML.interp_evar, h2] at ha'
  subst ha'
  exact ⟨w, CollTerms.symE_nil.mpr hw, hcat⟩

/-- `elemNotUnitPat` at one argument, from the fact about elements. -/
theorem elemNotUnit_one (hD : DefOK I) {K u e : String}
    (hno : ∀ {xs : List M} {x : M}, All2 (fun K a => InS I K a) [K] xs → I.evalSymb (.symbol u) x →
      SymE I e xs x → False) : I ⊧ᴵ elemNotUnitPat [K] u e := by
  intro ev m
  change (KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K)]
    (∼⌈symC u ⋀ KoreAML.appList (symC e) [.evar ⟨1⟩]⌉)).interpret I ev m
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := by
    have := hg _ (.head _)
    rw [KoreAML.interp_member hD] at this
    exact (inS_iff _).mp this
  rw [interpret_neg, KoreAML.interp_defined hD]
  rintro ⟨x, hx⟩
  rw [interpret_conj] at hx
  exact hno (.cons ha .nil) hx.1
    ((interp_symList _ _ [ev.evalEvar ⟨1⟩] (.cons (fun _ => KoreAML.interp_evar) .nil) x).mp hx.2)

/-- `elemNotUnitPat` at two arguments (a map's key and value). -/
theorem elemNotUnit_two (hD : DefOK I) {K V u e : String}
    (hno : ∀ {xs : List M} {x : M}, All2 (fun K a => InS I K a) [K, V] xs → I.evalSymb (.symbol u) x →
      SymE I e xs x → False) : I ⊧ᴵ elemNotUnitPat [K, V] u e := by
  intro ev m
  change (KoreAML.guarded [(⟨1⟩ : EVar) ∈∈ KoreAML.inhOf (sortP K), (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP V)]
    (∼⌈symC u ⋀ KoreAML.appList (symC e) [.evar ⟨1⟩, .evar ⟨2⟩]⌉)).interpret I ev m
  apply ConsEntail.guarded_intro
  intro hg
  have ha : InS I K (ev.evalEvar ⟨1⟩) := by
    have := hg _ (.head _)
    rw [KoreAML.interp_member hD] at this
    exact (inS_iff _).mp this
  have hb : InS I V (ev.evalEvar ⟨2⟩) := by
    have := hg _ (.tail _ (.head _))
    rw [KoreAML.interp_member hD] at this
    exact (inS_iff _).mp this
  rw [interpret_neg, KoreAML.interp_defined hD]
  rintro ⟨x, hx⟩
  rw [interpret_conj] at hx
  exact hno (.cons ha (.cons hb .nil)) hx.1
    ((interp_symList _ _ [ev.evalEvar ⟨1⟩, ev.evalEvar ⟨2⟩]
      (.cons (fun _ => KoreAML.interp_evar) (.cons (fun _ => KoreAML.interp_evar) .nil)) x).mp hx.2)

end Entail

/-! ## The datum -/

/-- The items a collection's datum is for. -/
inductive CollAxKind where
  /-- An element is not the unit (`elemNotUnitPat`). -/
  | elemNotUnit
  /-- The unit is a concatenation of units only (`CollTerms.unitSplitPat`). -/
  | unitSplit
  /-- A list's item is atomic, from the front (`CollAxList.elemAtomPat`). -/
  | listElemAtom
  /-- A list's item is atomic, from the back (`CollAxList.elemAtomBackPat`). -/
  | listElemAtomBack
  /-- A list's concatenation's first item (`CollAxList.decompPat`). -/
  | listDecomp
  /-- A set's element is atomic (`CollAxList.elemAtomPat`, read as a set's). -/
  | setElemAtom
  /-- A member of a union of sets is a member of one part (`CollAxSetMap.setDecompPat`). -/
  | setDecomp
  /-- A map's entry is atomic (`CollAxSetMap.mapElemAtomPat`). -/
  | mapElemAtom
  /-- An entry of a union of maps is an entry of one part (`CollAxSetMap.mapDecompPat`). -/
  | mapDecomp
  deriving Repr, DecidableEq

/-- The kinds, for the checker's enumeration. -/
def CollAxKind.all : List CollAxKind :=
  [.elemNotUnit, .unitSplit, .listElemAtom, .listElemAtomBack, .listDecomp, .setElemAtom, .setDecomp,
    .mapElemAtom, .mapDecomp]

/-- The kinds whose item is entailed at a LIST.List collection only: (c) is read as "the same
items in the same order". -/
def CollAxKind.listOnly : CollAxKind → Bool
  | .listElemAtom | .listElemAtomBack | .listDecomp => true
  | _ => false

/-- The kinds whose item is entailed at a SET.Set collection only: (c) is read as "the same
items", and the concatenation's values are ruled by kk:t405-hook-attribute `[ruling.kore]` (4). -/
def CollAxKind.setOnly : CollAxKind → Bool
  | .setElemAtom | .setDecomp => true
  | _ => false

/-- The kinds whose item is entailed at a MAP.Map collection only: (c) is read as "the same
entries", and the concatenation's values are ruled by kk:t36-map-concat `[ruling.kore]` (2) and
(3). -/
def CollAxKind.mapOnly : CollAxKind → Bool
  | .mapElemAtom | .mapDecomp => true
  | _ => false

/-- An item of a collection of the text by its names: which item, the sort hook `dom`, the sort
`Sort{S}{}`, and the unit, element and concatenation symbols. -/
structure CollAxDatum where
  kind : CollAxKind
  dom : String
  S : String
  u : String
  e : String
  cc : String

/-- The collection of the text whose sentences the datum reads. -/
def CollAxDatum.at (d : CollAxDatum) : Spec.CollAt :=
  ⟨d.dom, Spec.namedSort ("Sort" ++ d.S), d.u, d.e, d.cc⟩

/-- The datum's item. An element is not the unit: at the ruled sentences' item sorts
(`SortKItem{}`, twice for MAP.Map). The unit-split item has no item variable. -/
def CollAxDatum.item (d : CollAxDatum) : KoreAML.P :=
  match d.kind with
  | .elemNotUnit => elemNotUnitPat (itemSorts d.at) d.u d.e
  | .unitSplit => CollTerms.unitSplitPat d.S d.u d.cc
  | .listElemAtom => CollAxList.elemAtomPat "KItem" d.S d.u d.e d.cc
  | .listElemAtomBack => CollAxList.elemAtomBackPat "KItem" d.S d.u d.e d.cc
  | .listDecomp => CollAxList.decompPat "KItem" d.S d.u d.e d.cc
  | .setElemAtom => CollAxList.elemAtomPat "KItem" d.S d.u d.e d.cc
  | .setDecomp => CollAxSetMap.setDecompPat "KItem" d.S d.e d.cc
  | .mapElemAtom => CollAxSetMap.mapElemAtomPat "KItem" "KItem" d.S d.u d.e d.cc
  | .mapDecomp => CollAxSetMap.mapDecompPat "KItem" "KItem" d.S d.e d.cc

/-- The finite sentences a set's union laws are read from besides `CollTerms.lawPremises`: (b)'s
right unit and commutativity, the element's one-value sentence, and kk:t405-hook-attribute
`[ruling.kore]` (4)'s sentence at no common element. -/
def setUnionPremises (S K u e cc : String) : List KoreAML.P :=
  [unitRightPrem S u cc, CollAxSetMap.commPrem S cc, ConsEntail.funPrem S (.ctor ⟨e, [K], S⟩),
    CollAxSetMap.setDisjointPrem S K e cc]

/-- The finite sentences a map's union laws are read from besides `CollTerms.lawPremises`: (b)'s
right unit and commutativity, the element's one-value sentence, and kk:t36-map-concat
`[ruling.kore]` (2) and (3). -/
def mapUnionPremises (S K V u e cc : String) : List KoreAML.P :=
  [unitRightPrem S u cc, CollAxSetMap.commPrem S cc, ConsEntail.funPrem S (.ctor ⟨e, [K, V], S⟩),
    CollAxSetMap.mapSharedKeyPrem S K V e cc, CollAxSetMap.mapDisjointPrem S K V e cc]

/-- The finite sentences every item is read from, besides the schema (c): G-ceil-def, G-sort of
the collection's sort and of KItem, and the element symbol's arity. -/
def CollAxDatum.common (d : CollAxDatum) : List KoreAML.P :=
  [KoreAML.ceilDefItem.pat, sortConstPat d.S, sortConstPat "KItem", elemArityPat d.S (itemSorts d.at) d.e]

/-- The finite sentences the item's kind reads besides: (b)'s right unit; or, for the unit-split
item, (a) and the sentences of `CollTerms.lawPremises`; for a list's atom items those and (b)'s
right unit; for its decomposition item those and the one-value sentences of the element and the
concatenation (`CollAxList.oneValuePremises`); for a set's two items the laws' and
`setUnionPremises`; for a map's two items the laws' and `mapUnionPremises`. -/
def CollAxDatum.extra (d : CollAxDatum) : List KoreAML.P :=
  match d.kind with
  | .elemNotUnit => [unitRightPrem d.S d.u d.cc]
  | .unitSplit => CollTerms.lawPremises (decide (d.dom = "MAP.Map")) d.S "KItem" "KItem" d.u d.e d.cc
  | .listElemAtom | .listElemAtomBack =>
    CollTerms.lawPremises false d.S "KItem" "KItem" d.u d.e d.cc ++ [unitRightPrem d.S d.u d.cc]
  | .listDecomp =>
    CollTerms.lawPremises false d.S "KItem" "KItem" d.u d.e d.cc ++
      CollAxList.oneValuePremises d.S "KItem" d.e d.cc
  | .setElemAtom | .setDecomp =>
    CollTerms.lawPremises false d.S "KItem" "KItem" d.u d.e d.cc ++ setUnionPremises d.S "KItem" d.u d.e d.cc
  | .mapElemAtom | .mapDecomp =>
    CollTerms.lawPremises true d.S "KItem" "KItem" d.u d.e d.cc ++
      mapUnionPremises d.S "KItem" "KItem" d.u d.e d.cc

/-- The finite sentences the item is read from. -/
def CollAxDatum.premises (d : CollAxDatum) : List KoreAML.P := d.common ++ d.extra

/-- The text's theory states kk:t405-hook-attribute `[ruling.kore]` (4)'s nilpotence at the datum's
names: a symbol declaration named the datum's concatenation, in t405's reach
(`Spec.hookReach?` at `spec`), has a nilpotence sentence (`Spec.nilpotentAxiom?`) whose image is
`CollAxSetMap.nilpotentPrem` at the datum's sort, element and concatenation, up to its variables'
names. That image is a member of `Spec.hookSentences k .spec`. -/
def CollAxDatum.nilpotentStated (k : Kore.Definition) (d : CollAxDatum) : Bool :=
  (Spec.symDecls k).any fun s =>
    s.name == d.cc && decide (Spec.hookReach? k s = some .spec) &&
      match Spec.nilpotentAxiom? k s with
      | some ax => Rename.renEqB (Spec.readingItem k "kk:t405-hook-attribute" ax).pat
          (CollAxSetMap.nilpotentPrem d.S "KItem" d.e d.cc)
      | none => false

/-- The schema (c) is stated at the datum's collection, and its image is read as written: the
collection is one of the text's (`Spec.collAts`), and no alias has one of its three names. A
list-only kind's datum is of a LIST.List collection. A set-only kind's is of a SET.Set collection
at which the text's theory states nilpotence (`nilpotentStated`). A map-only kind's is of a
MAP.Map collection. -/
def CollAxDatum.gate (k : Kore.Definition) (d : CollAxDatum) : Bool :=
  decide (Spec.CollSignature.mk d.at none ∈ Spec.collAts k) && !k.aliasNames.contains d.u && !k.aliasNames.contains d.e &&
    !k.aliasNames.contains d.cc && (!d.kind.listOnly || d.dom == "LIST.List") &&
    (!d.kind.setOnly || (d.dom == "SET.Set" && d.nilpotentStated k)) &&
    (!d.kind.mapOnly || d.dom == "MAP.Map")

/-- **Nilpotence holds where the gate finds it**, in every model of the text's theory. -/
theorem CollAxDatum.nilpotent_of_stated {M : Type} {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {d : CollAxDatum} (h : d.nilpotentStated k = true) :
    I ⊧ᴵ CollAxSetMap.nilpotentPrem d.S "KItem" d.e d.cc := by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hreach⟩, hax⟩ := h
  cases hna : Spec.nilpotentAxiom? k s with
  | none => simp only [hna, Bool.false_eq_true] at hax
  | some ax =>
    simp only [hna] at hax
    exact (Rename.renEqB_sat hax).mp (hI _ (.inr (.inl (.inl ⟨s, hs, hreach, .inr ⟨ax, hna, rfl⟩⟩))))

/-- **A set's union laws in a model of the premises** and of nilpotence. -/
theorem setUnion_of {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {S K u e cc : String} (hS : I ⊧ᴵ sortConstPat S)
    (L : CollTerms.Laws I S [K] u e cc) (has : I ⊧ᴵ CollTerms.assocPrem S cc)
    (h : ∀ φ ∈ setUnionPremises S K u e cc, I ⊧ᴵ φ) (hn : I ⊧ᴵ CollAxSetMap.nilpotentPrem S K e cc) :
    CollAxSetMap.UnionLaws I S [K] u e cc (fun zi zj => zi = zj) :=
  CollAxSetMap.unionLaws_set_of hD hc hS L (h _ (.tail _ (.head _))) (h _ (.head _)) has
    (h _ (.tail _ (.tail _ (.head _)))) hn (h _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- **A map's union laws in a model of the premises.** -/
theorem mapUnion_of {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {S K V u e cc : String} (hS : I ⊧ᴵ sortConstPat S)
    (L : CollTerms.Laws I S [K, V] u e cc) (has : I ⊧ᴵ CollTerms.assocPrem S cc)
    (h : ∀ φ ∈ mapUnionPremises S K V u e cc, I ⊧ᴵ φ) :
    CollAxSetMap.UnionLaws I S [K, V] u e cc (fun zi zj => zi.head? = zj.head?) :=
  CollAxSetMap.unionLaws_map_of hD hc hS L (h _ (.tail _ (.head _))) (h _ (.head _)) has
    (h _ (.tail _ (.tail _ (.head _)))) (h _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- The item sorts of the datum's collection, by whether it is a map. -/
theorem CollAxDatum.itemSorts_eq (d : CollAxDatum) :
    itemSorts d.at = cond (decide (d.dom = "MAP.Map")) ["KItem", "KItem"] ["KItem"] := by
  unfold itemSorts CollAxDatum.at
  by_cases h : d.dom = "MAP.Map" <;> simp [h]

/-- **A datum's item entailed**, in every model of the text's theory `Spec.specFull k` (which holds
(c) at each collection of the text) that satisfies the datum's finite premises. -/
theorem CollAxDatum.entailed {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {d : CollAxDatum} (hg : d.gate k = true)
    (h : ∀ φ ∈ d.premises, I ⊧ᴵ φ) : I ⊧ᴵ d.item := by
  have hcm : ∀ φ ∈ d.common, I ⊧ᴵ φ := fun φ hφ => h φ (List.mem_append_left _ hφ)
  have hex : ∀ φ ∈ d.extra, I ⊧ᴵ φ := fun φ hφ => h φ (List.mem_append_right _ hφ)
  have hc : I ⊧ᴵ KoreAML.ceilDefItem.pat := hcm _ (.head _)
  have hS : I ⊧ᴵ sortConstPat d.S := hcm _ (.tail _ (.head _))
  have hK : I ⊧ᴵ sortConstPat "KItem" := hcm _ (.tail _ (.tail _ (.head _)))
  have har : I ⊧ᴵ elemArityPat d.S (itemSorts d.at) d.e := hcm _ (.tail _ (.tail _ (.tail _ (.head _))))
  unfold CollAxDatum.gate at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨hg, hmap⟩ := hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨hg, hset⟩ := hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨hg, hlist⟩ := hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨hmem, hu⟩, he⟩, hcc⟩ := hg
  have hdomOf : d.kind.listOnly = true → d.dom = "LIST.List" := fun h => by simpa [h] using hlist
  have hsetOf : d.kind.setOnly = true → d.dom = "SET.Set" ∧ d.nilpotentStated k = true := fun h => by
    simpa [h] using hset
  have hmapOf : d.kind.mapOnly = true → d.dom = "MAP.Map" := fun h => by simpa [h] using hmap
  have hsortsMap : d.dom = "MAP.Map" → itemSorts d.at = ["KItem", "KItem"] := fun h => by
    unfold itemSorts CollAxDatum.at; simp [h]
  have hsortsSet : d.dom = "SET.Set" → itemSorts d.at = ["KItem"] := fun h => by
    unfold itemSorts CollAxDatum.at; simp [h]
  have hsortsOf : d.dom = "LIST.List" → itemSorts d.at = ["KItem"] := fun h => by
    unfold itemSorts CollAxDatum.at; simp [h]
  have named : ∀ {s : String}, I ⊧ᴵ sortConstPat s → SortNamed I s := fun hs => by
    obtain ⟨σ, hσ, hsσ⟩ := ConsEntail.sortOf hD hs
    exact ⟨σ, hsσ, hσ⟩
  have hcd : CollDistinct I (decide (d.at.dom = "LIST.List")) d.S (itemSorts d.at) d.u d.e d.cc :=
    (collDistinctImage I hD hc k.symbolDecls k.aliasNames "kk:t34-collection-values" d.at d.S rfl
      (named hS) (named hK) hu he hcc).mp fun n m =>
        hI _ (.inr (.inl (.inr (.inr (.inr (.inl (Spec.collDistinct_of_mem hmem n m)))))))
  unfold CollAxDatum.item
  unfold CollAxDatum.extra at hex
  cases hk : d.kind with
  | elemNotUnit =>
    rw [hk] at hex
    have hur : I ⊧ᴵ unitRightPrem d.S d.u d.cc := hex _ (.head _)
    have hno : ∀ {xs : List M} {x : M}, All2 (fun K a => InS I K a) (itemSorts d.at) xs →
        I.evalSymb (.symbol d.u) x → SymE I d.e xs x → False :=
      fun hxs hu he => elem_not_unit hD hc hS har hur hcd hxs hu he
    revert hno
    unfold itemSorts
    split
    · exact fun hno => elemNotUnit_two hD hno
    · exact fun hno => elemNotUnit_one hD hno
  | unitSplit =>
    rw [hk] at hex
    rw [d.itemSorts_eq] at har hcd
    exact CollTerms.unitSplit_of hD (CollTerms.laws_of hD hc hS har hex) hcd
  | listElemAtom =>
    rw [hk] at hex
    have hdom := hdomOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I true d.S ["KItem"] d.u d.e d.cc := by
      rw [hsortsOf hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsOf hdom] at har
    have L := CollTerms.laws_of (map := false) (K := "KItem") (V := "KItem") hD hc hS har
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    exact CollAxList.elemAtom_of hD L (unitRight_of hD hc hS (hex _ (List.mem_append_right _ (.head _)))) hcd'
  | listElemAtomBack =>
    rw [hk] at hex
    have hdom := hdomOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I true d.S ["KItem"] d.u d.e d.cc := by
      rw [hsortsOf hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsOf hdom] at har
    have L := CollTerms.laws_of (map := false) (K := "KItem") (V := "KItem") hD hc hS har
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    exact CollAxList.elemAtomBack_of hD L
      (unitRight_of hD hc hS (hex _ (List.mem_append_right _ (.head _)))) hcd'
  | listDecomp =>
    rw [hk] at hex
    have hdom := hdomOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I true d.S ["KItem"] d.u d.e d.cc := by
      rw [hsortsOf hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsOf hdom] at har
    have L := CollTerms.laws_of (map := false) (K := "KItem") (V := "KItem") hD hc hS har
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    exact CollAxList.decomp_of hD L
      (CollAxList.oneValue_of hD hc hS L fun φ hφ => hex φ (List.mem_append_right _ hφ)) hcd'
  | setElemAtom =>
    rw [hk] at hex
    obtain ⟨hdom, hnil⟩ := hsetOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I false d.S ["KItem"] d.u d.e d.cc := by
      rw [hsortsSet hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsSet hdom] at har
    have hlaw : ∀ φ ∈ CollTerms.lawPremises false d.S "KItem" "KItem" d.u d.e d.cc, I ⊧ᴵ φ :=
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    have L := CollTerms.laws_of (map := false) (K := "KItem") (V := "KItem") hD hc hS har hlaw
    have U := setUnion_of hD hc hS L
      (hlaw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (fun φ hφ => hex φ (List.mem_append_right _ hφ)) (CollAxDatum.nilpotent_of_stated hI hnil)
    exact CollAxSetMap.setElemAtom_of hD L U hcd'
  | setDecomp =>
    rw [hk] at hex
    obtain ⟨hdom, hnil⟩ := hsetOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I false d.S ["KItem"] d.u d.e d.cc := by
      rw [hsortsSet hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsSet hdom] at har
    have hlaw : ∀ φ ∈ CollTerms.lawPremises false d.S "KItem" "KItem" d.u d.e d.cc, I ⊧ᴵ φ :=
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    have L := CollTerms.laws_of (map := false) (K := "KItem") (V := "KItem") hD hc hS har hlaw
    have U := setUnion_of hD hc hS L
      (hlaw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (fun φ hφ => hex φ (List.mem_append_right _ hφ)) (CollAxDatum.nilpotent_of_stated hI hnil)
    exact CollAxSetMap.setDecomp_of hD L U hcd'
  | mapElemAtom =>
    rw [hk] at hex
    have hdom := hmapOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I false d.S ["KItem", "KItem"] d.u d.e d.cc := by
      rw [hsortsMap hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsMap hdom] at har
    have hlaw : ∀ φ ∈ CollTerms.lawPremises true d.S "KItem" "KItem" d.u d.e d.cc, I ⊧ᴵ φ :=
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    have L := CollTerms.laws_of (map := true) (K := "KItem") (V := "KItem") hD hc hS har hlaw
    have U := mapUnion_of hD hc hS L
      (hlaw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (fun φ hφ => hex φ (List.mem_append_right _ hφ))
    exact CollAxSetMap.mapElemAtom_of hD L U hcd'
  | mapDecomp =>
    rw [hk] at hex
    have hdom := hmapOf (by rw [hk]; rfl)
    have hcd' : CollDistinct I false d.S ["KItem", "KItem"] d.u d.e d.cc := by
      rw [hsortsMap hdom] at hcd; simpa [CollAxDatum.at, hdom] using hcd
    rw [hsortsMap hdom] at har
    have hlaw : ∀ φ ∈ CollTerms.lawPremises true d.S "KItem" "KItem" d.u d.e d.cc, I ⊧ᴵ φ :=
      fun φ hφ => hex φ (List.mem_append_left _ hφ)
    have L := CollTerms.laws_of (map := true) (K := "KItem") (V := "KItem") hD hc hS har hlaw
    have U := mapUnion_of hD hc hS L
      (hlaw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (fun φ hφ => hex φ (List.mem_append_right _ hφ))
    exact CollAxSetMap.mapDecomp_of hD L U hcd'

end CollAxEntail
end KCore
