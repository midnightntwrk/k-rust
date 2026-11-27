/-
  kk:t34-collection-values `[ruling.kore]` (2)(c) in the standard interpretation (lanes L23c, L23e).

  `stdI`, the interpretation the other collection sentences are read in
  (`ModelDomains.sat_collNoJunk`), satisfies `CollDistinctSem.CollDistinct` at each list, set and
  map of the semantics (`collDistinctModel`, proved).

  What a collection's symbol holds on values is its library hook's value and nothing else
  (`coll_symE_inv`, the converse of `ModelDomains.coll_symE`, off the silent points). So a term
  `Tn` at items holds one value, the list of the items in order (`termHolds_list`), a set whose
  members are the items (`termHolds_set`) or a map whose entries are the pairs (`termHolds_map`);
  where two items of a set are one value, or two pairs of a map have one key, the concatenation is
  undefined and the term holds nothing.

  **Range maps are outside the statement.** The ruling's (c) is at LIST.List, SET.Set and MAP.Map
  (`Spec.collDomains`), and it is not a fact of `stdI` at a range map: `rmElem` and `rmConcat` are
  silent points (`silentTable`), where `hookRes` gives the interpretation's `fallback` wherever the
  hook gives no value (overlapping ranges), and `HypModelCore` says nothing of that value but its
  sort; it may be the unit's.
-/
import KcoreSpec.ModelColls
import KcoreSpec.MapLaws
import KcoreSpec.CollDistinctImage

set_option autoImplicit false

namespace KCore
namespace Faithful
namespace Model

open ML CollDistinctSem

variable {c : Semantics}

/-- **A collection's symbol holds nothing but its hook's value.** Where the hook `g` has no silent
point: an element the symbol holds on values is the value of `hook g`, at the collection's sort.
The converse of `coll_symE`, which reads a value the hook gives. -/
theorem coll_symE_inv (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) {f g : Sym} {args : List Srt}
    (hf : (f = k.unit ∧ g = (builtinColl k.kind).unit ∧ args = []) ∨
      (f = k.elem ∧ g = (builtinColl k.kind).elem ∧ args = elemArgs k) ∨
      (f = k.concat ∧ g = (builtinColl k.kind).concat ∧ args = [k.sort, k.sort]))
    (hsil : silentKey g = false) {vs : List GroundTerm} (hlen : vs.length = args.length)
    (hws : ∀ r, hook g vs = some (some r) → r.withSort (builtinColl k.kind).sort = r)
    {m : Elem} (hm : SymE (stdI c) (c.symName f) (vs.map Elem.val) m) :
    ∃ r, hook g vs = some (some r) ∧ m = .val (r.withSort k.sort) := by
  have hfm : f ∈ [k.unit, k.elem, k.concat] := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hnc := h.collNotCtor hk hfm
  rcases List.mem_append.mp hk with hb | hu
  · have hk' : k = builtinColl k.kind := by
      simp only [builtinColls, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> rfl
    have hfg : f = g ∧ (⟨f, args, k.sort⟩ : CtorSig) ∈ hookSigs ∧ isHook f = true := by
      simp only [builtinColls, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    obtain ⟨rfl, hmem, hh⟩ := hfg
    have hkm : (⟨f, args, k.sort⟩ : CtorSig) ∈ kernelSyms c := kernel_hook hmem
    obtain ⟨v, rfl, hv⟩ := (result_hook hnc hh m).mp ((symE_vals h.namesK hkm hlen m).mp hm)
    rw [Semantics.hookRes_of_notKey hsil] at hv
    exact ⟨v, hv, by rw [congrArg CollSig.sort hk', hws v hv]⟩
  · have hs := collSymsOK_spec (collsOK_colls h.collsOK hu)
    have hlp : c.lookupParam f = some { sig := ⟨f, args, k.sort⟩, impl := some g } := by
      rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hs.2.2.1
      · exact hs.2.2.2.1
      · exact hs.2.2.2.2
    have hmem : ({ sig := ⟨f, args, k.sort⟩, impl := some g } : ParamSig) ∈ c.params := by
      rw [Semantics.lookupParam_eq] at hlp; exact List.mem_of_find?_eq_some hlp
    have hh : isHook f = false := (hs.2.1 f hfm).1
    have hp : c.isParam f = true := by simp [Semantics.isParam, hlp]
    obtain ⟨v, rfl, hv⟩ := (result_param hnc hh hp m).mp ((symE_vals h.namesK (kernel_param hmem) hlen m).mp hm)
    have hcg : Semantics.rawArgHooks.contains g = true := by
      rcases hf with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> generalize k.kind = K <;> cases K <;> decide
    have hcs : c.lib.carrier k.sort = k.sort := carrier_of_collSortOK (collSortsOK_mem h.sound.2.2.2.2.2.1 hk)
    simp only [Semantics.paramVal, hlp, Semantics.libArgs_coll c hcg,
      Semantics.hookRes_of_notKey hsil] at hv
    cases hg : hook g vs with
    | none => simp [hg] at hv
    | some o =>
      cases o with
      | none => simp [hg] at hv
      | some r =>
        simp [hg, Option.filter] at hv
        exact ⟨r, rfl, by rw [← hv.2, GroundTerm.asSort_of_self hcs]⟩

/-- Items of numbered sorts are values, one for each sort. -/
theorem items_vals (h : HypModelCore c) : ∀ {ss : List Srt} {x : List Elem},
    (∀ s ∈ ss, s < nRegSorts + c.sortNames.length) →
    All2 (fun K a => InS (stdI c) K a) (ss.map c.sortName) x →
    ∃ vs : List GroundTerm, x = vs.map Elem.val ∧ vs.length = ss.length
  | [], x, _, hx => by
    rw [List.map_nil] at hx
    cases hx
    exact ⟨[], rfl, rfl⟩
  | s :: ss, x, hs, hx => by
    rw [List.map_cons] at hx
    cases hx with
    | cons ha hr =>
      obtain ⟨v, rfl, -⟩ := inSort_val ((inhOf_sort h.namesK (hs s (List.mem_cons_self ..)) KoreAML.val0 _).mp ha)
      obtain ⟨vs, rfl, hl⟩ := items_vals h (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) hr
      exact ⟨v :: vs, rfl, by simp [hl]⟩

/-- **A list's term holds one element, the list of its items**: what `Tn` holds at items of the key
sort is the list value of those items, in their order. -/
theorem termHolds_list (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .list) :
    ∀ (xs : List (List Elem)) (a : Elem), ItemsOf (stdI c) ((elemArgs k).map c.sortName) xs →
      TermHolds (stdI c) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) xs a →
      ∃ l : List GroundTerm, a = .val (.list k.sort l) ∧ xs = l.map (fun v => [Elem.val v])
  | [], a, _, ha => by
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inl ⟨rfl, rfl, rfl⟩) (by rw [hkind]; decide) (vs := []) rfl
      (fun r hr => by rw [hkind, builtinColl_list, hook_listUnit_eq] at hr; cases hr; rw [hkind]; rfl) ha
    rw [hkind, builtinColl_list, hook_listUnit_eq] at hr
    cases hr
    exact ⟨[], rfl, rfl⟩
  | x :: xs, a, hI, ha => by
    obtain ⟨el, b, hE, hT, hC⟩ := ha
    obtain ⟨l, rfl, rfl⟩ := termHolds_list h hk hkind xs b (fun y hy => hI y (List.mem_cons_of_mem _ hy)) hT
    have hkey : ∀ s ∈ elemArgs k, s < nRegSorts + c.sortNames.length := fun s hs => by
      unfold elemArgs at hs; rw [hkind] at hs
      rw [List.mem_singleton.mp hs]; exact (h.collSorts hk).2.1
    obtain ⟨vs, rfl, hl⟩ := items_vals h hkey (hI x (List.mem_cons_self ..))
    have hl1 : vs.length = 1 := hl.trans (elemArgs_length' (.inr hkind))
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
    · cases hl1
    rotate_left
    · simp at hl1
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide) (vs := [v]) hl
      (fun r hr => by rw [hkind, builtinColl_list, hook_listElem_eq] at hr; cases hr; rw [hkind]; rfl) hE
    rw [hkind, builtinColl_list, hook_listElem_eq] at hr
    cases hr
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide)
      (vs := [.list k.sort [v], .list k.sort l]) rfl
      (fun r hr => by rw [hkind, builtinColl_list, hook_listConcat_eq] at hr; cases hr; rw [hkind]; rfl) hC
    rw [hkind, builtinColl_list, hook_listConcat_eq] at hr
    cases hr
    exact ⟨v :: l, rfl, rfl⟩

/-- **(2)(c) at a list, in the standard interpretation**: an element two list terms both hold is
one list value, so the two have the same items in the same order. -/
theorem collDistinct_list (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .list) :
    CollDistinct (stdI c) true (c.sortName k.sort) ((elemArgs k).map c.sortName) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := by
  intro xs ys hxs hys a _ hx hy
  obtain ⟨l, rfl, rfl⟩ := termHolds_list h hk hkind xs a hxs hx
  obtain ⟨l', hl', rfl⟩ := termHolds_list h hk hkind ys _ hys hy
  cases hl'
  simp [SameItems]

/-- **A set's term holds one element, the set of its items**: what `Tn` holds at items of the key
sort is a set value whose members are those items. (Where two items are one value, `Tn` holds
nothing: the set's concatenation is undefined on sets that share a member.) -/
theorem termHolds_set (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .set) :
    ∀ (xs : List (List Elem)) (a : Elem), ItemsOf (stdI c) ((elemArgs k).map c.sortName) xs →
      TermHolds (stdI c) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) xs a →
      ∃ l : List GroundTerm, a = .val (.set k.sort l) ∧ ∀ x, x ∈ xs ↔ ∃ v ∈ l, x = [Elem.val v]
  | [], a, _, ha => by
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inl ⟨rfl, rfl, rfl⟩) (by rw [hkind]; decide) (vs := []) rfl
      (fun r hr => by rw [hkind, builtinColl_set, hook_setUnit_eq] at hr; cases hr; rw [hkind]; rfl) ha
    rw [hkind, builtinColl_set, hook_setUnit_eq] at hr
    cases hr
    exact ⟨[], rfl, fun x => by simp⟩
  | x :: xs, a, hI, ha => by
    obtain ⟨el, b, hE, hT, hC⟩ := ha
    obtain ⟨l, rfl, hmem⟩ := termHolds_set h hk hkind xs b (fun y hy => hI y (List.mem_cons_of_mem _ hy)) hT
    have hkey : ∀ s ∈ elemArgs k, s < nRegSorts + c.sortNames.length := fun s hs => by
      unfold elemArgs at hs; rw [hkind] at hs
      rw [List.mem_singleton.mp hs]; exact (h.collSorts hk).2.1
    obtain ⟨vs, rfl, hl⟩ := items_vals h hkey (hI x (List.mem_cons_self ..))
    have hl1 : vs.length = 1 := hl.trans (elemArgs_length' (.inl hkind))
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
    · cases hl1
    rotate_left
    · simp at hl1
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide) (vs := [v]) hl
      (fun r hr => by rw [hkind, builtinColl_set, hook_setElem_eq] at hr; cases hr; rw [hkind]; rfl) hE
    rw [hkind, builtinColl_set, hook_setElem_eq] at hr
    cases hr
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide)
      (vs := [.set k.sort [v], .set k.sort l]) rfl
      (fun r hr => by
        rw [hkind, builtinColl_set, hook_setConcat_eq] at hr
        cases hcs : concatS [v] l with
        | none => simp [hcs] at hr
        | some u => simp [hcs] at hr; cases hr; rw [hkind]; rfl) hC
    rw [hkind, builtinColl_set, hook_setConcat_eq] at hr
    cases hcs : concatS [v] l with
    | none => simp [hcs] at hr
    | some u =>
      simp [hcs] at hr
      cases hr
      refine ⟨u, rfl, fun y => ?_⟩
      rw [List.mem_cons, hmem y]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨v, (concatS_mem hcs v).mpr (.inl (List.mem_singleton_self v)), rfl⟩
        · exact ⟨w, (concatS_mem hcs w).mpr (.inr hw), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases (concatS_mem hcs w).mp hw with hw | hw
        · exact .inl (by rw [List.mem_singleton.mp hw]; rfl)
        · exact .inr ⟨w, hw, rfl⟩

/-- **(2)(c) at a set, in the standard interpretation**: an element two set terms both hold is one
set value, whose members are the items of each. -/
theorem collDistinct_set (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .set) :
    CollDistinct (stdI c) false (c.sortName k.sort) ((elemArgs k).map c.sortName) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := by
  intro xs ys hxs hys a _ hx hy
  obtain ⟨l, rfl, hl⟩ := termHolds_set h hk hkind xs a hxs hx
  obtain ⟨l', hl', hl2⟩ := termHolds_set h hk hkind ys _ hys hy
  cases hl'
  exact ⟨fun x hx => (hl2 x).mpr ((hl x).mp hx), fun y hy => (hl y).mpr ((hl2 y).mp hy)⟩

/-- **A map's term holds one element, the map of its pairs**: what `Tn` holds at pairs of the key
and value sorts is a map value whose entries are those pairs. (Where two pairs have one key, `Tn`
holds nothing: the map's concatenation is undefined on maps that share a key.) -/
theorem termHolds_map (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .map) :
    ∀ (xs : List (List Elem)) (a : Elem), ItemsOf (stdI c) ((elemArgs k).map c.sortName) xs →
      TermHolds (stdI c) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) xs a →
      ∃ l : Entries, a = .val (.map k.sort l) ∧ ∀ x, x ∈ xs ↔ ∃ e ∈ l, x = [Elem.val e.1, Elem.val e.2]
  | [], a, _, ha => by
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inl ⟨rfl, rfl, rfl⟩) (by rw [hkind]; decide) (vs := []) rfl
      (fun r hr => by rw [hkind, builtinColl_map, Exec.hook_unit_eq] at hr; cases hr; rw [hkind]; rfl) ha
    rw [hkind, builtinColl_map, Exec.hook_unit_eq] at hr
    cases hr
    exact ⟨[], rfl, fun x => by simp⟩
  | x :: xs, a, hI, ha => by
    obtain ⟨el, b, hE, hT, hC⟩ := ha
    obtain ⟨l, rfl, hmem⟩ := termHolds_map h hk hkind xs b (fun y hy => hI y (List.mem_cons_of_mem _ hy)) hT
    have hkey : ∀ s ∈ elemArgs k, s < nRegSorts + c.sortNames.length := fun s hs => by
      unfold elemArgs at hs; rw [hkind] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact (h.collSorts hk).2.1
      · exact (h.collSorts hk).2.2
    obtain ⟨vs, rfl, hl⟩ := items_vals h hkey (hI x (List.mem_cons_self ..))
    have hl2 : vs.length = 2 := hl.trans (elemArgs_length hkind)
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨z, vs⟩⟩⟩
    · cases hl2
    · cases hl2
    rotate_left
    · simp at hl2
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide) (vs := [v, w]) hl
      (fun r hr => by rw [hkind, builtinColl_map, Exec.hook_elem_eq] at hr; cases hr; rw [hkind]; rfl) hE
    rw [hkind, builtinColl_map, Exec.hook_elem_eq] at hr
    cases hr
    have hun : union [(v, w)] l = addNew v w l := by
      show (union [] l).bind (addNew v w) = _
      rfl
    obtain ⟨r, hr, rfl⟩ := coll_symE_inv h hk (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by rw [hkind]; decide)
      (vs := [.map k.sort [(v, w)], .map k.sort l]) rfl
      (fun r hr => by
        rw [hkind, builtinColl_map, Exec.hook_concat_eq] at hr
        cases hcs : union [(v, w)] l with
        | none => simp [hcs] at hr
        | some u => simp [hcs] at hr; cases hr; rw [hkind]; rfl) hC
    rw [hkind, builtinColl_map, Exec.hook_concat_eq] at hr
    cases hcs : union [(v, w)] l with
    | none => simp [hcs] at hr
    | some u =>
      simp [hcs] at hr
      cases hr
      rw [hun] at hcs
      unfold addNew at hcs
      split at hcs
      · cases hcs
      rename_i hnk
      cases hcs
      have hins := insertE_mem_of_new (v := w) (Bool.not_eq_true _ ▸ hnk)
      refine ⟨_, rfl, fun y => ?_⟩
      rw [List.mem_cons, hmem y]
      constructor
      · rintro (rfl | ⟨e, he, rfl⟩)
        · exact ⟨(v, w), (hins _).mpr (.inl rfl), rfl⟩
        · exact ⟨e, (hins e).mpr (.inr he), rfl⟩
      · rintro ⟨e, he, rfl⟩
        rcases (hins e).mp he with rfl | he
        · exact .inl rfl
        · exact .inr ⟨e, he, rfl⟩

/-- **(2)(c) at a map, in the standard interpretation**: an element two map terms both hold is one
map value, whose entries are the pairs of each. -/
theorem collDistinct_map (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls) (hkind : k.kind = .map) :
    CollDistinct (stdI c) false (c.sortName k.sort) ((elemArgs k).map c.sortName) (c.symName k.unit)
      (c.symName k.elem) (c.symName k.concat) := by
  intro xs ys hxs hys a _ hx hy
  obtain ⟨l, rfl, hl⟩ := termHolds_map h hk hkind xs a hxs hx
  obtain ⟨l', hl', hl2⟩ := termHolds_map h hk hkind ys _ hys hy
  cases hl'
  exact ⟨fun x hx => (hl2 x).mpr ((hl x).mp hx), fun y hy => (hl y).mpr ((hl2 y).mp hy)⟩

/-- **(2)(c) holds in the standard interpretation.** At each list, set and map `k` of a semantics
with `HypModelCore`: items of the key sort (for a map, of the key and value sorts), the
collection's sort and its unit, element and concatenation symbols. -/
theorem collDistinctModel (c : Semantics) (h : HypModelCore c) {k : CollSig} (hk : k ∈ c.allColls)
    (hrm : k.kind ≠ .rangeMap) :
    CollDistinctSem.CollDistinct (stdI c) (decide (k.kind = .list)) (c.sortName k.sort)
      ((elemArgs k).map c.sortName) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) := by
  cases hkind : k.kind with
  | list => simpa [hkind] using collDistinct_list h hk hkind
  | set => simpa [hkind] using collDistinct_set h hk hkind
  | map => simpa [hkind] using collDistinct_map h hk hkind
  | rangeMap => exact absurd hkind hrm

/-! ## From the semantics' collections to the text's (`Spec.collAts`)

The model's statement is at a collection `k` of the semantics and its key and value sorts; the
ruled sentence is at a `Spec.CollAt` of the text and at `SortKItem{}` (`itemSorts`). `CollAtRead`
is what joins the two; under it the model gives the predicate the sentence's image is
(`collDistinct_at`), and so the sentences (`sat_collDistinct_at`). The library's list, set and map
are read so at their own names when the registry KItem has the text's spelling (`collAtRead_builtin`).

**Not proved: that each `CollAt` of `Spec.collAts k` is read so by the semantics of `k`.** No lemma
joins the two readers. `Spec.collAts` takes the sorts by their `hook{}` attribute and each symbol
declared with the unit, element or concat hook at the sort's signature (`Spec.hookedAt`), every
triple of them. The semantics' collections are the library's four and the sorts declared with
`unit{}`, `element{}` and `concat{}` (`AttrsAgree.colls`, by names only). Nothing read here says:
- that a sort of `collAts` carries `unit{}` and `concat{}` (`Spec.sortReach` reads `element{}` only);
- that a symbol hooked `LIST.unit` at the sort is the one its `unit{}` names: two symbols hooked
  alike at one sort give two `CollAt`s and one `CollSig`, so "each `CollAt` is a `CollSig` with the
  same three names" is false of such a text;
- that a hooked symbol of the text is a parameter of the semantics at all, at its declared sorts
  (`AttrsAgree.hooks` reads the `impl` of a parameter of that name, where there is one);
- that the collection's kind is the sort hook's and its key sort KItem (`Definition.paramsOK` reads
  the presentation, not the text; `Parse.hookImplAt` compares the hooked library sorts, and KItem
  is none).
The statement that fits `collAts` is at a triple of parameters implemented by a kind's three hooks
at one sort, not at a `CollSig`: `coll_symE_inv`'s second case reads of `f` its `lookupParam` and
that it is no constructor and no hook, and of `k` its sort's carrier. -/

/-- The text's collection `ca`, at the sort named `S`, is the semantics' collection `k`: the kind
is the domain's, the sort and the three symbols have the text's names, and the key (for a map, the
value too) is KItem. -/
structure CollAtRead (c : Semantics) (ca : Spec.CollAt) (S : String) (k : CollSig) : Prop where
  mem : k ∈ c.allColls
  kind : (ca.dom = "LIST.List" ∧ k.kind = .list) ∨ (ca.dom = "SET.Set" ∧ k.kind = .set) ∨
    (ca.dom = "MAP.Map" ∧ k.kind = .map)
  sort : c.sortName k.sort = S
  key : c.sortName k.key = "KItem"
  val : k.kind = .map → c.sortName (valSort k) = "KItem"
  unit : c.symName k.unit = ca.unit
  elem : c.symName k.elem = ca.elem
  concat : c.symName k.concat = ca.concat

/-- **(2)(c) at a collection of the text, in the standard interpretation**: the predicate the
image of `Spec.collDistinctAx ca n m` is (`CollDistinctSem.CollDistinctImage`), at a `ca` the
semantics reads as one of its collections. -/
theorem collDistinct_at (h : HypModelCore c) {ca : Spec.CollAt} {S : String} {k : CollSig}
    (hr : CollAtRead c ca S k) :
    CollDistinct (stdI c) (decide (ca.dom = "LIST.List")) S (itemSorts ca) ca.unit ca.elem ca.concat := by
  have hm := collDistinctModel c h hr.mem
  rw [hr.sort, hr.unit, hr.elem, hr.concat] at hm
  rcases hr.kind with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · have hi : (elemArgs k).map c.sortName = itemSorts ca := by
      unfold elemArgs itemSorts; rw [hk, hd]; simp [hr.key]
    simpa [hk, hd, hi] using hm
  · have hi : (elemArgs k).map c.sortName = itemSorts ca := by
      unfold elemArgs itemSorts; rw [hk, hd]; simp [hr.key]
    simpa [hk, hd, hi] using hm
  · have hi : (elemArgs k).map c.sortName = itemSorts ca := by
      unfold elemArgs itemSorts; rw [hk, hd]; simp [hr.key, hr.val hk]
    simpa [hk, hd, hi] using hm

/-- **The sentences of (2)(c) hold in the standard interpretation** at a collection of the text the
semantics reads as one of its own, for every `n` and `m`: `collDistinctImage` at `stdI`, under its
hypotheses on the interpretation. -/
theorem sat_collDistinct_at (h : HypModelCore c) {ca : Spec.CollAt} {S : String} {k : CollSig}
    (hr : CollAtRead c ca S k) (hD : KoreAML.DefOK (stdI c)) (hceil : stdI c ⊧ᴵ KoreAML.ceilDefItem.pat)
    (decls : List KoreAML.SymbolDecl) (aliases : List String) (key : String)
    (hS : ca.S = Spec.namedSort ("Sort" ++ S)) (hSN : SortNamed (stdI c) S) (hKN : SortNamed (stdI c) "KItem")
    (hu : aliases.contains ca.unit = false) (he : aliases.contains ca.elem = false)
    (hcc : aliases.contains ca.concat = false) (n m : Nat) :
    stdI c ⊧ᴵ (KoreAML.trAxiom decls aliases ⟨0, key, Spec.collDistinctAx ca n m⟩).pat :=
  (collDistinctImage (stdI c) hD hceil decls aliases key ca S hS hSN hKN hu he hcc).mpr (collDistinct_at h hr) n m

/-- The library's list, set and map are read at their own names when their item sort is
the `KItem` named by the collection sentence. -/
theorem collAtRead_builtin (c : Semantics) {dom : String} {K : CollKind}
    (hItem : c.sortName Srt.kitem = "KItem")
    (hK : (dom = "LIST.List" ∧ K = .list) ∨ (dom = "SET.Set" ∧ K = .set) ∨ (dom = "MAP.Map" ∧ K = .map)) :
    CollAtRead c ⟨dom, Spec.namedSort ("Sort" ++ c.sortName (builtinColl K).sort), c.symName (builtinColl K).unit,
      c.symName (builtinColl K).elem, c.symName (builtinColl K).concat⟩ (c.sortName (builtinColl K).sort)
      (builtinColl K) where
  mem := List.mem_append_left _ (by rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
  kind := by
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  sort := rfl
  key := by rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hItem
  val := fun hm => by
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact hItem
  unit := rfl
  elem := rfl
  concat := rfl

end Model
end Faithful
end KCore
