import KcoreSpec.CellCollectionRows

set_option autoImplicit false

namespace KCore.Spec
open KoreAML

/-- Recognize the written functionality sentence, including the binder and the
declared injection. A subsort attribute alone does not establish its body. -/
def writtenSubsort (n : String) (C Y : Kore.KSort) (ad : AxiomDecl) : Bool :=
  match ad.ax.sortVars, ad.ax.pattern with
  | [R], .exist r y (.equals s r' (.var (.evar y')) (.app f [a,b] [.var (.evar x)])) =>
    decide (r = .var R ∧ r' = r ∧ s = Y ∧ y = y' ∧ y.sort = Y ∧ f.ident.name = n ∧
      a = C ∧ b = Y ∧ x.sort = C ∧ x ≠ y) &&
    ad.ax.attributes.any (fun attr => attr.head.ident.name == "subsort" &&
      decide (attr.sorts = [C,Y]) && attr.args.isEmpty)
  | _, _ => false

def writtenSubsort? (k : Kore.Definition) (n : String) (C Y : Kore.KSort) :=
  (keptAxioms k).find? (writtenSubsort n C Y)

theorem writtenSubsort_mem {k n C Y ad} (h : writtenSubsort? k n C Y = some ad) :
    writtenSubsort n C Y ad = true ∧ specFull k (axiomItem k ad).pat := by
  refine ⟨List.find?_some h, .inl (.inl ⟨_, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := axiomItem k) (List.mem_of_find?_eq_some h))), rfl⟩)⟩

private theorem dedup_acc {α : Type} [DecidableEq α] {x : α} (xs acc : List α)
    (h : x ∈ acc ∨ x ∈ xs) : x ∈ xs.foldl
      (fun a b => if a.any (fun d => decide (b = d)) then a else a ++ [b]) acc := by
  induction xs generalizing acc with
  | nil => exact h.resolve_right List.not_mem_nil
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i hb
      obtain ⟨y, hy, byEq⟩ := List.any_eq_true.mp hb
      obtain rfl := of_decide_eq_true byEq
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl hy
        · exact .inr h
    · simpa only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, false_or, or_assoc] using h

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    x ∈ dedup xs := dedup_acc xs [] (.inr h)

theorem written_mem_rel {k A B} (h : (A,B) ∈ subsortPairs k) (hne : A ≠ B) :
    (A,B) ∈ subsortRel k := by
  have keep (xs : List (Kore.KSort × Kore.KSort)) (j : (A,B) ∈ xs) :
      (A,B) ∈ transStep xs := mem_dedup (List.mem_append_left _ j)
  have rounds (n : Nat) (xs : List (Kore.KSort × Kore.KSort)) (j : (A,B) ∈ xs) :
      (A,B) ∈ Nat.repeat transStep n xs := by
    induction n generalizing xs with
    | zero => exact j
    | succ n ih => exact keep _ (ih xs j)
  exact List.mem_filter.mpr ⟨rounds _ _ h, decide_eq_true hne⟩

theorem injective_mem_injAxioms {k n A B} (hn : injName? k = some n) (hab : (A,B) ∈ subsortRel k) :
    injectiveAx n A B ∈ injAxioms k := by
  simp only [injAxioms, hn, List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨(A,B),hab,rfl⟩))

theorem triangle_mem_injAxioms {k n A B D} (hn : injName? k = some n)
    (hab : (A,B) ∈ subsortRel k) (hbd : (B,D) ∈ subsortRel k) (hne : A ≠ D) :
    triangleAx n A B D ∈ injAxioms k := by
  simp only [injAxioms, hn, List.mem_append]
  refine .inl (.inl (List.mem_map.mpr ⟨(A,B,D), List.mem_flatMap.mpr ⟨(A,B),hab,
    List.mem_filterMap.mpr ⟨(B,D),hbd,?_⟩⟩,rfl⟩))
  simp [hne]

theorem specFull_of_injAxiom {k ax} (h : ax ∈ injAxioms k) :
    specFull k (readingItem k "kk:t399-inj-coherence-convention/kk:t401-inj-ctor-distinct" ax).pat := by
  refine .inl (.inl ⟨_, List.mem_append_right _ ?_, rfl⟩)
  simp only [convSentences, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem h)))))

end KCore.Spec

namespace KCore.CellCollection
open Spec

theorem admit_pair {k c es e} (h : admit k c es = true) (he : e ∈ es) :
    (srtOf c e.cell, srtOf c e.coll) ∈ subsortPairs k := by
  obtain ⟨p, hp, eq⟩ := List.any_eq_true.mp (admit_written h he).1
  exact of_decide_eq_true eq ▸ hp

theorem admit_injection {k c es e} (h : admit k c es = true) (he : e ∈ es) :
    ∃ n, injName? k = some n := by
  have hne : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem he)
  simp only [admit, Bool.and_eq_true, hne, Bool.false_or] at h
  exact Option.isSome_iff_exists.mp h.1.1.1

private theorem selected_at_pair {k c es e n Rs Cs Hs ax} (apart : Bool)
    (ha : admit k c es = true) (he : e ∈ es) (hn : injName? k = some n)
    (sel : (if apart then ConvReading.cellCollectionApart else .oneCellCollection) ∈ Cs)
    (hx : ax ∈ cellPairAxioms k apart n (srtOf c e.cell) (srtOf c e.coll)) :
    readingsFull k Rs Cs Hs (readingItem k
      (if apart then ConvReading.cellCollectionApart else .oneCellCollection).key ax).pat := by
  have hax : ax ∈ cellSubsortAxioms k apart := by
    rw [cellSubsortAxioms, hn]
    exact List.mem_flatMap.mpr ⟨_, admit_pair ha he, hx⟩
  refine .inr (.inl ⟨_, sel, .inl ⟨_, List.mem_map.mpr ⟨(0,ax), ?_, rfl⟩, rfl⟩⟩)
  cases apart <;> exact List.mem_map_of_mem hax

private theorem set_at_pair {k c es e n} (apart : Bool) (ha : admit k c es = true)
    (he : e ∈ es) (hm : e.mapKey = none) :
    (if apart then injApartAx n (srtOf c e.cell) (srtOf c e.coll) kItemSort else
      cellSetAx n (c.symName e.elem) (srtOf c e.cell) (srtOf c e.coll)) ∈
      cellPairAxioms k apart n (srtOf c e.cell) (srtOf c e.coll) := by
  obtain ⟨_,hh,hn,hs,_⟩ := admit_written ha he
  simp only [hm, Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_none,
    Option.getD_none] at hh hs
  simp only [srtOf, KoreAML.srt] at hs
  simp only [cellPairAxioms, srtOf, KoreAML.srt, hh, hn, hs, ite_true, Id.run_pure, List.mem_singleton]

private theorem map_at_pair {k c es e n K f} (apart : Bool) (ha : admit k c es = true)
    (he : e ∈ es) (hm : e.mapKey = some K) (hf : f ∈ c.ctorSigs) (hr : f.result = e.cell) :
    (if apart then injApartAx n (srtOf c e.cell) (srtOf c e.coll) kItemSort else
      cellMapAx n (c.symName e.elem) (c.symName f.name) (srtOf c e.cell) (srtOf c e.coll)
        (srtOf c K) (f.args.tail.map (srtOf c))) ∈
      cellPairAxioms k apart n (srtOf c e.cell) (srtOf c e.coll) := by
  obtain ⟨_,hh,hn,hs,_,hw⟩ := admit_written ha he
  have hd := hw f hf hr (by simp [hm])
  change (symDecls k).any _ = true at hd
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp hd
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hdn,hdp⟩,hda⟩,hdr⟩,hdc⟩ := ok
  obtain ⟨_, _, coll, _, _, _, typed⟩ := (admit_sound ha).typed e he
  rw [hm] at typed
  have key := typed.2.2.2.1 f hf hr
  simp only [hm, Option.map_some, Option.getD_some, Option.isSome_some, ite_true] at hs hh
  obtain ⟨ss,hss,hargs⟩ := List.any_eq_true.mp hs
  obtain rfl := of_decide_eq_true hargs
  simp only [cellPairAxioms, srtOf, KoreAML.srt, hn, hh, Id.run_pure]
  refine List.mem_flatMap.mpr ⟨_, hss, ?_⟩
  simp only [srtOf, KoreAML.srt, ite_true]
  cases apart with
  | true => exact List.mem_singleton_self _
  | false =>
    refine List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, ?_⟩
    · simp only [cellMapHead, hdp, hda, hdr, hr, List.head?_map, key, Option.map_some, srtOf, KoreAML.srt, decide_true, hdc, Bool.and_self]
    · simp [hdn, hda]

theorem selected_set {k c es e n Rs Cs Hs} (ha : admit k c es = true) (he : e ∈ es)
    (hn : injName? k = some n) (hm : e.mapKey = none) (sel : ConvReading.oneCellCollection ∈ Cs) :
    readingsFull k Rs Cs Hs (readingItem k ConvReading.oneCellCollection.key
      (cellSetAx n (c.symName e.elem) (srtOf c e.cell) (srtOf c e.coll))).pat :=
  selected_at_pair false ha he hn sel (set_at_pair false ha he hm)

theorem selected_map {k c es e n K f Rs Cs Hs} (ha : admit k c es = true) (he : e ∈ es)
    (hn : injName? k = some n) (hm : e.mapKey = some K) (hf : f ∈ c.ctorSigs) (hr : f.result = e.cell)
    (sel : ConvReading.oneCellCollection ∈ Cs) :
    readingsFull k Rs Cs Hs (readingItem k ConvReading.oneCellCollection.key
      (cellMapAx n (c.symName e.elem) (c.symName f.name) (srtOf c e.cell) (srtOf c e.coll)
        (srtOf c K) (f.args.tail.map (srtOf c)))).pat :=
  selected_at_pair false ha he hn sel (map_at_pair false ha he hm hf hr)

theorem selected_apart {k c es e n Rs Cs Hs} (ha : admit k c es = true) (he : e ∈ es)
    (hn : injName? k = some n) (sel : ConvReading.cellCollectionApart ∈ Cs) :
    readingsFull k Rs Cs Hs (readingItem k ConvReading.cellCollectionApart.key
      (injApartAx n (srtOf c e.cell) (srtOf c e.coll) kItemSort)).pat := by
  apply selected_at_pair true ha he hn sel
  cases hm : e.mapKey with
  | none => exact set_at_pair true ha he hm
  | some K =>
    obtain ⟨f,hf,hr,_⟩ := (admit_written ha he).2.2.2.2.1
    exact map_at_pair true ha he hm hf hr

end KCore.CellCollection
