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

end KCore.CellCollection
