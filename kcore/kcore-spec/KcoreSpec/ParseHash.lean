/-
  The reader's lookups by number (`Parse.strHash`) give what the lookups by string give: the
  numbers `Parse.lean` computes when it is elaborated are the registry's names' and the library's
  keys' (checked here by the kernel), so a name whose number is none of them is none of the names.
-/
import KcoreSpec.Parse
import KcoreSpec.Kore.KernelRfl

namespace KCore.Parse

/-- `regSymHashes` is the list of the registry symbols' numbers. -/
theorem regSymHashes_eq : regSymNames.map strHash = regSymHashes := by kernel_rfl

/-- `regIdx?` is the position among the registry's symbol names. -/
theorem regIdx?_eq (n : String) : regIdx? n = regSymNames.idxOf? n := by
  unfold regIdx?
  split
  · rfl
  · rename_i h
    rw [← regSymHashes_eq] at h
    symm
    rw [List.idxOf?_eq_none_iff]
    intro hm
    exact h (List.elem_iff.mpr (List.mem_map_of_mem hm))

/-- `regHas` is membership among the registry's symbol names. -/
theorem regHas_eq (n : String) : regHas n = regSymNames.contains n := by
  unfold regHas
  cases hc : regSymNames.contains n
  · simp
  · rw [← regSymHashes_eq]
    have hm : n ∈ regSymNames := List.elem_iff.mp hc
    simpa using ⟨n, hm, rfl⟩

/-- `libraryPlacedHashes` is the list of the numbers of `libraryPlaced`'s keys. -/
theorem libraryPlacedHashes_eq : libraryPlaced.map (fun p => libKeyHash p.2) = libraryPlacedHashes := by
  kernel_rfl

/-- `kBuiltinModule?` is the library's module found by comparing the sentence with the library's
sentences of its key (`kBuiltinModuleSearch?`). -/
theorem kBuiltinModule?_eq_search (s : Kore.Sentence) : kBuiltinModule? s = kBuiltinModuleSearch? s := by
  unfold kBuiltinModule? kBuiltinModuleSearch?
  cases hk : libKey? s with
  | none => rfl
  | some k =>
    simp only
    rw [← libraryPlacedHashes_eq]
    have hz : ∀ (l : List (Nat × Kore.Sentence)), (l.map (fun p => libKeyHash p.2)).zip l =
        l.map (fun p => (libKeyHash p.2, p)) := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hz, List.find?_map]
    have hp : ((fun (x : Nat × Nat × Kore.Sentence) => match x with
        | (h', (_, t)) => h' == strHash k && libKey? t == some k && decide (t = bare s)) ∘
          (fun p => (libKeyHash p.2, p))) =
        (fun (x : Nat × Kore.Sentence) => match x with
        | (_, t) => libKey? t == some k && decide (t = bare s)) := by
      funext ⟨i, t⟩
      simp only [Function.comp]
      cases ht : libKey? t with
      | none => simp
      | some k' =>
        by_cases e : k' = k
        · subst e; simp [libKeyHash, ht]
        · have e' : (k' == k) = false := by simpa using e
          simp [e']
    rw [hp, Option.map_map]
    split
    · rfl
    · rename_i hc
      rw [List.find?_eq_none.mpr]
      · rfl
      · intro ⟨i, t⟩ hm
        cases ht : libKey? t with
        | none => simp [ht]
        | some k' =>
          by_cases e : k' = k
          · subst e
            exact absurd (List.elem_iff.mpr (List.mem_filterMap.mpr ⟨(i, t), hm, ht⟩)) hc
          · simp [ht, e]

/-- `isLibrarySentence` is the content search's. -/
theorem isLibrarySentence_eq_search (s : Kore.Sentence) :
    isLibrarySentence s = (kBuiltinModuleSearch? s).isSome := by
  unfold isLibrarySentence; rw [kBuiltinModule?_eq_search]

end KCore.Parse
