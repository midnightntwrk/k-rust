import KcoreSpec.ParseHash
import KcoreSpec.ModelCarrier

set_option autoImplicit false

namespace KCore.RegistryDeclIdentity

open Parse

/-- For a keyed sentence the reader finds a library module exactly when the key survives removal of source and location and the remaining sentence occurs in the library.
For a sort or symbol declaration the key is its name, and the remaining sentence includes its signature and attributes. -/
theorem librarySentence_iff {s : Kore.Sentence} {key : String} (hs : libKey? s = some key) :
    isLibrarySentence s = true ↔
      libKey? (bare s) = some key ∧ ∃ i, (i, bare s) ∈ libraryPlaced := by
  rw [isLibrarySentence_eq_search]
  unfold kBuiltinModuleSearch?
  rw [hs]
  dsimp only
  split
  · simp only [Option.isSome_map, List.find?_isSome, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, t⟩, hm, hk, rfl⟩
      exact ⟨hk, i, hm⟩
    · rintro ⟨hk, i, hm⟩
      exact ⟨(i, bare s), hm, hk, rfl⟩
  · rename_i absent
    constructor
    · intro h
      cases h
    · rintro ⟨hk, i, hm⟩
      exact False.elim (absent (List.elem_iff.mpr (List.mem_filterMap.mpr ⟨(i, bare s), hm, hk⟩)))

open Faithful Faithful.Model

/-- Keeping the text's spelling at a fresh sort number would violate the model's sort-name check. -/
theorem sortName_collision {c : Semantics} {registry own : Srt}
    (hr : registry < nRegSorts) (ho : nRegSorts ≤ own)
    (hb : own < nRegSorts + c.sortNames.length) (hn : c.sortName registry = c.sortName own) :
    ¬ NamesApartK c := by
  intro apart
  have rb := Nat.lt_of_lt_of_le hr (Nat.le_add_right nRegSorts c.sortNames.length)
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr ho))
    (apart.2.2 registry (List.mem_range.mpr rb) own (List.mem_range.mpr hb) hn)

/-- A text constructor with the spelling of an interpreted hook must have that hook's entire signature under the model's symbol-name check. -/
theorem ctorSig_eq_hook_of_name_eq {c : Semantics} (apart : NamesApartK c) {ctor hook : CtorSig}
    (hc : ctor ∈ c.ctorSigs) (hh : hook ∈ hookSigs) (hn : c.symName ctor.name = c.symName hook.name) :
    ctor = hook := by
  apply apart.1 ctor _ hook _ hn <;> simp only [kernelSyms, List.mem_append]
  · exact .inl (.inl (.inl (.inl hc)))
  · exact .inl (.inr hh)

end KCore.RegistryDeclIdentity
