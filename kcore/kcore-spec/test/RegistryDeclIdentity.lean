import KcoreSpec.Spec
import KcoreSpec.ParseHash
import KcoreSpec.ModelCarrier
import KcoreSpec.LibEv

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

/-- Giving the registry number and the own number the same spelling violates the model’s sort-name check. -/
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

/-- A plain declaration contributes no fixed operation to the text's hook specification. -/
theorem noHookOf_unhooked {d : Spec.SymDecl} (h : Spec.hookAttr? d.attrs = none) :
    Spec.hookOf? d = none := by
  cases hp : d.params.isEmpty <;> simp [Spec.hookOf?, hp, h]

/-- The canonical-spelling premise of a library certificate fails exactly at the
part relevant to a shadowed symbol: the canonical spelling belongs to the text. -/
theorem displaced_symbol {c : Semantics} {f : Sym} (hf : f < nRegSyms)
    (h : regSymNames.getD f "" ∈ c.symNames) :
    c.symName f ≠ regSymNames.getD f "" := by
  simpa only [Semantics.symName, if_pos hf] using registrySpelling_ne_own _ _ h

/-- At a shadowed sort the registry's sort pattern differs from the text's sort pattern. -/
theorem displaced_sort {c : Semantics} {s : Srt} (hs : s < nRegSorts)
    (h : regSortNames.getD s "" ∈ c.sortNames) :
    c.sortName s ≠ regSortNames.getD s "" := by
  simpa only [Semantics.sortName, if_pos hs] using registrySpelling_ne_own _ _ h

/-- Even a nullary library application cannot match the head owned by the text. -/
theorem certificate_displaced_app {c : Semantics} {f : Sym} (hf : f < nRegSyms)
    (ho : regSymNames.getD f "" ∈ c.symNames) :
    LibEv.koreR c.registryNames [] (.app f []) ≠ KoreAML.ap (regSymNames.getD f "") [] := by
  intro he
  apply displaced_symbol hf ho
  rw [LibEv.symName_reg c hf]
  exact congrArg (fun p : Kore.Pattern => match p with
    | .app head _ _ => head.ident.name
    | _ => "") he

/-- A library literal and an own literal with identical text have distinct rendered sorts. -/
theorem certificate_displaced_dv {c : Semantics} {s : Srt} (hs : s < nRegSorts)
    (ho : regSortNames.getD s "" ∈ c.sortNames) (lit : Lit) :
    LibEv.koreR c.registryNames [] (.dv s lit) ≠ KoreAML.dv (regSortNames.getD s "") lit.text := by
  intro he
  apply displaced_sort hs ho
  apply Faithful.srt_inj
  change srtOf c s = _
  rw [LibEv.srtOf_reg c hs]
  exact congrArg (fun p : Kore.Pattern => match p with
    | .dv sort _ => sort
    | _ => KoreAML.R) he

/-- A requirement still tests registry true when the text owns the name Bool. -/
example (c : Semantics) (h : "Bool" ∈ c.sortNames) (S : Kore.KSort) (r : Kore.Pattern) :
    reqPat c S (some r) ≠ .equals (KoreAML.srt "Bool") S r (KoreAML.dv "Bool" "true") := by
  intro he
  apply displaced_sort (s := Srt.bool) (by decide) h
  apply Faithful.srt_inj
  exact congrArg (fun p : Kore.Pattern => match p with
    | .equals b _ _ _ => b
    | _ => KoreAML.R) he

end KCore.RegistryDeclIdentity
