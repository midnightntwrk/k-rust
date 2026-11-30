import KcoreSpec.ScopedDeclarations

/-! Reading an import-free module through its selected declarations and settled sentences. -/

set_option autoImplicit false

namespace KCore.Parse

/-- A scoped success carries the actual declaration names and translated signature items.
A scoped failure carries a first refusal for the reader and the remaining refusals for the
account. Other module shapes are left to the configured reader. -/
def readSingleton? (k : Kore.Definition) :
    Option (Except (Refusal × List Refusal) (DeclarationRead (selectedText k 0))) :=
  match importFreeSingleton? k with
  | some m => some <| do
    let () ← (Kore.valid k).mapError fun v => (validityRefusal k v, [])
    let text := selectedText k 0
    match scanDeclarations k m with
    | r :: rs => throw (r, rs)
    | [] =>
      let names := DeclarationNames.ofText text
      let items := declarationItems text
      if h : declarationsInScope names items && declarationsInScope names (declarationLawItems text) then
        return ⟨names, items, rfl, rfl, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
      else throw (⟨none, m.name.ident.name, .unaccounted, "premise outside the selected declarations"⟩, [])
  | none => none

/-- A read with a configured executable semantics or a configuration-free declaration theory. -/
inductive ReadResult (k : Kore.Definition) where
  | configured (d : Definition)
  | declarations (d : DeclarationRead (selectedText k 0))

/-- The common reader for consumers of both kinds of definition. The configured branch uses
the original scan, finish and function-bound diagnostic. -/
def readDefinition (k : Kore.Definition) : Except Refusal (ReadResult k) :=
  match readSingleton? k with
  | some result => (result.mapError Prod.fst).map .declarations
  | none => (parse k).map .configured

/-- On a matching physical prefix both successful reads and refusals are exactly the
configured reader's. This includes the function-bound check on a finish failure. -/
theorem readDefinition_of_samePrelude {k : Kore.Definition} (pre : SamePrelude k.modules.dropLast preludeModules) :
    readDefinition k = (parse k).map .configured := by
  have positive : 0 < preludeModules.length := by decide +kernel
  have route : importFreeSingleton? k = none := by
    unfold importFreeSingleton?
    split
    · rename_i m singleton
      have empty : preludeModules.length = 0 := by simpa [singleton] using pre.1.symm
      omega
    · rfl
  simp only [readDefinition, readSingleton?, route]

theorem readDefinition_of_prelude {k : Kore.Definition} (pre : k.modules.dropLast = preludeModules) :
    readDefinition k = (parse k).map .configured :=
  readDefinition_of_samePrelude (pre ▸ samePrelude_refl _)

/-- The configured path may pass the original text to its diagnostics and ties: after a
successful parse, projecting to the selected modules gives exactly that text. -/
theorem selectedText_of_parse {k : Kore.Definition} {d : Definition} (read : parse k = .ok d) :
    selectedText k (k.modules.length - 1) = k := by
  have full : prefixInScope k = true := by
    cases hs : prefixInScope k with
    | true => rfl
    | false =>
      have valid := parse_valid read
      cases last : k.modules.getLast? <;> by_cases pre : SamePrelude k.modules.dropLast preludeModules <;>
        simp [parse, valid, last, pre, hs] at read
  have allModules : k.selectedModules (k.modules.length - 1) = k.modules.zipIdx := by
    apply List.filter_eq_self.mpr
    rintro ⟨m, i⟩ hi
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)
    apply decide_eq_true
    apply Kore.Definition.mem_scope_iff_importPath.mpr
    by_cases earlier : i < k.modules.length - 1
    · exact (prefixInScope_iff k).mp full i earlier
    · have last : i = k.modules.length - 1 := by omega
      rw [last]
      exact .refl
  simp only [selectedText, allModules, List.zipIdx_map_fst]

/-- Both representations give the original validity diagnostic, ahead of any scoped refusal. -/
theorem readDefinition_of_invalid {k : Kore.Definition} {v : Kore.Violation} (hv : Kore.valid k = .error v) :
    readDefinition k = .error (validityRefusal k v) := by
  cases route : importFreeSingleton? k <;>
    simp [readDefinition, readSingleton?, route, parse, hv, Except.mapError, Except.map, Bind.bind, Except.bind]

theorem readDefinition_valid {k : Kore.Definition} {d : ReadResult k} (h : readDefinition k = .ok d) :
    Kore.valid k = .ok () := by
  cases hv : Kore.valid k with
  | ok => rfl
  | error v => rw [readDefinition_of_invalid hv] at h; contradiction

end KCore.Parse
