import KoreParser.Validity

/-! # The selected module's import scope in source order -/

namespace Kore

/-- Modules in the scope of the module at `root`, paired with their zero-based positions in the
original definition. Filtering the indexed source retains empty modules and source order. -/
def Definition.selectedModules (d : Definition) (root : Nat) : List (Module × Nat) :=
  let scope := d.scope root
  d.modules.zipIdx.filter fun (_, i) => i ∈ scope

/-- A sentence with its zero-based source coordinates. `fileIndex` counts sentences across all
modules of the original definition, as in validity diagnostics. -/
structure ScopedSentence where
  moduleIndex : Nat
  sentenceIndex : Nat
  fileIndex : Nat
  sentence : Sentence
  deriving Repr, DecidableEq

/-- The sentences in the selected scope, including import sentences, in original file order. -/
def Definition.selectedSentences (d : Definition) (root : Nat) : List ScopedSentence :=
  (d.selectedModules root).flatMap fun (m, i) =>
    let offset := d.offset i
    m.sentences.zipIdx.map fun (s, j) => ⟨i, j, offset + j, s⟩

/-- A finite path of zero or more resolved imports from `root`. Each step uses the same module
name resolution as validity checking, including for forward and cyclic imports. -/
inductive Definition.ImportPath (d : Definition) (root : Nat) : Nat → Prop where
  | refl : d.ImportPath root root
  | step {i j} : d.ImportPath root i → j ∈ d.importsOf i → d.ImportPath root j

namespace Definition

private theorem memD_iff {i : Nat} {xs : List Nat} : memD i xs = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [memD]
  | cons x xs ih => simp [memD, ih]

private theorem dedup_spec (xs : List Nat) :
    (dedup xs).Nodup ∧ ∀ i, i ∈ dedup xs ↔ i ∈ xs := by
  let add := fun (acc : List Nat) i => if memD i acc then acc else acc ++ [i]
  have fold (acc : List Nat) (h : acc.Nodup) :
      (xs.foldl add acc).Nodup ∧ ∀ i, i ∈ xs.foldl add acc ↔ i ∈ acc ∨ i ∈ xs := by
    induction xs generalizing acc with
    | nil => simpa using h
    | cons x xs ih =>
      rw [List.foldl_cons]
      by_cases hx : x ∈ acc
      · simp only [add, memD_iff.mpr hx, ↓reduceIte]
        obtain ⟨nd, mem⟩ := ih acc h
        exact ⟨nd, by grind⟩
      · have hfalse : memD x acc = false := Bool.eq_false_iff.mpr (mt memD_iff.mp hx)
        simp only [add, hfalse, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨nd, mem⟩ := ih (acc ++ [x]) (by simp [List.nodup_append, h]; grind)
        exact ⟨nd, by grind⟩
  simpa [dedup, add] using fold [] .nil

private theorem import_lt_length {d : Definition} {i j : Nat} (edge : j ∈ d.importsOf i) :
    j < d.modules.length := by
  unfold importsOf at edge
  split at edge
  · contradiction
  · obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp edge
    cases s <;> simp only [reduceCtorEq] at hs
    exact (List.findIdx?_eq_some_iff_getElem.mp hs).choose

/-- When the queue empties, every discovered module has been processed. A set containing the root
and closed under imports contains the endpoint of every import path. -/
private theorem complete_of_closed {d : Definition} {root : Nat} {seen : List Nat}
    (start : root ∈ seen) (closed : ∀ i ∈ seen, d.importsOf i ⊆ seen) :
    ∀ {j}, d.ImportPath root j → j ∈ seen := by
  intro j path
  induction path with
  | refl => exact start
  | step _ edge ih => exact closed _ ih edge

/-- The discovered list is the processed prefix followed by the queue. Each step moves the head
into that prefix and appends only fresh imports. Its length bound rules out exhausting the fuel
with a nonempty queue, even for a cyclic graph. -/
private theorem reach_spec (d : Definition) (root fuel : Nat) (done todo : List Nat)
    (budget : d.modules.length + 1 ≤ done.length + fuel)
    (unique : (done ++ todo).Nodup) (start : root ∈ done ++ todo)
    (sound : ∀ i ∈ done ++ todo, d.ImportPath root i)
    (closed : ∀ i ∈ done, d.importsOf i ⊆ done ++ todo) :
    ∀ j, j ∈ d.reach fuel todo (done ++ todo) ↔ d.ImportPath root j := by
  induction fuel generalizing done todo with
  | zero =>
    have sub : done ++ todo ⊆ root :: List.range d.modules.length := by
      intro i hi
      cases sound i hi with
      | refl => simp
      | step _ edge => exact List.mem_cons_of_mem _ (List.mem_range.mpr (import_lt_length edge))
    have bound := unique.length_le_of_subset sub
    have empty : todo = [] := by
      simp only [List.length_append, List.length_cons, List.length_range] at bound
      apply List.length_eq_zero_iff.mp
      omega
    subst todo
    simp only [List.append_nil] at *
    exact fun j => ⟨sound j, complete_of_closed start closed⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      simp only [List.append_nil] at *
      exact fun j => ⟨sound j, complete_of_closed start closed⟩
    | cons i todo =>
      let seen := done ++ i :: todo
      let fresh := dedup ((d.importsOf i).filter (!memD · seen))
      have fresh_mem (j) : j ∈ fresh ↔ j ∈ d.importsOf i ∧ j ∉ seen := by
        simp [fresh, (dedup_spec _).2, memD_iff, Bool.eq_false_iff]
      have same : (done ++ [i]) ++ (todo ++ fresh) = seen ++ fresh := by
        simp [seen, List.append_assoc]
      change ∀ j, j ∈ d.reach fuel (todo ++ fresh) (seen ++ fresh) ↔ _
      rw [← same]
      apply ih (done ++ [i]) (todo ++ fresh)
      · simpa [Nat.add_assoc, Nat.add_comm 1] using budget
      · rw [same, List.nodup_append]
        exact ⟨unique, (dedup_spec _).1, fun a ha b hb eq => (fresh_mem b |>.mp hb).2 (eq ▸ ha)⟩
      · rw [same]
        exact List.mem_append_left _ start
      · rw [same]
        intro j hj
        rcases List.mem_append.mp hj with h | h
        · exact sound j h
        · exact .step (sound i (by simp)) ((fresh_mem j).mp h).1
      · rw [same]
        intro j hj k hk
        rcases List.mem_append.mp hj with h | h
        · exact List.mem_append_left _ (closed j h hk)
        · obtain rfl := List.mem_singleton.mp h
          by_cases old : k ∈ seen
          · exact List.mem_append_left _ old
          · exact List.mem_append_right _ ((fresh_mem k).mpr ⟨hk, old⟩)

/-- The validity checker's computed scope is exactly reflexive, transitive import reachability. -/
theorem mem_scope_iff_importPath {d : Definition} {root j : Nat} :
    j ∈ d.scope root ↔ d.ImportPath root j := by
  apply reach_spec d root (d.modules.length + 1) [] [root] (by simp) (by simp) (by simp)
  · simp [ImportPath.refl]
  · simp

/-- A module belongs to the view exactly at its source position and on an import path. -/
theorem mem_selectedModules {d : Definition} {root i : Nat} {m : Module} :
    (m, i) ∈ d.selectedModules root ↔ d.modules[i]? = some m ∧ d.ImportPath root i := by
  simp [selectedModules, List.mk_mem_zipIdx_iff_getElem?, mem_scope_iff_importPath]

/-- The selected indices form a subsequence of the original module indices. -/
theorem selectedModuleIndices_sublist (d : Definition) (root : Nat) :
    ((d.selectedModules root).map Prod.snd).Sublist (List.range d.modules.length) := by
  unfold selectedModules
  simpa only [List.zipIdx_map_snd, List.range_eq_range'] using
    (List.filter_sublist (l := d.modules.zipIdx) (p := fun p => decide (p.2 ∈ d.scope root))).map Prod.snd

/-- Even at the join of a diamond, each reachable source module occurs exactly once. The count
is independent of which path witnesses reachability and how many other paths reach that index. -/
theorem count_selectedModuleIndex {d : Definition} {root i : Nat} {m : Module}
    (atIndex : d.modules[i]? = some m) (path : d.ImportPath root i) :
    ((d.selectedModules root).map Prod.snd).count i = 1 :=
  ((d.selectedModuleIndices_sublist root).nodup List.nodup_range).count_of_mem
    (List.mem_map.mpr ⟨(m, i), mem_selectedModules.mpr ⟨atIndex, path⟩, rfl⟩)

/-- Import paths compose. -/
theorem ImportPath.trans {d : Definition} {root i j : Nat} (first : d.ImportPath root i)
    (second : d.ImportPath i j) : d.ImportPath root j := by
  induction second with
  | refl => exact first
  | step _ edge ih => exact .step ih edge

/-- Every module selected by a transitive import is also selected by the importing module. -/
theorem selectedModules_subset_of_importPath {d : Definition} {root i : Nat}
    (path : d.ImportPath root i) : d.selectedModules i ⊆ d.selectedModules root := by
  rintro ⟨m, j⟩ h
  obtain ⟨atIndex, suffixPath⟩ := mem_selectedModules.mp h
  exact mem_selectedModules.mpr ⟨atIndex, path.trans suffixPath⟩

/-- A module with no resolved imports selects exactly itself, wherever it occurs in the file. -/
theorem selectedModules_of_no_imports {d : Definition} {root : Nat} {m : Module}
    (atRoot : d.modules[root]? = some m) (leaf : d.importsOf root = []) :
    d.selectedModules root = [(m, root)] := by
  have onlyRoot {j} (path : d.ImportPath root j) : j = root := by
    induction path with
    | refl => rfl
    | step _ edge ih => simp [ih, leaf] at edge
  have ordered := (d.selectedModuleIndices_sublist root).nodup List.nodup_range
  have unique : (d.selectedModules root).Nodup :=
    (List.pairwise_map.mp ordered).imp (fun h eq => h (congrArg Prod.snd eq))
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup unique (by simp)).mpr
  rintro ⟨n, j⟩
  rw [mem_selectedModules, List.mem_singleton]
  constructor
  · rintro ⟨hn, path⟩
    obtain rfl := onlyRoot path
    simp_all
  · rintro ⟨⟩
    exact ⟨atRoot, .refl⟩

/-- The selected sentence is exactly the original sentence at its module and local index.
Its file index includes the lengths of all earlier modules, including unreachable siblings. -/
theorem mem_selectedSentences {d : Definition} {root i j pos : Nat} {s : Sentence} :
    ⟨i, j, pos, s⟩ ∈ d.selectedSentences root ↔
      d.ImportPath root i ∧ pos = d.offset i + j ∧
        ∃ m, d.modules[i]? = some m ∧ m.sentences[j]? = some s := by
  constructor
  · intro h
    obtain ⟨⟨m, k⟩, hm, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨t, l⟩, ht, eq⟩ := List.mem_map.mp hs
    cases eq
    obtain ⟨atIndex, path⟩ := mem_selectedModules.mp hm
    exact ⟨path, rfl, m, atIndex, List.mk_mem_zipIdx_iff_getElem?.mp ht⟩
  · rintro ⟨path, rfl, m, atIndex, atSentence⟩
    exact List.mem_flatMap.mpr ⟨(m, i), mem_selectedModules.mpr ⟨atIndex, path⟩,
      List.mem_map.mpr ⟨(s, j), List.mk_mem_zipIdx_iff_getElem?.mpr atSentence, rfl⟩⟩

/-- A sibling with no import path from the root contributes no sentences. -/
theorem not_mem_selectedSentences_of_unreachable {d : Definition} {root i j pos : Nat}
    {s : Sentence} (unreachable : ¬d.ImportPath root i) :
    ⟨i, j, pos, s⟩ ∉ d.selectedSentences root :=
  fun h => unreachable (mem_selectedSentences.mp h).1

end Definition
end Kore
