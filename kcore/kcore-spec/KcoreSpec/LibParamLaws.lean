import KcoreSpec.LibAdmitted
import KcoreSpec.Collections
import KcoreSpec.RangeMapHooks

/-! # LibParamLaws
Ground-value laws for the twelve library collection parameters and the ruled domain of FLOAT.atan2.
The canonical carriers give equal collections a single representation.
-/

set_option autoImplicit false

namespace KCore

/-- The three binary Map parameters on canonical maps. -/
structure MapBindingLaws (H : HookParams) : Prop where
  /-- Pair difference retains a binding exactly when the second map lacks that pair (domains.md:302–312). -/
  difference : ∀ a b, Map.Canon a → Map.Canon b →
    ∃ m, H.app 187 [.map Srt.map a, .map Srt.map b] = some (.map Srt.map m) ∧ Map.Canon m ∧
      ∀ k v, Map.find m k = some v ↔ Map.find a k = some v ∧ Map.find b k ≠ some v
  /-- Updating gives the second map's binding precedence at each key (domains.md:314–324). -/
  updateMap : ∀ a b, Map.Canon a → Map.Canon b →
    ∃ m, H.app 188 [.map Srt.map a, .map Srt.map b] = some (.map Srt.map m) ∧ Map.Canon m ∧
      ∀ k, Map.find m k = (Map.find b k).or (Map.find a k)
  /-- The literal strict-subset sentence for `<=Map` compares sets of bindings (domains.md:376–383). -/
  strictSubset : ∀ a b, Map.Canon a → Map.Canon b →
    ∃ t, H.app 191 [.map Srt.map a, .map Srt.map b] = some (bool t) ∧
      (t = true ↔ a ⊆ b ∧ ¬ b ⊆ a)

/-- Every non-empty collection supplies a member of its domain. -/
structure CollectionMemberLaws (H : HookParams) : Prop where
  /-- Set choice returns an element (domains.md:797–804). -/
  setChoice : ∀ xs, Set.Canon xs → xs ≠ [] → ∃ x ∈ xs, H.app 193 [.set Srt.set xs] = some x
  /-- Map choice returns a key (domains.md:386–393). -/
  mapChoice : ∀ es, Map.Canon es → es ≠ [] →
    ∃ k ∈ es.map Prod.fst, H.app 192 [.map Srt.map es] = some k
  /-- RangeMap choice returns a KItem integer in a half-open interval (domains.md:471–477,498–500,674–682). -/
  rangeMapChoice : ∀ es, rangesOK es = true → es ≠ [] →
    ∃ i, H.app 372 [rmV es] = some (kint i) ∧
      ∃ a b v, (rangeT a b, v) ∈ es ∧ a ≤ i ∧ i < b

/-- A list of all members specified by a projection, with membership as its only constraint. -/
def ListsMembers (answer : Option GroundTerm) (members : List GroundTerm) : Prop :=
  ∃ ys, answer = some (.list Srt.list ys) ∧ ∀ x, x ∈ ys ↔ x ∈ members

/-- The four key and value list parameters. -/
structure CollectionListLaws (H : HookParams) : Prop where
  /-- The list contains all and only the Map's keys (domains.md:344–349). -/
  mapKeys : ∀ es, Map.Canon es → ListsMembers (H.app 189 [.map Srt.map es]) (es.map Prod.fst)
  /-- The list contains all and only the Map's values (domains.md:360–365). -/
  mapValues : ∀ es, Map.Canon es → ListsMembers (H.app 190 [.map Srt.map es]) (es.map Prod.snd)
  /-- The keys listed are the maximal ranges, injected into KItem (domains.md:498–500,628–634). -/
  rangeMapKeys : ∀ es, rangesOK es = true → ListsMembers (H.app 373 [rmV es])
    (es.map fun e => .inj Srt.range Srt.kitem e.1)
  /-- The list contains all and only the values on those ranges (domains.md:646–652). -/
  rangeMapValues : ∀ es, rangesOK es = true → ListsMembers (H.app 374 [rmV es]) (es.map Prod.snd)

/-- The conversions between the builtin Set and List sorts. -/
structure SetListConversionLaws (H : HookParams) : Prop where
  /-- Set2List enumerates the distinct elements in some order (domains.md:1050–1061). -/
  set2List : ∀ xs, Set.Canon xs →
    ∃ ys, H.app 206 [.set Srt.set xs] = some (.list Srt.list ys) ∧ ys.Perm xs
  /-- List2Set gives a canonical set with exactly the input members (domains.md:1064–1070). -/
  list2Set : ∀ xs, ∃ ys, H.app 207 [.list Srt.list xs] = some (.set Srt.set ys) ∧
    Set.Canon ys ∧ ∀ x, x ∈ ys ↔ x ∈ xs

/-- The library text's laws at the twelve collection parameter symbols. -/
structure CollectionParamLaws (H : HookParams) : Prop where
  /-- Binary Map operations (domains.md:302–324,376–383). -/
  mapOps : MapBindingLaws H
  /-- Member choice (domains.md:386–393,674–682,797–804). -/
  choice : CollectionMemberLaws H
  /-- Key and value lists (domains.md:344–365,628–652). -/
  lists : CollectionListLaws H
  /-- Set and List conversions (domains.md:1050–1070). -/
  conversions : SetListConversionLaws H

/-- The empty-no-value reading for Map and Set choice (t206-collection-order-choice/entry.toml:67–71). -/
def EmptyChoice (H : HookParams) : Prop :=
  H.app 192 [.map Srt.map []] = none ∧ H.app 193 [.set Srt.set []] = none

/-- The collection laws together with the empty-choice reading. -/
def ParamLaws (H : HookParams) : Prop := CollectionParamLaws H ∧ EmptyChoice H

private def mapDifference (a b : Entries) : Entries :=
  a.filter fun e => decide (Map.find b e.1 ≠ some e.2)

private def mapOverride (a b : Entries) : Entries :=
  b.foldr (fun e m => insertE e.1 e.2 m) a

private theorem mapOverride_spec (a : Entries) (ha : Map.Canon a) (b : Entries) :
    Map.Canon (mapOverride a b) ∧
    ∀ k, Map.find (mapOverride a b) k = (Map.find b k).or (Map.find a k) := by
  induction b with
  | nil => exact ⟨ha, fun _ => rfl⟩
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    refine ⟨Map.insert_canon ih.1, fun x => ?_⟩
    change Map.find (insertE k v (mapOverride a es)) x = _
    rw [Map.find_insert, Map.find_cons, ih.2]
    by_cases h : x = k <;> simp [h]

private def bindingSubset (a b : Entries) : Bool := a.all fun e => decide (e ∈ b)

private theorem bindingSubset_iff (a b : Entries) : bindingSubset a b = true ↔ a ⊆ b := by
  change (a.all fun e => decide (e ∈ b)) = true ↔ ∀ ⦃e⦄, e ∈ a → e ∈ b
  simp only [List.all_eq_true, decide_eq_true_eq]

/-- A consistency witness only. No default mode reads it or uses it to choose a member for any answer. -/
def collectionWitness : HookParams where
  app f vs := match f, vs with
    | 187, [.map Srt.map a, .map Srt.map b] => some (.map Srt.map (mapDifference a b))
    | 188, [.map Srt.map a, .map Srt.map b] => some (.map Srt.map (mapOverride a b))
    | 189, [.map Srt.map es] => some (.list Srt.list (es.map Prod.fst))
    | 190, [.map Srt.map es] => some (.list Srt.list (es.map Prod.snd))
    | 191, [.map Srt.map a, .map Srt.map b] => some (bool (bindingSubset a b && !bindingSubset b a))
    | 192, [.map Srt.map es] => es.head?.map Prod.fst
    | 193, [.set Srt.set xs] => xs.head?
    | 206, [.set Srt.set xs] => some (.list Srt.list xs)
    | 207, [.list Srt.list xs] => some (.set Srt.set (unionS xs []))
    | rmChoice, [.map Srt.rangeMap es] =>
      es.head?.bind fun e => (asRange e.1).map fun ab => kint ab.1
    | rmKeysList, [.map Srt.rangeMap es] =>
      some (.list Srt.list (es.map fun e => .inj Srt.range Srt.kitem e.1))
    | rmValues, [.map Srt.rangeMap es] => some (.list Srt.list (es.map Prod.snd))
    | _, _ => HookParams.lib.app f vs

private theorem mapBindingLaws_witness : MapBindingLaws collectionWitness where
  difference a b ha _ := by
    have hc : Map.Canon (mapDifference a b) := sorted_sublist (List.filter_sublist ..) ha
    refine ⟨_, rfl, hc, fun k v => ?_⟩
    rw [Map.find_iff_mem hc, Map.find_iff_mem ha]
    simp [mapDifference]
  updateMap a b ha _ := ⟨_, rfl, mapOverride_spec a ha b⟩
  strictSubset a b _ _ := by
    refine ⟨_, rfl, ?_⟩
    simp [Bool.eq_false_iff, bindingSubset_iff]

private theorem collectionMemberLaws_witness : CollectionMemberLaws collectionWitness where
  setChoice xs _ hn := by
    rcases xs with _ | ⟨x, xs⟩
    · exact (hn rfl).elim
    exact ⟨x, List.mem_cons_self .., rfl⟩
  mapChoice es _ hn := by
    rcases es with _ | ⟨e, es⟩
    · exact (hn rfl).elim
    exact ⟨e.1, List.mem_cons_self .., rfl⟩
  rangeMapChoice es hc hn := by
    rcases es with _ | ⟨⟨k, v⟩, es⟩
    · exact (hn rfl).elim
    have hh := rangesOK_head hc
    cases hk : asRange k with
    | none => simp [hk] at hh
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨he, hlt⟩ := asRange_some hk
      refine ⟨a, ?_, a, b, v, he ▸ List.mem_cons_self .., Int.le_refl _, hlt⟩
      change (asRange k).map _ = _
      rw [hk]
      rfl

private theorem listsMembers_self (xs : List GroundTerm) : ListsMembers (some (.list Srt.list xs)) xs :=
  ⟨xs, rfl, fun _ => Iff.rfl⟩

/-- All twelve collection laws and the two empty-choice equations hold for the witness. -/
theorem paramLaws_witness : ParamLaws collectionWitness := by
  refine ⟨⟨mapBindingLaws_witness, collectionMemberLaws_witness, ?_, ?_⟩, ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ _ => listsMembers_self _, fun _ _ => listsMembers_self _,
           fun _ _ => listsMembers_self _, fun _ _ => listsMembers_self _⟩
  · refine ⟨fun xs _ => ⟨xs, rfl, List.Perm.refl _⟩, fun xs => ?_⟩
    exact ⟨unionS xs [], rfl, Set.union_canon (b := []) rfl, fun x => by simp [Set.mem_union]⟩

/-- There is an interpretation satisfying the collection parameter laws and the empty-choice reading. -/
theorem exists_paramLaws : ∃ H, ParamLaws H := ⟨collectionWitness, paramLaws_witness⟩

/-- On a singleton Set, choice must return its sole member. The everywhere-undefined interpretation fails here. -/
theorem not_collectionParamLaws_none : ¬ CollectionParamLaws HookParams.none := by
  intro h
  obtain ⟨_, _, hchoice⟩ := h.choice.setChoice [kint 0] rfl (by simp)
  cases hchoice

/-- The ordinate is the first argument of FLOAT.atan2 (t532). At (+0, x) for positive
finite x in the same format, the angle is zero and either zero encoding is allowed. -/
def Atan2OrdinateFirst (H : HookParams) : Prop :=
  ∀ p e b, KFloat.ok p e b = true →
    (asDatum (.dv Srt.float (.float p e b))).any (fun u => u matches .finite .positive ..) = true →
    let zero := GroundTerm.dv Srt.float (.float p e 0)
    let answer := H.app 249 [zero, .dv Srt.float (.float p e b)]
    answer = some zero ∨ answer = some (.dv Srt.float (.float p e (2 ^ (p - 1 + e))))

end KCore
