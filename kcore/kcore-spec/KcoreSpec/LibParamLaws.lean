import KcoreSpec.LibAdmitted
import KcoreSpec.Collections
import KcoreSpec.RangeMapHooks

/-! # LibParamLaws
Ground-value laws for the twelve library collection parameters.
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

/-- The empty-no-value reading for Map and Set choice (t206-collection-order-choice/entry.toml:79–83). -/
def EmptyChoice (H : HookParams) : Prop :=
  H.app 192 [.map Srt.map []] = none ∧ H.app 193 [.set Srt.set []] = none

/-- The collection laws together with the empty-choice reading. -/
def ParamLaws (H : HookParams) : Prop := CollectionParamLaws H ∧ EmptyChoice H

end KCore
