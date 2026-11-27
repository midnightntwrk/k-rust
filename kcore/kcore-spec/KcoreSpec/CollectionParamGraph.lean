import KcoreSpec.LibParamLaws
import KcoreSpec.ParamSchema

/-! The collection laws in ΓDomains, at the library signatures and well-sorted arguments.
For a semantics `c.withHooks H` the law hypothesis is on `H`.
-/

set_option autoImplicit false

namespace KCore.CollectionParamGraph

open ML Faithful ParamSchema

variable {c : Semantics}

/-- The parameter that `libParams` supplies when the library signature is in use. -/
abbrev Declares (c : Semantics) (f : Sym) (args : List Srt) (result : Srt) : Prop :=
  c.lookupParam f = some { sig := ⟨f, args, result⟩ }

/-- The ground graph equation in Γ for one parameter application. -/
abbrev Graph (c : Semantics) (f : Sym) (vs : List GroundTerm) (answer : Option GroundTerm) : Prop :=
  Γ c (paramApp c f vs ≡ (match answer with | some v => den c v | none => ⊥))

private theorem graph_of_answer {f : Sym} {args : List Srt} {result : Srt} {vs : List GroundTerm}
    (decl : Declares c f args result) (hv : c.sortsOf vs = some args) {answer : Option GroundTerm}
    (ha : c.hooks.app f vs = answer) (hs : ∀ v ∈ answer, c.sortOf v = some result) :
    Graph c f vs answer := by
  let p : ParamSig := { sig := ⟨f, args, result⟩ }
  have hp : p ∈ c.params := by
    change c.lookupParam f = some p at decl
    rw [Semantics.lookupParam_eq] at decl
    exact List.mem_of_find?_eq_some decl
  have eqn := gamma_param c hp hv
  change Graph c f vs (c.paramVal f vs) at eqn
  have val : c.paramVal f vs = answer := by
    simp only [Semantics.paramVal, decl, Bool.false_eq_true, ↓reduceIte, ha]
    cases answer with
    | none => rfl
    | some v => exact filter_sorted (hs v rfl)
  rwa [val] at eqn

private theorem oneArg {v : GroundTerm} {s : Srt} (hv : c.sortOf v = some s) :
    c.sortsOf [v] = some [s] := sortsOf_eq_cons.mpr ⟨hv, rfl⟩

/-- Map difference denotes the canonical map of bindings absent from the second map. -/
theorem mapDifference (h : CollectionParamLaws c.hooks) (decl : Declares c 187 [Srt.map, Srt.map] Srt.map)
    {a b : Entries} (ha : c.sortOf (.map Srt.map a) = some Srt.map) (hb : c.sortOf (.map Srt.map b) = some Srt.map) :
    ∃ m, Graph c 187 [.map Srt.map a, .map Srt.map b] (some (.map Srt.map m)) ∧ Map.Canon m ∧
      ∀ k v, Map.find m k = some v ↔ Map.find a k = some v ∧ Map.find b k ≠ some v := by
  obtain ⟨ca, ea⟩ := entriesOK_of ha
  obtain ⟨m, answer, cm, hm⟩ := h.mapOps.difference a b ca (entriesOK_of hb).1
  have hs := sortOf_map_of (c := c) cm (by
    rintro ⟨k, v⟩ he
    exact ea _ (Map.mem_of_find ((hm k v).mp (Map.find_of_mem cm he)).1))
  exact ⟨m, graph_of_answer decl (Faithful.sortsOf_two ha hb) answer (by simpa using hs), cm, hm⟩

/-- Updating a Map denotes the canonical map in which the second map's bindings take precedence. -/
theorem updateMap (h : CollectionParamLaws c.hooks) (decl : Declares c 188 [Srt.map, Srt.map] Srt.map)
    {a b : Entries} (ha : c.sortOf (.map Srt.map a) = some Srt.map) (hb : c.sortOf (.map Srt.map b) = some Srt.map) :
    ∃ m, Graph c 188 [.map Srt.map a, .map Srt.map b] (some (.map Srt.map m)) ∧ Map.Canon m ∧
      ∀ k, Map.find m k = (Map.find b k).or (Map.find a k) := by
  obtain ⟨ca, ea⟩ := entriesOK_of ha
  obtain ⟨cb, eb⟩ := entriesOK_of hb
  obtain ⟨m, answer, cm, hm⟩ := h.mapOps.updateMap a b ca cb
  have hs := sortOf_map_of (c := c) cm (by
    rintro ⟨k, v⟩ he
    have hv := Map.find_of_mem cm he
    rw [hm k] at hv
    cases hbk : Map.find b k with
    | none => exact ea _ (Map.mem_of_find (by simpa [hbk] using hv))
    | some w =>
      have : w = v := by simpa [hbk] using hv
      subst v
      exact eb _ (Map.mem_of_find hbk))
  exact ⟨m, graph_of_answer decl (Faithful.sortsOf_two ha hb) answer (by simpa using hs), cm, hm⟩

/-- The literal strict-subset law compares the two sets of Map bindings. -/
theorem mapStrictSubset (h : CollectionParamLaws c.hooks) (decl : Declares c 191 [Srt.map, Srt.map] Srt.bool)
    {a b : Entries} (ha : c.sortOf (.map Srt.map a) = some Srt.map) (hb : c.sortOf (.map Srt.map b) = some Srt.map) :
    ∃ t, Graph c 191 [.map Srt.map a, .map Srt.map b] (some (bool t)) ∧
      (t = true ↔ a ⊆ b ∧ ¬ b ⊆ a) := by
  obtain ⟨t, answer, ht⟩ := h.mapOps.strictSubset a b (entriesOK_of ha).1 (entriesOK_of hb).1
  exact ⟨t, graph_of_answer decl (Faithful.sortsOf_two ha hb) answer (by simpa using rmS_sortOf_bool c t), ht⟩

/-- Choice on a nonempty Set denotes one of its members. -/
theorem setChoice (h : CollectionParamLaws c.hooks) (decl : Declares c 193 [Srt.set] Srt.kitem)
    {xs : List GroundTerm} (hs : c.sortOf (.set Srt.set xs) = some Srt.set) (hn : xs ≠ []) :
    ∃ x ∈ xs, Graph c 193 [.set Srt.set xs] (some x) := by
  obtain ⟨hc, he⟩ := setOK_of hs
  obtain ⟨x, hx, ha⟩ := h.choice.setChoice xs (elemsSorted_iff.mpr hc) hn
  exact ⟨x, hx, graph_of_answer decl (oneArg hs) ha (by simpa using he x hx)⟩

/-- Choice on a nonempty Map denotes a key. -/
theorem mapChoice (h : CollectionParamLaws c.hooks) (decl : Declares c 192 [Srt.map] Srt.kitem)
    {es : Entries} (hs : c.sortOf (.map Srt.map es) = some Srt.map) (hn : es ≠ []) :
    ∃ k ∈ es.map Prod.fst, Graph c 192 [.map Srt.map es] (some k) := by
  obtain ⟨hc, he⟩ := entriesOK_of hs
  obtain ⟨k, hk, ha⟩ := h.choice.mapChoice es hc hn
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hk
  exact ⟨e.1, hk, graph_of_answer decl (oneArg hs) ha (by simpa using (he e hm).1)⟩

/-- The empty-no-value reading supplies the empty Set equation. -/
theorem emptySetChoice (h : EmptyChoice c.hooks) (decl : Declares c 193 [Srt.set] Srt.kitem) :
    Graph c 193 [.set Srt.set []] none :=
  graph_of_answer decl (oneArg (sortOf_set_of .nil (by simp))) h.2 (by simp)

/-- The empty-no-value reading supplies the empty Map equation. -/
theorem emptyMapChoice (h : EmptyChoice c.hooks) (decl : Declares c 192 [Srt.map] Srt.kitem) :
    Graph c 192 [.map Srt.map []] none :=
  graph_of_answer decl (oneArg (sortOf_map_of rfl (by simp))) h.1 (by simp)

/-- Choice on a nonempty RangeMap denotes an injected integer in a covered interval. -/
theorem rangeMapChoice (h : CollectionParamLaws c.hooks)
    (decl : Declares c rmChoice [Srt.rangeMap] Srt.kitem)
    {es : Entries} (hs : c.sortOf (rmV es) = some Srt.rangeMap) (hn : es ≠ []) :
    ∃ i, Graph c rmChoice [rmV es] (some (kint i)) ∧
      ∃ a b v, (rangeT a b, v) ∈ es ∧ a ≤ i ∧ i < b := by
  obtain ⟨_, hc, he⟩ := (rmS_sortOf_map rfl).mp hs
  obtain ⟨i, ha, a, b, v, hm, hlo, hhi⟩ := h.choice.rangeMapChoice es hc hn
  obtain ⟨_, hargs⟩ := c.sortsOf_of_sortOf_ctor (ts := [kint a, kint b]) (f := rangeCtor) (he _ hm).1
  obtain ⟨_, _, hbound, _, _⟩ := sortsOf_cons.mp hargs
  obtain ⟨_, _, _, rfl⟩ := sortOf_inj.mp hbound
  have hv : c.sortOf (kint i) = some Srt.kitem := by
    rw [sortOf_kint c i a]
    exact hbound
  exact ⟨i, graph_of_answer decl (oneArg hs) ha (by simpa using hv), a, b, v, hm, hlo, hhi⟩

/-- The list equation preserves precisely the specified membership relation. -/
abbrev Lists (c : Semantics) (f : Sym) (arg : GroundTerm) (members : List GroundTerm) : Prop :=
  ∃ ys, Graph c f [arg] (some (.list Srt.list ys)) ∧ ∀ x, x ∈ ys ↔ x ∈ members

private theorem lists_of_members {f : Sym} {s : Srt} {v : GroundTerm} {members : List GroundTerm}
    (decl : Declares c f [s] Srt.list) (hs : c.sortOf v = some s)
    (hm : ListsMembers (c.hooks.app f [v]) members) (he : ∀ x ∈ members, c.sortOf x = some Srt.kitem) :
    Lists c f v members := by
  obtain ⟨ys, ha, hy⟩ := hm
  have hv := sortOf_list_of (fun x hx => he x ((hy x).mp hx))
  exact ⟨ys, graph_of_answer decl (oneArg hs) ha (by simpa using hv), hy⟩

/-- The Map key list denotes a list of all and only the keys. -/
theorem mapKeys (h : CollectionParamLaws c.hooks) (decl : Declares c 189 [Srt.map] Srt.list)
    {es : Entries} (hs : c.sortOf (.map Srt.map es) = some Srt.map) :
    Lists c 189 (.map Srt.map es) (es.map Prod.fst) := by
  obtain ⟨hc, he⟩ := entriesOK_of hs
  apply lists_of_members decl hs (h.lists.mapKeys es hc)
  intro x hx
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
  exact (he e hm).1

/-- The Map value list denotes a list of all and only the values. -/
theorem mapValues (h : CollectionParamLaws c.hooks) (decl : Declares c 190 [Srt.map] Srt.list)
    {es : Entries} (hs : c.sortOf (.map Srt.map es) = some Srt.map) :
    Lists c 190 (.map Srt.map es) (es.map Prod.snd) := by
  obtain ⟨hc, he⟩ := entriesOK_of hs
  apply lists_of_members decl hs (h.lists.mapValues es hc)
  intro x hx
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
  exact (he e hm).2

/-- The RangeMap key list denotes a list of its maximal ranges, injected into KItem. -/
theorem rangeMapKeys (h : CollectionParamLaws c.hooks) (decl : Declares c rmKeysList [Srt.rangeMap] Srt.list)
    (below : RangeBelow c) {es : Entries} (hs : c.sortOf (rmV es) = some Srt.rangeMap) :
    Lists c rmKeysList (rmV es) (es.map fun e => .inj Srt.range Srt.kitem e.1) := by
  obtain ⟨_, hc, he⟩ := (rmS_sortOf_map rfl).mp hs
  apply lists_of_members decl hs (h.lists.rangeMapKeys es hc)
  obtain ⟨ts, _, rfl, _⟩ := rmOK_of_value hc
  intro x hx
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
  have hk := (he e hm).1
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
  exact sortOf_inj.mpr ⟨below _ _ hk, rfl, hk, rfl⟩

/-- The RangeMap value list denotes a list with precisely its stored values. -/
theorem rangeMapValues (h : CollectionParamLaws c.hooks) (decl : Declares c rmValues [Srt.rangeMap] Srt.list)
    {es : Entries} (hs : c.sortOf (rmV es) = some Srt.rangeMap) :
    Lists c rmValues (rmV es) (es.map Prod.snd) := by
  obtain ⟨_, hc, he⟩ := (rmS_sortOf_map rfl).mp hs
  apply lists_of_members decl hs (h.lists.rangeMapValues es hc)
  intro x hx
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
  exact (he e hm).2

/-- Set2List denotes a permutation of the Set's elements. -/
theorem set2List (h : CollectionParamLaws c.hooks) (decl : Declares c 206 [Srt.set] Srt.list)
    {xs : List GroundTerm} (hs : c.sortOf (.set Srt.set xs) = some Srt.set) :
    ∃ ys, Graph c 206 [.set Srt.set xs] (some (.list Srt.list ys)) ∧ ys.Perm xs := by
  obtain ⟨hc, he⟩ := setOK_of hs
  obtain ⟨ys, ha, hp⟩ := h.conversions.set2List xs (elemsSorted_iff.mpr hc)
  have hv := sortOf_list_of (fun x hx => he x (hp.mem_iff.mp hx))
  exact ⟨ys, graph_of_answer decl (oneArg hs) ha (by simpa using hv), hp⟩

/-- List2Set denotes the canonical Set with precisely the List's members. -/
theorem list2Set (h : CollectionParamLaws c.hooks) (decl : Declares c 207 [Srt.list] Srt.set)
    {xs : List GroundTerm} (hs : c.sortOf (.list Srt.list xs) = some Srt.list) :
    ∃ ys, Graph c 207 [.list Srt.list xs] (some (.set Srt.set ys)) ∧
      Set.Canon ys ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  obtain ⟨ys, ha, hc, he⟩ := h.conversions.list2Set xs
  have hv := sortOf_set_of (elemsSorted_iff.mp hc) (fun x hx => listOK_of hs x ((he x).mp hx))
  exact ⟨ys, graph_of_answer decl (oneArg hs) ha (by simpa using hv), hc, he⟩

end KCore.CollectionParamGraph
