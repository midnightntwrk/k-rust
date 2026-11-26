import KcoreSpec.FaithfulCollPat

set_option autoImplicit false

namespace KCore.CellCollection
open ML Faithful

/-- At a shared cell, idempotent union refutes the atom item. Only the local
singleton graph at the instance is needed, independently of the injection model. -/
theorem not_setElemAtom_of_shared_instance {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I) {c : Semantics} {k : CollSig}
    {a x : M} (ha : InS I (c.sortName k.key) a) (hx : InS I (c.sortName k.sort) x)
    (he : SymE I (c.symName k.elem) [a] x) (hu : ¬ I.evalSymb (.symbol (c.symName k.unit)) x)
    (shared : SymE I (c.symName k.concat) [x, x] x) : ¬ (I ⊧ᴵ setElemAtomAx c k) := by
  intro atom
  let args := [a, a, x]
  have atSingleton := atom (listVal args) x
  unfold setElemAtomAx at atSingleton
  dsimp only at atSingleton
  have applyAtom := KoreAML.interp_guarded atSingleton (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact guard_at hD (s := k.key) ha _
    · exact guard_at hD (s := k.key) ha _
    · exact guard_at hD (s := k.sort) hx _)
  have result := applyAtom ((KoreAML.interp_defined hD).mpr ⟨x, by
    rw [interpret_conj]
    exact ⟨(interp_symList _ _ [a] (.cons (ev_list args 2) .nil) x).mpr he,
      (interp_concatItem _ _ (ev_list args 1) (ev_list args 3) x).mpr ⟨x, he, shared⟩⟩⟩)
  rw [interpret_conj, KoreAML.interp_equal hD, KoreAML.interp_equal hD] at result
  exact hu ((result.2 x).mp rfl)

/-- If a concatenation is the unit, each of its two arguments is the unit. -/
private theorem split_unit {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : KoreAML.DefOK I) {c : Semantics} {k : CollSig} (split : I ⊧ᴵ setUnitSplitAx c k)
    {l r u : M} (hl : InS I (c.sortName k.sort) l) (hr : InS I (c.sortName k.sort) r)
    (hu : I.evalSymb (.symbol (c.symName k.unit)) u) (cat : SymE I (c.symName k.concat) [l,r] u) :
    I.evalSymb (.symbol (c.symName k.unit)) l ∧ I.evalSymb (.symbol (c.symName k.unit)) r := by
  let args := [l,r]
  have atPair := split (listVal args) u
  unfold setUnitSplitAx at atPair
  have applySplit := KoreAML.interp_guarded atPair (fun p hp => by
    rcases mem_two hp with rfl | rfl
    · exact guard_at hD (s := k.sort) hl _
    · exact guard_at hD (s := k.sort) hr _)
  have both := applySplit ((KoreAML.interp_defined hD).mpr ⟨u, by
    rw [interpret_conj]
    exact ⟨hu, (interp_symList _ _ [l,r] (.cons (ev_list args 1) (.cons (ev_list args 2) .nil)) u).mpr cat⟩⟩)
  rw [interpret_conj, KoreAML.interp_equal hD, KoreAML.interp_equal hD] at both
  exact ⟨(both.1 l).mp rfl, (both.2 r).mp rfl⟩

/-- For the singleton x, the equal unions x ∪ ∅ and x ∪ x satisfy the
decomposition antecedent under dedup. In either disjunct the remainder ∅
would have to be a union with the nonempty x as one operand. -/
theorem not_setDecomp_of_shared_instance {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I) {c : Semantics} {k : CollSig}
    (split : I ⊧ᴵ setUnitSplitAx c k) {a x u : M} (ha : InS I (c.sortName k.key) a)
    (hx : InS I (c.sortName k.sort) x) (hus : InS I (c.sortName k.sort) u)
    (he : SymE I (c.symName k.elem) [a] x) (hu : I.evalSymb (.symbol (c.symName k.unit)) u)
    (hne : ¬ I.evalSymb (.symbol (c.symName k.unit)) x)
    (rightUnit : SymE I (c.symName k.concat) [x,u] x)
    (shared : SymE I (c.symName k.concat) [x,x] x) : ¬ (I ⊧ᴵ setDecompAx c k) := by
  intro decomp
  let args := [a,u,x,x]
  have atPair := decomp (listVal args) u
  unfold setDecompAx at atPair
  have applyDecomp := KoreAML.interp_guarded atPair (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact guard_at hD (s := k.key) ha _
    · exact guard_at hD (s := k.sort) hus _
    · exact guard_at hD (s := k.sort) hx _
    · exact guard_at hD (s := k.sort) hx _)
  have casesOfUnion := applyDecomp ((KoreAML.interp_defined hD).mpr ⟨x, by
    rw [interpret_conj]
    exact ⟨(interp_concatItem _ _ (ev_list args 1) (ev_list args 2) x).mpr ⟨x, he, rightUnit⟩,
      (interp_symList _ _ [x,x] (.cons (ev_list args 3) (.cons (ev_list args 4) .nil)) x).mpr shared⟩⟩)
  rw [interpret_disj, KoreAML.interp_sExists, KoreAML.interp_sExists] at casesOfUnion
  rcases casesOfUnion with ⟨y, hsort, eqs⟩ | ⟨y, hsort, eqs⟩
  all_goals
    change (_ : KoreAML.P).interpret I (listValAt args 5 y) u at eqs hsort
    rw [KoreAML.interp_member hD] at hsort
    have hy : InS I (c.sortName k.sort) y := (inS_iff _).mp hsort
    rw [interpret_conj, KoreAML.interp_equal hD, KoreAML.interp_equal hD] at eqs
    have rest := (eqs.2 u).mp ((ev_listAt args 5 y (j := 2) (by decide) u).mpr rfl)
  · have cat := (interp_symList _ _ [y,x] (.cons (ev_listAt_self args 5 y)
        (.cons (ev_listAt args 5 y (j := 4) (by decide)) .nil)) u).mp rest
    exact hne (split_unit hD split hy hx hu cat).2
  · have cat := (interp_symList _ _ [x,y] (.cons (ev_listAt args 5 y (j := 3) (by decide))
        (.cons (ev_listAt_self args 5 y) .nil)) u).mp rest
    exact hne (split_unit hD split hx hy hu cat).1

end KCore.CellCollection
