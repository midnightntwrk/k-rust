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

end KCore.CellCollection
