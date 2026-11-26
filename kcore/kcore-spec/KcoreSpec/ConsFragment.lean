import KcoreSpec.ModelSatOff
import KcoreSpec.Spec
import KcoreSpec.TieCons

set_option autoImplicit false

namespace KCore.Faithful

open ML

/-- A written constructor or subsort sentence has a constructor certificate, and its
translation with the text's declarations and aliases is the pattern that certificate proves. -/
def consImageB (c : Semantics) (k : Kore.Definition) (ad : KoreAML.AxiomDecl) : Bool :=
  tieConsB c ad.ax && decide ((Spec.axiomItem k ad).pat = (KoreAML.trAxiom [] [] ad).pat)

/-- The actual images of the kept sentences accepted by `consImageB`, together with
definedness at every variable and domain-value arity at every literal spelling. -/
def consFragment (c : Semantics) (k : Kore.Definition) : Premises KoreAML.Sym :=
  KoreAML.itemsPremises (((Spec.keptAxioms k).filter (consImageB c k)).map (Spec.axiomItem k)) ∪
    KoreAML.dvArityAll

namespace Model

/-- The value model at its own step satisfies the core theory and the checked text fragment
together, under the semantic hypotheses of `sat_off_nil`. For the need for determinism in
the core model, see `FnDetWitness.not_consistent` and `consistent_needs_fnDet` in
`test/FnSolvesDet.lean`. -/
theorem sat_consFragment {c : Semantics} (k : Kore.Definition) (h : c.coreOKEx = true)
    (hd : FnDet c) (hs : FnSolves c) (hp : ClausePreDecided c) (hq : ClausePostDecided c)
    (hl : OpenLaws c) :
    stdI_T c (StepV c) ⊧ᴵP ((Γc c ∪ Γstep c) ∪ consFragment c k) := by
  have hcore := sat_off_nil h hd hs hp hq hl
  have hΓ : stdI_T c (StepV c) ⊧ᴵP Γ c := fun φ hφ => hcore φ (.inl (.inl hφ))
  haveI : OvlOK c := ovlOK_of_coreEx h
  rintro φ (hφ | ((⟨it, hit, rfl⟩ | ⟨x, rfl⟩) | ⟨lit, rfl⟩))
  · exact hcore φ hφ
  · obtain ⟨ad, had, rfl⟩ := List.mem_map.mp hit
    have hcheck := (List.mem_filter.mp had).2
    simp only [consImageB, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rw [hcheck.2]
    exact tieCons_entailed hcheck.1 ad.index ad.module hΓ
  · exact AtT.model_sat_definedness c x
  · exact AtT.sat_dvArity lit

end Model

end KCore.Faithful
