import KcoreSpec.ConsComposite

set_option autoImplicit false

namespace KCore.ConsEntail
open ML Faithful

/-- Direct one-value premises along the path, with a t399 triangle for each composition. -/
def pathPremises (A N : String) : List String → List KoreAML.P
  | [] => funPremises N (.inj A)
  | B :: bs => funPremises B (.inj A) ++ pathPremises B N bs ++ cohPremises A B N

variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

private theorem pathValue (hD : KoreAML.DefOK I) {N : String} :
    ∀ (via : List String) {A : String}, (∀ p ∈ pathPremises A N via, I ⊧ᴵ p) →
      ∀ {x : M}, InS I A x → ∃ y, InS I N y ∧ ∀ m, GS I N (.inj A) [x] m ↔ m = y
  | [], _, h, _, hx => injectionValue hD h hx
  | B :: bs, A, h, x, hx => by
    obtain ⟨b, hb, hab⟩ := injectionValue (B := B) hD
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp))) hx
    obtain ⟨y, hy, hby⟩ := pathValue hD bs
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp))) hb
    refine ⟨y, hy, fun m => ?_⟩
    rw [triangleAt (B := B) hD (fun p hp => h p (List.mem_append_right _ hp)) hx]
    simpa only [hab, exists_eq_left] using hby m

/-- The path entails the actual sorted one-value premise. It can therefore supply that
premise to Fun, t399 injectivity, or t401 apartness of the composite injection. -/
theorem pathFunPrem_entailed (hD : KoreAML.DefOK I) {A N : String} {via : List String}
    (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) (hn : I ⊧ᴵ sortConstPat N)
    (h : ∀ p ∈ pathPremises A N via, I ⊧ᴵ p) : I ⊧ᴵ funPrem N (.inj A) := by
  obtain ⟨σ, hσ, hsσ⟩ := sortOf hD hn
  intro e m
  change (KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨3⟩ : EVar) ∈∈ KoreAML.inhOf (KoreAML.Cons.sortP A)] ⇒
    (KoreAML.sExists ⟨2⟩ (KoreAML.Cons.sortP N) (KoreAML.sEquals (KoreAML.Cons.sortP N)
      (.evar ⟨1⟩) (.evar ⟨2⟩) (injAp A N (.evar ⟨3⟩))) ≡ KoreAML.inhOf (.evar ⟨1⟩))).interpret I e m
  rw [interpret_impl]
  intro guards
  have hr := KoreAML.interp_sortsDomain.mp ((KoreAML.interp_member hD).mp (conjList_mem guards _ (.head _)))
  have hx := (inS_iff e).mp ((KoreAML.interp_member hD).mp (conjList_mem guards _ (.tail _ (.head _))))
  obtain ⟨y, hy, hxy⟩ := pathValue hD via h hx
  apply (KoreAML.interp_equal hD).mpr
  intro r
  rw [KoreAML.interp_inhOf_of (σ := e.evalEvar ⟨1⟩) (fun _ => Iff.rfl), KoreAML.interp_sExists]
  have eqAt (z : M) := KoreAML.interp_sEquals hD hc (hσ ⟨Function.update e.evalEvar ⟨2⟩ z, e.evalSvar⟩)
    (S' := .evar ⟨1⟩) (σ' := e.evalEvar ⟨1⟩) (fun a => by simp [Function.update])
    hsσ hr (φ := .evar ⟨2⟩) (ψ := injAp A N (.evar ⟨3⟩)) r
  constructor
  · rintro ⟨z, _, he⟩
    exact ((eqAt z).mp he).1
  · intro hin
    refine ⟨y, (KoreAML.interp_member hD).mpr ?_, (eqAt y).mpr ⟨hin, fun a _ => ?_⟩⟩
    · simp only [Function.update_same]
      exact (inS_iff _).mpr hy
    · simpa [interp_injAp, KoreAML.interp_evar, Function.update] using (hxy a).symm

end KCore.ConsEntail
