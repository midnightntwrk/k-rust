import KcoreSpec.FaithfulFamilies

set_option autoImplicit false

namespace KCore.EquationGuard

open ML KoreAML

/-- The requires read by `Parse.eqnReqCut` when the text lacks K equality's law.
At every result element, equating a nonempty intersection of single-valued Bool patterns to
`true` is equivalent to equating each operand to `true`. An operand may be undefined. -/
theorem and_eq_true_iff {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (ctx : Ctx) (e : Valuation M)
    (R : Kore.KSort) (p : Kore.Pattern) (ps : List Kore.Pattern) {σB σR v : M}
    (hB : ∀ a, (trSort ctx.vars (srt "Bool")).interpret I e a ↔ a = σB)
    (hR : ∀ a, (trSort ctx.vars R).interpret I e a ↔ a = σR)
    (hσB : IsSort I σB) (hσR : IsSort I σR) (hv : Inh I σB v)
    (ht : ∀ a, (tr ctx (dv "Bool" "true")).interpret I e a ↔ a = v)
    (hs : ∀ q ∈ p :: ps, ∀ a b, (tr ctx q).interpret I e a → (tr ctx q).interpret I e b → a = b)
    (m : M) :
    (tr ctx (.equals (srt "Bool") R (.and (srt "Bool") (p :: ps)) (dv "Bool" "true"))).interpret I e m ↔
      ∀ q ∈ p :: ps, (tr ctx (.equals (srt "Bool") R q (dv "Bool" "true"))).interpret I e m := by
  have eqTrue (q : Kore.Pattern) :
      (tr ctx (.equals (srt "Bool") R q (dv "Bool" "true"))).interpret I e m ↔
        Inh I σR m ∧ ∀ a, Inh I σB a → ((tr ctx q).interpret I e a ↔ a = v) := by
    rw [tr, interp_sEquals hD hc hB hR hσB hσR]
    simp only [ht]
  simp only [eqTrue, Faithful.interp_and (List.cons_ne_nil p ps)]
  constructor
  · rintro ⟨hm, h⟩ q hq
    have hqv := (h v hv).mpr rfl q hq
    exact ⟨hm, fun a _ => ⟨fun ha => hs q hq a v ha hqv, fun he => he ▸ hqv⟩⟩
  · intro h
    have hp := h p (List.mem_cons_self ..)
    exact ⟨hp.1, fun a ha => ⟨fun hall => (hp.2 a ha).mp (hall p (List.mem_cons_self ..)),
      fun he q hq => ((h q hq).2 a ha).mpr he⟩⟩

end KCore.EquationGuard
