import KcoreSpec.RhsEntail
import KcoreSpec.TieRuleUnheld
import KcoreSpec.Parse

set_option autoImplicit false

namespace KCore.TieRuleUnheld
open ML Faithful KoreAML

variable {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- The reader's declaration test supplies the witness used in both forms of binder elimination. -/
theorem elem_of_declared {n : String} (hI : I ⊧ᴵP Spec.specFull k)
    (hs : Parse.declaresBinderSort k (srt n) = true) : ∃ a, InS I n a := by
  obtain ⟨σ, _, hS, a, ha⟩ := RhsEntail.carrier hI (s := "Sort" ++ n) hs
  exact ⟨a, (interp_inhOf_of (S := sortP n) (e := val0) hS).mpr ha⟩

/-- On the left of a rewrite, an unused existential over a declared sort includes its whole body. -/
theorem sub_exists_declared {t : VarTable} {x : Kore.EVar} {R : Kore.KSort} {φ : Kore.Pattern}
    {n : String} (hI : I ⊧ᴵP Spec.specFull k) (hx : x.sort = srt n)
    (hs : Parse.declaresBinderSort k (srt n) = true)
    (hf : (tr ⟨t, []⟩ φ).isFreeEvar (t.ev (evarKey x)) = false) {e : Valuation M} (b : M) :
    (tr ⟨t, []⟩ φ).interpret I e b → (tr ⟨t, []⟩ (.exist R x φ)).interpret I e b :=
  sub_exists_unheld (RhsEntail.definedLaw hI) hx (elem_of_declared hI hs) hf b

/-- A disjunct that omits a universally guarded variable follows by instantiating the source
rewrite at an inhabitant of its declared sort. -/
theorem drop_declared_var {t : VarTable} {fT fG : List VarKey} {C : Kore.KSort}
    {L r : Kore.Pattern} {x : Kore.EVar} {n : String} (hI : I ⊧ᴵP Spec.specFull k)
    (hx : x.sort = srt n) (hs : Parse.declaresBinderSort k (srt n) = true)
    (h : I ⊧ᴵ TieRuleLhs.itemAt t fT C L r) (hT : ∀ v ∈ fT, v = evarKey x ∨ v ∈ fG)
    (hf : (tr ⟨t, []⟩ (.rewrites C L r) ≡ inhOf (trSort t C)).isFreeEvar (t.ev (evarKey x)) = false)
    (hg : ∀ v ∈ fG, (guardOf t v).isFreeEvar (t.ev (evarKey x)) = false) :
    I ⊧ᴵ TieRuleLhs.itemAt t fG C L r :=
  drop_var (RhsEntail.definedLaw hI) hx h hT hf hg (elem_of_declared hI hs)

end KCore.TieRuleUnheld
