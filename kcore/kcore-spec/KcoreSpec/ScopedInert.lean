import KcoreSpec.ScopedDeclarations
import KcoreSpec.GenEqsInit

/-! Independence of a declaration theory from the interpretations of inactive registered slots. -/

set_option autoImplicit false

namespace KCore.Parse.DeclarationRead

open ML

variable {text : Kore.Definition} {M : Type}

/-- Changing the denotation at one registered number preserves the denotation of every pattern
whose names are active, for every valuation. This also applies to an application of an ordinary
symbol whose result can have any cardinality. -/
theorem inactive_slot_interpret (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText text).active slot.head = false)
    {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ)
    {φ : KoreAML.P} (active : ∀ σ ∈ psyms φ, (DeclarationNames.ofText text).active σ = true)
    (ρ : Valuation M) : φ.interpret I ρ = φ.interpret J ρ := by
  apply GenEqs.interpret_symb_congr I J app φ _ ρ
  intro σ h
  apply other
  rintro rfl
  simpa [off] using active _ h

theorem inert_of_active {P : Premises KoreAML.Sym}
    (active : ∀ φ, P φ → ∀ σ ∈ psyms φ, (DeclarationNames.ofText text).active σ = true)
    (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText text).active slot.head = false)
    {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) : I ⊧ᴵP P ↔ J ⊧ᴵP P := by
  have eq {φ} (h : P φ) (ρ : Valuation M) := inactive_slot_interpret slot off app other (active φ h) ρ
  constructor
  · intro hi φ h ρ m
    change φ.interpret J ρ m
    rw [← eq h ρ]
    exact hi φ h ρ m
  · intro hj φ h ρ m
    change φ.interpret I ρ m
    rw [eq h ρ]
    exact hj φ h ρ m

/-- An inactive registered slot is inert. Its interpretation may be changed arbitrarily while
preserving satisfaction of the entire declaration theory in both directions. -/
theorem inactive_slot_inert (d : DeclarationRead text) (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText text).active slot.head = false)
    {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) :
    I ⊧ᴵP d.Γ ↔ J ⊧ᴵP d.Γ :=
  inert_of_active (fun _ h _ => d.active_of_mem h) slot off app other

/-- Even after selecting attribute readings, changing an inactive slot preserves satisfaction.
This includes pairwise constructor sentences and the settled bounds of partial functions. -/
theorem inactive_slot_valuePremises (d : DeclarationRead text) (rs : List Spec.ReadingId)
    (slot : RegisteredSlot) (off : (DeclarationNames.ofText text).active slot.head = false)
    {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) :
    I ⊧ᴵP d.valuePremises rs ↔ J ⊧ᴵP d.valuePremises rs := by
  apply inert_of_active _ slot off app other
  rintro φ (h | ⟨it, rfl, h⟩ | dom)
  · exact fun _ => d.active_of_mem h
  · have mem : it ∈ declarationLawItems text := by
      simp only [declarationLawItems, List.mem_append]
      rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    rw [← d.names_eq]
    exact List.all_eq_true.mp (List.all_eq_true.mp d.lawsInScope it mem)
  · rw [← d.names_eq]
    exact List.all_eq_true.mp dom.1

end KCore.Parse.DeclarationRead
