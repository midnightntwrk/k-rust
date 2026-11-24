/-
  KCore. The bridge between the sort elements of a model and the ground sorts of the text.

  The sorted step (`SortedStep`) quantifies over the elements of `⟦Sort⟧`; the per-sort closures
  (`Spec.closureSchema`) are stated at the ground sorts of the text (`Spec.groundSort`). The bridge
  says the two range over the same things, in a model of two signature sentences of
  `Theory.ofDefinition`, both in spec (`Spec.specSentences` keeps the signature as it is):
  - `sortConstantItem d` (G-sort) for each declared sort `d`: applied to sort elements, one per
    parameter, the constructor denotes one element, and it is a sort;
  - `sortsItem ds` (G-sorts): `⟦Sort⟧` is the least set closed under the declared constructors.

  `Denotes I S σ`: the translation of the sort `S` denotes the one element `σ`, at every table and
  valuation (the shape `SortedStep.nextArity_of_codomain` reads).
  - `GroundIsSort I ds`: every ground sort of the text denotes one element, a sort. It discharges
    `IsSort` at `groundSort` sorts.
  - `SortIsGround I ds`: every sort element is denoted by a ground sort of the text.

  A condition on the text, not a sentence: `ParamsDistinct ds`, each declared sort's parameters
  pairwise distinct. `sortConstantItem` reads a parameter by its index in the parameter table
  (`VarTable.idxOf`), so a declaration `C{a, a}` states its constructor's value on the diagonal
  only.
-/
import KcoreSpec.SortedStep
import KcoreSpec.FaithfulNeg
import KcoreSpec.TieUnion

set_option autoImplicit false

namespace KCore.SortBridge

open ML KoreAML
open KCore.Spec (groundSort groundSorts)
open KCore.Faithful (All2 AppE interp_appList interp_appList_sing)

variable {M : Type}

/-- The translation of the sort `S` denotes the one element `σ`, at every table and valuation. -/
def Denotes (I : Interpretation KoreAML.Sym M) (S : Kore.KSort) (σ : M) : Prop :=
  ∀ (t : VarTable) (e : Valuation M) (a : M), (trSort t S).interpret I e a ↔ a = σ

/-- Every ground sort of the text denotes one element, and it is a sort. -/
def GroundIsSort (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  ∀ S, groundSort ds S = true → ∃ σ, IsSort I σ ∧ Denotes I S σ

/-- Every sort element is denoted by a ground sort of the text. -/
def SortIsGround (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  ∀ σ, IsSort I σ → ∃ S, groundSort ds S = true ∧ Denotes I S σ

/-- Each declared sort's parameters are pairwise distinct. -/
def ParamsDistinct (ds : List SortDecl) : Prop :=
  ∀ d ∈ ds, (d.params.map sortVarKey).Nodup

/-- **The bridge**, as the statement owed: in a model that states definedness, of the G-sort
sentence of each declared sort and of the G-sorts sentence, the sort elements are exactly what the
ground sorts of the text denote. -/
def Bridge (I : Interpretation KoreAML.Sym M) (ds : List SortDecl) : Prop :=
  DefOK I → ParamsDistinct ds → (∀ d ∈ ds, I ⊧ᴵ (sortConstantItem d).pat) →
    (I ⊧ᴵ (sortsItem ds).pat) → GroundIsSort I ds ∧ SortIsGround I ds

end KCore.SortBridge
