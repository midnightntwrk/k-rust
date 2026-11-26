import KcoreSpec.ConsEntail

set_option autoImplicit false

namespace KCore.ConsEntail

open ML Faithful

variable {M : Type} {I : Interpretation KoreAML.Sym M}

private theorem strengthenGuards {ws extra : List KoreAML.P} {body : KoreAML.P}
    (h : I ⊧ᴵ KoreAML.guarded ws body) : I ⊧ᴵ KoreAML.guarded (ws ++ extra) body := by
  intro e m
  apply guarded_intro
  exact fun hg => KoreAML.interp_guarded (h e m) fun p hp => hg p (List.mem_append_left _ hp)

variable [Inhabited M]

/-- An unconditional one-value sentence entails functionality at uncovered arguments. -/
theorem funUnc_entailed (hD : KoreAML.DefOK I) {N : String} {g : KoreAML.Gen}
    (covs : List (List String)) (h : ∀ φ ∈ funPremises N g, I ⊧ᴵ φ) :
    I ⊧ᴵ (KoreAML.Cons.funUncItem N g covs).pat :=
  strengthenGuards (funItem_entailed hD h)

/-- The written self no-confusion remains valid when both argument tuples are uncovered. -/
theorem injUnc_entailed (hD : KoreAML.DefOK I) {N : String} {g : KoreAML.Gen}
    (covs : List (List String)) (h : ∀ φ ∈ injPremises N g, I ⊧ᴵ φ) :
    I ⊧ᴵ (KoreAML.Cons.injUncItem N g covs).pat :=
  strengthenGuards (injItem_entailed hD h)

/-- Unconditional no-confusion in either head order entails the guarded item. -/
theorem distUnc_entailed (hD : KoreAML.DefOK I) {N : String} {g g' : KoreAML.Gen} {swap : Bool}
    (ug ug' : Option (List (List String))) (h : ∀ φ ∈ distPremises N g g' swap, I ⊧ᴵ φ) :
    I ⊧ᴵ (KoreAML.Cons.distUncItem N g g' ug ug').pat := by
  unfold KoreAML.Cons.distUncItem
  dsimp only
  exact strengthenGuards (strengthenGuards (distItem_entailed hD h))

end KCore.ConsEntail
