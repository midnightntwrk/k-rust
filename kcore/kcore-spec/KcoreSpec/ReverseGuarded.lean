import KcoreSpec.OwiseEntail

set_option autoImplicit false

namespace KCore.Reverse

open ML KoreAML Rename TieAlpha

/-- Shared translation of an equation and a rewrite. The conclusion contains the
whole sorted equality or the successor of the entire right side, including its binders. -/
structure GuardedImage where
  memberships : P
  sort : P
  premise : P
  conclusion : P

def GuardedImage.pat (q : GuardedImage) : P :=
  q.memberships ⇒ (sImp q.sort q.premise q.conclusion ≡ inhOf q.sort)

/-- Recover the four operands and check the complete image. -/
private def readGuarded? (p : P) : Option GuardedImage := do
  let .implication ws eq := p | none
  let (body, .application (.symbol .inh) sort) ← eqParts eq | none
  let (_, neg, conclusion) ← orParts body
  let (premise, _) ← notParts neg
  return ⟨ws, sort, premise, conclusion⟩

def guardedImage? (p : P) : Option GuardedImage :=
  (readGuarded? p).filter (fun q => q.pat == p)

theorem guardedImage?_pat {p : P} {q : GuardedImage} (h : guardedImage? p = some q) : q.pat = p := by
  exact beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

/-- Check both guard inclusions under a single variable correspondence.
At a point of the result sort its sorted top is available in the text premise. -/
private def GuardedImage.env (g t : GuardedImage) : List (EVar × EVar) :=
  let vars := fun q : GuardedImage =>
    (freeOcc [] q.conclusion ++ freeOcc [] q.memberships ++ freeOcc [] q.premise).eraseDups
  (vars g).zip (vars t)

def GuardedImage.covers (g t : GuardedImage) : Bool :=
  let ee := g.env t
  let back := sw ee
  renEq acFuel ee [] (inhOf g.sort) (inhOf t.sort) &&
    renLe acFuel ee [] g.conclusion t.conclusion &&
    renLe acFuel back [] t.memberships g.memberships &&
    (renLe acFuel back [] t.premise g.premise ||
      (!t.sort.isFreeEvar topVar && renLe acFuel back [] (sAnd t.premise (sTop t.sort)) g.premise))

theorem GuardedImage.covers_sound {g t : GuardedImage} (h : g.covers t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (hg : I ⊧ᴵ g.pat) : I ⊧ᴵ t.pat := by
  simp only [covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hsort, hcon⟩, hmem⟩, hp⟩ := h
  intro f m
  let e : Valuation M := ⟨lft (g.env t) f.evalEvar, f.evalSvar⟩
  have he : Agree (g.env t) e.evalEvar f.evalEvar := lft_agree _ _
  have hs : Agree [] e.evalSvar f.evalSvar := agree_nil _
  have hb : Agree [] f.evalSvar e.evalSvar := agree_nil _
  have hcore := hg e m
  simp only [pat, interpret_impl, interp_equal hD, interp_sImp] at hcore ⊢
  intro hw a
  refine ⟨And.left, fun ha => ⟨ha, fun ht => ?_⟩⟩
  apply renLe_interp _ hcon he hs a
  apply ((hcore (renLe_interp _ hmem (agree_sw he) hb m hw) a).mpr
    ((renEq_interp _ hsort he hs a).mpr ha)).2
  rcases hp with hp | ⟨hclosed, hp⟩
  · exact renLe_interp _ hp (agree_sw he) hb a ht
  · exact renLe_interp _ hp (agree_sw he) hb a
      (interp_sAnd.mpr ⟨ht, (interp_sTop hD hclosed a).mpr ha⟩)

/-- Changing the order of an equation's own premise and the exclusion preserves truth. -/
private theorem exclusion_order {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (q : OwiseEntail.GuardedEq) : (I ⊧ᴵ q.pat false) ↔ (I ⊧ᴵ q.pat true) := by
  unfold Interpretation.satisfies Valuation.satifies
  simp only [OwiseEntail.GuardedEq.pat, Bool.false_eq_true, ↓reduceIte,
    interpret_impl, interp_equal hD, interp_sImp, interp_sAnd, and_comm]

/-- Each kernel blocker has a witness among the emitted exclusions. Reorient the
applicability check to start at a kernel match, preserving the guards of its binders. -/
def excludedByText (g t : P) : Bool :=
  (OwiseEntail.equation? false g).any fun kernel =>
    (OwiseEntail.equation? true t).any fun emitted => OwiseEntail.equationLe kernel emitted

theorem excludedByText_sound {g t : P} (h : excludedByText g t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (hg : I ⊧ᴵ g) : I ⊧ᴵ t := by
  simp only [excludedByText, Option.any_eq_true] at h
  obtain ⟨k, hk, t', ht, hle⟩ := h
  have eqpat {p : P} {q : OwiseEntail.GuardedEq} {b : Bool}
      (he : OwiseEntail.equation? b p = some q) : q.pat b = p :=
    beq_iff_eq.mp (Option.filter_eq_some_iff.mp he).2
  rw [← eqpat hk] at hg
  rw [← eqpat ht]
  exact (exclusion_order hD t').mp (OwiseEntail.equationLe_sound hle hD ((exclusion_order hD k).mp hg))

end KCore.Reverse
