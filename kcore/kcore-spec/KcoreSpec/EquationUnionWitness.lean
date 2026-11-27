import KcoreSpec.EquationBinders
import KcoreSpec.Rename

/-! Membership in a union with a bound alternative. The reader may keep the alternative's
binder inside the union or move it outside the result witness. -/
namespace KCore.EquationUnionWitness
open ML KoreAML EquationBinders TieAlpha Rename

private abbrev named (s : String) : P := sym (.sort s)

/-- The left disjunct and the predicate on the element supplied by the right disjunct. -/
structure Branches where
  left : P
  bound : EVar
  test : P

def Branches.written (s : P) (b : Branches) : P :=
  sOr s b.left (sExists b.bound s (sAnd (.evar b.bound) b.test))

private def witness (y : EVar) (s cond : P) :=
  sExists y s (sAnd (.evar y) (sAnd (sTop s) cond))

def Branches.generated (s : P) (b : Branches) (y : EVar) (hoisted : Bool) : P :=
  let left := sIn s s (.evar y) b.left
  let right := sAnd (sIn s s (.evar y) (.evar b.bound)) b.test
  if hoisted then sExists b.bound s (witness y s (sOr s left right))
  else witness y s (sOr s left (sExists b.bound s right))

private def read (p : P) : Option Branches := do
  let (_, left, ex) ← Print.asSOr? p
  let (x, _, body) ← Print.asSExists? ex
  let (_, test) ← Print.asConj? body
  return ⟨left, x, test⟩

private def resultVar (b : Branches) : EVar :=
  ⟨1 + (freeOcc [] b.left ++ freeOcc [] b.test).foldl (fun n v => max n v.val) b.bound.val⟩

/-- The candidate must reconstruct the full source and target, up to bound names in the target.
The left branch is independent of the moved binder. -/
def checks (s p t : P) : Bool :=
  (read p).any fun b =>
    let y := resultVar b
    p == b.written s && !b.left.isFreeEvar b.bound && !b.left.isFreeEvar y &&
      !b.test.isFreeEvar y && y != b.bound &&
      [false, true].any fun hoist => renEq acFuel [] [] (b.generated s y hoist) t

private theorem witnessAt {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (s : String) (y : EVar) (p : P) (e : Valuation M) (a : M) (ha : (inhOf (named s)).interpret I e a) :
    (witness y (named s) p).interpret I e a ↔ p.interpret I (bindVal e y a) a := by
  rw [witness, existsAt hD]
  constructor
  · rintro ⟨w, _, h⟩
    obtain ⟨aw, hbody⟩ := interp_sAnd.mp h
    have hwa : w = a := by simpa [interp_evar] using aw.symm
    rw [← hwa]
    exact hwa ▸ (interp_sAnd.mp hbody).2
  · intro hp
    exact ⟨a, ha, interp_sAnd.mpr ⟨by simp, interp_sAnd.mpr
      ⟨(interp_sTop hD (by rfl) a).mpr ha, hp⟩⟩⟩

private theorem memAt {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {s : String} {σ : M} (hs : IsSort I σ)
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (e : Valuation M) (a : M)
    (ha : Inh I σ a) (y : EVar) (hy : e.evalEvar y = a) (p : P) :
    (sIn (named s) (named s) (.evar y) p).interpret I e a ↔ p.interpret I e a := by
  rw [interp_sIn (S := named s) (S' := named s) hD hc hS hS hs hs
    (fun v hv => ((interp_evar.mp hv).trans hy) ▸ ha), and_iff_left ha]
  simp only [interp_evar, hy]
  exact ⟨fun ⟨_, eq, h⟩ => eq ▸ h, fun h => ⟨a, rfl, h⟩⟩

private theorem generated_iff {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {s : String} (hC : Carrier I s)
    (b : Branches) (y : EVar) (hlx : b.left.isFreeEvar b.bound = false)
    (hly : b.left.isFreeEvar y = false) (hty : b.test.isFreeEvar y = false)
    (hne : y ≠ b.bound) (hoist : Bool) (e : Valuation M) (a : M) (ha : (inhOf (named s)).interpret I e a) :
    (b.generated (named s) y hoist).interpret I e a ↔ (b.written (named s)).interpret I e a := by
  obtain ⟨σ, hs, hS, _, _⟩ := hC
  have hai := (interp_inhOf_of (S := named s) hS).mp ha
  let ex := fun (w : M) => bindVal e b.bound w
  let point := bindVal e y a
  have atPoint (f : Valuation M) (fy : f.evalEvar y = a) (p : P) :=
    memAt hD hc hs hS f a hai y fy p
  have written : (b.written (named s)).interpret I e a ↔ b.left.interpret I e a ∨
      ∃ w, Inh I σ w ∧ a = w ∧ b.test.interpret I (ex w) a := by
    simp only [Branches.written, interp_sOr, ha, true_and, existsAt hD, interp_inhOf_of (S := named s) hS,
      interp_sAnd, interp_evar, Function.update_same, ex]
  rw [written]
  cases hoist with
  | false =>
    simp only [Branches.generated, Bool.false_eq_true, ↓reduceIte, witnessAt hD _ _ _ _ _ ha,
      interp_sOr, true_and,
      existsAt hD, interp_inhOf_of (S := named s) hS, hai]
    apply or_congr ((atPoint point (Function.update_same ..) _).trans (fresh hly e a a))
    apply exists_congr
    intro w
    apply and_congr_right
    intro _
    let f := bindVal point b.bound w
    have fy : f.evalEvar y = a := by simp [f, point, Function.update_noteq hne]
    rw [interp_sAnd, atPoint f fy, interp_evar]
    have hswap : f = bindVal (ex w) y a := by
      dsimp only [f, point, ex, bindVal]
      congr 1
      funext z
      by_cases hy : z = y
      · subst z; simp [Function.update_noteq hne]
      · by_cases hx : z = b.bound
        · subst z; simp [Function.update_noteq hne.symm]
        · simp [Function.update_noteq hy, Function.update_noteq hx]
    apply and_congr (by simp [f])
    change b.test.interpret I f a ↔ _
    rw [hswap]
    exact fresh hty (ex w) a a
  | true =>
    simp only [Branches.generated, ↓reduceIte, existsAt hD, interp_inhOf_of (S := named s) hS]
    have atW (w : M) :
        (witness y (named s) (sOr (named s) (sIn (named s) (named s) (.evar y) b.left)
          (sAnd (sIn (named s) (named s) (.evar y) (.evar b.bound)) b.test))).interpret I (ex w) a ↔
          b.left.interpret I e a ∨ (a = w ∧ b.test.interpret I (ex w) a) := by
      let f := bindVal (ex w) y a
      rw [witnessAt hD _ _ _ (ex w) a ha, interp_sOr, and_iff_right (show
        (inhOf (named s)).interpret I f a from ha), interp_sAnd,
        atPoint f (Function.update_same ..), atPoint f (Function.update_same ..)]
      exact or_congr ((fresh hly (ex w) a a).trans (fresh hlx e w a))
        (and_congr (by simp [f, ex, Function.update_noteq hne.symm]) (fresh hty (ex w) a a))
    constructor
    · rintro ⟨w, hw, body⟩
      exact ((atW w).mp body).elim Or.inl (fun h => Or.inr ⟨w, hw, h⟩)
    · rintro (hl | ⟨w, hw, h⟩)
      · exact ⟨a, hai, (atW a).mpr (.inl hl)⟩
      · exact ⟨w, hw, (atW w).mpr (.inr h)⟩

/-- In both placements of the binder the result witness tests membership at the result itself. -/
theorem checks_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {s : String} (hC : Carrier I s)
    {p t : P} (h : checks (named s) p t = true) (e : Valuation M) (a : M)
    (ha : (inhOf (named s)).interpret I e a) : p.interpret I e a ↔ t.interpret I e a := by
  simp only [checks, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    bne_iff_ne, List.any_eq_true] at h
  obtain ⟨b, _, ⟨⟨⟨⟨rfl, hlx⟩, hly⟩, hty⟩, hne⟩, hoist, _, ren⟩ := h
  exact (generated_iff hD hc hC b _ hlx hly hty hne hoist e a ha).symm.trans
    (renEq_interp _ ren (agree_nil _) (agree_nil _) a)

end KCore.EquationUnionWitness
