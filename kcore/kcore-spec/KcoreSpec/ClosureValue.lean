import KcoreSpec.FaithfulTr

namespace KCore.ClosureEntail
open ML KoreAML

/-- The translated functional sentence of a monomorphic binary symbol. -/
def binaryValueLaw (f a b s : String) : P :=
  let sort := fun n => sym (.sort n)
  let predSort : P := .evar ⟨1⟩
  let val : EVar := ⟨2⟩
  let x : EVar := ⟨3⟩
  let y : EVar := ⟨4⟩
  conjList [sortGuard ⟨1⟩, x ∈∈ inhOf (sort a), y ∈∈ inhOf (sort b)] ⇒
    (sExists val (sort s) (sEquals (sort s) predSort (.evar val)
      (sym (.symbol f) ⬝ .evar x ⬝ .evar y)) ≡ inhOf predSort)

/-- A binary application at two singleton arguments has at most one result on its
result carrier whenever the written functional sentence holds. -/
theorem binaryValue_unique {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {f a b s : String} {σ : M} (hd : DefOK I) (ceil : I ⊧ᴵ ceilDefItem.pat)
    (hs : IsSort I σ) (hS : ∀ w, I.evalSymb (.sort s) w ↔ w = σ)
    (law : I ⊧ᴵ binaryValueLaw f a b s) (v : Valuation M) {l r : P} {x y : M}
    (hx : (inhOf (sym (.sort a))).interpret I v x) (hy : (inhOf (sym (.sort b))).interpret I v y)
    (hl : ∀ w, l.interpret I v w ↔ w = x) (hr : ∀ w, r.interpret I v w ↔ w = y)
    {u w : M} (hu : Inh I σ u) (hw : Inh I σ w)
    (h₁ : (sym (.symbol f) ⬝ l ⬝ r).interpret I v u)
    (h₂ : (sym (.symbol f) ⬝ l ⬝ r).interpret I v w) : u = w := by
  let e : Valuation M := ⟨fun i => if i == ⟨1⟩ then σ else if i == ⟨3⟩ then x else y, v.evalSvar⟩
  have sg : (sortGuard ⟨1⟩).interpret I e u :=
    (interp_member hd).mpr (interp_sortsDomain.mpr hs)
  have guards : (conjList [sortGuard ⟨1⟩, (⟨3⟩ : EVar) ∈∈ inhOf (sym (.sort a)),
      (⟨4⟩ : EVar) ∈∈ inhOf (sym (.sort b))]).interpret I e u := interp_sAnd.mpr ⟨sg,interp_sAnd.mpr
    ⟨(interp_member hd).mpr (show (inhOf (sym (.sort a))).interpret I e (e.evalEvar ⟨3⟩) from hx),
     (interp_member hd).mpr (show (inhOf (sym (.sort b))).interpret I e (e.evalEvar ⟨4⟩) from hy)⟩⟩
  have h := ((interp_equal hd).mp (law e u guards) u).mpr
    ((interp_inhOf_of (S := .evar ⟨1⟩) (σ := σ) (fun _ => Iff.rfl)).mpr hu)
  obtain ⟨z, _, heq⟩ := interp_sExists.mp h
  let e' : Valuation M := ⟨Function.update e.evalEvar ⟨2⟩ z, e.evalSvar⟩
  have hvar : ∀ t, (Pattern.evar ⟨1⟩ : P).interpret I e' t ↔ t = σ := fun _ => Iff.rfl
  have eq := ((interp_sEquals (S := sym (.sort s)) (S' := .evar ⟨1⟩) hd ceil hS hvar hs hs u).mp heq).2
  have app (t : M) : (sym (.symbol f) ⬝ l ⬝ r).interpret I v t ↔
      (sym (.symbol f) ⬝ .evar ⟨3⟩ ⬝ .evar ⟨4⟩).interpret I e' t :=
    interp_app_congr (e := v) (e' := e') (interp_app_congr (φ := sym (.symbol f))
      (φ' := sym (.symbol f)) (e := v) (e' := e') (ψ := l) (ψ' := .evar ⟨3⟩)
      (fun _ => Iff.rfl) hl) (ψ := r) (ψ' := .evar ⟨4⟩) hr t
  have eu : u = e'.evalEvar ⟨2⟩ := (eq u hu).mpr ((app u).mp h₁)
  have ew : w = e'.evalEvar ⟨2⟩ := (eq w hw).mpr ((app w).mp h₂)
  exact eu.trans ew.symm

end KCore.ClosureEntail
