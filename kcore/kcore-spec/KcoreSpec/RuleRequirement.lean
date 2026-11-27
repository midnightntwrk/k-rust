import KcoreSpec.RhsEntail

/-! Entailment between Boolean requirements of a rewrite, on their declared carriers. -/
namespace KCore.RuleRequirement
open ML KoreAML TieAlpha Rename

abbrev named (s : String) : P := sym (.sort s)
def literal (s : String) (b : Bool) : P := sym (.dv (toString b)) ⬝ named s
def test (s c : String) (p : P) (b : Bool) := sEquals (named s) (named c) p (literal s b)

/-- The true witness restricted to its carrier. -/
def truePoint (s : String) : P := sAnd (literal s true) (inhOf (named s))

private def operands (p : P) : Option (String × String × P) := do
  let (.application (.application (.application (.symbol .ceil) (.symbol (.sort s))) (.symbol (.sort c))) n, _) ← notParts p | none
  let (iffPat, _) ← notParts n
  let (imp, _) ← conjParts iffPat
  let (_, neg, _) ← orParts imp
  let (term, _) ← notParts neg
  return (s,c,term)

/-- On the Boolean carrier, the complement of false is true. -/
theorem boolComplement {M : Type} {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) {s : String} (hb : RhsEntail.hookedBool k s = true)
    (e : Valuation M) (a : M) (ha : (inhOf (named s)).interpret I e a) :
    (¬ (literal s false).interpret I e a) ↔ (literal s true).interpret I e a := by
  have hc := RhsEntail.boolLaw hI hb (ax := ⟨[], .or (Spec.namedSort s)
    [.dv (Spec.namedSort s) "true", .dv (Spec.namedSort s) "false"], []⟩) (by simp [Spec.boolAxioms])
  have hn := RhsEntail.boolLaw hI hb (ax := Spec.dvApartAx (Spec.namedSort s) "true" "false")
    (by simp [Spec.boolAxioms])
  have law (p : P) (h : I ⊧ᴵ (conjList [] ⇒ (p ≡ inhOf (named s)))) : p.interpret I e a :=
    ((interp_equal (RhsEntail.definedLaw hI)).mp (h e a (by simp [conjList])) a).mpr ha
  have cover := (interp_sOr.mp (law (sOr (named s) (literal s true) (literal s false)) hc)).2
  have apart := (interp_sNot.mp (law (sNot (named s) (sAnd (literal s true) (literal s false))) hn)).1
  exact ⟨fun hf => cover.resolve_right hf, fun ht hf => apart (interp_sAnd.mpr ⟨ht,hf⟩)⟩

private def unionBranch (atoms : List P) (s c : String) (p : P) : Bool :=
  (conjParts p).any fun (o,point) => point == truePoint s &&
    (orParts o).any fun (_,a,b) => o == sOr (named s) a b &&
      (atoms.contains (test s c a true) || atoms.contains (test s c b true))

/-- Compare an equality with true to equality tests on its operands in the generated premise. -/
def follows (k : Kore.Definition) (lhs goal : P) : Bool :=
  (operands goal).any fun (s,c,p) =>
    RhsEntail.declared k s && RhsEntail.declared k c && goal == test s c p true &&
    (let atoms := conjOps acFuel lhs
     ((conjParts p).any fun (a,b) => atoms.contains (test s c a true) && atoms.contains (test s c b true)) ||
     ((notParts p).any fun (a,_) => p == sNot (named s) a && RhsEntail.hookedBool k s && atoms.contains (test s c a false)) ||
     unionBranch atoms s c p)

theorem follows_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {lhs goal : P} (h : follows k lhs goal = true)
    (e : Valuation M) (u : M) (hl : lhs.interpret I e u) : goal.interpret I e u := by
  simp only [follows, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨s,c,p⟩, _, ⟨⟨hs,hc⟩,rfl⟩, hm⟩ := h
  obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI hs
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  have eqv (q : P) (b : Bool) := interp_sEquals (S := named s) (S' := named c)
    (φ := q) (ψ := literal s b) (e := e) (RhsEntail.definedLaw hI) (RhsEntail.ceilLaw hI) hS hC hσ hκ u
  have known (q : P) (b : Bool) (hq : test s c q b ∈ conjOps acFuel lhs) :=
    (eqv q b).mp ((conjOps_interp u _ _).mp hl _ hq)
  apply (eqv p true).mpr
  rcases hm with hm | branch
  case inr =>
    simp only [unionBranch, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at branch
    obtain ⟨⟨o,point⟩, hand, he, ⟨_,a,b⟩, _, ho, hbranch⟩ := branch
    change conjParts p = some (o,point) at hand
    change o = sOr (named s) a b at ho
    change point = truePoint s at he
    have one : Inh I κ u ∧ ∀ v, Inh I σ v → (literal s true).interpret I e v →
        a.interpret I e v ∨ b.interpret I e v := by
      rcases hbranch with ha | hb
      · obtain ⟨hu,h⟩ := known a true ha
        exact ⟨hu, fun v hv ht => .inl ((h v hv).mpr ht)⟩
      · obtain ⟨hu,h⟩ := known b true hb
        exact ⟨hu, fun v hv ht => .inr ((h v hv).mpr ht)⟩
    refine ⟨one.1, fun v hv => ?_⟩
    have hi := (interp_inhOf_of (S := named s) hS (e := e)).mpr hv
    rw [conjParts_eq hand, ho, he, interpret_conj, truePoint, interp_sAnd, interp_sOr]
    exact ⟨fun h => h.2.1, fun ht => ⟨⟨hi, one.2 v hv ht⟩, ht, hi⟩⟩
  rcases hm with ⟨⟨a,b⟩,hab,ha,hb⟩ | ⟨⟨a,_⟩,_,⟨hp,hbool⟩,ha⟩
  · obtain ⟨hu,h₁⟩ := known a true ha
    obtain ⟨_,h₂⟩ := known b true hb
    refine ⟨hu, fun v hv => ?_⟩
    change conjParts p = some (a,b) at hab
    rw [conjParts_eq hab, interpret_conj, h₁ v hv, h₂ v hv, and_self]
  · obtain ⟨hu,h₁⟩ := known a false ha
    refine ⟨hu, fun v hv => ?_⟩
    have inside := (interp_inhOf_of (S := named s) hS (e := e)).mpr hv
    change p = sNot (named s) a at hp
    rw [hp, interp_sNot, and_iff_left inside, h₁ v hv]
    exact boolComplement hI hbool e v inside

end KCore.RuleRequirement
