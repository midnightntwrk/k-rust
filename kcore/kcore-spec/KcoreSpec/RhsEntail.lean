import KcoreSpec.OwiseEntail
import KcoreSpec.TieRhs
import KcoreSpec.TieInstArity

/-! Certificates for changes of right side in the settled equation sentences. -/
namespace KCore.RhsEntail
open ML KoreAML TieAlpha Rename

/-- A translated guarded equation at a constant result sort. -/
structure Equation where
  guards : P
  predSort : P
  result : String
  premise : P
  lhs : P
  rhs : P

abbrev Equation.sort (q : Equation) : P := sym (.sort q.result)

def Equation.pat (q : Equation) : P :=
  q.guards ⇒ (sImp q.predSort q.premise (sEquals q.sort q.predSort q.lhs q.rhs) ≡ inhOf q.predSort)

private def impArgs (p : P) : Option (P × P) := do
  let (_, n, b) ← orParts p
  let (a, _) ← notParts n
  return (a, b)

private def decode (p : P) : Option Equation := do
  let .implication ws eq := p | none
  let (imp, .application (.symbol .inh) r) ← eqParts eq | none
  let (pre, conclusion) ← impArgs imp
  let (.application (.application (.application (.symbol .ceil) (.symbol (.sort s))) _) inner, _) ←
    notParts conclusion | none
  let (iffPat, _) ← notParts inner
  let (first, _) ← conjParts iffPat
  let (lhs, rhs) ← impArgs first
  return ⟨ws, r, s, pre, lhs, rhs⟩

/-- Read operands for the matcher and verify the entire AML image, including its sort guards. -/
def equation? (p : P) : Option Equation :=
  (decode p).filter (fun q => q.pat == p)

theorem equation?_pat {p : P} {q : Equation} (h : equation? p = some q) : q.pat = p :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

/-- Transport a settled equation along a stronger premise and agreement of the two right sides
on the result carrier, under that premise. -/
theorem replaceRhs {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {q : Equation} {pre rhs : P} (h : I ⊧ᴵ q.pat)
    (hp : ∀ (e : Valuation M) v, pre.interpret I e v → q.premise.interpret I e v)
    (hr : ∀ (e : Valuation M) m, q.guards.interpret I e m → ∀ v,
      (inhOf q.predSort).interpret I e v → pre.interpret I e v → ∀ a,
      (inhOf q.sort).interpret I e a → (q.rhs.interpret I e a ↔ rhs.interpret I e a)) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  intro e m hw
  have src := (interp_equal hD).mp (h e m hw)
  apply (interp_equal hD).mpr
  intro v
  rw [interp_sImp]
  refine ⟨And.left, fun hv => ⟨hv, fun hpre => ?_⟩⟩
  exact (TieRhs.sEquals_congr (hr e m hw v hv hpre) v).mp
    ((interp_sImp.mp ((src v).mpr hv)).2 (hp e v hpre))

end KCore.RhsEntail
