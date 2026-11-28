import KcoreSpec.ClosureCompare
import KcoreSpec.ClosureMemberCut

/-! Transport a written intersection or connective to the configuration condition on the
element selected at that position. -/
namespace KCore.ClosureEntail
open ML KoreAML TieAlpha Rename
open RuleMembership (Form named)

/-- Either conjunct suffices to bound an intersection. The declaration's arity bounds an
ordinary application, including one used as a map key. -/
private def bounded (k : Kore.Definition) (gs : RuleInclusion.Facts) (s : String) (p : P) :=
  RulePredicate.inside k gs p s || (conjParts p).any fun (a,b) =>
    RulePredicate.inside k gs a s || RulePredicate.inside k gs b s

private theorem bounded_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {gs : RuleInclusion.Facts}
    (hg : RuleInclusion.Holds I e gs) {s : String} {p : P} (ok : bounded k gs s p = true)
    (v : M) (hp : p.interpret I e v) : (inhOf (named s)).interpret I e v := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact RulePredicate.inside_sound hI hg h v hp
  · simp only [Option.any_eq_true] at h
    obtain ⟨⟨a,b⟩,hc,ha⟩ := h
    obtain ⟨hl,hr⟩ := interpret_conj.mp (conjParts_eq hc ▸ hp)
    rcases Bool.or_eq_true_iff.mp ha with h | h
    · exact RulePredicate.inside_sound hI hg h v hl
    · exact RulePredicate.inside_sound hI hg h v hr

private structure TypedCut extends MemberCut where
  form : Form

private def TypedCut.valid (d : TypedCut) (k : Kore.Definition) (existing : Bool) : Bool :=
  RhsEntail.declared k d.sort && RhsEntail.declared k d.cell &&
    d.arg == d.form.pattern (named d.sort) && d.cond == d.form.condition (named d.sort) (named d.cell) d.x &&
    d.fresh existing && (existing || bounded k (RuleInclusion.facts d.guards) d.sort d.arg)

private theorem TypedCut.expand {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : TypedCut) (existing : Bool)
    (ok : d.valid k existing = true) (e : Valuation M) (m : M) :
    (d.written existing).interpret I e m → (d.expanded existing).interpret I e m := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨hs,hc⟩,ha⟩,hcond⟩,hf⟩,hb⟩ := ok
  obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI hs
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  apply d.toMemberCut.expand (RhsEntail.definedLaw hI) existing hf _ _ e m
  · intro v u hu hx hp
    rw [hcond]
    rw [ha] at hp
    exact (d.form.atValue (RhsEntail.definedLaw hI) (RhsEntail.ceilLaw hI) hσ hκ hS hC v d.x u
      ((interp_inhOf_of hS).mp hx) ((interp_inhOf_of hC).mp hu)).mpr hp
  · rintro rfl v u hg w hw
    exact bounded_sound hI (RuleInclusion.facts_sound (RhsEntail.definedLaw hI) hg)
      (by simpa only [Bool.false_or] using hb) w hw

/-- Every proposal is checked against both complete disjuncts. Local membership binders may
use the written rule's witnesses, including a variable occurring only in the cut operand. -/
private def memberCuts (d : ClosureBody) : List (Bool × TypedCut) := Id.run do
  let mut cuts : Array (Bool × TypedCut) := #[]
  for premise in d.premises do
    let (locals, body) := splitBinders acFuel premise
    for (x, sort) in d.binders do
      let .symbol (.sort s) := sort | continue
      for cond in body :: ((conjParts body).map Prod.fst).toList do
        let some form := RuleMembership.read? (named s) d.cellSort x cond | continue
        for (pos, term) in positions acFuel d.term do
          if term == .evar x then
            for existing in [false, true] do
              let bs := if existing then d.binders else d.binders.filter (fun b => b.1 != x)
              cuts := cuts.push (existing, ⟨⟨bs, locals, x, s, d.cell, pos, form.pattern (named s),
                cond, d.rest premise, body⟩, form⟩)
  return cuts.toList

def ClosureBody.membershipMatch (d : ClosureBody) (k : Kore.Definition)
    (ee : List (EVar × EVar)) (p q : P) : Bool :=
  (memberCuts d).any fun (existing, cut) => cut.valid k existing &&
    throughBranch ee p q (cut.written existing) (cut.expanded existing)

theorem ClosureBody.membershipMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : ClosureBody)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.membershipMatch k ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  obtain ⟨⟨existing,cut⟩, _, ok⟩ := List.any_eq_true.mp h
  obtain ⟨hv,hm⟩ := Bool.and_eq_true_iff.mp ok
  exact throughBranch_sound hm (cut.expand hI existing hv) he hs hp

end KCore.ClosureEntail
