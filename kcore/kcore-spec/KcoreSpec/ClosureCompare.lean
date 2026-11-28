import KcoreSpec.ClosureBody
import KcoreSpec.ClosureEmpty
import KcoreSpec.RuleEntail

namespace KCore.ClosureEntail
open ML KoreAML Rename TieAlpha

/-- Compare complete branches after opening their existential prefixes. Try unchanged names
and then the first occurrences in their bodies. Every candidate assignment is checked. -/
def compareBranch (ee : List (EVar × EVar)) (p q : P) : Bool :=
  OwiseEntail.branchLeWith ee [] p q ||
    OwiseEntail.branchLeWith ee (freeEnv (OwiseEntail.peel acFuel q).body
      (OwiseEntail.peel acFuel p).body) p q || OwiseEntail.branchLe ee p q

theorem compareBranch_sound {M : Type} {I : Interpretation KoreAML.Sym M}
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : compareBranch ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [compareBranch, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact OwiseEntail.branchLeWith_interp h he hs hp
  · exact OwiseEntail.branchLeWith_interp h he hs hp
  · exact OwiseEntail.branchLe_interp h he hs hp

/-- Empty positive positions include a false Boolean equality and a bottom below a result
application. A sorted predicate tested for equality with true also uses the binder guards. -/
def emptyBranch (k : Kore.Definition) (p : P) : Bool :=
  strictlyEmpty (fun a => RuleCompetitor.isBot a || RuleEntail.falseEquality k a) acFuel p ||
    RuleCompetitor.empty acFuel k [] p

theorem emptyBranch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : emptyBranch k p = true)
    (e : Valuation M) (u : M) : ¬ p.interpret I e u := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine strictlyEmpty_sound ?_ acFuel h e u
    intro a ok v w
    rcases Bool.or_eq_true_iff.mp ok with hb | hf
    · exact RuleCompetitor.isBot_sound (RhsEntail.definedLaw hI) hb v w
    · exact RuleEntail.falseEquality_empty hI hf v w
  · exact RuleCompetitor.empty_sound hI acFuel h (fun _ _ h => nomatch h) u

/-- A model-valid inclusion between reconstructed branches must match both the written and
generated disjunct, including the successor and all variable occurrences. -/
def throughBranch (ee : List (EVar × EVar)) (p q written generated : P) : Bool :=
  compareBranch ee p written && compareBranch [] generated q

theorem throughBranch_sound {M : Type} {I : Interpretation KoreAML.Sym M}
    {ee : List (EVar × EVar)} {p q written generated : P} {e f : Valuation M} {m : M}
    (h : throughBranch ee p q written generated = true)
    (sub : ∀ (v : Valuation M) u, written.interpret I v u → generated.interpret I v u)
    (he : Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar)
    (hp : p.interpret I e m) : q.interpret I f m :=
  compareBranch_sound (Bool.and_eq_true_iff.mp h).2 (agree_nil _) rfl
    (sub f m (compareBranch_sound (Bool.and_eq_true_iff.mp h).1 he hs hp))

/-- An argument binder can occur at any depth in the written configuration. -/
def scopedBranch (ee : List (EVar × EVar)) (p q : P) : Bool :=
  (scopedArguments q).any fun d => d.valid && throughBranch ee p q d.written d.expanded

theorem scopedBranch_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : scopedBranch ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  obtain ⟨d, _, ok⟩ := List.any_eq_true.mp h
  obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp ok
  exact throughBranch_sound hm (d.expand hd hv) he hs hp


def ClosureBody.resultMatch (d : ClosureBody) (k : Kore.Definition)
    (ee : List (EVar × EVar)) (p q : P) : Bool :=
  (RuleResult.readCut? k d.cellSort d.result).any fun cut =>
    throughBranch ee p q (d.branch d.premises cut.written) (d.branch d.premises d.result)

theorem ClosureBody.resultMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : ClosureBody)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.resultMatch k ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [resultMatch, Option.any_eq_true] at h
  obtain ⟨cut, hc, hm⟩ := h
  apply throughBranch_sound hm _ he hs hp
  apply bindAll_mono
  intro v u h
  obtain ⟨ht,hr⟩ := interpret_conj.mp h
  exact interpret_conj.mpr ⟨ht, side_result (RhsEntail.definedLaw hI) d
    (fun e a => (RuleResult.readCut?_equiv hI hc e a).symm) v u hr⟩

def ClosureBody.unblocked (d : ClosureBody) (k : Kore.Definition)
    (ee : List (EVar × EVar)) (p q : P) : Bool :=
  d.premises.any fun cond => (Print.asSNot? cond).any fun (_,apps) =>
    cond == sNot d.cellSort apps && emptyBranch k apps &&
      (let rest := d.term ⋀ d.rest cond
       throughBranch ee p q (bindAll d.binders (rest ⋀ sTop d.cellSort))
         (bindAll d.binders (rest ⋀ cond)))

theorem ClosureBody.unblocked_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : ClosureBody)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.unblocked k ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [unblocked, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨cond, _, ⟨_,apps⟩, _, ⟨eq,hempty⟩, hm⟩ := h
  apply throughBranch_sound hm _ he hs hp
  apply bindAll_mono
  intro v u h
  obtain ⟨hr,ht⟩ := interpret_conj.mp h
  exact interpret_conj.mpr ⟨hr, eq ▸ interp_sNot.mpr
    ⟨emptyBranch_sound hI hempty v u, (interp_sTop (RhsEntail.definedLaw hI) (by rfl) u).mp ht⟩⟩

end KCore.ClosureEntail
