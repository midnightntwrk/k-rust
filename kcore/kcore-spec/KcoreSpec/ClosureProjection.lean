import KcoreSpec.ClosureMembership

/-! A conjunct selected under applications can constrain the configuration that contains it. -/
namespace KCore.ClosureEntail
open ML KoreAML TieAlpha Rename
open RuleRequirement (named)

/-- An implication justified at the names of the written rule. -/
def fromBranch (ee : List (EVar × EVar)) (p q written generated : P) :=
  compareBranch [] p written && compareBranch ee generated q

theorem fromBranch_sound {M : Type} {I : Interpretation KoreAML.Sym M}
    {ee : List (EVar × EVar)} {p q written generated : P} {e f : Valuation M} {m : M}
    (h : fromBranch ee p q written generated = true)
    (sub : ∀ (v : Valuation M) u, written.interpret I v u → generated.interpret I v u)
    (he : Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) :
    q.interpret I f m :=
  compareBranch_sound (Bool.and_eq_true_iff.mp h).2 he hs
    (sub e m (compareBranch_sound (Bool.and_eq_true_iff.mp h).1 (agree_nil _) rfl hp))

private structure Projection where
  frame : ClosureBody
  pos : Position
  operand : P
  other : P

private def projections (d : ClosureBody) : List Projection :=
  (positions acFuel d.term).filterMap fun (pos, t) =>
    (conjParts t).map fun (a, b) => ⟨d, pos, a, b⟩

private def Projection.side (d : Projection) := d.frame.side d.frame.premises d.frame.result

private def Projection.written (d : Projection) :=
  bindAll d.frame.binders (((d.pos.fill (d.operand ⋀ d.other) ⋀ d.side) ⋀
    binderGuards d.frame.binders) ⋀ sTop d.frame.cellSort)

private def Projection.projected (d : Projection) (term cond : P) :=
  bindAll d.frame.binders ((d.pos.fill term ⋀ d.side) ⋀ cond)

private def predSort? (p : P) : Option String := do
  if let some (_, .symbol (.sort s), _) := Print.asSCeil? p then return s
  let (_, .application (.symbol .inh) (.symbol (.sort s))) ← notParts p | none
  return s

private def Projection.predMatch (d : Projection) (k : Kore.Definition)
    (ee : List (EVar × EVar)) (p q : P) :=
  let gs := RuleInclusion.facts (binderGuards d.frame.binders)
  (predSort? d.other).any fun s =>
    RhsEntail.declared k d.frame.cell && RhsEntail.declared k s &&
    RulePredicate.inside k gs d.operand s && (RulePredicate.read? k gs s d.other).any fun pred =>
      fromBranch ee p q d.written (d.projected d.operand (pred.pat d.frame.cell))

private theorem Projection.predMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : Projection)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.predMatch k ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [predMatch, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨s, _, ⟨⟨hc,hsort⟩,hi⟩,pred,hr,hm⟩ := h
  obtain ⟨eq,valid⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp hr).2
  apply fromBranch_sound hm _ he hs hp
  apply bindAll_mono
  intro v u hw
  simp only [interpret_conj] at hw
  obtain ⟨⟨⟨ht,hside⟩,hg⟩,hu⟩ := hw
  obtain ⟨w,hw⟩ := d.pos.uses ht
  obtain ⟨ha,hb⟩ := interpret_conj.mp hw
  have gs := RuleInclusion.facts_sound (RhsEntail.definedLaw hI) hg
  have tr := pred.transfer hI s d.frame.cell hsort hc gs valid w u
    (RulePredicate.inside_sound hI gs hi w ha) ((interp_sTop (RhsEntail.definedLaw hI) rfl u).mp hu)
  rw [beq_iff_eq.mp eq] at tr
  exact interpret_conj.mpr ⟨interpret_conj.mpr
    ⟨d.pos.mono (fun _ h => (interpret_conj.mp h).1) ht,hside⟩,tr.mp hb⟩

/-- Reordering an as-pattern can also change the order of its rule's prefix. -/
private def Projection.swapMatch (d : Projection) (ee : List (EVar × EVar)) (p q : P) :=
  let branch := fun t => bindAll d.frame.binders (d.pos.fill t ⋀ d.side)
  fromBranch ee p q (branch (d.operand ⋀ d.other)) (branch (d.other ⋀ d.operand))

private theorem Projection.swapMatch_sound {M : Type} {I : Interpretation KoreAML.Sym M}
    (d : Projection) {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.swapMatch ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  apply fromBranch_sound h _ he hs hp
  apply bindAll_mono
  intro v u hw
  obtain ⟨hterm,hside⟩ := interpret_conj.mp hw
  exact interpret_conj.mpr ⟨d.pos.mono (fun _ h => interpret_conj.mpr (interpret_conj.mp h).symm) hterm,hside⟩

def ClosureBody.projectionMatch (d : ClosureBody) (k : Kore.Definition) (ee : List (EVar × EVar)) (p q : P) :=
  (projections d).any fun proj => proj.swapMatch ee p q || proj.predMatch k ee p q

theorem ClosureBody.projectionMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (d : ClosureBody)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : d.projectionMatch k ee p q = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  obtain ⟨proj,_,ok⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact proj.swapMatch_sound h he hs hp
  · exact proj.predMatch_sound hI h he hs hp

end KCore.ClosureEntail
