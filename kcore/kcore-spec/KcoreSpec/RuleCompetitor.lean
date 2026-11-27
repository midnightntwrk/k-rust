import KcoreSpec.RulePredicate
import KcoreSpec.RuleRequirement

/-! A competitor requiring a Boolean-valued predicate to equal the single true element cannot apply. -/
namespace KCore.RuleCompetitor
open ML KoreAML TieAlpha Rename RuleInclusion
open RuleRequirement (named literal)

private def vacuous (k : Kore.Definition) (gs : Facts) (p : P) :=
  (RuleRequirement.operands p).any fun (s,c,b) =>
    RhsEntail.declared k s && RhsEntail.declared k c && RhsEntail.hookedBool k s &&
    p == RuleRequirement.test s c b true && (RulePredicate.read? k gs s b).isSome

private theorem vacuous_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {gs : Facts} {e : Valuation M}
    (hg : RuleInclusion.Holds I e gs) {p : P} (h : vacuous k gs p = true) (u : M) : ¬ p.interpret I e u := by
  simp only [vacuous, Option.any_eq_true, Option.isSome_iff_exists, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s,c,b⟩, _, ⟨⟨⟨hs,hc⟩,hook⟩, rfl⟩, q,hq⟩ := h
  obtain ⟨he,hvalid⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp hq).2
  obtain ⟨σ,hσ,hS,n,hn⟩ := RhsEntail.carrier hI hs
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  obtain ⟨t,ht,htrue⟩ := RhsEntail.literalAt hI hook (l := "true") (.inl rfl) hσ hS hn e
  obtain ⟨f,hf,hfalse⟩ := RhsEntail.literalAt hI hook (l := "false") (.inr rfl) hσ hS hn e
  have hit := (interp_inhOf_of (S := named s) hS (e := e)).mpr ht
  have hif := (interp_inhOf_of (S := named s) hS (e := e)).mpr hf
  have law := q.transfer hI s s hs hs hg hvalid t f hit hif
  have heq : q.pat s = b := beq_iff_eq.mp he
  rw [heq] at law
  intro hv
  have eq := ((interp_sEquals (S := named s) (S' := named c) (RhsEntail.definedLaw hI)
    (RhsEntail.ceilLaw hI) hS hC hσ hκ u).mp hv).2
  exact (RuleRequirement.boolComplement hI hook e f hif).mpr
    ((eq f hf).mp (law.mp ((eq t ht).mpr ((htrue t ht).mpr rfl)))) ((hfalse f hf).mpr rfl)

private def guardSort? (g : P) : Option String := do
  let .application _ arg := g | none
  let (_, .application (.symbol .inh) (.symbol (.sort s))) ← conjParts arg | none
  return s

private def binderSort (x : EVar) (g : P) :=
  (guardSort? g).filter (fun s => g == (x ∈∈ inhOf (named s)))

private def isBot (p : P) : Bool :=
  (notParts p).any fun (a,i) => match i with
    | .application (.symbol .inh) (.symbol (.sort s)) => a == sTop (named s)
    | _ => false

private theorem isBot_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    {p : P} (h : isBot p = true) (e : Valuation M) (u : M) : ¬ p.interpret I e u := by
  simp only [isBot, Option.any_eq_true] at h
  obtain ⟨⟨a,i⟩,hp,h⟩ := h
  dsimp only at h
  split at h <;> try contradiction
  cases beq_iff_eq.mp h
  rw [notParts_eq hp, interpret_conj, interpret_neg, interp_sTop hd (s := named _) rfl]
  exact fun ⟨hn,hi⟩ => hn hi

/-- Contradiction under a disjunction, a conjunction, or a sorted existential binder. -/
private def empty : Nat → Kore.Definition → Facts → P → Bool
  | 0, _, _, _ => false
  | n+1, k, gs, p =>
    vacuous k gs p || isBot p ||
    match orParts p with
    | some (_,a,b) => empty n k gs a && empty n k gs b
    | none => match p with
      | .existential x body => (conjParts body).any fun (g,q) =>
        (binderSort x g).any fun s => empty n k (RulePredicate.under gs x s) q
      | _ => !sortedNot p && (conjParts p).any fun (a,b) => empty n k gs a || empty n k gs b

private theorem empty_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) :
    ∀ n {gs p}, empty n k gs p = true → ∀ ⦃e : Valuation M⦄, RuleInclusion.Holds I e gs →
      ∀ u, ¬ p.interpret I e u
  | 0,_,_,h => by cases h
  | n+1,gs,p,h => by
    intro e hg u hu
    unfold empty at h
    rcases Bool.or_eq_true_iff.mp h with hv | h
    · rcases Bool.or_eq_true_iff.mp hv with hv | hb
      · exact vacuous_sound hI hg hv u hu
      · exact isBot_sound (RhsEntail.definedLaw hI) hb e u hu
    · split at h
      · rename_i a b ho
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
        exact ((orParts_interp ho u).mp hu).1.elim (empty_sound hI n ha hg u) (empty_sound hI n hb hg u)
      · split at h
        · simp only [Option.any_eq_true] at h
          obtain ⟨⟨g,q⟩,he,s,hs,hq⟩ := h
          obtain ⟨v, hv⟩ := hu
          rw [conjParts_eq he, interpret_conj] at hv
          have hg' := hv.1
          dsimp only at hs
          rw [beq_iff_eq.mp (Option.filter_eq_some_iff.mp hs).2, interp_member (RhsEntail.definedLaw hI)] at hg'
          exact empty_sound hI n hq (RulePredicate.under_sound hg _ s v (by simpa using hg')) u hv.2
        · simp only [Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true] at h
          obtain ⟨_,⟨a,b⟩,he,ha | hb⟩ := h
          · exact empty_sound hI n ha hg u (interp_sAnd.mp (conjParts_eq he ▸ hu)).1
          · exact empty_sound hI n hb hg u (interp_sAnd.mp (conjParts_eq he ▸ hu)).2

def excludes (k : Kore.Definition) (gs : Facts) (c q : P) :=
  (notParts q).any fun (a,i) => i == inhOf c && empty acFuel k gs a

theorem excludes_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {gs : Facts} {e : Valuation M}
    (hg : RuleInclusion.Holds I e gs) {c q : P} (h : excludes k gs c q = true)
    {u : M} (hu : (inhOf c).interpret I e u) : q.interpret I e u := by
  simp only [excludes, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a,i⟩,he,hi,ha⟩ := h
  cases hi
  rw [notParts_eq he, interpret_conj, interpret_neg]
  exact ⟨empty_sound hI acFuel ha hg u,hu⟩

end KCore.RuleCompetitor
