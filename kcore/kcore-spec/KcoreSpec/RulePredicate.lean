import KcoreSpec.RuleTyping
import KcoreSpec.TieRuleConnText
import KcoreSpec.TieEX

/-! A predicate has one truth value at every inhabitant of its result sort. -/
namespace KCore.RulePredicate
open ML KoreAML TieAlpha Rename RuleInclusion
open RuleTyping (named)

inductive Pred where
  | top
  | ceil (s : String) (term : P)
  | eq (s : String) (l r : P)
  | neg (p : Pred)
  | imp (p q : Pred)
  | ex (x : EVar) (s : String) (body : Pred)

def Pred.pat (c : String) : Pred → P
  | .top => sTop (named c)
  | .ceil s t => sCeil (named s) (named c) t
  | .eq s a b => sEquals (named s) (named c) a b
  | .neg p => sNot (named c) (p.pat c)
  | .imp p q => sImp (named c) (p.pat c) (q.pat c)
  | .ex x s p => sExists x (named s) (p.pat c)

/-- Guards usable under a sorted binder. -/
def under (gs : Facts) (x : EVar) (s : String) : Facts :=
  (.evar x, inhOf (named s)) :: gs.filter (fun (a,b) => !a.isFreeEvar x && !b.isFreeEvar x)

theorem under_sound {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M} {gs : Facts}
    (hg : RuleInclusion.Holds I e gs) (x : EVar) (s : String) (v : M)
    (hv : (inhOf (named s)).interpret I (TieEX.updX e x v) v) :
    RuleInclusion.Holds I (TieEX.updX e x v) (under gs x s) := by
  intro a b hm u ha
  rcases List.mem_cons.mp hm with eq | hm
  · cases eq
    have huv : u = v := by simpa [TieEX.updX] using interp_evar.mp ha
    exact huv.symm ▸ hv
  · obtain ⟨hm,hf⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact (TieRuleConnText.noRead_of_notFree hf.2 e v u).mpr
      (hg _ _ hm u ((TieRuleConnText.noRead_of_notFree hf.1 e v u).mp ha))

/-- Sorted negation is already restricted to its carrier, independently of its operand. -/
private def inside (k : Kore.Definition) (gs : Facts) (p : P) (s : String) :=
  ((notParts p).any fun (_,i) => i == inhOf (named s)) || RuleTyping.below acFuel k gs p (inhOf (named s))

private theorem inside_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {gs : Facts} (hg : RuleInclusion.Holds I e gs)
    {p : P} {s : String} (h : inside k gs p s = true) (u : M) :
    p.interpret I e u → (inhOf (named s)).interpret I e u := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨a,i⟩,hn,hi⟩ := h
    rw [notParts_eq hn]
    cases hi
    exact fun hp => (interp_sAnd.mp hp).2
  · exact RuleTyping.below_sound hI hg _ h u

def Pred.valid (k : Kore.Definition) (gs : Facts) : Pred → Bool
  | .top => true
  | .ceil s t => RhsEntail.declared k s && inside k gs t s
  | .eq s _ _ => RhsEntail.declared k s
  | .neg p => p.valid k gs
  | .imp p q => p.valid k gs && q.valid k gs
  | .ex x s p => p.valid k (under gs x s)

theorem Pred.transfer {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) (p : Pred) (c d : String) (hc : RhsEntail.declared k c = true)
    (hd : RhsEntail.declared k d = true) {e : Valuation M} {gs : Facts} (hg : RuleInclusion.Holds I e gs)
    (h : p.valid k gs = true) (u v : M) (hu : (inhOf (named c)).interpret I e u)
    (hv : (inhOf (named d)).interpret I e v) : (p.pat c).interpret I e u ↔ (p.pat d).interpret I e v := by
  have defLaw := RhsEntail.definedLaw hI
  have ceilLaw := RhsEntail.ceilLaw hI
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  obtain ⟨δ,hδ,hD,_⟩ := RhsEntail.carrier hI hd
  induction p generalizing gs e with
  | top => simp only [pat, interp_sTop defLaw (s := named c) rfl, interp_sTop defLaw (s := named d) rfl, hu,hv]
  | ceil s t =>
    obtain ⟨hs,hi⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI hs
    have ht := fun a ha => (interp_inhOf_of (S := named s) hS).mp (inside_sound hI hg hi a ha)
    simp only [pat, interp_sCeil (S := named s) (S' := named c) defLaw ceilLaw hS hC hσ hκ ht,
      interp_sCeil (S := named s) (S' := named d) defLaw ceilLaw hS hD hσ hδ ht,
      (interp_inhOf_of hC).mp hu, (interp_inhOf_of hD).mp hv]
  | eq s a b =>
    obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI h
    simp only [pat, interp_sEquals (S := named s) (S' := named c) defLaw ceilLaw hS hC hσ hκ,
      interp_sEquals (S := named s) (S' := named d) defLaw ceilLaw hS hD hσ hδ,
      (interp_inhOf_of hC).mp hu, (interp_inhOf_of hD).mp hv]
  | neg p ih =>
    simp only [pat, interp_sNot, hu,hv, and_true]
    exact not_congr (ih hg h hu hv)
  | imp p q il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [pat, interp_sImp, hu,hv, true_and, il hg hl hu hv, ir hg hr hu hv]
  | ex x s p ih =>
    simp only [pat, interp_sExists, interp_member defLaw, Function.update_same]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    exact ih (under_sound hg x s a ha) h hu hv

private def eqArgs? (p : P) : Option (String × P × P) := do
  let (.application (.application (.application (.symbol .ceil) (.symbol (.sort s))) _) n, _) ← notParts p | none
  let (iffPat, _) ← notParts n
  let (imp, _) ← conjParts iffPat
  let (_, neg, b) ← orParts imp
  let (a, _) ← notParts neg
  return (s,a,b)

private def decode (c : String) : Nat → P → Option Pred
  | 0, _ => none
  | n+1, p => do
    if p == sTop (named c) then return .top
    if let some (s,a,b) := eqArgs? p then
      if p == sEquals (named s) (named c) a b then return .eq s a b
    if let .application (.application (.application (.symbol .ceil) (.symbol (.sort s))) _) t := p then
      return .ceil s t
    if let some (_, neg, b) := orParts p then
      let (a,_) ← notParts neg
      return .imp (← decode c n a) (← decode c n b)
    if let some (a, .application (.symbol .inh) _) := notParts p then return .neg (← decode c n a)
    let .existential x body := p | none
    let (.application _ guard, t) ← conjParts body | none
    let (_, .application (.symbol .inh) (.symbol (.sort s))) ← conjParts guard | none
    return .ex x s (← decode c n t)

/-- Recognize only the complete translation at the requested result sort. -/
def read? (k : Kore.Definition) (gs : Facts) (c : String) (p : P) :=
  (decode c acFuel p).filter fun q => q.pat c == p && q.valid k gs

private def intersections : Nat → P → Facts
  | 0, _ => []
  | n+1, p =>
    if sortedNot p then []
    else if let some (a,b) := conjParts p then (a,b) :: (intersections n a ++ intersections n b)
    else match p with
      | .application f a => intersections n f ++ intersections n a
      | _ => []

private def resultSort? (p : P) : Option String := do
  if let .application (.application (.application (.symbol .ceil) _) (.symbol (.sort d))) _ := p then return d
  let (_, .application (.symbol .inh) (.symbol (.sort d))) ← notParts p | none
  return d

private def lifted (k : Kore.Definition) (gs : Facts) (c : String) (lhs a b : P) : Bool :=
  (resultSort? b).any fun d => RhsEntail.declared k d && RuleTyping.below acFuel k gs a (inhOf (named d)) &&
    (read? k gs d b).any fun q => (conjOps acFuel lhs).contains (q.pat c)

/-- A configuration requirement also holds at each inhabitant of a typed application argument. -/
def liftedFacts (k : Kore.Definition) (gs : Facts) (sort lhs written : P) : Facts :=
  match sort with
  | .symbol (.sort c) => if RhsEntail.declared k c then
      (intersections acFuel written).filter fun (a,b) => lifted k gs c lhs a b
    else []
  | _ => []

theorem liftedFacts_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {gs : Facts} (hg : RuleInclusion.Holds I e gs)
    {s lhs written : P} {u : M} (hu : (inhOf s).interpret I e u) (hl : lhs.interpret I e u) :
    RuleInclusion.Holds I e (liftedFacts k gs s lhs written) := by
  intro a b hm v ha
  unfold liftedFacts at hm
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  rename_i hc
  have ok := (List.mem_filter.mp hm).2
  simp only [lifted, Option.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at ok
  obtain ⟨d, _, ⟨hd,hb⟩, q, hq, hpre⟩ := ok
  obtain ⟨heq,hvalid⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp hq).2
  have ht := q.transfer hI _ d hc hd hg hvalid u v hu (RuleTyping.below_sound hI hg _ hb v ha)
  exact beq_iff_eq.mp heq ▸ ht.mp ((conjOps_interp u _ _).mp hl _ hpre)

end KCore.RulePredicate
