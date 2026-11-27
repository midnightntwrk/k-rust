import KcoreSpec.RhsEntail
import KcoreSpec.RuleInclusion

/-! Transport a rule's cut condition from a configuration to the guarded element it tests. -/
namespace KCore.RuleMembership
open ML KoreAML TieAlpha Rename RuleInclusion

abbrev named (s : String) : P := sym (.sort s)

/-- A Boolean combination of membership tests at a single cut position. -/
inductive Form where
  | atom (term : P)
  | inter (l r : Form)
  | union (l r : Form)
  | neg (a : Form)
  | imp (l r : Form)

def Form.pattern (s : P) : Form → P
  | .atom p => p
  | .inter l r => sAnd (l.pattern s) (r.pattern s)
  | .union l r => sOr s (l.pattern s) (r.pattern s)
  | .neg a => sNot s (a.pattern s)
  | .imp l r => sImp s (l.pattern s) (r.pattern s)

def Form.condition (s c : P) (x : EVar) : Form → P
  | .atom p => sIn s c (.evar x) p
  | .inter l r => sAnd (l.condition s c x) (r.condition s c x)
  | .union l r => sOr c (l.condition s c x) (r.condition s c x)
  | .neg a => sNot c (a.condition s c x)
  | .imp l r => sImp c (l.condition s c x) (r.condition s c x)

/-- A condition at a configuration tests the written pattern at the cut variable's value. -/
theorem Form.atValue {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (hc : I ⊧ᴵ ceilDefItem.pat) {s c : String} {σ κ : M} (hs : IsSort I σ) (hc' : IsSort I κ)
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hC : ∀ a, I.evalSymb (.sort c) a ↔ a = κ)
    (e : Valuation M) (x : EVar) (u : M) (hx : Inh I σ (e.evalEvar x)) (hu : Inh I κ u) (f : Form) :
    (f.condition (named s) (named c) x).interpret I e u ↔ (f.pattern (named s)).interpret I e (e.evalEvar x) := by
  have hsc : (inhOf (named s)).interpret I e (e.evalEvar x) := (interp_inhOf_of hS).mpr hx
  have hcc : (inhOf (named c)).interpret I e u := (interp_inhOf_of hC).mpr hu
  induction f with
  | atom p =>
    rw [condition, pattern, interp_sIn (S := named s) (S' := named c) hd hc hS hC hs hc' (fun _ h => (interp_evar.mp h) ▸ hx)]
    rw [and_iff_left hu]
    exact ⟨fun ⟨_,eq,h⟩ => (interp_evar.mp eq) ▸ h, fun h => ⟨_,rfl,h⟩⟩
  | inter _ _ hl hr => simp only [condition, pattern, interp_sAnd, hl, hr]
  | union _ _ hl hr => simp only [condition, pattern, interp_sOr, hl, hr, hsc, hcc, true_and]
  | neg _ ha => simp only [condition, pattern, interp_sNot, ha, hsc, hcc, and_true]
  | imp _ _ hl hr => simp only [condition, pattern, interp_sImp, hl, hr, hsc, hcc, true_and]

private def decode : Nat → P → Option Form
  | 0, _ => none
  | n+1, p => do
    if let .application (.application (.application (.symbol .ceil) _) _) arg := p then
      let (_, t) ← conjParts arg
      return .atom t
    if let some (_,a,b) := orParts p then
      if let some (l,_) := notParts a then return .imp (← decode n l) (← decode n b)
      return .union (← decode n a) (← decode n b)
    if let some (a,.application (.symbol .inh) _) := notParts p then return .neg (← decode n a)
    let (a,b) ← conjParts p
    return .inter (← decode n a) (← decode n b)

/-- Validate every sort and operand, including the tested variable at every leaf. -/
def read? (s c : P) (x : EVar) (p : P) : Option Form :=
  (decode acFuel p).filter fun f => f.condition s c x == p

private def cutFacts (k : Kore.Definition) (c : String) (gs : Facts) (p : P) : Facts :=
  gs.filterMap fun
    | (.evar x, .application (.symbol .inh) (.symbol (.sort s))) =>
      if RhsEntail.declared k s then (read? (named s) (named c) x p).map fun f => (.evar x, f.pattern (named s))
      else none
    | _ => none

def cuts (k : Kore.Definition) (c : P) (gs : Facts) (lhs : P) : Facts :=
  match c with
  | .symbol (.sort n) => if RhsEntail.declared k n then (conjOps acFuel lhs).flatMap (cutFacts k n gs) else []
  | _ => []

theorem cuts_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {gs : Facts} {c lhs : P} {e : Valuation M}
    {u : M} (hg : RuleInclusion.Holds I e gs) (hu : (inhOf c).interpret I e u) (hl : lhs.interpret I e u) :
    RuleInclusion.Holds I e (cuts k c gs lhs) := by
  intro a b hab v hv
  unfold cuts at hab
  split at hab <;> try contradiction
  split at hab <;> try contradiction
  rename_i hn
  obtain ⟨p,hp,hab⟩ := List.mem_flatMap.mp hab
  obtain ⟨pair,hpair,hm⟩ := List.mem_filterMap.mp hab
  split at hm <;> try contradiction
  rename_i _ x s
  split at hm <;> try contradiction
  rename_i hsd
  obtain ⟨f, hf, heq⟩ := Option.map_eq_some_iff.mp hm
  cases heq
  have hgx := hg _ _ hpair (e.evalEvar x) (show (Pattern.evar x : P).interpret I e _ from rfl)
  obtain ⟨σ,hs,hS,_⟩ := RhsEntail.carrier hI hsd
  obtain ⟨κ,hc,hC,_⟩ := RhsEntail.carrier hI hn
  have member := f.atValue (RhsEntail.definedLaw hI) (RhsEntail.ceilLaw hI) hs hc hS hC e x u
    ((interp_inhOf_of hS).mp hgx) ((interp_inhOf_of hC).mp hu)
  rw [beq_iff_eq.mp (Option.filter_eq_some_iff.mp hf).2] at member
  exact (interp_evar.mp hv).symm ▸ member.mp ((conjOps_interp u _ _).mp hl p hp)

end KCore.RuleMembership
