import KcoreSpec.RuleMembership
import KcoreSpec.TieRuleConnText

/-! A cut result under applications is the union over its sorted witnesses. -/
namespace KCore.RuleResult
open ML KoreAML TieAlpha RuleMembership

private def context? (x : EVar) : P → Option CutCtx
  | .evar y => if x == y then some .hole else none
  | .application f a =>
    if !a.isFreeEvar x then (context? x f).map (.fn · a)
    else if !f.isFreeEvar x then (context? x a).map (.arg f ·)
    else none
  | _ => none

private def fresh (x : EVar) : CutCtx → Bool
  | .hole => true
  | .fn k p | .arg p k => !p.isFreeEvar x && fresh x k

private theorem fresh_sound {M : Type} {I : Interpretation KoreAML.Sym M} {x : EVar} :
    ∀ k, fresh x k = true → k.Fresh I x
  | .hole, _ => trivial
  | .fn k _, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fresh_sound k h.2, TieRuleConnText.noRead_of_notFree h.1⟩
  | .arg _ k, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨TieRuleConnText.noRead_of_notFree h.1, fresh_sound k h.2⟩

structure Cut where
  argSort : String
  config : String
  var : EVar
  ctx : CutCtx
  test : Option Form

def Cut.arg (d : Cut) := d.test.elim (sTop (named d.argSort)) (·.pattern (named d.argSort))

def Cut.written (d : Cut) := sAnd (d.ctx.fill d.arg) (sTop (named d.config))

def Cut.post (d : Cut) := d.test.elim (sTop (named d.config)) fun f =>
  sAnd (sTop (named d.config)) (f.condition (named d.argSort) (named d.config) d.var)

def Cut.generated (d : Cut) := sExists d.var (named d.argSort) (sAnd (d.ctx.fill (.evar d.var)) d.post)

private def bounded : Option Form → Bool
  | none | some (.neg _) | some (.imp ..) | some (.union ..) => true
  | _ => false

private theorem bounded_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (d : Cut) (h : bounded d.test = true) (e : Valuation M) (v : M) :
    d.arg.interpret I e v → (inhOf (named d.argSort)).interpret I e v := by
  unfold Cut.arg
  cases ht : d.test with
  | none => exact (interp_sTop hd rfl v).mp
  | some f =>
    rw [ht] at h
    cases f <;> try contradiction
    · exact fun ha => (interp_sOr.mp ha).1
    · exact fun ha => (interp_sNot.mp ha).2
    · exact fun ha => (interp_sImp.mp ha).1

def Cut.valid (k : Kore.Definition) (d : Cut) :=
  RhsEntail.declared k d.argSort && RhsEntail.declared k d.config && fresh d.var d.ctx &&
    !d.arg.isFreeEvar d.var && bounded d.test

theorem Cut.equiv {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) (d : Cut) (h : d.valid k = true) (e : Valuation M) (u : M) :
    d.generated.interpret I e u ↔ d.written.interpret I e u := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hs,hc⟩,hf⟩,ha⟩,hb⟩ := h
  obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI hs
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  have hd := RhsEntail.definedLaw hI
  let up (v : M) : Valuation M := ⟨Function.update e.evalEvar d.var v,e.evalSvar⟩
  have post (v : M) (hv : Inh I σ v) :
      d.post.interpret I (up v) u ↔ Inh I κ u ∧ d.arg.interpret I e v := by
    rw [← TieRuleConnText.noRead_of_notFree ha e v v]
    change d.post.interpret I (up v) u ↔ Inh I κ u ∧ d.arg.interpret I (up v) v
    unfold post arg
    cases ht : d.test with
    | none =>
      simp only [Option.elim_none, interp_sTop hd (s := named d.config) rfl,
        interp_sTop hd (s := named d.argSort) rfl, interp_inhOf_of (S := named d.argSort) hS,
        interp_inhOf_of (S := named d.config) hC, hv, and_true]
    | some f =>
      simp only [Option.elim_some, interp_sAnd, interp_sTop hd (s := named d.config) rfl,
        interp_inhOf_of (S := named d.config) hC]
      apply and_congr_right
      intro hu
      have hpoint : (up v).evalEvar d.var = v := by simp [up]
      simpa only [hpoint] using f.atValue hd (RhsEntail.ceilLaw hI) hσ hκ hS hC (up v) d.var u (by simpa only [hpoint] using hv) hu
  rw [generated, written, interp_sAnd, cut_sem d.var d.arg d.ctx (fresh_sound _ hf) e u,
    interp_sTop hd (s := named d.config) rfl, interp_inhOf_of (S := named d.config) hC, interp_sExists]
  constructor
  · rintro ⟨v,hv,hm⟩
    have hv' : Inh I σ v := by
      rw [interp_member hd, interp_inhOf_of (S := named d.argSort) hS] at hv
      simpa using hv
    obtain ⟨hx, hp⟩ := interp_sAnd.mp hm
    obtain ⟨hu,ha⟩ := (post v hv').mp hp
    exact ⟨⟨v,ha,hx⟩,hu⟩
  · rintro ⟨⟨v,ha,hx⟩,hu⟩
    have hv := (interp_inhOf_of (S := named d.argSort) hS).mp (bounded_sound hd d hb e v ha)
    refine ⟨v, ?_, interp_sAnd.mpr ⟨hx, (post v hv).mpr ⟨hu,ha⟩⟩⟩
    rw [interp_member hd, interp_inhOf_of (S := named d.argSort) hS]
    simpa using hv

private def decode (c : String) (rhs : P) : Option Cut := do
  let .existential x body := rhs | none
  let (.application _ guard, main) ← conjParts body | none
  let (_, .application (.symbol .inh) (.symbol (.sort s))) ← conjParts guard | none
  let (term, post) ← conjParts main
  let ctx ← context? x term
  if post == sTop (named c) then return ⟨s,c,x,ctx,none⟩
  let (_,cond) ← conjParts post
  let f ← read? (named s) (named c) x cond
  return ⟨s,c,x,ctx,some f⟩

/-- Recover the application context and require the entire generated result to agree. -/
def readCut? (k : Kore.Definition) (sort rhs : P) : Option Cut := do
  let .symbol (.sort c) := sort | none
  (decode c rhs).filter fun d => d.generated == rhs && d.valid k

theorem readCut?_equiv {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) {s rhs : P} {d : Cut} (h : readCut? k s rhs = some d)
    (e : Valuation M) (u : M) : rhs.interpret I e u ↔ d.written.interpret I e u := by
  unfold readCut? at h
  split at h <;> try contradiction
  obtain ⟨he,hv⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp h).2
  exact beq_iff_eq.mp he ▸ d.equiv hI hv e u

end KCore.RuleResult
