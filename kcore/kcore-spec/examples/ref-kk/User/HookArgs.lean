import KcoreSpec.KKEncLemmas
import KcoreSpec.LazySound

/-! # Argument sorts of kore.k operations

The fixed operations obtain their sorts from the registry.
Opcode 30 implements the conditional at the declared sorts of a parameter.
-/

set_option autoImplicit false

namespace KCore.KK

/-- Every fixed operation has Float-free arguments. Only the conditional has no fixed signature. -/
theorem hookArgSignatures : ((boolNe :: hookCodes.map (·.1)).all fun f =>
    match lookupSig hookSigs f with
    | some k => !k.args.contains Srt.float
    | none => f == kIte) = true := by decide +kernel

/-- An argument of a fixed operation obtains a Float-free sort from its registry entry. -/
theorem hookArgs_ne_float_kst {f : Sym} (hf : f ∈ boolNe :: hookCodes.map (·.1)) {k : CtorSig}
    (hk : lookupSig hookSigs f = some k) {s : Srt} (hs : s ∈ k.args) : s ≠ Srt.float := by
  have h := List.all_eq_true.mp hookArgSignatures f hf
  simp only [hk] at h
  rintro rfl
  simp [hs] at h

/-- C5 checks the argument sorts of the declared parameter, including the two branches of ite. -/
theorem paramArg_ne_float {d : Semantics} (hc : encodable d = true) {p : ParamSig}
    (hp : p ∈ d.params) {s : Srt} (hs : s ∈ p.sig.args) : s ≠ Srt.float :=
  fun e => (encodable_facts hc).2.2 (e ▸ sigSorts_param_kel hp hs)

/-- A parameter application is sorted at the signature of the parameter found for its head. -/
theorem rhs_param_signature {c : Semantics} {L : List CtorSig} {f : Sym} {p : ParamSig} {k : CtorSig}
    (hc : c.isCtor f = false) (hh : isHook f = false) (hp : c.lookupParam f = some p)
    (hk : lookupSig (c.rhsCtx L).heads f = some k) : k = p.sig := by
  have hctor : lookupSig c.ctorSigs f = none := Option.not_isSome_iff_eq_none.mp (by simpa [Semantics.isCtor] using hc)
  simp only [Semantics.rhsCtx, List.append_assoc] at hk
  rw [lookupSig_append_of_none hctor, lookupSig_append_of_none (lookupSig_hookSigs_of_not_isHook hh),
    lookupSig_append_of_some (l' := c.sortPreds.map Fn.sig ++ (L ++ c.ovlSigs)) (k := p.sig)
      (by rw [c.lookupSig_params, hp]; rfl)] at hk
  exact (Option.some.inj hk).symm

/-- The parameter result filter preserves the branch selected by opcode 30 at its declared sort. -/
theorem paramVal_eq_iteHook {c : Semantics} {f : Sym} {p : ParamSig} {ws : List GroundTerm}
    (hc : encodable c = true) (hp : c.lookupParam f = some p) (hi : p.impl = some kIte)
    (hs : Semantics.iteSig p.sig = true) (hw : c.sortsOf ws = some p.sig.args) :
    c.paramVal f ws = (c.hookRes kIte ws).join := by
  rw [show p.sig.args = [Srt.bool, p.sig.result, p.sig.result] from beq_iff_eq.mp hs] at hw
  obtain ⟨cond, x, y, rfl, _, hx, hy⟩ := sortsOf_three hw
  rw [c.paramVal_nil (encodable_facts hc).2.1, hp]
  simp only [hi]
  rw [c.hookRes_of_notKey (f := kIte) (by decide)]
  change ((asBool cond).map (fun b => if b then x else y) |>.map (GroundTerm.withSort p.sig.result)
    |>.filter (fun v => c.sortOf v == some p.sig.result)) = (asBool cond).map (fun b => if b then x else y)
  cases hb : asBool cond with
  | none => rfl
  | some b =>
    cases b <;> simp [withSort_of_sortOf hx, withSort_of_sortOf hy, hx, hy]

/-- A sorted ite parameter evaluates to the strict application of its implementation to the
argument results, including an undefined result when any argument is undefined. -/
theorem evalTerm_iteParam {c : Semantics} {f : Sym} {p : ParamSig} {σ : Subst} {ts : List Term}
    {os : List (Option GroundTerm)} (hc : encodable c = true) (hct : c.isCtor f = false)
    (hh : isHook f = false) (hp : c.lookupParam f = some p) (hi : p.impl = some kIte)
    (hs : Semantics.iteSig p.sig = true) (hos : EvalTerms c σ ts os)
    (hw : ∀ ws, allSome os = some ws → c.sortsOf ws = some p.sig.args) :
    EvalTerm c σ (.app f ts) ((allSome os).bind fun ws => (c.hookRes kIte ws).join) := by
  refine .param hct hh (by simp [Semantics.isParam, hp]) hos ?_
  cases hws : allSome os with
  | none => rfl
  | some ws => exact (paramVal_eq_iteHook hc hp hi hs (hw ws hws)).symm

end KCore.KK
