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

end KCore.KK
