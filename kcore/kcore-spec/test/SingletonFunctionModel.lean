import KcoreSpec.Kore.KoreTerm
import KcoreSpec.SpecConv

set_option autoImplicit false

namespace KCore.SingletonFunctionModel
open ML KoreAML

/-- One plain sort and the equation f(X) = X, with no hook declarations. -/
def identityText : Kore.Definition := by_elab
  let src := "[] module ID sort S{} [] symbol f{}(S{}) : S{} [function{}()] " ++
    "axiom{R} \\implies{R}(\\top{R}(), \\equals{S{},R}(f{}(X:S{}),X:S{})) [] endmodule []"
  match Kore.parseDefinition src with
  | .ok k => return Lean.toExpr k
  | .error e => throwError "{e}"

example : (Spec.eqSpec identityText).length = 1 ∧ (Spec.functionBoundItems identityText).length = 1 := by decide

private def present : KoreAML.Sym → Bool
  | .next => false
  | _ => true

/-- Every carrier and function application has the unique element. There are no steps. -/
def singleton : Interpretation KoreAML.Sym Unit :=
  ⟨fun s _ => present s = true, fun _ _ _ => True⟩

/-- Evaluate the AML patterns used by this text on the singleton.
A set variable has no fixed truth value. A constant fixed-point body denotes its own value. -/
private def truth : P → Option Bool
  | .bottom => some false
  | .symbol s => some (present s)
  | .evar _ => some true
  | .svar _ => none
  | .application l r => return (← truth l) && (← truth r)
  | .implication l r => return !(← truth l) || (← truth r)
  | .existential _ p | .mu _ p => truth p

private theorem truth_sound {p : P} {v : Bool} (h : truth p = some v) (e : Valuation Unit) (m : Unit) :
    p.interpret singleton e m ↔ v = true := by
  induction p generalizing v e m with
  | bottom => cases h; simp
  | symbol s => cases h; rfl
  | evar x => cases h; exact ⟨fun _ => rfl, fun _ => (Subsingleton.elim m (e.evalEvar x))⟩
  | svar x => cases h
  | application l r il ir =>
    cases hl : truth l <;> cases hr : truth r <;> simp [truth, hl, hr] at h
    subst v
    rw [interpret_app]
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨a, b, ha, hb, _⟩
      exact ⟨(il hl e a).mp ha, (ir hr e b).mp hb⟩
    · rintro ⟨hl', hr'⟩
      exact ⟨(), (), (il hl e ()).mpr hl', (ir hr e ()).mpr hr', trivial⟩
  | implication l r il ir =>
    cases hl : truth l <;> cases hr : truth r <;> simp [truth, hl, hr] at h
    subst v
    rw [interpret_impl, il hl, ir hr]
    rename_i a b
    cases a <;> cases b <;> decide
  | existential x p ih =>
    constructor
    · rintro ⟨a, ha⟩; exact (ih h _ m).mp ha
    · intro hv; exact ⟨(), (ih h _ m).mpr hv⟩
  | mu X p ih =>
    constructor
    · intro hm
      exact hm (fun _ => v = true) (fun a => (ih h _ _).mp)
    · intro hv B hp
      exact hp m ((ih h _ _).mpr hv)

private theorem sat {p : P} (h : truth p = some true) : singleton ⊧ᴵ p :=
  fun e m => (truth_sound h e m).mpr rfl

private abbrev S := Spec.namedSort "S"

private theorem ground {s : Kore.KSort} (h : Spec.groundSort identityText.sortDecls s = true) : s = S := by
  cases s with
  | var => cases h
  | ctor c args =>
    have ds : identityText.sortDecls = [⟨"S", [], false⟩] := rfl
    rw [ds, Spec.groundSort] at h
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, ha⟩, _⟩ := h
    cases args with
    | cons => contradiction
    | nil =>
      obtain ⟨⟨n⟩⟩ := c
      change "S" = n at hn
      subst n
      rfl

/-- All the premises of specFull hold, including the written equation and the function bound. -/
theorem identity_model : singleton ⊧ᴵP Spec.specFull identityText := by
  intro p hp
  rcases hp with ((⟨it, hi, rfl⟩ | ⟨x, rfl⟩) | hh | hcl | ⟨l, rfl⟩ | ⟨it, hi, rfl⟩)
  · apply sat
    have h : (Spec.specSentences identityText ++ Spec.convSentences identityText).all
        (fun i => truth i.pat == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ hi)
  · exact sat (by rfl)
  · rcases hh with ⟨d, hd, hr, _⟩ | ⟨s, hs, _⟩ | ⟨s, hs, _⟩ | ⟨c, hc, _⟩ | ⟨d, hd, b, hb, _⟩ | ⟨s, hs, _⟩
    · have h : (Spec.symDecls identityText).all (fun d => Spec.hookReach? identityText d == none) = true := by decide
      rw [beq_iff_eq.mp (List.all_eq_true.mp h _ hd)] at hr
      contradiction
    · change s ∈ ([] : List Kore.KSort) at hs; contradiction
    · change s ∈ ([] : List Kore.KSort) at hs; contradiction
    · change c ∈ ([] : List Spec.CollSignature) at hc; contradiction
    · have h : (Spec.symDecls identityText).all (fun d => (Spec.iteCondition? identityText d).isNone) = true := by decide
      rw [Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h _ hd)] at hb
      contradiction
    · change s ∈ ([] : List Kore.KSort) at hs; contradiction
  · obtain ⟨s, hs, ha | ⟨ax, _, hx, rfl⟩⟩ := hcl
    · obtain ⟨_, rfl⟩ := ha
      cases ground hs
      exact sat (by decide)
    · cases ground hs
      have h := Option.some.inj (hx.symm.trans (by rfl : Spec.closureAxiom? (Spec.rules identityText) .appliedBlocks S = some _))
      subst ax
      exact sat (by decide)
  · exact sat (by rfl)
  · apply sat
    have h : (Spec.functionBoundItems identityText).all (fun i => truth i.pat == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ hi)

end KCore.SingletonFunctionModel
