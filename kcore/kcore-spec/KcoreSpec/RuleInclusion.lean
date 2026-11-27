import KcoreSpec.Rename
import KcoreSpec.TieRename

/-! Inclusion of rule operands at one valuation, using its sort guards and cut memberships. -/
namespace KCore.RuleInclusion
open ML KoreAML Rename TieAlpha

abbrev Facts := List (P × P)

/-- Each pair holds pointwise at the current valuation. -/
def Holds {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M) (fs : Facts) :=
  ∀ a b, (a, b) ∈ fs → ∀ v, a.interpret I e v → b.interpret I e v

private def asInhabitants : P → Option P
  | .application (.symbol .inh) s => some s
  | _ => none

private theorem asInhabitants_eq {b s : P} (h : asInhabitants b = some s) : b = inhOf s := by
  unfold asInhabitants at h
  split at h <;> simp_all [inhOf, sym]

private def binding? (p : P) : Option (P × EVar × P) := do
  let .application f arg := p | none
  let (.evar x, b) ← conjParts arg | none
  return (f, x, b)

/-- An inhabited application to an intersection with an element variable witnesses membership.
A variable's definedness guard also holds at every evaluation point. -/
def bindings (p : P) : Facts :=
  match binding? p with
  | none => []
  | some (f,x,b) => [(.evar x, b)] ++ (if f == sym .defined then [(⊤, p)] else []) ++
      ((asInhabitants b).filter fun s => !s.isFreeEvar topVar).toList.map fun s => (.evar x, sTop s)

private theorem binding?_eq {p f b : P} {x : EVar} (h : binding? p = some (f,x,b)) :
    p = f ⬝ sAnd (.evar x) b := by
  unfold binding? at h
  split at h <;> try contradiction
  change Option.bind _ _ = some _ at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,b'⟩, ha, hc⟩ := h
  split at hc <;> try contradiction
  cases hc
  rw [conjParts_eq ha]
  grind [sAnd]

theorem bindings_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    {e : Valuation M} {u : M} {p : P} (h : p.interpret I e u) : Holds I e (bindings p) := by
  intro a b hab v hv
  unfold bindings at hab
  split at hab <;> try contradiction
  rename_i f x q hp
  have he := binding?_eq hp
  rw [he] at h
  obtain ⟨_, w, _, hw, _⟩ := interp_app.mp h
  obtain ⟨hx,hq⟩ := interp_sAnd.mp hw
  have atX : q.interpret I e (e.evalEvar x) := (interp_evar.mp hx) ▸ hq
  rcases List.mem_append.mp hab with hab | hab
  · rcases List.mem_append.mp hab with hab | hab
    · cases List.mem_singleton.mp hab
      exact (interp_evar.mp hv).symm ▸ atX
    · split at hab <;> try contradiction
      rename_i hd'
      cases List.mem_singleton.mp hab
      rw [he, beq_iff_eq.mp hd']
      exact (interp_member hd).mpr atX
  · obtain ⟨s, hs, eq⟩ := List.mem_map.mp hab
    cases eq
    have hs' := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hs)
    rw [asInhabitants_eq hs'.1] at atX
    exact (interp_sTop hd (by simpa using hs'.2) v).mpr ((interp_evar.mp hv).symm ▸ atX)

def facts (p : P) : Facts := (conjOps acFuel p).flatMap bindings

theorem facts_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    {e : Valuation M} {u : M} {p : P} (h : p.interpret I e u) : Holds I e (facts p) := by
  intro a b hab
  obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hab
  exact bindings_sound hd ((conjOps_interp u _ _).mp h q hq) a b hm

/-- Inclusion under known memberships. An existential on the larger side can use a free
element of the smaller pattern as witness when substitution preserves its binding. -/
def included : Nat → Facts → P → P → Bool
  | 0, _, _, _ => false
  | n+1, fs, a, b =>
    if a == b || fs.contains (a,b) || fs.contains (⊤,b) then true
    else if let some (b₁,b₂) := conjParts b then included n fs a b₁ && included n fs a b₂
    else
      ((conjParts a).any fun (a₁,a₂) => included n fs a₁ b || included n fs a₂ b) ||
      match a, b with
      | .application f x, .application g y => included n fs f g && included n fs x y
      | _, .existential y body => ((freeOcc [] a).eraseDups).any fun x =>
        Faithful.renOK y x body && included n fs a (body.substEvar y (.evar x))
      | .implication p q, .implication r s => included n fs r p && included n fs q s
      | _, _ => false

theorem included_sound {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {fs : Facts} (hs : Holds I e fs) : ∀ n {a b}, included n fs a b = true →
    ∀ v, a.interpret I e v → b.interpret I e v
  | 0, _, _, h => by cases h
  | n+1, a, b, h => by
    unfold included at h
    split at h
    · rename_i h'
      rcases Bool.or_eq_true_iff.mp h' with h' | hall
      case inr => exact fun v _ => hs _ b (List.contains_iff_mem.mp hall) v (by simp)
      rcases Bool.or_eq_true_iff.mp h' with ha | hf
      · cases beq_iff_eq.mp ha
        exact fun _ => id
      · exact hs a b (List.contains_iff_mem.mp hf)
    · split at h
      · rename_i b₁ b₂ hb
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        rw [conjParts_eq hb]
        exact fun v hv => interp_sAnd.mpr ⟨included_sound hs n h₁ v hv, included_sound hs n h₂ v hv⟩
      · rcases Bool.or_eq_true_iff.mp h with ha | h
        · simp only [Option.any_eq_true] at ha
          obtain ⟨⟨a₁,a₂⟩, heq, hp⟩ := ha
          rw [conjParts_eq heq]
          intro v hv
          rcases Bool.or_eq_true_iff.mp hp with hp | hp
          · exact included_sound hs n hp v (interp_sAnd.mp hv).1
          · exact included_sound hs n hp v (interp_sAnd.mp hv).2
        · split at h <;> try contradiction
          · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
            intro v hv
            obtain ⟨x,y,hx,hy,hxy⟩ := interp_app.mp hv
            exact interp_app.mpr ⟨x,y,included_sound hs n hl x hx,included_sound hs n hr y hy,hxy⟩
          · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
            obtain ⟨hsub, hbody⟩ := Bool.and_eq_true_iff.mp hx
            intro v hv
            refine ⟨e.evalEvar x, ?_⟩
            rw [← subf_xy_eq_eval_xey v e (Faithful.renOK_sound hsub)]
            exact included_sound hs n hbody v hv
          · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
            exact fun v hv hp => included_sound hs n hr v (hv (included_sound hs n hl v hp))

end KCore.RuleInclusion
