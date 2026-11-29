import KcoreSpec.GenEqsNodirLacked

set_option autoImplicit false

namespace KCore.Reverse

open ML KoreAML Faithful Faithful.Model GenEqs

/-- Suppose the kernel lacks the binary head `f`. At a sorted base value `u` and a distinct
constructor value `t = k(a,u)`, one Γ-model falsifies the ground instances of both recursion
equations. In this model `f` returns `u` on every pair of values, so both left sides denote
`u` and both right sides denote `t`. -/
theorem absentFunction_recursion_instances {c : Semantics} (hc : c.coreOK = true) (hf : FnHyp c)
    {f : String} (hl : nodLackedB c f = true) {k : KCore.Sym} {a u : GroundTerm} {i s : Srt}
    (ha : c.sortOf a = some i) (hu : c.sortOf u = some s)
    (ht : c.sortOf (.ctor k [a, u]) = some s) (hne : u ≠ .ctor k [a, u]) :
    let t := den c (.ctor k [a, u])
    let inner := appList (symP f) [den c u, t]
    ∃ I : Interpretation KoreAML.Sym Elem, (I ⊧ᴵP Γ c) ∧
      ¬ (I ⊧ᴵ (inner ≡ t)) ∧
      ¬ (I ⊧ᴵ (appList (symP f) [t, t] ≡ appList (symP (c.symName k)) [den c a, inner])) := by
  obtain ⟨I, hM, _⟩ := model_with_inits_arm c hc hf (· = f) (fun _ => 2) (fun _ _ => some u)
    (fun _ he => he ▸ nodLacked_free hc hl)
  have inner := hM.name (n := f) rfl (.cons (hM.val hu) (.cons (hM.val ht) .nil)) rfl rfl hu
  have outer := hM.name (n := f) rfl (.cons (hM.val ht) (.cons (hM.val ht) .nil)) rfl rfl hu
  have rhs := hM.ctor (.cons (hM.val ha) (.cons inner .nil)) ht
  have separate {p q : P} (hp : DenV c I p u) (hq : DenV c I q (.ctor k [a, u])) :
      ¬ (I ⊧ᴵ (p ≡ q)) := by
    intro he
    let e : Valuation Elem := ⟨fun _ => .val u, fun _ _ => False⟩
    have h := (den_of_eqn hM.defOK he e (.val u)).mp ((hp.2 e _).mpr rfl)
    exact hne (Elem.val.inj ((hq.2 e _).mp h))
  exact ⟨I, fun p hp => hM.sat p (.inl (.inl hp)), separate inner (hM.val ht), separate outer rhs⟩

end KCore.Reverse
