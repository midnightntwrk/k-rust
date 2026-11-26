import KcoreSpec.TieRuleW2GuardedGen

set_option autoImplicit false

namespace KCore.Reverse

open ML Faithful KoreAML TieRulePair

/-- The finite tests for the four fields of the overload premise of constructor entailment. -/
def overloadsChecked (c : Semantics) : Bool :=
  c.overloadsOK && c.subsorts.all (fun p => p.1 != p.2) &&
  c.ovls.all (fun o => (c.ovlOver o).all fun kg =>
    (kg.result :: kg.args).all fun A => (o.sig.result :: o.sig.args).all fun B =>
      c.sortName A != c.sortName B || A == B) &&
  c.ovls.all (fun o => !c.fnOvlSyms.contains o.sig.name || (c.ovlOver o).any c.ovlByFn)

theorem overloadsChecked_sound {c : Semantics} (h : overloadsChecked c = true) : OvlOK c := by
  simp only [overloadsChecked, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_true] at h
  refine ⟨h.1.1.1, fun a ha => h.1.1.2 (a, a) ha rfl, ?_, ?_⟩
  · intro o ho kg hg A ha B hb he
    exact (h.1.2 o ho kg hg A ha B hb).resolve_left (not_not_intro he)
  · intro o ho hf
    exact (h.2 o ho).resolve_left (by simpa using hf)


/-- The generators whose unconditional Cons-Fun item occurs in Γ. -/
private def functionalGens (c : Semantics) : List (String × KoreAML.Gen) :=
  (consSorts c).flatMap fun s =>
    (((c.gens s).filter (!c.isOpenGen ·)).filter (!c.fnOvl ·)).map fun g =>
      (c.sortName s, g.toK c)

private theorem functionalGens_checked (c : Semantics) :
    TieRuleCutG.funsInGB c (functionalGens c) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨s, hs, hgs⟩ := List.mem_flatMap.mp hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgs
  obtain ⟨hg, hnf⟩ := List.mem_filter.mp hg
  exact List.any_eq_true.mpr ⟨_, funItem_mem hs hg (by simpa using hnf), decide_eq_true rfl⟩

private def strippedRule (g : Kore.Pattern) := trAxiom [] [] (kAx (textOf g))

/-- W2 before guard discharge. The residual RuleGuard includes the core priority
exclusions and definedness of the complete right side at the valuation. -/
theorem strippedRule_conditional {c : Semantics} {r : Rule} (hr : r ∈ c.rules)
    {φ : P} (hp : ruleTextB φ (prioRuleK c r) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ c)
    (e : Valuation M) (guard : RuleGuard (prioRuleK c r) I e) (m : M) : φ.interpret I e m :=
  rule_w2 (defOK hI) hp
    (hI _ (.inl (.inr (.inl ⟨_, List.mem_map_of_mem hr, rfl⟩)))) e guard m

/-- Recover the candidate generator term from the right side. The check below
compares the complete definedness conjunct and requires the other extra conjuncts to be empty. -/
private def builtRhs? : Kore.Pattern → Option Kore.Pattern
  | .rewrites _ _ (.and _ [p, .top _]) => some p
  | _ => none

def builtRuleItems (c : Semantics) : List Item :=
  let gs := functionalGens c
  c.rules.filterMap fun r => do
    let g := prioRuleK c r
    let p ← builtRhs? g
    let t := strippedRule g
    guard (topCellSort < nRegSorts + c.sortNames.length && ruleTextB t.pat g &&
      TieRuleW2G.rightBuiltGB gs (freeOf [] g).eraseDups (c.sortName topCellSort) [] p g)
    return t

theorem builtRuleItems_sound {c : Semantics} [OvlOK c] {it : Item}
    (hmem : it ∈ builtRuleItems c) : Γ c ⊧ it.pat := by
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp hmem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, _, _, hguard, he⟩ := h
  simp only [guard, pure] at hguard
  split at hguard <;> try contradiction
  rename_i hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  cases he
  intro M _ I hI e m
  exact TieRuleW2G.rule_w2_builtG hI hcheck.1.2
    (hI _ (.inl (.inr (.inl ⟨_, List.mem_map_of_mem hr, rfl⟩))))
    hcheck.1.1 rfl (functionalGens_checked c) hcheck.2 e m (fun _ x hx => by contradiction)

end KCore.Reverse
