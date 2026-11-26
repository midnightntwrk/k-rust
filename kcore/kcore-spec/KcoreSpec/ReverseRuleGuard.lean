import KcoreSpec.TieRuleW2GuardedGen
import KcoreSpec.SpecConv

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


private theorem soleCompetitor {rule competitor : Spec.RuleAx} (hown : Spec.ownWhy? rule = none)
    (hc : Spec.compAt rule competitor = .yes) (hr : Spec.compAt rule rule = .no) :
    Spec.ruleState [competitor, rule] rule = .ok [competitor] := by
  simp [Spec.ruleState, hown, hc, hr]

/-- A smaller-priority competitor matching the whole sort with empty RHS passes the
undefined-RHS reading's exclusion at every inhabited point. The same valuation fails
the applied-blocks exclusion. Both tests include the current rule's full RHS ceil. -/
theorem undefinedCompetitor_guard {c : Semantics} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ c) {s : Srt}
    (hs : s < nRegSorts + c.sortNames.length) (e : Valuation M) (m : M)
    (hm : (inhOf (trSort [] (srtOf c s))).interpret I e m) :
    let S := srtOf c s
    let rule : Spec.RuleAx := ⟨⟨2, "rules", ⟨[], .rewrites S (.top S) (.top S), [attr "owise"]⟩⟩,
      S, .top S, .top S⟩
    let competitor : Spec.RuleAx := ⟨⟨1, "rules", ⟨[], .rewrites S (.top S) (.bottom S), []⟩⟩,
      S, .top S, .bottom S⟩
    Spec.ruleState [competitor, rule] rule = .ok [competitor] ∧
      ∃ u a, Spec.guardedLhs? .undefinedRhs rule [competitor] = some u ∧
      Spec.guardedLhs? .appliedBlocks rule [competitor] = some a ∧
      (tr ⟨[], []⟩ u).interpret I e m ∧ ¬ (tr ⟨[], []⟩ a).interpret I e m := by
  let S := srtOf c s
  let T := trSort [] S
  let l := Kore.Pattern.top S
  let u := Kore.Pattern.and S [l, .not S (.and S [l, .ceil S S (.bottom S)]), .ceil S S l]
  let a := Kore.Pattern.and S [l, .not S l, .ceil S S l]
  refine ⟨?_, u, a, rfl, rfl, ?_, ?_⟩
  · apply soleCompetitor
    · rfl
    · unfold Spec.compAt
      simp only [Spec.reaches, decide_true, Bool.true_or, Nat.reduceEqDiff, ↓reduceIte]
      rfl
    · rfl
  · have hD := defOK hI
    have hc := sat_sigItem hI sig_ceilDef
    obtain ⟨σ, hσ, hsort⟩ := sortSing hI hs
    have hd : ∀ b, T.interpret I e b ↔ b = σ := hσ
    have top (b : M) : (sTop T).interpret I e b ↔ (inhOf T).interpret I e b := interp_sTop hD rfl b
    have empty (b : M) : ¬ (sBot T).interpret I e b := by
      rw [sBot, interp_sNot, top]
      exact fun ⟨hn, hy⟩ => hn hy
    have htu := (top m).mpr hm
    have hceil := interp_sCeil hD hc hd hd hsort hsort (fun b h => (interp_inhOf_of hd).mp ((top b).mp h)) m
    have hbot := interp_sCeil hD hc hd hd hsort hsort (fun b h => (empty b h).elim) m
    change (sAnd (sTop T) (sAnd (sNot T (sAnd (sTop T) (sCeil T T (sBot T))))
      (sCeil T T (sTop T)))).interpret I e m
    simp only [interp_sAnd, interp_sNot, hbot, hceil]
    exact ⟨htu, ⟨fun h => (h.2.1.elim fun b hb => empty b hb), hm⟩, ⟨m, htu⟩, (interp_inhOf_of hd).mp hm⟩
  · change ¬ (sAnd (sTop T) (sAnd (sNot T (sTop T)) (sCeil T T (sTop T)))).interpret I e m
    simp only [interp_sAnd, interp_sNot]
    exact fun h => h.2.1.1 h.1

end KCore.Reverse
