import KcoreSpec.RhsEntail
import KcoreSpec.RuleResult
import KcoreSpec.RuleCompetitor
import KcoreSpec.RuleRequirement
import KcoreSpec.TieEXReadB

/-! Forward certificates for guarded rewrite sentences. -/
namespace KCore.RuleEntail
open ML KoreAML Rename TieAlpha

/-- A rewrite at its configuration sort, under the guards on its free variables. -/
structure Rewrite where
  guards : P
  sort : P
  lhs : P
  rhs : P

def Rewrite.pat (r : Rewrite) : P :=
  r.guards ⇒ (sRewrites r.sort r.lhs r.rhs ≡ inhOf r.sort)

private def decode (p : P) : Option Rewrite := do
  let .implication gs body := p | none
  let (rew, .application (.symbol .inh) s) ← eqParts body | none
  let (_, neg, .application (.symbol .next) rhs) ← orParts rew | none
  let (lhs, _) ← notParts neg
  return ⟨gs, s, lhs, rhs⟩

/-- Recover the four operands and check the complete translation. -/
def rewrite? (p : P) : Option Rewrite :=
  (decode p).filter (fun r => r.pat == p)

theorem rewrite?_pat {p : P} {r : Rewrite} (h : rewrite? p = some r) : r.pat = p :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

private def falseEquality (k : Kore.Definition) (p : P) : Bool := Id.run do
  let some (.application (.application (.application (.symbol .ceil) (.symbol (.sort b)))
    (.symbol (.sort s))) _, _) := notParts p | return false
  let B := sym (.sort b)
  return RhsEntail.declared k b && RhsEntail.declared k s && RhsEntail.hookedBool k b &&
    p == sEquals B (sym (.sort s)) (sym (.dv "false") ⬝ B) (sym (.dv "true") ⬝ B)

private theorem falseEquality_empty {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : falseEquality k p = true)
    (e : Valuation M) (v : M) : ¬ p.interpret I e v := by
  unfold falseEquality at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hb, hs⟩, hook⟩, rfl⟩ := h
  exact RhsEntail.falseEnsures hI hb hs hook e v

/-- A false conjunct, including one under the definedness guard of a rule. -/
private def impossible (k : Kore.Definition) (lhs : P) : Bool :=
  (conjOps acFuel lhs).any fun p =>
    falseEquality k p || match p with
      | .application (.application (.application (.symbol .ceil) _) _) arg =>
        (conjOps acFuel arg).any (falseEquality k)
      | _ => false

private theorem impossible_empty {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : impossible k p = true)
    (e : Valuation M) (v : M) : ¬ p.interpret I e v := by
  obtain ⟨a, ha, hf⟩ := List.any_eq_true.mp h
  intro hv
  have h₁ := (conjOps_interp v _ _).mp hv a ha
  rcases Bool.or_eq_true_iff.mp hf with hf | hf
  · exact falseEquality_empty hI hf e v h₁
  · split at hf <;> try contradiction
    obtain ⟨b, hb, h₂⟩ := List.any_eq_true.mp hf
    obtain ⟨_, x, _, hx, _⟩ := interp_app.mp h₁
    exact falseEquality_empty hI h₂ e x ((conjOps_interp x _ _).mp hx b hb)

private def sortedVars (r : Rewrite) : List (EVar × P) :=
  (RuleInclusion.facts r.guards).filterMap fun
    | (.evar x, .application (.symbol .inh) s) => some (x,s)
    | _ => none

/-- Search same-sort assignments breadth first. Limit the partial assignments at each variable
so a rule with many variables of one sort cannot allocate their permutations. -/
private def assignments (targets : List (EVar × P)) (vars : List (EVar × P)) :
    List (List (EVar × EVar)) :=
  vars.foldl (fun envs (x,s) => Id.run do
    let mut found := #[]
    for env in envs do
      for (y,t) in targets do
        if s == t && !env.any (fun pair => pair.2 == y) then
          found := found.push ((x,y) :: env)
          if found.size == 64 then return found.toList
    return found.toList) [[]]

private def reindex (env : List (EVar × EVar)) (base : Nat) : P → P
  | .evar x => .evar (partner env x)
  | .application f x => .application (reindex env base f) (reindex env base x)
  | .implication a b => .implication (reindex env base a) (reindex env base b)
  | .existential x b =>
    let y := if x == topVar then topVar else ⟨base + x.val⟩
    .existential y (reindex ((x,y)::env) base b)
  | .mu x b => .mu x (reindex env base b)
  | p => p

private def reindexed (r : Rewrite) (env : List (EVar × EVar)) (base : Nat) : Rewrite :=
  ⟨reindex env base r.guards, reindex env base r.sort, reindex env base r.lhs, reindex env base r.rhs⟩

private def strongerLeft (k : Kore.Definition) (s t : Rewrite) :=
  s.sort == t.sort &&
    (s.rhs == t.rhs || (RuleResult.readCut? k t.sort t.rhs).any (fun d => s.rhs == d.written)) &&
    (s.guards == (⊤ : P) || renLe acFuel [] [] t.guards s.guards) &&
    (let gs := RuleInclusion.facts t.guards
     let fs := (t.rhs,s.rhs) :: (gs ++ RuleInclusion.facts t.lhs ++ RuleMembership.cuts k t.sort gs t.lhs ++
       RulePredicate.liftedFacts k gs t.sort t.lhs s.lhs)
     (conjOps acFuel s.lhs).all fun q =>
       RuleInclusion.included acFuel fs t.lhs q || RuleRequirement.follows k t.lhs q ||
         RuleCompetitor.excludes k gs t.sort q)

private theorem strongerLeft_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {s t : Rewrite}
    (h : strongerLeft k s t = true) (hs : I ⊧ᴵ s.pat) : I ⊧ᴵ t.pat := by
  have hd := RhsEntail.definedLaw hI
  simp only [strongerLeft, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hS,hr⟩,hg⟩,hl⟩ := h
  intro e m hguards
  have hsg : s.guards.interpret I e m := by
    rcases hg with hg | hg
    · simp [hg]
    · exact renLe_interp acFuel hg (agree_nil _) (agree_nil _) m hguards
  have res (u : M) : t.rhs.interpret I e u ↔ s.rhs.interpret I e u := by
    rcases hr with heq | hr
    · rw [heq]
    · simp only [Option.any_eq_true, beq_iff_eq] at hr
      obtain ⟨d,hcut,heq⟩ := hr
      rw [heq]
      exact RuleResult.readCut?_equiv hI hcut e u
  have ax := (interp_equal hd).mp (hs e m hsg)
  apply (interp_equal hd).mpr
  intro v
  refine interp_sImp.trans ⟨And.left, fun hv => ⟨hv, fun hleft => ?_⟩⟩
  have gs := RuleInclusion.facts_sound hd hguards
  have lhs : s.lhs.interpret I e v := by
    apply (conjOps_interp v _ _).mpr
    intro q hq
    rcases hl q hq with (hinc | hreq) | hexc
    · apply RuleInclusion.included_sound (fs := _) (e := e) _ _ hinc v hleft
      intro a b hm
      rcases List.mem_cons.mp hm with hres | hm
      · cases hres
        exact fun u => (res u).mp
      rcases List.mem_append.mp hm with hm | hp
      case inr => exact RulePredicate.liftedFacts_sound hI gs hv hleft a b hp
      rcases List.mem_append.mp hm with hmem | hcut
      · exact (List.mem_append.mp hmem).elim (gs a b ·) (RuleInclusion.facts_sound hd hleft a b ·)
      · exact RuleMembership.cuts_sound hI gs hv hleft a b hcut
    · exact RuleRequirement.follows_sound hI hreq e v hleft
    · exact RuleCompetitor.excludes_sound hI gs hexc hv
  obtain ⟨a,b,hnext,hrhs,hab⟩ := interp_app.mp ((interp_sImp.mp ((ax v).mpr (hS ▸ hv))).2 lhs)
  exact interp_app.mpr ⟨a,b,hnext,(res b).mpr hrhs,hab⟩

private def sourceMatch (k : Kore.Definition) (s t : Rewrite) : Bool :=
  let vs := sortedVars t
  let base := vs.foldl (fun n v => max n (v.1.val + 1)) 1
  (assignments vs (sortedVars s)).any fun env =>
    let r := reindexed s env base
    strongerLeft k r t && renEqB s.pat r.pat

private theorem sourceMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {q t : Rewrite}
    (hm : sourceMatch k q t = true) (hq : I ⊧ᴵ q.pat) : I ⊧ᴵ t.pat := by
  simp only [sourceMatch, List.any_eq_true, Bool.and_eq_true] at hm
  obtain ⟨_, _, ok, eq⟩ := hm
  exact strongerLeft_sound hI ok ((renEqB_sat eq).mp hq)

private def specializeTrue (r : Rewrite) (x : EVar) (b : String) : Rewrite :=
  let point := RuleRequirement.truePoint b
  let rest := (conjOps acFuel r.guards).filter (· != (x ∈∈ inhOf (RuleRequirement.named b)))
  ⟨conjList (rest.map (·.substEvar x point)), r.sort.substEvar x point,
    r.lhs.substEvar x point, r.rhs.substEvar x point⟩

/-- Specialize a universally quantified rule variable to the true element of a hooked Bool sort. -/
private theorem specializeTrue_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {b : String}
    (hd : RhsEntail.declared k b = true) (hb : RhsEntail.hookedBool k b = true)
    (s : Rewrite) (x : EVar) (h : I ⊧ᴵ s.pat) : I ⊧ᴵ (specializeTrue s x b).pat := by
  obtain ⟨σ,hσ,hS,n,hn⟩ := RhsEntail.carrier hI hd
  obtain ⟨w,hw,hpoint⟩ := RhsEntail.literalAt hI hb (l := "true") (.inl rfl) hσ hS hn val0
  have point (e : Valuation M) (m : M) : (RuleRequirement.truePoint b).interpret I e m ↔ m = w := by
    have eq := (Closed.app (Closed.sym (.dv "true")) (Closed.sym (.sort b))).interp (I := I) e val0 m
    rw [RuleRequirement.truePoint, interp_sAnd, interp_inhOf_of (S := RuleRequirement.named b) hS]
    exact ⟨fun ⟨hp,hi⟩ => (hpoint m hi).mp (eq.mp hp), fun hmw =>
      ⟨eq.mpr ((hpoint m (hmw.symm ▸ hw)).mpr hmw), hmw.symm ▸ hw⟩⟩
  intro e m hg
  let inst := fun p : P => p.substEvar x (RuleRequirement.truePoint b)
  have sub (p : P) := TieEXReadB.interp_substEvar_one (x := x) point p e
  have reduced := (TieUnion.interp_conjListAll (I := I) (e := e) (m := m)).mp hg
  let f := TieEX.updX e x w
  have guards : s.guards.interpret I f m := by
    apply (conjOps_interp m _ _).mpr
    intro p hp
    by_cases he : p = (x ∈∈ inhOf (RuleRequirement.named b))
    · rw [he, interp_member (RhsEntail.definedLaw hI), interp_inhOf_of (S := RuleRequirement.named b) hS]
      simpa [f, TieEX.updX] using hw
    · exact (sub p m).mp (reduced (inst p) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using he⟩, rfl⟩))
  let body := sRewrites s.sort s.lhs s.rhs ≡ inhOf s.sort
  exact (sub body m).mpr (h f m guards)

private def withTrueWitness (k : Kore.Definition) (s t : Rewrite) : Bool :=
  (sortedVars s).any fun (x,S) => match S with
    | .symbol (.sort b) => RhsEntail.declared k b && RhsEntail.hookedBool k b &&
        sourceMatch k (specializeTrue s x b) t
    | _ => false

private def sourceItem (k : Kore.Definition) (i : Nat) (ax : Kore.Axiom) : Item :=
  Spec.axiomItem k ⟨i, "kk:t02-step-successors", ax⟩

private def writtenRule (k : Kore.Definition) (t : Rewrite) : Bool :=
  let rs := Spec.rules k
  rs.any fun r => Spec.noCompetitor rs r && (Spec.ruleAxiom? rs .appliedBlocks r).any fun ax =>
    (rewrite? (sourceItem k r.ad.index ax).pat).any fun s => sourceMatch k s t || withTrueWitness k s t

private theorem writtenRule_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {t : Rewrite}
    (h : writtenRule k t = true) : I ⊧ᴵ t.pat := by
  simp only [writtenRule, List.any_eq_true, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨r, hr, hn, ax, ha, s, hs, how⟩ := h
  have hmem : (r.ad.index, ax) ∈ Spec.stepSpec k := List.mem_append_left _
    (List.mem_filterMap.mpr ⟨r, hr, by simp [hn, ha]⟩)
  have hc : sourceItem k r.ad.index ax ∈ Spec.convSentences k := by
    simp only [Spec.convSentences, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨_, hmem, rfl⟩))))))
  have hsrc : I ⊧ᴵ s.pat := rewrite?_pat hs ▸
    hI _ (.inl (.inl ⟨_, List.mem_append_right _ hc, rfl⟩))
  rcases Bool.or_eq_true_iff.mp how with hm | htrue
  · exact sourceMatch_sound hI hm hsrc
  · obtain ⟨⟨x,S⟩, _, hm⟩ := List.any_eq_true.mp htrue
    dsimp only at hm
    split at hm <;> try contradiction
    obtain ⟨⟨hd,hb⟩, hsp⟩ := (by simpa only [Bool.and_eq_true] using hm)
    exact sourceMatch_sound hI hsp (specializeTrue_sound hI hd hb s x hsrc)

/-- Move a sorted existential conjunct to a fresh universally guarded rule variable.
The other conjuncts and the successor must be independent of that variable. -/
private structure OpenWitness where
  x : EVar
  sort : String
  cond : P

private def OpenWitness.guard (w : OpenWitness) : P := w.x ∈∈ inhOf (RuleRequirement.named w.sort)
private def OpenWitness.ex (w : OpenWitness) := sExists w.x (RuleRequirement.named w.sort) w.cond
private def OpenWitness.rest (w : OpenWitness) (t : Rewrite) := (conjOps acFuel t.lhs).filter (· != w.ex)
private def OpenWitness.rule (w : OpenWitness) (t : Rewrite) : Rewrite :=
  {t with guards := sAnd t.guards w.guard, lhs := conjList (w.cond :: w.rest t)}

private def OpenWitness.valid (w : OpenWitness) (t : Rewrite) :=
  (conjOps acFuel t.lhs).contains w.ex && !(w.rest t).any (·.isFreeEvar w.x) &&
    !t.guards.isFreeEvar w.x && !(inhOf t.sort).isFreeEvar w.x && !(sNext t.rhs).isFreeEvar w.x

private theorem OpenWitness.close {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (w : OpenWitness) (t : Rewrite) (h : w.valid t = true) (hs : I ⊧ᴵ (w.rule t).pat) : I ⊧ᴵ t.pat := by
  simp only [valid, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.any_eq_false] at h
  obtain ⟨⟨⟨⟨hex,hrest⟩,hg⟩,hS⟩,hr⟩ := h
  intro e m hguards
  apply (interp_equal hd).mpr
  intro u
  refine interp_sImp.trans ⟨And.left, fun hu => ⟨hu, fun hl => ?_⟩⟩
  have hall := (conjOps_interp u acFuel _).mp hl
  obtain ⟨a,hx,hcond⟩ := interp_sExists.mp (hall _ hex)
  let f := TieEX.updX e w.x a
  have hguard : w.guard.interpret I f m := (interp_member hd).mpr ((interp_member hd).mp hx)
  have hax := (interp_equal hd).mp (hs f m (interp_sAnd.mpr
    ⟨(TieRuleConnText.noRead_of_notFree hg e a m).mpr hguards,hguard⟩)) u
  apply (TieRuleConnText.noRead_of_notFree hr e a u).mp
  apply (interp_sImp.mp (hax.mpr ((TieRuleConnText.noRead_of_notFree hS e a u).mpr hu))).2
  apply interp_conjList
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hcond
  · exact (TieRuleConnText.noRead_of_notFree (by simpa using hrest p hp) e a u).mpr (hall _ (List.mem_filter.mp hp).1)

private def open? : P → Option OpenWitness
  | .existential x body => do
    guard (x != topVar)
    let (.application _ pred, cond) ← conjParts body | none
    let (_, .application (.symbol .inh) (.symbol (.sort s))) ← conjParts pred | none
    return ⟨x,s,cond⟩
  | _ => none

private def openedRule (k : Kore.Definition) (t : Rewrite) : Bool :=
  (conjOps acFuel t.lhs).any fun p => (open? p).any fun w => w.valid t && writtenRule k (w.rule t)

/-- Certify a rewrite from an impossible guard or a settled sentence with compatible guards, match and successor. -/
def ruleEntailed (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && (rewrite? it.pat).any fun r => impossible k r.lhs || writtenRule k r || openedRule k r

/-- Every rewrite certified here holds in each model of the specification. -/
theorem ruleEntailed_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} {it : Item} (h : ruleEntailed k it = true)
    (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ it.pat := by
  simp only [ruleEntailed, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨_, r, hr, hi⟩ := h
  rw [← rewrite?_pat hr]
  rcases Bool.or_eq_true_iff.mp hi with hi | ho
  case inr =>
    simp only [openedRule, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true] at ho
    obtain ⟨_,_,w,_,hv,hok⟩ := ho
    exact w.close (RhsEntail.definedLaw hI) r hv (writtenRule_sound hI hok)
  rcases Bool.or_eq_true_iff.mp hi with hi | hw
  case inr => exact writtenRule_sound hI hw
  intro e m _
  apply (interp_equal (defOK_of fun x => hI _ (.inl (.inr ⟨x, rfl⟩)))).mpr
  intro v
  exact interp_sImp.trans ⟨And.left, fun hv => ⟨hv, fun hl => (impossible_empty hI hi e v hl).elim⟩⟩

/-- Candidate restricted rule sentences. The caller must certify the premise against its
selected readings before using it. -/
def competingPremises (k : Kore.Definition) (it : Item) : List P :=
  if it.rule != "T-axiom" then [] else
  match rewrite? it.pat with
  | none => []
  | some t =>
    let rs := Spec.rules k
    rs.flatMap fun r => if Spec.noCompetitor rs r then [] else
      [Spec.AppReading.appliedBlocks, .undefinedRhs].filterMap fun reading => do
        let ax ← Spec.ruleAxiom? rs reading r
        let p := (sourceItem k r.ad.index ax).pat
        let s ← rewrite? p
        if sourceMatch k s t then some p else none

theorem competingPremises_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {it : Item} {p : P}
    (h : p ∈ competingPremises k it) (hp : I ⊧ᴵ p) : I ⊧ᴵ it.pat := by
  unfold competingPremises at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i t ht
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
  split at h <;> try contradiction
  obtain ⟨reading,_,h⟩ := List.mem_filterMap.mp h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨ax, _, s, hs, h⟩ := h
  split at h <;> try contradiction
  rename_i ok
  cases h
  rw [← rewrite?_pat ht]
  exact sourceMatch_sound hI ok (rewrite?_pat hs ▸ hp)

end KCore.RuleEntail
