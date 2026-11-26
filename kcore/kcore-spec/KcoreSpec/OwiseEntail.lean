import KcoreSpec.Rename
import KcoreSpec.FaithfulTr
import KcoreSpec.SpecConv
import KcoreSpec.RegistryOwn

/-! Entailment between the restricted t12 equation and a clause with an explicit
competitor exclusion. All comparisons below are over translated AML patterns. -/
namespace KCore.OwiseEntail

open ML KoreAML TieAlpha Rename

/-- Compare atoms under a relation on element variables. Binders shadow the relation
on both sides, including where a clause reuses an outer variable name in its exclusion. -/
def same (rel : EVar → EVar → Bool) : P → P → Bool
  | .evar x, .evar y => rel x y
  | .svar x, .svar y => x == y
  | .symbol x, .symbol y => x == y
  | .bottom, .bottom => true
  | .application a b, .application c d
  | .implication a b, .implication c d => same rel a c && same rel b d
  | .existential x a, .existential y b =>
    same (fun u v => if u == x || v == y then u == x && v == y else rel u v) a b
  | _, _ => false

private theorem same_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {rel : EVar → EVar → Bool} {a b : P} {e f : Valuation M}
    (h : same rel a b = true) (he : ∀ x y, rel x y = true → e.evalEvar x = f.evalEvar y)
    (hs : e.evalSvar = f.evalSvar) (m : M) : a.interpret I e m ↔ b.interpret I f m := by
  unfold same at h
  split at h
  · simp only [Pattern.interpret, he _ _ h]
  · simp only [beq_iff_eq] at h
    subst_vars
    simp only [Pattern.interpret, hs]
  · simp only [beq_iff_eq] at h
    subst_vars
    rfl
  · rfl
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Pattern.interpret]
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (same_interp ha he hs u) (and_congr (same_interp hb he hs v) Iff.rfl)
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact imp_congr (same_interp ha he hs m) (same_interp hb he hs m)
  · rename_i x a y b
    apply exists_congr
    intro w
    apply same_interp h (e := ⟨Function.update e.evalEvar x w, e.evalSvar⟩)
      (f := ⟨Function.update f.evalEvar y w, f.evalSvar⟩) _ hs
    intro u v huv
    split at huv
    · simp only [Bool.and_eq_true, beq_iff_eq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact (Function.update_same u w e.evalEvar).trans (Function.update_same v w f.evalEvar).symm
    · rename_i hn
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      simpa [Function.update_noteq hn.1, Function.update_noteq hn.2] using he u v huv
  · cases h
termination_by sizeOf a

/-- A prefix of sorted existentials, retaining each binder's membership guard. -/
structure Spine where
  vars : List EVar
  guards : List P
  body : P

/-- Pull a membership through inner binders only when those variables are fresh in it. -/
def peel : Nat → P → Spine
  | n+1, p@(.existential x q) =>
    match conjParts q with
    | some (g, b) =>
      let inner := peel n b
      if inner.vars.all (fun y => !g.isFreeEvar y) then
        ⟨x :: inner.vars, g :: inner.guards, inner.body⟩
      else ⟨[], [], p⟩
    | none => ⟨[], [], p⟩
  | _, p => ⟨[], [], p⟩

private def Outside {M : Type} (xs : List EVar) (e f : Valuation M) :=
  (∀ x, x ∉ xs → e.evalEvar x = f.evalEvar x) ∧ e.evalSvar = f.evalSvar

private theorem unaffected {M : Type} {I : Interpretation KoreAML.Sym M} {g : P}
    {xs : List EVar} {e f : Valuation M} (ho : Outside xs e f)
    (hg : xs.all (fun y => !g.isFreeEvar y) = true) (m : M) :
    g.interpret I e m ↔ g.interpret I f m :=
  only_free_var_relevant _ _ _ _ (fun x hx => ho.1 x fun h =>
    by simpa [hx] using List.all_eq_true.mp hg x h)
    (fun _ _ => congrFun ho.2 _) m

/-- Within a sorted existential prefix, all memberships and the body hold at one
valuation differing from the outer valuation only on the bound variables. -/
private def Holds {M : Type} (I : Interpretation KoreAML.Sym M) (s : Spine)
    (e : Valuation M) (m : M) : Prop :=
  ∃ f, Outside s.vars e f ∧ (∀ g ∈ s.guards, g.interpret I f m) ∧ s.body.interpret I f m

private theorem holds_nil {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {p : P} {m : M} : Holds I ⟨[], [], p⟩ e m ↔ p.interpret I e m := by
  constructor
  · rintro ⟨f, ho, _, hp⟩
    have he : e.evalEvar = f.evalEvar := funext fun x => ho.1 x (by simp)
    have hs := ho.2
    exact (only_free_var_relevant _ _ _ _ (fun x _ => congrFun he x) (fun x _ => congrFun hs x) m).mpr hp
  · intro h
    exact ⟨e, ⟨fun _ _ => rfl, rfl⟩, by simp, h⟩

private theorem holds_cons {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {s : Spine} {x : EVar} {g : P} {m : M} (hg : s.vars.all (fun y => !g.isFreeEvar y) = true) :
    Holds I ⟨x :: s.vars, g :: s.guards, s.body⟩ e m ↔
      ∃ w, let e' : Valuation M := ⟨Function.update e.evalEvar x w, e.evalSvar⟩
           g.interpret I e' m ∧ Holds I s e' m := by
  constructor
  · rintro ⟨f, ho, hgs, hb⟩
    let e' : Valuation M := ⟨Function.update e.evalEvar x (f.evalEvar x), e.evalSvar⟩
    have h' : Outside s.vars e' f := by
      refine ⟨fun y hy => ?_, ho.2⟩
      by_cases h : y = x
      · subst y; simp [e']
      · exact (Function.update_noteq h ..).trans (ho.1 y (by simp [h, hy]))
    exact ⟨_, (unaffected h' hg m).mpr (hgs g (.head _)),
      f, h', fun a ha => hgs a (.tail _ ha), hb⟩
  · rintro ⟨w, h, f, ho, hgs, hb⟩
    refine ⟨f, ⟨fun y hy => ?_, ho.2⟩, ?_, hb⟩
    · simp only [List.mem_cons, not_or] at hy
      exact (Function.update_noteq hy.1 ..).symm.trans (ho.1 y hy.2)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (unaffected ho hg m).mp h
      · exact hgs a ha

private theorem peel_interp {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    (m : M) : ∀ n (p : P), Holds I (peel n p) e m ↔ p.interpret I e m
  | 0, p => holds_nil
  | n+1, .existential x q => by
    simp only [peel]
    split
    · rename_i g b hq
      split
      · rename_i hg
        rw [holds_cons hg, conjParts_eq hq]
        apply exists_congr
        intro w
        rw [interpret_conj]
        exact and_congr_right fun _ => peel_interp m n b
      · exact holds_nil
    · exact holds_nil
  | _+1, .evar _ | _+1, .svar _ | _+1, .bottom | _+1, .symbol _
  | _+1, .implication _ _ | _+1, .application _ _ | _+1, .mu _ _ => holds_nil


/-- Extra conjuncts (including top) may be discarded. To reorder the remaining
conjuncts, check each target operand independently in the source. -/
private def covers (rel : EVar → EVar → Bool) (src dst : List P) : Bool :=
  dst.all fun b => src.any fun a => same rel a b

private theorem covers_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {rel : EVar → EVar → Bool} {src dst : List P} {e f : Valuation M} {m : M}
    (h : covers rel src dst = true) (he : ∀ x y, rel x y = true → e.evalEvar x = f.evalEvar y)
    (hs : e.evalSvar = f.evalSvar) (ha : ∀ a ∈ src, a.interpret I e m) :
    ∀ b ∈ dst, b.interpret I f m := by
  intro b hb
  obtain ⟨a, ham, hab⟩ := List.any_eq_true.mp (List.all_eq_true.mp h b hb)
  exact (same_interp hab he hs m).mp (ha a ham)

/-- Pair an exclusion's bound variables by their occurrences in its predicate and arguments.
The map only proposes witnesses. The checker verifies every use and every sort membership. -/
private def bindings (src dst : P) : List (EVar × EVar) :=
  (freeOcc [] dst).zip (freeOcc [] src)

private def branchAtoms (b : Spine) : List P := b.guards ++ conjOps acFuel b.body

/-- A bound variable equated with an argument may be replaced by that argument, also
when other sorted existentials separate the binder and the argument membership. -/
private def aliases (s : Spine) (x : EVar) := OnePoint.forcedBy x acFuel s.body

private theorem aliases_interp {M : Type} {I : Interpretation KoreAML.Sym M} {s : Spine}
    {e : Valuation M} {m : M} {x z : EVar} (hz : z ∈ aliases s x) (hb : s.body.interpret I e m) :
    e.evalEvar z = e.evalEvar x := OnePoint.forcedBy_interp _ _ _ _ hz hb

/-- Under the opened prefixes, a target binder takes its proposed source witness.
An unbound target variable keeps its outer meaning. -/
private def baseVar (ee : List (EVar × EVar)) (s t : Spine) (bs : List (EVar × EVar))
    (x y : EVar) : Bool :=
  if y ∈ t.vars then x == (bs.lookup y).getD y else decide (x ∉ s.vars) && varOK ee x y

private def checkBindings (ee : List (EVar × EVar)) (s t : Spine) (bs : List (EVar × EVar)) : Bool :=
  let base := baseVar ee s t bs
  let eqs := s.vars.map fun x => (x, aliases s x)
  covers (fun x y => base x y || ((eqs.lookup x).getD []).any (base · y))
    (branchAtoms s) (branchAtoms t)

private theorem lookup_alias {s : Spine} {x z : EVar}
    (h : z ∈ (((s.vars.map fun u => (u, aliases s u)).lookup x).getD [])) : z ∈ aliases s x := by
  generalize s.vars = vs at h
  induction vs with
  | nil => simp at h
  | cons u us ih =>
    by_cases he : u = x
    · subst u; simpa using h
    · have hxu : (x == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      apply ih; simpa [List.lookup, hxu] using h

private theorem checkBindings_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {s t : Spine} {ee bs : List (EVar × EVar)} {e f : Valuation M} {m : M}
    (hc : checkBindings ee s t bs = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) : Holds I s e m → Holds I t f m := by
  rintro ⟨v, hvs, hguards, hbody⟩
  let w : Valuation M := ⟨fun y => if y ∈ t.vars then v.evalEvar ((bs.lookup y).getD y)
                                    else f.evalEvar y, f.evalSvar⟩
  have hb : ∀ x y, baseVar ee s t bs x y = true → v.evalEvar x = w.evalEvar y := by
    intro x y h
    by_cases hy : y ∈ t.vars
    · simpa [baseVar, w, hy] using congrArg v.evalEvar (show x = (bs.lookup y).getD y by
        simpa [baseVar, hy] using h)
    · simp only [baseVar, hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hvs.1 x h.1).symm.trans (by simpa [w, hy] using he x y h.2)
  have ha : ∀ a ∈ branchAtoms s, a.interpret I v m := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hguards a ha
    · exact (conjOps_interp m _ _).mp hbody a ha
  have ht := covers_interp (I := I) (f := w) hc (fun x y h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hb x y h
    · obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp h
      exact (aliases_interp (lookup_alias hz) hbody).symm.trans (hb z y hzy))
    (hvs.2.symm.trans hs) ha
  exact ⟨w, ⟨fun y hy => by simp [w, hy], rfl⟩,
    fun g hg => ht g (List.mem_append_left _ hg),
    (conjOps_interp m _ _).mpr fun a ha => ht a (List.mem_append_right _ ha)⟩

/-- Match one competitor application to one exclusion operand. The application body
puts the renamed premise before the additional argument memberships. -/
def branchLe (ee : List (EVar × EVar)) (a b : P) : Bool :=
  let s := peel acFuel a
  let t := peel acFuel b
  let primary := ((conjParts s.body).map Prod.fst).getD s.body
  checkBindings ee s t (bindings primary t.body) ||
    checkBindings ee s t (bindings s.body t.body)

theorem branchLe_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {ee : List (EVar × EVar)} {a b : P} {e f : Valuation M} {m : M}
    (h : branchLe ee a b = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (ha : a.interpret I e m) : b.interpret I f m := by
  apply (peel_interp m acFuel b).mp
  have h' := (peel_interp m acFuel a).mpr ha
  rcases Bool.or_eq_true_iff.mp h with h | h <;> exact checkBindings_interp h he hs h'

/-- A translated equation with a negated disjunction in its premise. In the
specification the restriction follows the written premise. In Γ it comes first. -/
structure GuardedEq where
  memberships : P
  sort : P
  premise : P
  applications : P
  conclusion : P

def GuardedEq.pat (q : GuardedEq) (source : Bool) : P :=
  let neg := sNot q.sort q.applications
  let prem := if source then sAnd q.premise neg else sAnd neg q.premise
  q.memberships ⇒ (sImp q.sort prem q.conclusion ≡ inhOf q.sort)

/-- Read the two conjuncts, checking the full translation including all sort guards. -/
private def readEq? (source : Bool) (p : P) : Option GuardedEq := do
  let .implication ws eq := p | none
  let (imp, .application (.symbol .inh) sort) ← eqParts eq | none
  let (_, np, rhs) ← orParts imp
  let (prem, _) ← notParts np
  let (a,b) ← conjParts prem
  let (app, _) ← notParts (if source then b else a)
  return ⟨ws, sort, (if source then a else b), app, rhs⟩

def equation? (source : Bool) (p : P) : Option GuardedEq :=
  (readEq? source p).filter (fun q => q.pat source == p)

private theorem equation?_pat {side : Bool} {p : P} {q : GuardedEq}
    (h : equation? side p = some q) : q.pat side = p := by
  exact beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

/-- A candidate correspondence obtained from the conclusion and the clause's own
premise. Exclusion binders may shadow free variables of that premise. -/
private def signatureVars (q : GuardedEq) (p : P) : List EVar :=
  (freeOcc [] q.conclusion ++ freeOcc [] p ++ freeOcc [] q.memberships).eraseDups

private def ownPrem (p : P) : P :=
  match conjParts p with
  | some (a,b) => if sortedNot a then b else p
  | none => p

private def clauseEnv (s t : GuardedEq) :=
  (signatureVars s (ownPrem s.premise)).zip (signatureVars t t.premise)

/-- Compare the two inclusions in the antecedent and retain the equation conclusion.
Every operand of the theory's competitor disjunction needs a witness in Γ's exclusion. -/
def equationLe (s t : GuardedEq) : Bool :=
  let ee := clauseEnv s t
  let back := sw ee
  renEq acFuel ee [] s.conclusion t.conclusion &&
    renEq acFuel ee [] (inhOf s.sort) (inhOf t.sort) &&
    renLe acFuel back [] t.memberships s.memberships &&
    (renLe acFuel back [] t.premise s.premise ||
      renLe acFuel back [] (sAnd (sNot t.sort t.applications) t.premise) s.premise) &&
    (orChain (inhOf s.sort) acFuel s.applications).all fun a =>
      (orChain (inhOf t.sort) acFuel t.applications).any fun b => branchLe ee a b

/-- Γ's guarded equation follows from the restricted theory sentence when each
competitor application lies in Γ's exclusion. -/
theorem equationLe_sound {s t : GuardedEq} (h : equationLe s t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hS : I ⊧ᴵ s.pat true) : I ⊧ᴵ t.pat false := by
  simp only [equationLe, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hi⟩, hw⟩, hp⟩, happs⟩ := h
  intro f m
  let ee := clauseEnv s t
  let e : Valuation M := ⟨lft ee f.evalEvar, f.evalSvar⟩
  have he : Agree ee e.evalEvar f.evalEvar := lft_agree ee _
  have hs : Agree [] e.evalSvar f.evalSvar := agree_nil _
  have hb : Agree [] f.evalSvar e.evalSvar := agree_nil _
  simp only [GuardedEq.pat, Bool.false_eq_true, ↓reduceIte, interpret_impl, interp_equal hD, interp_sImp, interp_sAnd, interp_sNot]
  intro hws v
  have hws' := renLe_interp _ hw (agree_sw he) hb _ hws
  have hS' := hS e m
  simp only [GuardedEq.pat, ↓reduceIte, interpret_impl, interp_equal hD, interp_sImp, interp_sAnd, interp_sNot] at hS'
  constructor
  · exact And.left
  · intro ht
    refine ⟨ht, fun ⟨⟨hno, _⟩, hbase⟩ => ?_⟩
    have hi' := (renEq_interp _ hi he hs v).mpr ht
    have hbase' : s.premise.interpret I e v := by
      rcases hp with hp | hp
      · exact renLe_interp _ hp (agree_sw he) hb _ hbase
      · exact renLe_interp _ hp (agree_sw he) hb _
          (interp_sAnd.mpr ⟨interp_sNot.mpr ⟨hno, ht⟩, hbase⟩)
    apply (renEq_interp _ hc he hs v).mp
    apply ((hS' hws' v).mpr hi').2
    refine ⟨hbase', ⟨fun happ => ?_, hi'⟩⟩
    obtain ⟨⟨a, ha, hav⟩, _⟩ := (orChain_interp _ v acFuel _).mp ⟨happ, hi'⟩
    obtain ⟨b, hb', hab⟩ := happs a ha
    exact hno ((orChain_interp _ v acFuel _).mpr
      ⟨⟨b, hb', branchLe_interp hab he rfl hav⟩, ht⟩).1


private def sourceItem (k : Kore.Definition) (i : Nat) (ax : Kore.Axiom) : Item :=
  Spec.axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩

/-- Search the settled, restricted equations whose function occurs in Γ's conclusion. -/
def owiseEntailed (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && (equation? false it.pat).any fun t =>
    let names := psymsAcc t.conclusion []
    let es := Spec.eqns k
    es.any fun r => names.contains (.symbol r.fn.ident.name) &&
      ((Spec.eqState es r).toOption.any (!·.isEmpty)) && Spec.eqSettled es r &&
      (Spec.eqAxiom? es r).any fun ax =>
        (equation? true (sourceItem k r.ad.index ax).pat).any (equationLe · t)

/-- Every certified item follows from the settled equation sentence in the text's
theory. Definedness, used to read the outer AML equality, is also in that theory. -/
theorem owiseEntailed_sound {k : Kore.Definition} {it : Item} (h : owiseEntailed k it = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ it.pat := by
  simp only [owiseEntailed, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true] at h
  obtain ⟨_, t, ht, r, hr, ⟨⟨_, _⟩, hsettled⟩, ax, hax, s, hs, hm⟩ := h
  have hmem : (r.ad.index, ax) ∈ Spec.eqSpec k := by
    apply List.mem_filterMap.mpr
    exact ⟨r, hr, by simp [hsettled, hax]⟩
  have hc : sourceItem k r.ad.index ax ∈ Spec.convSentences k := by
    unfold Spec.convSentences
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩))))))
  have hD : DefOK I := defOK_of fun x => hI _ (.inl (.inr ⟨x, rfl⟩))
  rw [← equation?_pat ht]
  apply equationLe_sound hm hD
  rw [equation?_pat hs]
  exact hI _ (.inl (.inl ⟨_, List.mem_append_right _ hc, rfl⟩))

end KCore.OwiseEntail
