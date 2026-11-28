import KcoreSpec.EquationPremise

namespace KCore.EquationPremise
open ML KoreAML Rename TieAlpha

/-- A universally guarded equation at the variable result sort. Both the sort
guards and the complete conclusion are part of its translation. -/
structure Sentence where
  guards : P
  premise : P
  conclusion : P

def Sentence.pat (s : Sentence) : P :=
  s.guards ⇒ (sImp R s.premise s.conclusion ≡ inhOf R)

private def Guard.atoms : Guard → List P
  | .top | .member .. => []
  | .atom p => [p]
  | .both p q | .either p q => p.atoms ++ q.atoms
  | .neg p | .ex _ p | .matched _ _ p => p.atoms

/-- At both truth values of the tested predicate the clause either cannot apply,
or the settled equation applies. The target's argument memberships are available
on entry to each implication. -/
private def casesOnAtom (sg tg : Guard) (sx tx : List EVar) : Bool :=
  let probes := (tg.atoms ++ sg.atoms).eraseDups
  (if probes.isEmpty then [⊥] else probes).any fun probe =>
    [false,true].all fun b => sg.proves probe b true sx || tg.proves probe b false tx

private def argVars (s : String) (gs : List P) : List EVar :=
  gs.filterMap fun g => do
    let (x, ins) ← Print.asMember? g
    guard (ins == inhOf (named s) && x != resultVar)
    return x

private def Guard.hasExclusion : Guard → Bool
  | .neg _ => true
  | .both p q => p.hasExclusion || q.hasExclusion
  | _ => false

/-- Compare the original restricted premise with the clause at a matched argument.
A positive free-variable membership establishes which other argument names denote it.
Both membership lists are checked before instantiating the universal source axiom. -/
def argumentMatch (s : String) (x : EVar) (src dst : Sentence) : Bool :=
  let S := named s
  let sg := read S acFuel src.premise
  let tg := read S acFuel dst.premise
  let ws := conjChain acFuel src.guards
  let wt := conjChain acFuel dst.guards
  let sx := argVars s ws
  let tx := tg.known [x]
  sg.hasExclusion && wt.contains (sortGuard resultVar) && wt.contains (x ∈∈ inhOf S) &&
    ws.all (fun p => p == sortGuard resultVar || sx.any (fun z => z != resultVar && p == (z ∈∈ inhOf S))) &&
    atProbe tx dst.conclusion src.conclusion &&
    sg.pat S == src.premise && tg.pat S == dst.premise &&
    casesOnAtom sg tg sx tx

theorem argumentMatch_sound {M : Type} [Inhabited M] {I : Interpretation Sym M}
    {s : String} {x : EVar} {src dst : Sentence} {σ : M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (hs : IsSort I σ)
    (hS : ∀ w, I.evalSymb (.sort s) w ↔ w = σ)
    (h : argumentMatch s x src dst = true) (hsrc : I ⊧ᴵ src.pat) : I ⊧ᴵ dst.pat := by
  let S := named s
  let sg := read S acFuel src.premise
  let tg := read S acFuel dst.premise
  let ws := conjChain acFuel src.guards
  let sx := argVars s ws
  let tx := tg.known [x]
  simp only [argumentMatch, Bool.and_eq_true, List.contains_iff_mem,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,gr⟩,gx⟩,srcGuards⟩,concl⟩,sp⟩,tp⟩,truth⟩ := h
  intro e m hg
  let r := e.evalEvar resultVar
  let a := e.evalEvar x
  let f := uniform r a e
  have hr : IsSort I r := interp_sortsDomain.mp ((interp_member hD).mp ((conjChain_interp m _ _).mp hg _ gr))
  have ha : Inh I σ a := (interp_inhOf_of (S := S) hS).mp
    ((interp_member hD).mp ((conjChain_interp m _ _).mp hg _ gx))
  have hr' : f.evalEvar resultVar = r := by simp [f,uniform]
  have hgs : src.guards.interpret I f m := by
    apply (conjChain_interp m _ _).mpr
    intro g hit
    rcases srcGuards g hit with rfl | ⟨z, _, hne, rfl⟩
    · exact (interp_member hD).mpr (interp_sortsDomain.mpr (hr' ▸ hr))
    · apply (interp_member hD).mpr
      apply (interp_inhOf_of (S := S) hS).mpr
      simpa [f,uniform,hne] using ha
  have knownS : AtArg f a sx := by
    intro y hy
    obtain ⟨g, _, he⟩ := List.mem_filterMap.mp hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at he
    obtain ⟨⟨z,ins⟩,_,h⟩ := he
    split at h <;> simp at h
    rename_i hguard
    subst y
    have ne : z ≠ resultVar := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hguard).2
    simp [f,uniform,ne]
  apply (interp_equal hD).mpr
  intro v
  rw [interp_sImp]
  refine ⟨And.left, fun hv => ⟨hv, fun ht => ?_⟩⟩
  have htg : (tg.pat S).interpret I e v := tp ▸ ht
  have knownT : AtArg e a tx := tg.known_sound htg (List.forall_mem_singleton.mpr rfl)
  have hv' : Inh I r v := (interp_inhOf_of (S := R) (σ := r) (fun _ => Iff.rfl)).mp hv
  have hsg : (sg.pat S).interpret I f v := by
    simp only [casesOnAtom, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at truth
    obtain ⟨probe, _, casesAt⟩ := truth
    have atCase (b : Bool) (hb : Says b (probe.interpret I f v)) : (sg.pat S).interpret I f v := by
      rcases casesAt b (by cases b <;> simp) with hp | hp
      · exact sg.proves_sound hD hc hS hs hr ha hv' knownS hr' hb hp
      · exact (tg.proves_sound hD hc hS hs hr ha hv' knownT rfl hb hp htg).elim
    by_cases hp : probe.interpret I f v
    · exact atCase true hp
    · exact atCase false hp
  have hsval := ((interp_equal hD).mp (hsrc f m hgs) v).mpr
    ((interp_inhOf_of (S := R) (e := f) (σ := r) (fun _ => by simp only [interp_evar,hr'])).mpr hv')
  exact (atProbe_interp concl knownT rfl v).mpr ((interp_sImp.mp hsval).2 (sp ▸ hsg))


/-- Read an equality with an intersection on its left, checking the operand and
predicate sorts. All of the original equality, including its right side, is retained. -/
private def intersection? (S p : P) : Option (P × P) := do
  let (_, _, a, b) ← Print.asSEquals? p
  guard ((conjParts a).isSome && p == sEquals S R a b)
  return (a,b)

private def supplied (ee : List (EVar × EVar)) (atoms : List P) (p : P) : Bool :=
  atoms.any fun q => renEq acFuel ee [] p q

/-- A written intersection is equal to its right operand when every conjunct has
that value. A conjunct identical to the right operand needs no premise. -/
private def intersectionSupplied (ee : List (EVar × EVar)) (S : P) (atoms : List P) (p : P) :=
  (intersection? S p).any fun (a,b) =>
    let xs := conjChain acFuel a
    !xs.isEmpty && xs.all fun q => q == b || supplied ee atoms (sEquals S R q b)

private theorem supplied_sound {M : Type} {I : Interpretation Sym M} {e f : Valuation M}
    {ee : List (EVar × EVar)} {atoms : List P} {p : P} {v : M}
    (he : Agree ee e.evalEvar f.evalEvar) (hse : Agree [] e.evalSvar f.evalSvar)
    (hs : ∀ q ∈ atoms, q.interpret I f v) (h : supplied ee atoms p = true) : p.interpret I e v := by
  obtain ⟨q,hq,hcomp⟩ := List.any_eq_true.mp h
  exact (renEq_interp _ hcomp he hse v).mpr (hs q hq)

private theorem intersectionSupplied_sound {M : Type} [Inhabited M] {I : Interpretation Sym M}
    {e f : Valuation M} {ee : List (EVar × EVar)} {atoms : List P} {s : String} {p : P} {v r σ : M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat)
    (hS : ∀ w, I.evalSymb (.sort s) w ↔ w = σ) (hs : IsSort I σ)
    (hr : IsSort I r) (hR : e.evalEvar resultVar = r) (hv : Inh I r v)
    (he : Agree ee e.evalEvar f.evalEvar) (hse : Agree [] e.evalSvar f.evalSvar)
    (available : ∀ q ∈ atoms, q.interpret I f v)
    (h : intersectionSupplied ee (named s) atoms p = true) : p.interpret I e v := by
  simp only [intersectionSupplied, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,read,nonempty,each⟩ := h
  simp only [intersection?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, guard] at read
  obtain ⟨⟨_,_,l,rhs⟩,_,read⟩ := read
  split at read <;> simp at read
  rename_i check
  obtain ⟨rfl,rfl⟩ := read
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).2]
  have hR' : ∀ w, R.interpret I e w ↔ w = r := fun _ => by simp only [interp_evar,hR]
  have eqAt := fun q => interp_sEquals (φ := q) (ψ := rhs) (S := named s) hD hc hS hR' hs hr v
  apply (eqAt l).mpr ⟨hv, ?_⟩
  cases hxs : conjChain acFuel l with
  | nil => simp [hxs] at nonempty
  | cons first rest =>
    have allEq (q) (hq : q ∈ first :: rest) : ∀ w, Inh I σ w → (q.interpret I e w ↔ rhs.interpret I e w) := by
      rcases each q (hxs ▸ hq) with rfl | suppliedEq
      · exact fun _ _ => Iff.rfl
      · exact ((eqAt q).mp (supplied_sound he hse available suppliedEq)).2
    intro w hw
    simpa only [conjChain_interp w acFuel l, hxs] using
      EquationGuard.intersection_eq_of_each allEq w hw

private def equationVars (s : Sentence) :=
  (freeOcc [] s.conclusion ++ freeOcc [] s.premise ++ freeOcc [] s.guards).eraseDups

/-- Compare the clause with a written equation containing a conjunct-wise requires.
The free-variable correspondence must preserve the result sort, the memberships,
the conclusion and every required operand. -/
def conjunctiveMatch (s : String) (src dst : Sentence) : Bool :=
  let S := named s
  let goals := conjOps acFuel src.premise
  let atoms := conjOps acFuel dst.premise
  let ee := (equationVars src).zip (equationVars dst)
  goals.any (fun p => (intersection? S p).isSome) &&
    (conjChain acFuel dst.guards).contains (sortGuard resultVar) && varOK ee resultVar resultVar &&
    renEq acFuel ee [] src.conclusion dst.conclusion &&
    renLe acFuel (sw ee) [] dst.guards src.guards &&
    goals.all fun p => supplied ee atoms p || intersectionSupplied ee S atoms p

theorem conjunctiveMatch_sound {M : Type} [Inhabited M] {I : Interpretation Sym M}
    {s : String} {src dst : Sentence} {σ : M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (hs : IsSort I σ)
    (hS : ∀ w, I.evalSymb (.sort s) w ↔ w = σ)
    (h : conjunctiveMatch s src dst = true) (hsrc : I ⊧ᴵ src.pat) : I ⊧ᴵ dst.pat := by
  simp only [conjunctiveMatch, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨_,gr⟩,sameR⟩,concl⟩,guards⟩,goals⟩ := h
  intro f m hgs
  let ee := (equationVars src).zip (equationVars dst)
  let e : Valuation M := ⟨lft ee f.evalEvar,f.evalSvar⟩
  have he : Agree ee e.evalEvar f.evalEvar := lft_agree ee _
  have se : Agree [] e.evalSvar f.evalSvar := agree_nil _
  have hR := he _ _ sameR
  have hr := interp_sortsDomain.mp ((interp_member hD).mp ((conjChain_interp m _ _).mp hgs _ gr))
  have row := (interp_equal hD).mp (hsrc e m (renLe_interp _ guards (agree_sw he) (agree_nil _) m hgs))
  apply (interp_equal hD).mpr
  intro v
  rw [interp_sImp]
  refine ⟨And.left,fun hv => ⟨hv,fun hp => ?_⟩⟩
  have hR' : ∀ w, R.interpret I e w ↔ w = f.evalEvar resultVar := fun _ => by simp only [interp_evar,hR]
  have hv' := (interp_inhOf_of (S := R) (σ := f.evalEvar resultVar) (fun _ => Iff.rfl)).mp hv
  apply (renEq_interp _ concl he se v).mp
  apply (interp_sImp.mp ((row v).mpr ((interp_inhOf_of hR').mpr hv'))).2
  apply (conjOps_interp v acFuel _).mpr
  intro p hit
  have atDst := (conjOps_interp v acFuel _).mp hp
  rcases goals p hit with ha | ha
  · exact supplied_sound he se atDst ha
  · exact intersectionSupplied_sound hD hc hS hs hr hR hv' he se atDst ha

end KCore.EquationPremise

namespace KCore.RhsEntail
open ML KoreAML Rename TieAlpha

/-- A translated guarded equation at a constant result sort. -/
structure Equation where
  guards : P
  predSort : P
  result : String
  premise : P
  lhs : P
  rhs : P

abbrev Equation.sort (q : Equation) : P := sym (.sort q.result)

def Equation.pat (q : Equation) : P :=
  q.guards ⇒ (sImp q.predSort q.premise (sEquals q.sort q.predSort q.lhs q.rhs) ≡ inhOf q.predSort)

/-- The two operands proposed by the shape of a sorted implication. -/
def impArgs? (p : P) : Option (P × P) := do
  let (_, n, b) ← orParts p
  let (a, _) ← notParts n
  return (a, b)

private def decode (p : P) : Option Equation := do
  let .implication ws eq := p | none
  let (imp, .application (.symbol .inh) r) ← eqParts eq | none
  let (pre, conclusion) ← impArgs? imp
  let (.application (.application (.application (.symbol .ceil) (.symbol (.sort s))) _) inner, _) ←
    notParts conclusion | none
  let (iffPat, _) ← notParts inner
  let (first, _) ← conjParts iffPat
  let (lhs, rhs) ← impArgs? first
  return ⟨ws, r, s, pre, lhs, rhs⟩

/-- Read operands for the matcher and verify the entire AML image, including its sort guards. -/
def equation? (p : P) : Option Equation :=
  (decode p).filter (fun q => q.pat == p)

theorem equation?_pat {p : P} {q : Equation} (h : equation? p = some q) : q.pat = p :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

private def Equation.sentence (q : Equation) : EquationPremise.Sentence :=
  ⟨q.guards, q.premise, sEquals q.sort q.predSort q.lhs q.rhs⟩

private theorem Equation.sentence_pat {q : Equation} (h : q.predSort = EquationPremise.R) :
    q.sentence.pat = q.pat := by simp only [sentence, EquationPremise.Sentence.pat, Equation.pat, h]

/-- The outer guard supplies the sort of the argument used for the exclusion witness. -/
private def Equation.argument? (q : Equation) : Option (String × EVar) := do
  let .application _ (.evar x) := q.lhs | none
  (conjChain acFuel q.guards).findSome? fun g => do
    let (y,.application (.symbol .inh) (.symbol (.sort s))) ← Print.asMember? g | none
    guard (x == y)
    return (s,x)

/-- Match the premise of a settled equation against a clause with the same conclusion.
The conjunct-wise requires uses the declared Bool sort. A written exclusion uses
the sort of its matched argument. -/
def premiseMatch (declared : String → Bool) (s t : Equation) : Bool :=
  s.predSort == EquationPremise.R && t.predSort == EquationPremise.R &&
    ((declared "SortBool" && EquationPremise.conjunctiveMatch "SortBool" s.sentence t.sentence) ||
      t.argument?.any fun (n,x) => declared n && EquationPremise.argumentMatch n x s.sentence t.sentence)

theorem premiseMatch_sound {M : Type} [Inhabited M] {I : Interpretation Sym M}
    {declared : String → Bool} {s t : Equation} (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat)
    (sorts : ∀ n, declared n = true → ∃ σ, IsSort I σ ∧ ∀ w, I.evalSymb (.sort n) w ↔ w = σ)
    (h : premiseMatch declared s t = true) (hsrc : I ⊧ᴵ s.pat) : I ⊧ᴵ t.pat := by
  simp only [premiseMatch, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨sr,tr⟩,h⟩ := h
  rw [← Equation.sentence_pat sr] at hsrc
  rw [← Equation.sentence_pat tr]
  rcases h with ⟨hd,hm⟩ | ⟨⟨n,x⟩,_,hd,hm⟩
  · obtain ⟨_,hs,hS⟩ := sorts _ hd
    exact EquationPremise.conjunctiveMatch_sound hD hc hs hS hm hsrc
  · obtain ⟨_,hs,hS⟩ := sorts _ hd
    exact EquationPremise.argumentMatch_sound hD hc hs hS hm hsrc

end KCore.RhsEntail
