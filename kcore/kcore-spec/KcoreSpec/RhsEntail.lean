import KcoreSpec.OwiseEntail
import KcoreSpec.EquationUnionWitness
import KcoreSpec.SetVarIn
import KcoreSpec.TieRhs
import KcoreSpec.TieInstArity

/-! Certificates for changes of right side in the settled equation sentences. -/
namespace KCore.RhsEntail
open ML KoreAML TieAlpha Rename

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

private def impArgs (p : P) : Option (P × P) := do
  let (_, n, b) ← orParts p
  let (a, _) ← notParts n
  return (a, b)

private def decode (p : P) : Option Equation := do
  let .implication ws eq := p | none
  let (imp, .application (.symbol .inh) r) ← eqParts eq | none
  let (pre, conclusion) ← impArgs imp
  let (.application (.application (.application (.symbol .ceil) (.symbol (.sort s))) _) inner, _) ←
    notParts conclusion | none
  let (iffPat, _) ← notParts inner
  let (first, _) ← conjParts iffPat
  let (lhs, rhs) ← impArgs first
  return ⟨ws, r, s, pre, lhs, rhs⟩

/-- Read operands for the matcher and verify the entire AML image, including its sort guards. -/
def equation? (p : P) : Option Equation :=
  (decode p).filter (fun q => q.pat == p)

theorem equation?_pat {p : P} {q : Equation} (h : equation? p = some q) : q.pat = p :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

/-- Transport a settled equation along a stronger premise and agreement of the two right sides
on the result carrier, under that premise. -/
theorem replaceRhs {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {q : Equation} {pre rhs : P} (h : I ⊧ᴵ q.pat)
    (hp : ∀ (e : Valuation M) v, pre.interpret I e v → q.premise.interpret I e v)
    (hr : ∀ (e : Valuation M) m, q.guards.interpret I e m → ∀ v,
      (inhOf q.predSort).interpret I e v → pre.interpret I e v → ∀ a,
      (inhOf q.sort).interpret I e a → (q.rhs.interpret I e a ↔ rhs.interpret I e a)) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  intro e m hw
  have src := (interp_equal hD).mp (h e m hw)
  apply (interp_equal hD).mpr
  intro v
  rw [interp_sImp]
  refine ⟨And.left, fun hv => ⟨hv, fun hpre => ?_⟩⟩
  exact (TieRhs.sEquals_congr (hr e m hw v hv hpre) v).mp
    ((interp_sImp.mp ((src v).mpr hv)).2 (hp e v hpre))


private abbrev named (s : String) : P := sym (.sort s)
private def dv (s l : String) : P := sym (.dv l) ⬝ named s
private def R : P := .evar ⟨1⟩

private def declared (k : Kore.Definition) (s : String) :=
  k.sortDecls.any fun d => d.name == s && d.params.isEmpty

private def hookedBool (k : Kore.Definition) (s : String) :=
  (Spec.hookedSorts k "BOOL.Bool").any fun t => decide (t = Spec.namedSort s)

section Models
variable {k : Kore.Definition} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

omit [Inhabited M] in
private theorem definedLaw (hI : I ⊧ᴵP Spec.specFull k) : DefOK I :=
  defOK_of fun x => hI _ (.inl (.inr ⟨x, rfl⟩))

omit [Inhabited M] in
private theorem signatureLaw (hI : I ⊧ᴵP Spec.specFull k) {it : Item}
    (h : it ∈ (Theory.ofDefinition k).signature) : I ⊧ᴵ it.pat :=
  hI _ (.inl (.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ h), rfl⟩))

omit [Inhabited M] in
private theorem ceilLaw (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ ceilDefItem.pat := by
  apply signatureLaw hI
  simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact .inl (.inl (.inr (.inr trivial)))

private theorem carrier (hI : I ⊧ᴵP Spec.specFull k) {s : String} (h : declared k s = true) :
    ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort s) a ↔ a = σ) ∧ ∃ n, Inh I σ n := by
  obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hn
  obtain ⟨n, ps, b⟩ := d
  obtain ⟨rfl, rfl⟩ := hn
  obtain ⟨σ, hS, hσ⟩ := sortConst_of (definedLaw hI) (signatureLaw hI (sortConst_mem_sig hd))
  have hne : I ⊧ᴵ (nonemptyItem ⟨n, [], b⟩).pat := by
    apply signatureLaw hI
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩)))))
  obtain ⟨n, hi⟩ := nonempty_of (definedLaw hI) hne (e := val0)
  exact ⟨σ, hσ, hS, n, (interp_inhOf_of hS).mp hi⟩

omit [Inhabited M] in
private theorem boolLaw (hI : I ⊧ᴵP Spec.specFull k) {s : String} (hb : hookedBool k s = true)
    {ax : Kore.Axiom} (ha : ax ∈ Spec.boolAxioms (Spec.namedSort s)) :
    I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute" ax).pat := by
  apply hI _ (.inl (.inl ⟨_, List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨("kk:t405-hook-attribute", ax), ?_, rfl⟩))), rfl⟩))
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨_, (show Spec.namedSort s ∈ Spec.hookedSorts k "BOOL.Bool" by simpa [hookedBool, List.any_eq_true] using hb), List.mem_map.mpr ⟨ax, ha, rfl⟩⟩))

/-- Bool coverage and apartness distinguish its literals at every inhabitant. -/
private theorem falseEnsures {s t : String} (hI : I ⊧ᴵP Spec.specFull k)
    (hs : declared k s = true) (ht : declared k t = true) (hb : hookedBool k s = true)
    (e : Valuation M) (m : M) :
    ¬ (sEquals (named s) (named t) (dv s "false") (dv s "true")).interpret I e m := by
  obtain ⟨β, hβ, hB, b, hbi⟩ := carrier hI hs
  obtain ⟨σ, hσ, hS, _⟩ := carrier hI ht
  have hi : (inhOf (named s)).interpret I e b := (interp_inhOf_of hB).mpr hbi
  have cover := boolLaw hI hb (ax := ⟨[], .or (Spec.namedSort s)
    [.dv (Spec.namedSort s) "true", .dv (Spec.namedSort s) "false"], []⟩) (by simp [Spec.boolAxioms])
  have apart := boolLaw hI hb (ax := Spec.dvApartAx (Spec.namedSort s) "true" "false") (by simp [Spec.boolAxioms])
  have law (p : P) (hp : I ⊧ᴵ (conjList [] ⇒ (p ≡ inhOf (named s)))) : p.interpret I e b :=
    (((interp_equal (definedLaw hI)).mp (hp e b (by simp [conjList])) b).mpr hi)
  have hc := (interp_sOr.mp (law (sOr (named s) (dv s "true") (dv s "false")) cover)).2
  have ha := (interp_sNot.mp (law (sNot (named s) (sAnd (dv s "true") (dv s "false"))) apart)).1
  intro he
  have he' := ((interp_sEquals (S := named s) (S' := named t) (definedLaw hI) (ceilLaw hI)
    hB hS hβ hσ m).mp he).2 b hbi
  exact ha (interp_sAnd.mpr (hc.elim (fun h => ⟨h, he'.mpr h⟩) (fun h => ⟨he'.mp h, h⟩)))

end Models

/-- The false postcondition may accompany any placeholder. -/
private def emptyMatch (k : Kore.Definition) (s : Equation) (pre rhs : P) : Bool := Id.run do
  let some (ph, post) := conjParts rhs | return false
  let some (.application (.application (.application (.symbol .ceil) (.symbol (.sort b))) _) _, _) :=
    notParts post | return false
  return declared k b && declared k s.result && hookedBool k b && pre == s.premise &&
    s.rhs == sAnd (sBot s.sort) (sTop s.sort) &&
    rhs == sAnd ph (sEquals (named b) s.sort (dv b "false") (dv b "true"))

private theorem emptyMatch_sound {k : Kore.Definition} {q : Equation} {pre rhs : P}
    (h : emptyMatch k q pre rhs = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) (hs : I ⊧ᴵ q.pat) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  unfold emptyMatch at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, ht⟩, hook⟩, rfl⟩, src⟩, rfl⟩ := h
  apply replaceRhs (definedLaw hI) hs (fun _ _ h => h)
  intro e m _ v _ _ a _
  rw [src, interp_sAnd, sBot, interp_sNot, interp_sAnd]
  exact ⟨fun h => (h.1.1 h.2).elim, fun h => (falseEnsures hI hb ht hook e a h.2).elim⟩


open EquationBinders (bindVal fresh existsAt)

private def singletonBody (s : String) (x : EVar) (p : P) : P :=
  sExists x (named s) (sEquals (named s) R (.evar x) p)

/-- A sorted functional witness identifies exactly one point on the result carrier. -/
private theorem singletonAt {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {s : String} {x : EVar} {p : P} {e : Valuation M} {σ v : M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (hs : IsSort I σ)
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hR : IsSort I (e.evalEvar ⟨1⟩))
    (hx : x ≠ ⟨1⟩) (hf : p.isFreeEvar x = false) (h : (singletonBody s x p).interpret I e v) :
    ∃ w, Inh I σ w ∧ ∀ a, Inh I σ a → (p.interpret I e a ↔ a = w) := by
  obtain ⟨w, hw, he⟩ := (existsAt hD).mp h
  have hr : ∀ a, R.interpret I (bindVal e x w) a ↔ a = e.evalEvar ⟨1⟩ := by
    simp [R, interp_evar, Function.update_noteq (Ne.symm hx)]
  have eq := ((interp_sEquals (S := named s) hD hc hS hr hs hR v).mp he).2
  refine ⟨w, (interp_inhOf_of hS).mp hw, fun a ha => ?_⟩
  rw [← fresh hf e w a]
  simpa only [interp_evar, Function.update_same] using (eq a ha).symm

private theorem literalAt {k : Kore.Definition} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} {s l : String} {σ n : M}
    (hI : I ⊧ᴵP Spec.specFull k) (hb : hookedBool k s = true) (hl : l = "true" ∨ l = "false")
    (hs : IsSort I σ) (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hn : Inh I σ n)
    (e : Valuation M) :
    ∃ w, Inh I σ w ∧ ∀ a, Inh I σ a → ((dv s l).interpret I e a ↔ a = w) := by
  have ax := boolLaw hI hb (ax := Spec.dvOneAx (Spec.namedSort s) l) (by
    rcases hl with rfl | rfl <;> simp [Spec.boolAxioms])
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have one : I ⊧ᴵ (sortGuard ⟨1⟩ ⇒ (singletonBody s ⟨2⟩ (dv s l) ≡ inhOf R)) := by
    let X := evarKey (Spec.evarK "X" (Spec.namedSort s))
    let r := sortVarKey Spec.sortR
    have hRX : (r == X) = false := rfl
    have hXR : (X == r) = false := rfl
    have ht : [r, r, X, r, X].eraseDups = [r, X] := by
      simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, hRX, hXR]
    have hi : VarTable.ev [r, X] X = ⟨2⟩ := by
      simp [VarTable.ev, VarTable.index, List.idxOf, List.findIdx_cons, hRX]
    let t : VarTable := [r,r,X,r,X].eraseDups
    let f := ([r] ++ ((if [X].contains X then [] else [X]) ++ [])).eraseDups
    change I ⊧ᴵ (conjList (f.map (guardOf t)) ⇒ (sExists (t.ev X) (named s)
      (sEquals (named s) (.evar (t.ev r)) (.evar (t.ev X)) (dv s l)) ≡ inhOf (.evar (t.ev r)))) at ax
    dsimp only [t, f] at ax
    rw [ht, show [X].contains X = true by simp, hi] at ax
    exact ax
  have hg : (sortGuard ⟨1⟩).interpret I u n := (interp_member (definedLaw hI)).mpr (interp_sortsDomain.mpr hs)
  have h := ((interp_equal (definedLaw hI)).mp (one u n hg) n).mpr
    ((interp_inhOf_of (S := R) (σ := σ) (e := u) (fun _ => Iff.rfl)).mpr hn)
  obtain ⟨w, hw, he⟩ := singletonAt (definedLaw hI) (ceilLaw hI) hs hS hs (by decide) rfl h
  exact ⟨w, hw, fun a ha => ((Closed.app (Closed.sym _) (Closed.sym _)).interp e u a).trans (he a ha)⟩

private def inputs (q : Equation) :=
  (conjChain acFuel q.guards).filter fun g =>
    (freeOcc [] g).all fun x => (freeOcc [] q.lhs).contains x || x == ⟨1⟩

private def functional (k : Kore.Definition) (q : Equation) (x : EVar) :=
  let claim := conjList (inputs q) ⇒ (singletonBody q.result x q.lhs ≡ inhOf R)
  k.axiomDecls.any fun ad => (attrNames ad.ax.attributes).contains "functional" &&
    (Spec.dropOf? k ad).isNone && renEqB (Spec.axiomItem k ad).pat claim

private theorem functionalAt {k : Kore.Definition} {q : Equation} {x : EVar}
    (h : functional k q x = true) {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {m v : M}
    (hg : q.guards.interpret I e m) (hv : (inhOf R).interpret I e v) :
    (singletonBody q.result x q.lhs).interpret I e v := by
  obtain ⟨ad, had, h⟩ := List.any_eq_true.mp h
  obtain ⟨⟨_, keep⟩, eq⟩ := (by simpa only [Bool.and_eq_true] using h)
  have hax := hI _ (.inl (.inl ⟨_, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨ad, List.mem_filter.mpr ⟨had, keep⟩, rfl⟩)), rfl⟩))
  have one := (renEqB_sat eq).mp hax
  apply ((interp_equal (definedLaw hI)).mp (one e m ?_) v).mpr hv
  exact interp_conjList fun p hp => (conjChain_interp m _ _).mp hg p (List.mem_filter.mp hp).1

private structure BoolCases where
  x : EVar
  term : P
  negated : Bool

private def BoolCases.test (c : BoolCases) (s out arg : P) :=
  let eq := sEquals s out arg c.term
  if c.negated then sNot out eq else eq

private def BoolCases.body (c : BoolCases) (s : P) :=
  sAnd (sExists c.x s (sAnd (.evar c.x) (c.test s s (.evar c.x)))) (sTop s)

private def readCases (q : Equation) : Option BoolCases := do
  let (.existential x g, _) ← conjParts q.rhs | none
  let (_, inner) ← conjParts g
  let (_, test) ← conjParts inner
  let (a, _) ← notParts test
  let negative := (notParts a).isSome
  let (ceil, _) ← notParts (if negative then a else test)
  let .application _ negIff := ceil | none
  let (iffPat, _) ← notParts negIff
  let (imp, _) ← conjParts iffPat
  let (_, term) ← impArgs imp
  return ⟨x, term, negative⟩

private def BoolCases.eligible (c : BoolCases) (s arg : P) :=
  sAnd (sCeil s R arg) (c.test s R arg)

private def BoolCases.noCase (c : BoolCases) (s : P) :=
  sNot R (sExists c.x s (c.eligible s (.evar c.x)))

/-- Equality and its sorted negation test the same proposition at every result sort. -/
private theorem testAt {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (c : BoolCases)
    {s : String} {out arg : P} {e : Valuation M} {σ ρ m : M}
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hO : ∀ a, out.interpret I e a ↔ a = ρ)
    (hs : IsSort I σ) (ho : IsSort I ρ) (hm : Inh I ρ m) :
    (c.test (named s) out arg).interpret I e m ↔
      (if c.negated then ¬ (∀ a, Inh I σ a → (arg.interpret I e a ↔ c.term.interpret I e a))
       else ∀ a, Inh I σ a → (arg.interpret I e a ↔ c.term.interpret I e a)) := by
  unfold BoolCases.test
  split <;> simp only [interp_sNot, interp_sEquals (S := named s) (e := e) hD hc hS hO hs ho, interp_inhOf_of hO, hm,
    true_and, and_true]


private theorem transferTest {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {c : BoolCases} {s : String}
    {e f : Valuation M} {out out' arg arg' : P} {σ ρ ρ' m m' : M}
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hs : IsSort I σ)
    (ho : ∀ a, out.interpret I e a ↔ a = ρ) (hs₁ : IsSort I ρ) (hm : Inh I ρ m)
    (ho' : ∀ a, out'.interpret I f a ↔ a = ρ') (hs₂ : IsSort I ρ') (hm' : Inh I ρ' m')
    (argEq : ∀ a, Inh I σ a → (arg.interpret I e a ↔ arg'.interpret I f a))
    (termEq : ∀ a, c.term.interpret I e a ↔ c.term.interpret I f a) :
    (c.test (named s) out arg).interpret I e m ↔ (c.test (named s) out' arg').interpret I f m' := by
  rw [testAt hD hc c hS ho hs hs₁ hm, testAt hD hc c hS ho' hs hs₂ hm']
  have eq := forall_congr' fun a => forall_congr' fun ha => iff_congr (argEq a ha) (termEq a)
  split <;> first | exact not_congr eq | exact eq

private def BoolCases.pre (c : BoolCases) (q : Equation) (branch : Option Bool) :=
  sAnd q.premise (match branch with
    | some b => c.eligible q.sort (dv q.result (toString b))
    | none => c.noCase q.sort)

private def branchRhs (q : Equation) (branch : Option Bool) :=
  match branch with
  | some b => sAnd (dv q.result (toString b)) (sTop q.sort)
  | none => sAnd (dv q.result "true")
      (sEquals q.sort q.sort (dv q.result "false") (dv q.result "true"))

private def caseMatch (k : Kore.Definition) (q : Equation) (pre rhs : P) :=
  (readCases q).any fun c => q.rhs == c.body q.sort && q.predSort == R &&
    (conjChain acFuel q.guards).contains (sortGuard ⟨1⟩) && c.x != ⟨1⟩ &&
    !c.term.isFreeEvar c.x && !q.lhs.isFreeEvar c.x &&
    declared k q.result && hookedBool k q.result &&
    [some true, some false, none].any fun b => pre == c.pre q b && rhs == branchRhs q b &&
      (b.isNone || functional k q c.x)

private theorem caseMatch_sound {k : Kore.Definition} {q : Equation} {pre rhs : P}
    (h : caseMatch k q pre rhs = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) (src : I ⊧ᴵ q.pat) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  simp only [caseMatch, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.contains_iff_mem, bne_iff_ne, List.any_eq_true] at h
  obtain ⟨c, _, ⟨⟨⟨⟨⟨⟨⟨hq, hR⟩, hguard⟩, hx⟩, ht⟩, hL⟩, hdecl⟩, hook⟩,
    branch, _, ⟨rfl, rfl⟩, hfn⟩ := h
  apply replaceRhs (definedLaw hI) src (fun _ _ h => (interp_sAnd.mp h).1)
  intro e m hw v hv pre a ha
  obtain ⟨σ, hs, hS, n, hn⟩ := carrier hI hdecl
  have hD := definedLaw hI
  have hc := ceilLaw hI
  have hr : IsSort I (e.evalEvar ⟨1⟩) := interp_sortsDomain.mp
    ((interp_member hD).mp ((conjChain_interp m _ _).mp hw _ hguard))
  have hRv : ∀ u, R.interpret I e u ↔ u = e.evalEvar ⟨1⟩ := fun _ => Iff.rfl
  rw [hR] at hv
  have hv' := (interp_inhOf_of hRv).mp hv
  have hai := (interp_inhOf_of (S := q.sort) hS).mp ha
  have htop := interp_sTop (I := I) (s := q.sort) (e := e) hD (by rfl)
  obtain ⟨hpre, hbranch⟩ := interp_sAnd.mp pre
  have row := ((interp_equal hD).mp (src e m hw) v).mpr (hR ▸ hv)
  have eqn := (interp_sImp.mp row).2 hpre
  rw [hR] at eqn
  have he := ((interp_sEquals (S := q.sort) hD hc hS hRv hs hr v).mp eqn).2
  cases branch with
  | some b =>
    let lit := dv q.result (toString b)
    obtain ⟨w, hwS, hlit⟩ := literalAt hI hook (l := toString b) (by cases b <;> decide) hs hS hn e
    obtain ⟨y, _, hy⟩ := singletonAt hD hc hs hS hr hx hL
      (functionalAt (by simpa using hfn) hI hw hv)
    let f := bindVal e c.x w
    have gw : (inhOf q.sort).interpret I e w := (interp_inhOf_of hS).mpr hwS
    have argEq (u : M) (hu : Inh I σ u) : lit.interpret I e u ↔ (.evar c.x : P).interpret I f u := by
      simpa [f, lit, interp_evar] using hlit u hu
    have test : (c.test q.sort q.sort (.evar c.x)).interpret I f w :=
      (transferTest hD hc (s := q.result) hS hs hRv hr hv' (out' := q.sort) hS hs hwS argEq
        (fun u => (fresh ht e w u).symm)).mp (interp_sAnd.mp hbranch).2
    have hwritten : q.rhs.interpret I e w := by
      rw [hq, BoolCases.body, interp_sAnd, existsAt (s := q.result) hD]
      exact ⟨⟨w, gw, interp_sAnd.mpr ⟨by simp, test⟩⟩, (htop w).mpr gw⟩
    have hwy := (hy w hwS).mp ((he w hwS).mpr hwritten)
    change _ ↔ (sAnd lit (sTop q.sort)).interpret I e a
    rw [interp_sAnd, htop, and_iff_left ha, ← he a hai, hy a hai, ← hwy]
    exact (hlit a hai).symm
  | none =>
    have hempty : ¬ q.rhs.interpret I e a := by
      rw [hq, BoolCases.body, interp_sAnd, existsAt (s := q.result) hD]
      rintro ⟨⟨w, gw, hb⟩, _⟩
      obtain ⟨aw, test⟩ := interp_sAnd.mp hb
      have haw : a = w := by simpa [interp_evar] using aw
      subst w
      apply (interp_sNot.mp hbranch).1
      apply (existsAt hD).mpr
      refine ⟨a, gw, interp_sAnd.mpr ⟨?_, ?_⟩⟩
      · have hr' : ∀ u, R.interpret I (bindVal e c.x a) u ↔ u = e.evalEvar ⟨1⟩ := by
          simp [R, interp_evar, Function.update_noteq (Ne.symm hx)]
        apply (interp_sCeil (S := q.sort) (φ := .evar c.x) hD hc hS hr' hs hr ?_ v).mpr
        · exact ⟨⟨a, by simp⟩, hv'⟩
        · intro u hu
          have : u = a := by simpa [interp_evar] using hu
          exact this ▸ hai
      · apply (transferTest hD hc hS hs (out := q.sort) hS hs hai
          (out' := R) (ρ' := e.evalEvar ⟨1⟩) (by simp [R, interp_evar, Function.update_noteq (Ne.symm hx)])
          hr hv' (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)).mp test
    exact ⟨fun h => (hempty h).elim, fun h => (falseEnsures hI hdecl hdecl hook e a (interp_sAnd.mp h).2).elim⟩


/-- Sufficient sorting evidence for the operand of a rewritten ceil. An intersection
is inside the carrier if its left operand is. -/
private def boundedAtom (k : Kore.Definition) (s : String) (guards atom : P) : Bool :=
  match atom with
  | .application (.symbol (.symbol f)) (.evar x) =>
    (conjChain acFuel guards).contains (x ∈∈ inhOf (named s)) &&
    k.symbolDecls.any fun d => d.name == f && (arityItem d).pat ==
      ((sym (.symbol f) ⬝ inhOf (named s)) ⊆⊆ inhOf (named s))
  | _ => false

private theorem boundedAtom_sound {k : Kore.Definition} {s : String} {guards atom : P}
    (h : boundedAtom k s guards atom = true) {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {m : M} (hg : guards.interpret I e m)
    (u : M) (hu : atom.interpret I e u) : (inhOf (named s)).interpret I e u := by
  unfold boundedAtom at h
  split at h <;> try contradiction
  next f x =>
    obtain ⟨hx, ds⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp ds
    have law := signatureLaw hI (arity_mem_sig hd)
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2] at law
    apply ((interp_included (definedLaw hI)).mp (law e m)) u
    obtain ⟨a,b, head, rfl, app⟩ := interp_app.mp hu
    exact interp_app.mpr ⟨a, _, head, (interp_member (definedLaw hI)).mp
      ((conjChain_interp m _ _).mp hg _ (List.contains_iff_mem.mp hx)), app⟩


/-- A nonempty subset of a singleton contains its unique element. In a functional
equation this is what permits selecting a defined disjunct of the right side. -/
theorem singletonBranch {M : Type} {carrier lhs branch : M → Prop}
    (one : ∃ w, ∀ a, carrier a → (lhs a ↔ a = w))
    (sub : ∀ a, carrier a → branch a → lhs a)
    (nonempty : ∃ a, carrier a ∧ branch a) {a : M} (ha : carrier a) : lhs a ↔ branch a := by
  obtain ⟨w, hw⟩ := one
  obtain ⟨b, hb, hit⟩ := nonempty
  have bw := (hw b hb).mp (sub b hb hit)
  exact ⟨fun h => ((hw a ha).mp h |>.trans bw.symm) ▸ hit, sub a ha⟩

private inductive UnionBranch where
  | left | right | empty (boolSort : String) (placeholder : P)

private def UnionBranch.clause (q : Equation) (l r : P) : UnionBranch → P × P
  | .left => (sAnd q.premise (sCeil q.sort R l), sAnd l (sTop q.sort))
  | .right => (sAnd q.premise (sCeil q.sort R r), sAnd r (sTop q.sort))
  | .empty b ph => (sAnd q.premise (sAnd (sNot R (sCeil q.sort R l)) (sNot R (sCeil q.sort R r))),
      sAnd ph (sEquals (named b) q.sort (dv b "false") (dv b "true")))

private def UnionBranch.evidence (k : Kore.Definition) (q : Equation) (x : EVar) : UnionBranch → Bool
  | .left | .right => x != ⟨1⟩ && !q.lhs.isFreeEvar x && functional k q x
  | .empty b _ => declared k b && hookedBool k b

private def unionMatch (k : Kore.Definition) (q : Equation) (pre rhs : P) : Bool := Id.run do
  let some (p, _) := conjParts q.rhs | return false
  let some (_, l, r) := orParts p | return false
  let some (ph, _) := conjParts rhs | return false
  let x : EVar := ⟨2 + (freeOcc [] q.lhs).foldl (fun n v => max n v.val) 0⟩
  let bs := [UnionBranch.left, .right] ++ (Spec.hookedSorts k "BOOL.Bool").filterMap fun
    | .ctor C [] => some (.empty C.ident.name ph)
    | _ => none
  return q.predSort == R && (conjChain acFuel q.guards).contains (sortGuard ⟨1⟩) &&
    declared k q.result && q.rhs == sAnd (sOr q.sort l r) (sTop q.sort) &&
    boundedAtom k q.result q.guards l && boundedAtom k q.result q.guards r &&
    bs.any fun b => b.clause q l r == (pre, rhs) && b.evidence k q x

private theorem unionMatch_sound {k : Kore.Definition} {q : Equation} {pre rhs : P}
    (h : unionMatch k q pre rhs = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) (src : I ⊧ᴵ q.pat) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  unfold unionMatch at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i l r _
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, guardR⟩, decl⟩, form⟩, bl⟩, br⟩, b, _, matchClause, evidence⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((b.clause q l r).1, (b.clause q l r).2) = _ from matchClause)
  apply replaceRhs (definedLaw hI) src (fun e v h => ?_)
  · intro e m hg v hv pre a ha
    obtain ⟨σ, hs, hS, _⟩ := carrier hI decl
    rw [hR] at hv
    have hρ := interp_sortsDomain.mp ((interp_member (definedLaw hI)).mp
      ((conjChain_interp m _ _).mp hg _ guardR))
    have hRval : ∀ u, R.interpret I e u ↔ u = e.evalEvar ⟨1⟩ := fun _ => Iff.rfl
    have hv' := (interp_inhOf_of hRval).mp hv
    have ha' := (interp_inhOf_of (S := q.sort) hS).mp ha
    have ht := (interp_sTop (I := I) (s := q.sort) (e := e) (definedLaw hI) (by rfl) a).mpr ha
    have hu (u) (hu : Inh I σ u) : q.rhs.interpret I e u ↔ l.interpret I e u ∨ r.interpret I e u := by
      have hi := (interp_inhOf_of (S := q.sort) (e := e) hS).mpr hu
      simp only [form, interp_sAnd, interp_sOr, interp_sTop (definedLaw hI) (by rfl : q.sort.isFreeEvar topVar = false), hi, true_and, and_true]
    have ceil (p : P) (bound : boundedAtom k q.result q.guards p = true) :
        (sCeil q.sort R p).interpret I e v ↔ ∃ u, p.interpret I e u := by
      rw [interp_sCeil (S := q.sort) (definedLaw hI) (ceilLaw hI) hS hRval hs hρ
        (fun u hp => (interp_inhOf_of hS).mp (boundedAtom_sound bound hI hg u hp)), and_iff_left hv']
    have select (p : P) (hp : (sAnd q.premise (sCeil q.sort R p)).interpret I e v)
        (bound : boundedAtom k q.result q.guards p = true)
        (sub : ∀ u, p.interpret I e u → l.interpret I e u ∨ r.interpret I e u)
        {x : EVar} (hx : x ≠ ⟨1⟩) (hf : q.lhs.isFreeEvar x = false) (fn : functional k q x = true) :
        q.rhs.interpret I e a ↔ (sAnd p (sTop q.sort)).interpret I e a := by
      obtain ⟨hw, defined⟩ := interp_sAnd.mp hp
      have eqn := (interp_sImp.mp (((interp_equal (definedLaw hI)).mp (src e m hg) v).mpr (hR ▸ hv))).2 hw
      rw [hR] at eqn
      have he := ((interp_sEquals (S := q.sort) (definedLaw hI) (ceilLaw hI) hS hRval hs hρ v).mp eqn).2
      obtain ⟨w, _, one⟩ := singletonAt (definedLaw hI) (ceilLaw hI) hs hS hρ hx hf (functionalAt fn hI hg hv)
      obtain ⟨u, hit⟩ := (ceil p bound).mp defined
      have within := (interp_inhOf_of hS).mp (boundedAtom_sound bound hI hg u hit)
      rw [interp_sAnd, and_iff_left ht, ← he a ha']
      exact singletonBranch ⟨w, one⟩ (fun z hz h => (he z hz).mpr ((hu z hz).mpr (sub z h))) ⟨u, within, hit⟩ ha'
    cases b with
    | left =>
      simp only [UnionBranch.evidence, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at evidence
      exact select l pre bl (fun _ => Or.inl) evidence.1.1 evidence.1.2 evidence.2
    | right =>
      simp only [UnionBranch.evidence, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at evidence
      exact select r pre br (fun _ => Or.inr) evidence.1.1 evidence.1.2 evidence.2
    | empty b ph =>
      obtain ⟨hb, hook⟩ := Bool.and_eq_true_iff.mp evidence
      obtain ⟨nl, nr⟩ := interp_sAnd.mp (interp_sAnd.mp pre).2
      have no := fun h => ((hu a ha').mp h).elim
        (fun hl => (interp_sNot.mp nl).1 ((ceil l bl).mpr ⟨a, hl⟩))
        (fun hr => (interp_sNot.mp nr).1 ((ceil r br).mpr ⟨a, hr⟩))
      exact ⟨fun h => (no h).elim, fun h => (falseEnsures hI hb decl hook e a (interp_sAnd.mp h).2).elim⟩
  · cases b <;> exact (interp_sAnd.mp h).1

/-- The written pattern and the predicate testing a result witness in it. A copied
predicate is evaluated at the result itself. A nested ceil opens a second witness. -/
private inductive Membership where
  | atom (p : P)
  | predicate (p : P)
  | inter (left right : Membership)
  | union (left right : Membership)
  | notCeil (y : EVar) (body : Membership)

private def Membership.written (s : P) : Membership → P
  | .atom p | .predicate p => p
  | .inter l r => sAnd (l.written s) (r.written s)
  | .union l r => sOr s (l.written s) (r.written s)
  | .notCeil _ body => sNot s (sCeil s s (body.written s))

private def Membership.condition (s : P) (x : EVar) : Membership → P
  | .atom p => sIn s s (.evar x) p
  | .predicate p => p
  | .inter l r => sAnd (l.condition s x) (r.condition s x)
  | .union l r => sOr s (l.condition s x) (r.condition s x)
  | .notCeil y body => sNot s (sExists y s (sAnd (sCeil s s (.evar y)) (body.condition s y)))

private def Membership.bound (k : Kore.Definition) (s : String) (guards : P) : Membership → Bool
  | .inter l _ => l.bound k s guards
  | .atom p => boundedAtom k s guards p
  | _ => false

private theorem Membership.bound_sound {k : Kore.Definition} {s : String} {guards : P}
    {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k)
    {e : Valuation M} {m : M} (hg : guards.interpret I e m) (u : M) :
    ∀ f : Membership, f.bound k s guards = true → (f.written (named s)).interpret I e u →
      (inhOf (named s)).interpret I e u
  | .inter l _, h, hp => l.bound_sound hI hg u h (interp_sAnd.mp hp).1
  | .atom _, h, hp => boundedAtom_sound h hI hg u hp
  | .predicate _, h, _ | .union .., h, _ | .notCeil .., h, _ => by cases h

private def Membership.valid (k : Kore.Definition) (s : String) (guards : P) (atWitness : Bool) :
    Membership → Bool
  | .atom _ => true
  | .predicate _ => atWitness
  | .inter l r | .union l r => l.valid k s guards atWitness && r.valid k s guards atWitness
  | .notCeil y body => !guards.isFreeEvar y && !(body.written (named s)).isFreeEvar y &&
      body.bound k s guards && body.valid k s guards false

private theorem Membership.interp {k : Kore.Definition} {s : String} {guards : P} {σ : M}
    {I : Interpretation KoreAML.Sym M} [Inhabited M] (hI : I ⊧ᴵP Spec.specFull k)
    (hs : IsSort I σ) (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (form : Membership) :
    ∀ {samePoint : Bool}, form.valid k s guards samePoint = true → ∀ (e : Valuation M) (m : M),
      guards.interpret I e m → ∀ (x : EVar) (v : M), Inh I σ v → Inh I σ (e.evalEvar x) →
      (samePoint = true → v = e.evalEvar x) →
      ((form.condition (named s) x).interpret I e v ↔
       (form.written (named s)).interpret I e (e.evalEvar x)) := by
  induction form with
  | atom p =>
    intro _ _ e _ _ x v hv hx _
    rw [condition, written, interp_sIn (S := named s) (S' := named s) (definedLaw hI) (ceilLaw hI)
      hS hS hs hs (fun _ h => (interp_evar.mp h) ▸ hx)]
    simp only [and_iff_left hv, interp_evar]
    exact ⟨fun ⟨_, rfl, hp⟩ => hp, fun hp => ⟨_, rfl, hp⟩⟩
  | predicate p =>
    intro _ h e _ _ x v _ _ he
    rw [he h]; rfl
  | inter l r ihl ihr =>
    intro _ h e m hg x v hv hx same
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact interp_sAnd.trans ((and_congr (ihl hl e m hg x v hv hx same)
      (ihr hr e m hg x v hv hx same)).trans interp_sAnd.symm)
  | union l r ihl ihr =>
    intro _ h e m hg x v hv hx same
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [condition, written, interp_sOr, interp_inhOf_of (S := named s) hS, hv, hx, true_and]
    exact or_congr (ihl hl e m hg x v hv hx same) (ihr hr e m hg x v hv hx same)
  | notCeil y body ih =>
    intro _ h e m hg x v hv hx _
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hguard, hf⟩, hbound⟩, hbody⟩ := h
    have inside := fun a ha => (interp_inhOf_of (S := named s) hS).mp
      (body.bound_sound hI hg a hbound ha)
    simp only [condition, written, interp_sNot, interp_inhOf_of (S := named s) hS, hv, hx, and_true]
    apply not_congr
    rw [interp_sCeil (S := named s) (S' := named s) (definedLaw hI) (ceilLaw hI) hS hS hs hs inside,
      and_iff_left hx, existsAt (s := s) (definedLaw hI)]
    apply exists_congr
    intro w
    let f := bindVal e y w
    have wy : f.evalEvar y = w := Function.update_same ..
    have iffAt (hw : Inh I σ w) : (body.condition (named s) y).interpret I f v ↔
        (body.written (named s)).interpret I e w := by
      rw [ih hbody f m ((fresh hguard e w m).mpr hg) y v hv (wy ▸ hw) (by simp), wy]
      exact fresh hf e w w
    constructor
    · rintro ⟨hw, ht⟩
      exact (iffAt ((interp_inhOf_of hS).mp hw)).mp (interp_sAnd.mp ht).2
    · intro hp
      have hw := inside w hp
      refine ⟨(interp_inhOf_of hS).mpr hw, interp_sAnd.mpr ⟨?_, (iffAt hw).mpr hp⟩⟩
      apply (interp_sCeil (S := named s) (S' := named s) (φ := .evar y) (e := f)
        (definedLaw hI) (ceilLaw hI) hS hS hs hs ?_ v).mpr
      · exact ⟨⟨w, wy.symm⟩, hv⟩
      · intro a ha
        exact ((interp_evar.mp ha).trans wy) ▸ hw

/-- Read the membership proof suggested by the two trees. Its caller compares both
reconstructed patterns and checks freshness before opening a binder. -/
private def readMembership (s : P) (x : EVar) : Nat → P → P → Option Membership
  | 0, _, _ => none
  | n+1, p, g => do
    if g == sIn s s (.evar x) p then return .atom p
    if g == p then return .predicate p
    if let some (.application _ inner, _) := notParts p then
      if let some (.existential y t, _) := notParts g then
        let (_, body) ← conjParts t
        let (_, cond) ← conjParts body
        return .notCeil y (← readMembership s y n inner cond)
    if let some (_, l, r) := orParts p then
      let (_, a, b) ← orParts g
      return .union (← readMembership s x n l a) (← readMembership s x n r b)
    let (l, r) ← conjParts p
    let (a, b) ← conjParts g
    return .inter (← readMembership s x n l a) (← readMembership s x n r b)

private def witnessRhs (s : P) (x : EVar) (condition : P) :=
  sAnd (sExists x s (sAnd (.evar x) (sAnd (sTop s) condition))) (sTop s)

private def readWitness (s t : P) : Option (EVar × P) := do
  let (.existential x inner, _) ← conjParts t | none
  let (_, body) ← conjParts inner
  let (_, post) ← conjParts body
  let (_, cond) ← conjParts post
  guard (t == witnessRhs s x cond)
  return (x, cond)

private def witnessMatch (k : Kore.Definition) (q : Equation) (pre rhs : P) : Bool := Id.run do
  let some (x, cond) := readWitness q.sort rhs | return false
  let some (p, _) := conjParts q.rhs | return false
  let some form := readMembership q.sort x acFuel p cond | return false
  return pre == q.premise && declared k q.result && !q.guards.isFreeEvar x &&
    !(form.written q.sort).isFreeEvar x && form.valid k q.result q.guards true &&
    q.rhs == sAnd (form.written q.sort) (sTop q.sort) &&
    rhs == witnessRhs q.sort x (form.condition q.sort x)

private theorem witnessMatch_sound {k : Kore.Definition} {q : Equation} {pre rhs : P}
    (h : witnessMatch k q pre rhs = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) (src : I ⊧ᴵ q.pat) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  unfold witnessMatch at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  rename_i x cond _
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i form _
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, decl⟩, hg⟩, hf⟩, valid⟩, srcRhs⟩, rfl⟩ := h
  apply replaceRhs (definedLaw hI) src (fun _ _ h => h)
  intro e m hw _ _ _ a ha
  obtain ⟨σ, hs, hS, _⟩ := carrier hI decl
  let f := bindVal e x a
  have hfx : f.evalEvar x = a := Function.update_same ..
  have hi := (interp_inhOf_of (S := q.sort) hS).mp ha
  have htop (u : Valuation M) : (sTop q.sort).interpret I u a :=
    (interp_sTop (definedLaw hI) (by rfl) a).mpr ((interp_inhOf_of hS).mpr hi)
  have equiv := form.interp hI hs hS valid f m ((fresh hg e a m).mpr hw) x a hi (hfx ▸ hi) (fun _ => hfx.symm)
  rw [hfx] at equiv
  have iffAt := equiv.trans (fresh hf e a a)
  rw [srcRhs, witnessRhs, interp_sAnd, interp_sAnd, and_iff_left (htop e), and_iff_left (htop e),
    existsAt (s := q.result) (definedLaw hI)]
  constructor
  · intro hp
    exact ⟨a, ha, interp_sAnd.mpr ⟨hfx.symm, interp_sAnd.mpr ⟨htop f, iffAt.mpr hp⟩⟩⟩
  · rintro ⟨w, _, hb⟩
    obtain ⟨aw, post⟩ := interp_sAnd.mp hb
    have : a = w := by simpa [interp_evar] using aw
    subst w
    exact iffAt.mp (interp_sAnd.mp post).2

private def binderMatch (k : Kore.Definition) (q : Equation) (pre rhs : P) : Bool := Id.run do
  let some (p, _) := conjParts q.rhs | return false
  let some (t, _) := conjParts rhs | return false
  return pre == q.premise && q.rhs == sAnd p (sTop q.sort) && rhs == sAnd t (sTop q.sort) &&
    (((EquationBinders.readForm p t).any fun f => declared k (f.binderSort q.result) && f.valid &&
        p == f.written q.sort && t == f.generated q.sort) ||
      (declared k q.result && EquationUnionWitness.checks q.sort p t))

private theorem binderMatch_sound {k : Kore.Definition} {q : Equation} {pre rhs : P}
    (h : binderMatch k q pre rhs = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Spec.specFull k) (src : I ⊧ᴵ q.pat) :
    I ⊧ᴵ ({ q with premise := pre, rhs := rhs } : Equation).pat := by
  unfold binderMatch at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨rfl, form⟩, rfl⟩, check⟩ := h
  apply replaceRhs (definedLaw hI) src (fun _ _ hp => hp)
  intro e _ _ _ _ _ a ha
  rw [form, interp_sAnd, interp_sAnd]
  apply and_congr_left
  intro _
  rcases check with ⟨f, _, ⟨⟨decl, valid⟩, rfl⟩, rfl⟩ | ⟨decl, union⟩
  · exact f.interp (definedLaw hI) (ceilLaw hI) q.result valid (carrier hI decl) e a ha
  · exact EquationUnionWitness.checks_sound (definedLaw hI) (ceilLaw hI) (carrier hI decl) union e a ha

private structure SetArgs where
  sort : String
  set : SVar
  first : EVar
  second : EVar

private def SetArgs.pre (a : SetArgs) : P :=
  let mem := fun x => sIn (named a.sort) R (.evar x) (.svar a.set)
  sAnd (sTop R) (sAnd (mem a.first) (sAnd (mem a.second) (sTop R)))

private def readSetArgs (p : P) : Option SetArgs := do
  let (_, args) ← conjParts p
  let (first, rest) ← conjParts args
  let (second, _) ← conjParts rest
  let (.symbol (.sort s), _, .evar x, .svar set) ← Print.asSIn? first | none
  let (_, _, .evar y, _) ← Print.asSIn? second | none
  return ⟨s, set, x, y⟩

private def SetArgs.guard (a : SetArgs) := (.svar a.set : P) ⊆⊆ inhOf (named a.sort)

private def conclusion (q : Equation) := sEquals q.sort q.predSort q.lhs q.rhs

/-- The universally quantified set can contain both argument elements. Guards copied
to the instance and its conclusion must be independent of the set valuation. -/
private def setArgsMatch (k : Kore.Definition) (s t : Equation) : Bool :=
  (readSetArgs s.premise).any fun a =>
    let gs := conjChain acFuel t.guards
    s.premise == a.pre && s.predSort == R && t.predSort == R && conclusion s == conclusion t &&
      !(conclusion t).isFreeSvar a.set && declared k a.sort &&
      [sortGuard ⟨1⟩, a.first ∈∈ inhOf (named a.sort), a.second ∈∈ inhOf (named a.sort)].all gs.contains &&
      (conjChain acFuel s.guards).all fun g => g == a.guard || (gs.contains g && !g.isFreeSvar a.set)

private theorem setArgsMatch_sound {k : Kore.Definition} {s t : Equation} (h : setArgsMatch k s t = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k)
    (src : I ⊧ᴵ s.pat) : I ⊧ᴵ t.pat := by
  simp only [setArgsMatch, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨a, _, ⟨⟨⟨⟨⟨⟨form, sr⟩, tr⟩, eq⟩, freshSet⟩, decl⟩, args⟩, guards⟩ := h
  obtain ⟨σ, hs, hS, _⟩ := carrier hI decl
  have hD := definedLaw hI
  intro e m hg
  have member := fun g h => (conjChain_interp m _ _).mp hg g (args g h)
  have hr : IsSort I (e.evalEvar ⟨1⟩) :=
    interp_sortsDomain.mp ((interp_member hD).mp (member (sortGuard ⟨1⟩) (.head _)))
  have inside (x : EVar) (hx : x ∈ [a.first, a.second]) : Inh I σ (e.evalEvar x) := by
    apply (interp_inhOf_of (S := named a.sort) hS).mp
    apply (interp_member hD).mp (member _ ?_)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩ :
      _ ∈ [a.first, a.second].map (fun v => v ∈∈ inhOf (named a.sort)))
  have hR : ∀ v, R.interpret I e v ↔ v = e.evalEvar ⟨1⟩ := fun _ => Iff.rfl
  apply (interp_equal hD).mpr
  intro v
  change (sImp t.predSort t.premise (conclusion t)).interpret I e v ↔ _
  rw [tr, interp_sImp]
  refine ⟨And.left, fun hv => ⟨hv, fun _ => ?_⟩⟩
  have allSets (A : Set M) (hA : ∀ w, A w → Inh I σ w) :
      (sImp R a.pre (conclusion t)).interpret I (svarAt_svin e a.set A) v := by
    let f := svarAt_svin e a.set A
    have srcGuards : s.guards.interpret I f m := by
      apply (conjChain_interp m _ _).mpr
      intro g hit
      rcases guards g hit with rfl | ⟨mem, fresh⟩
      · apply (interp_included hD).mpr
        intro w hw
        apply (interp_inhOf_of (S := named a.sort) hS).mpr
        apply hA
        simpa [f, svarAt_svin, Pattern.interpret] using hw
      · exact (interp_svarAt_svin fresh _).mpr ((conjChain_interp _ _ _).mp hg g mem)
    have row := (interp_equal hD).mp (src f m srcGuards) v
    change (sImp s.predSort s.premise (conclusion s)).interpret I f v ↔ _ at row
    rw [eq, sr, form] at row
    exact row.mpr hv
  have drop := (setvar_in_drop (Q := sTop R) (T := sTop R) hD (ceilLaw hI)
    (S := named a.sort) hS hR hs hr (inside a.first (by simp)) (inside a.second (by simp))
    rfl rfl rfl rfl freshSet v).mp allSets
  have ht := (interp_sTop hD (by decide : R.isFreeEvar topVar = false) v).mpr hv
  exact (interp_sImp.mp drop).2 (interp_sAnd.mpr ⟨ht, ht⟩)

private def equationMatch (k : Kore.Definition) (s t : Equation) : Bool :=
  (({s with premise := t.premise, rhs := t.rhs} : Equation).pat == t.pat &&
    (emptyMatch k s t.premise t.rhs || caseMatch k s t.premise t.rhs ||
      witnessMatch k s t.premise t.rhs || unionMatch k s t.premise t.rhs ||
      binderMatch k s t.premise t.rhs)) || setArgsMatch k s t

private def source (k : Kore.Definition) (i : Nat) (ax : Kore.Axiom) : Item :=
  Spec.axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩

/-- Certify a generated equation by checking its right side against a settled equation of the same head. -/
def rhsEntailed (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && (equation? it.pat).any fun t =>
    let heads := psymsAcc t.lhs []
    let es := Spec.eqns k
    es.any fun r => heads.contains (.symbol r.fn.ident.name) && Spec.eqSettled es r &&
      (Spec.eqAxiom? es r).any fun ax =>
        (equation? (source k r.ad.index ax).pat).any (equationMatch k · t)

/-- The checked equation holds in every model of the text's full theory. -/
theorem rhsEntailed_sound {k : Kore.Definition} {it : Item} (h : rhsEntailed k it = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ it.pat := by
  simp only [rhsEntailed, equationMatch, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨_, t, ht, r, hr, ⟨_, settled⟩, ax, hax, s, hs, result⟩ := h
  have hmem : (r.ad.index, ax) ∈ Spec.eqSpec k :=
    List.mem_filterMap.mpr ⟨r, hr, by simp [settled, hax]⟩
  have hc : source k r.ad.index ax ∈ Spec.convSentences k := by
    simp only [Spec.convSentences, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩))))))
  have hsrc : I ⊧ᴵ s.pat := equation?_pat hs ▸ hI _ (.inl (.inl ⟨_, List.mem_append_right _ hc, rfl⟩))
  intro e m
  letI : Inhabited M := ⟨m⟩
  rw [← equation?_pat ht]
  rcases Bool.or_eq_true_iff.mp result with result | setArgs
  case inr => exact setArgsMatch_sound setArgs hI hsrc e m
  obtain ⟨heq, hm⟩ := Bool.and_eq_true_iff.mp result
  rw [← beq_iff_eq.mp heq]
  simp only [Bool.or_eq_true] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · exact emptyMatch_sound hm hI hsrc e m
  · exact caseMatch_sound hm hI hsrc e m
  · exact witnessMatch_sound hm hI hsrc e m
  · exact unionMatch_sound hm hI hsrc e m
  · exact binderMatch_sound hm hI hsrc e m

end KCore.RhsEntail
