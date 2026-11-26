import KcoreSpec.OwiseEntail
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


private def named (s : String) : P := sym (.sort s)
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

private def equationMatch (k : Kore.Definition) (s t : Equation) : Bool :=
  ({s with premise := t.premise, rhs := t.rhs} : Equation).pat == t.pat &&
    emptyMatch k s t.premise t.rhs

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
  obtain ⟨_, t, ht, r, hr, ⟨_, settled⟩, ax, hax, s, hs, heq, hm⟩ := h
  have hmem : (r.ad.index, ax) ∈ Spec.eqSpec k :=
    List.mem_filterMap.mpr ⟨r, hr, by simp [settled, hax]⟩
  have hc : source k r.ad.index ax ∈ Spec.convSentences k := by
    simp only [Spec.convSentences, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩))))))
  have hsrc : I ⊧ᴵ s.pat := equation?_pat hs ▸ hI _ (.inl (.inl ⟨_, List.mem_append_right _ hc, rfl⟩))
  intro e m
  letI : Inhabited M := ⟨m⟩
  rw [← equation?_pat ht, ← heq]
  exact emptyMatch_sound hm hI hsrc e m

end KCore.RhsEntail
