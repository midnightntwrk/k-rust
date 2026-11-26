import KcoreSpec.ClosedEntail
import KcoreSpec.FaithfulTr

/-! Sorted literal sentences and their value and apartness premises in the forward tie. -/

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful KoreAML

/-- The text's full theory under the chosen readings: `specFull k ∪ readingsFull k Rs Cs Hs`.
`specFull` holds t405's hook models (`Spec.hookSpec`, a schema: the equations at literal tuples and
`\not(\ceil(f(..)))` at stated-none points; t34 (2)(c) at each collection); `certify1` reads the finite sentences only, so an item
the schema alone gives is not certified yet. -/
def theory (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) : Premises KoreAML.Sym :=
  Spec.specFull k ∪ Spec.readingsFull k Rs Cs Hs

theorem specFull_of_mem {k : Kore.Definition} {ψ : KoreAML.Item}
    (h : ψ ∈ Spec.specSentences k ++ Spec.convSentences k) : Spec.specFull k ψ.pat :=
  Or.inl (Or.inl ⟨ψ, h, rfl⟩)

theorem specFull_definedness (k : Kore.Definition) (x : EVar) :
    Spec.specFull k (@definedness KoreAML.Sym _ x) :=
  Or.inl (Or.inr ⟨x, rfl⟩)

theorem sat_definedness {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory Rs Cs Hs k) (x : EVar) : I ⊧ᴵ @definedness KoreAML.Sym _ x :=
  hI _ (Or.inl (specFull_definedness k x))

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics}

theorem theory_signature {it : Item} (h : it ∈ (Theory.ofDefinition k).signature) :
    theory Rs Cs Hs k it.pat :=
  .inl (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ h)))

theorem theory_ceilDef (k : Kore.Definition) : theory Rs Cs Hs k ceilDefItem.pat := by
  apply theory_signature
  simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact .inl (.inl (.inr (.inr trivial)))

/-- The signature declares the literal's nullary sort. -/
def literalSortDeclared (k : Kore.Definition) (N : String) : Bool :=
  k.sortDecls.any fun d => d.name == "Sort" ++ N && d.params.isEmpty

theorem literal_in_sort {N : String} (l : String) (h : literalSortDeclared k N = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ) ∧
      (∃ a, Inh I σ a) ∧ ∀ (e : Valuation M) a, (ClosedEntail.dvPat l N).interpret I e a → Inh I σ a := by
  simp only [literalSortDeclared, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨_, _, b⟩, hd, rfl, rfl⟩ := h
  have hD := defOK_of (sat_definedness hI)
  have hs : I ⊧ᴵ (sortConstantItem ⟨"Sort" ++ N, [], b⟩).pat := by
    apply hI _ (theory_signature ?_)
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩))))))
  have hn : I ⊧ᴵ (nonemptyItem ⟨"Sort" ++ N, [], b⟩).pat := by
    apply hI _ (theory_signature ?_)
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩)))))
  obtain ⟨σ, hS, hσ⟩ := sortConst_of hD hs
  obtain ⟨n, hn⟩ := nonempty_of hD hn (e := val0)
  refine ⟨σ, hσ, hS, ⟨n, (interp_inhOf_of hS).mp hn⟩, ?_⟩
  intro e a ha
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have ar := hI _ (.inl (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))) u a
  have inc := ar (show (sortGuard ⟨1⟩).interpret I u a from
    (interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  obtain ⟨tag, s, ht, hs, happ⟩ := interp_app.mp ha
  have hmem := (interp_included hD).mp inc a (interp_app.mpr ⟨tag, σ, ht, rfl, (hS s).mp hs ▸ happ⟩)
  exact (interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mp hmem

/-- The AML image of the sorted singleton sentence, with R at index 1 and its bound X at 2. -/
def literalOnePrem (N l : String) : P :=
  let S := KCore.sortP N
  let R : P := .evar ⟨1⟩
  guarded [sortGuard ⟨1⟩] (sExists ⟨2⟩ S (sEquals S R (.evar ⟨2⟩) (ClosedEntail.dvPat l N)) ≡ inhOf R)

/-- The AML image of sorted disjointness of two literals. -/
def literalApartPrem (N l r : String) : P :=
  let S := KCore.sortP N
  conjList [] ⇒ (sNot S (ClosedEntail.dvPat l N ⋀ ClosedEntail.dvPat r N) ≡ inhOf S)

theorem translate_literalOne (k : Kore.Definition) (N l : String) :
    (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx (srt N) l)).pat = literalOnePrem N l := by
  let X := evarKey (Spec.evarK "X" (srt N))
  let R := sortVarKey Spec.sortR
  have hRX : (R == X) = false := rfl
  have hXR : (X == R) = false := rfl
  have htab : [R, R, X, R, X].eraseDups = [R, X] := by
    simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, hRX, hXR]
  have hfree : ([X].contains X) = true := by simp
  have hidx : VarTable.ev [R,X] X = ⟨2⟩ := by
    simp [VarTable.ev, VarTable.index, List.idxOf, List.findIdx_cons, hRX]
  let tbl := [R,R,X,R,X].eraseDups
  let free := ([R] ++ ((if [X].contains X then [] else [X]) ++ [])).eraseDups
  let S := KCore.sortP N
  let v : P := .evar (VarTable.ev tbl R)
  change conjList (free.map (guardOf tbl)) ⇒ (sExists (VarTable.ev tbl X) S
    (sEquals S v (.evar (VarTable.ev tbl X)) (ClosedEntail.dvPat l N)) ≡ inhOf v) = _
  dsimp only [v, free, tbl]
  rw [htab, hfree, hidx]
  rfl

theorem translate_literalApart (k : Kore.Definition) (N l r : String) :
    (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvApartAx (srt N) l r)).pat = literalApartPrem N l r := by
  rfl

/-- A sorted singleton sentence suffices at every spelling of a declared literal sort. -/
theorem value_of_statedLiteral {s : Srt} {l : Lit}
    (hsort : literalSortDeclared k (c.sortName s) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hst : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute"
      (Spec.dvOneAx (srt (c.sortName s)) l.text)).pat) :
    I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s l) ≡ .evar ⟨1⟩) := by
  let N := c.sortName s
  obtain ⟨σ, hσ, hS, ⟨n, hn⟩, hin⟩ := literal_in_sort l.text hsort hI
  rw [translate_literalOne] at hst
  have hD := defOK_of (sat_definedness hI)
  have hc := hI _ (theory_ceilDef k)
  intro e m
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hs := hst u n ((interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  obtain ⟨x, hx, hq⟩ := interp_sExists.mp (((interp_equal hD).mp hs n).mpr
    ((interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mpr hn))
  have hxS : Inh I σ x := (interp_inhOf_of hS).mp (by simpa using (interp_member hD).mp hx)
  have heq := ((interp_sEquals (S := KCore.sortP N) (S' := .evar ⟨1⟩) (e := ⟨Function.update u.evalEvar ⟨2⟩ x, u.evalSvar⟩) hD hc hS (σ' := σ) (fun _ => Iff.rfl) hσ hσ n).mp hq).2
  apply interp_sExists.mpr
  refine ⟨x, (interp_member hD).mpr (by simpa using (interp_inhOf_of hS).mpr hxS), (interp_equal hD).mpr ?_⟩
  intro a
  change (ClosedEntail.dvPat l.text N).interpret I _ a ↔ a = x
  constructor
  · intro ha
    exact (heq a (hin _ a ha)).mpr ha
  · intro ha
    subst a
    exact (heq x hxS).mp rfl

/-- A sorted apartness sentence excludes overlap of the literals throughout the AML universe. -/
theorem distinct_of_statedLiterals {s : Srt} {l r : Lit}
    (hsort : literalSortDeclared k (c.sortName s) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hst : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute"
      (Spec.dvApartAx (srt (c.sortName s)) l.text r.text)).pat) :
    I ⊧ᴵ ∼(KCore.den c (.dv s l) ⋀ KCore.den c (.dv s r)) := by
  obtain ⟨_, _, hS, _, hin⟩ := literal_in_sort l.text hsort hI
  rw [translate_literalApart] at hst
  intro e a
  rw [interpret_neg, interpret_conj]
  intro ⟨hl, hr⟩
  have heq := (interp_equal (defOK_of (sat_definedness hI))).mp (hst e a ClosedEntail.interp_top)
  exact (interp_sNot.mp ((heq a).mpr ((interp_inhOf_of hS).mpr (hin e a hl)))).1
    (interpret_conj.mpr ⟨hl, hr⟩)

set_option maxHeartbeats 2000000 in
/-- Without sort parameters, the declaration that scopes the reading also supplies literal arity. -/
theorem declared_of_hooklessToken {N : String} (h : srt N ∈ Spec.hooklessTokenSorts k) :
    literalSortDeclared k N = true := by
  dsimp only [Spec.hooklessTokenSorts] at h
  obtain ⟨m, hm, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨sn, hsn, h⟩ := List.mem_filterMap.mp hs
  unfold literalSortDeclared Kore.Definition.sortDecls
  apply List.any_eq_true.mpr
  cases sn <;> simp [srt] at h
  all_goals
    refine ⟨_, List.mem_flatMap.mpr ⟨m, hm, List.mem_filterMap.mpr ⟨_, hsn, rfl⟩⟩, ?_⟩
    simp [h.1.1.1, h.2]

/-- Γ's two literal premises at the token sorts in scope. -/
def tokenDomainPremise (c : Semantics) (sorts : List Srt) : Premises KoreAML.Sym := fun φ =>
  ∃ s ∈ sorts, ∃ l : String,
    φ = sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s (.tok l)) ≡ .evar ⟨1⟩) ∨
    ∃ r : String, l ≠ r ∧ φ = ∼(KCore.den c (.dv s (.tok l)) ⋀ KCore.den c (.dv s (.tok r)))

/-- A model of the selected reading satisfies Γ's token premises for all decoded strings. -/
theorem sat_tokenDomainPremise {sorts : List Srt} {φ : P} (sel : .tokenDistinctElements ∈ Rs)
    (scope : ∀ s ∈ sorts, srtOf c s ∈ Spec.hooklessTokenSorts k) (hp : tokenDomainPremise c sorts φ)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ φ := by
  obtain ⟨s, hs, l, h⟩ := hp
  have ht := scope s hs
  have sat : ∀ p, Spec.hooklessTokenSentences k p → I ⊧ᴵ p := fun p h =>
    hI p (.inr (.inl (.inl ⟨_, sel, .inr ⟨rfl, h⟩⟩)))
  rcases h with rfl | ⟨r, hn, rfl⟩
  · exact value_of_statedLiteral (declared_of_hooklessToken ht) hI
      (sat _ ⟨_, ht, l, .inl rfl⟩)
  · exact distinct_of_statedLiterals (declared_of_hooklessToken ht) hI
      (sat _ ⟨_, ht, l, .inr ⟨r, hn, rfl⟩⟩)

end KCore.TieCheck
