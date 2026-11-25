/-
  KCore. The sorted step (kk:t02-step-successors `[ruling.kore]` (2), ruling
  daf07bd4394283d01ae71d210c4beb4872b33cebbb7aa73ec76c5cdd61655016), read in a model of the
  unsorted encoding.

  `Steps I x y`: `x ∈ •y`, the element `x` steps to `y`. The three sentences of
  `Spec.sortedStepItems` say, in a model that states definedness:
  - `Codomain`: a predecessor of an element of a sort is in that sort (`sat_codomain`);
  - `Domain`: a successor of an element of a sort is in that sort (`sat_domain`);
  - `Carried`: an element with a predecessor is in some sort (`sat_carried`).
  Together: every step has both ends in one sort, and at every sort both ends or neither
  (`sorted_iff`). The carriers of two sorts are not stated disjoint, so the second half is not a
  consequence of the first.

  What follows from them:
  - the image of `\next{S}`'s signature at a sort term `S` that denotes a sort element
    (`nextArity_of_codomain`, G-next-arity), and the domain item there (`nextDomain_of_domain`);
  - every element of `•⊤` is in some sort (`source_carried`);
  - **the unguarded closure** (`closure_of_sorted`): where at every sort element `σ` every step
    between two elements of `σ` ends at `y` only from an element of `D`, `∀y. •y ⊆ D` holds. It is
    the three-sentence argument: `y` has a predecessor, so `y` is in a sort `σ` (`Carried`), so the
    predecessor is in `σ` (`Codomain`), so the closure at `σ` reads it. `Domain` is not read.
  - a model with no step satisfies the three (`sorted_of_noSteps`), and so does one whose steps lie
    in the squares of pairwise disjoint carriers (`sorted_of_squares`).

  Every member of `sortedStepItems` is in the text's theory (`specFull_sortedStep`), so a model of
  `Spec.specFull k` has the three properties (`sorted_of_specFull`).
-/
import KcoreSpec.FaithfulTr
import KcoreSpec.SpecConv

set_option autoImplicit false

namespace KCore.SortedStep

open ML KoreAML

variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- `x` steps to `y`: `x ∈ •y` ("•y is the set of states that step to y"). -/
def Steps (I : Interpretation KoreAML.Sym M) (x y : M) : Prop := ∃ n, I.evalSymb .next n ∧ I.evalApp n y x

theorem interp_sNext {e : Valuation M} {φ : P} {m : M} :
    (sNext φ).interpret I e m ↔ ∃ b, φ.interpret I e b ∧ Steps I m b := by
  unfold sNext Steps
  simp only [interp_app, interp_sym]
  constructor
  · rintro ⟨n, b, hn, hb, h⟩; exact ⟨b, hb, n, hn, h⟩
  · rintro ⟨b, hb, n, hn, h⟩; exact ⟨n, b, hn, hb, h⟩

/-- A predecessor of an element of a sort is in that sort. -/
def Codomain (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ σ, IsSort I σ → ∀ x y, Steps I x y → Inh I σ y → Inh I σ x

/-- A successor of an element of a sort is in that sort. -/
def Domain (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ σ, IsSort I σ → ∀ x y, Steps I x y → Inh I σ x → Inh I σ y

/-- An element with a predecessor is in some sort. -/
def Carried (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ x y, Steps I x y → ∃ σ, IsSort I σ ∧ Inh I σ y

/-- The three patterns of `Spec.sortedStepItems`. -/
def codomainPat : P :=
  guarded [sortGuard ⟨1⟩] (sNext (inhOf (.evar ⟨1⟩)) ⊆⊆ inhOf (.evar ⟨1⟩))
def domainPat : P :=
  guarded [sortGuard ⟨1⟩] (sNext (∼ inhOf (.evar ⟨1⟩)) ⊆⊆ ∼ inhOf (.evar ⟨1⟩))
def carriedPat : P :=
  ⌈sNext (.evar ⟨1⟩)⌉ ⇒ ((⟨1⟩ : EVar) ∈∈ sExists ⟨2⟩ (sym .sortSort) (inhOf (.evar ⟨2⟩)))

theorem sortedStepItems_pats :
    Spec.sortedStepItems.map (·.pat) = [codomainPat, domainPat, carriedPat] := rfl

theorem interp_inhOf_evar {e : Valuation M} {x : EVar} {m : M} :
    (inhOf (.evar x)).interpret I e m ↔ Inh I (e.evalEvar x) m := by
  refine interp_inhOf_of fun a => ?_
  exact Iff.rfl

section
variable (hD : DefOK I)
include hD

theorem interp_sortGuard {e : Valuation M} {x : EVar} {m : M} :
    (sortGuard x).interpret I e m ↔ IsSort I (e.evalEvar x) := by
  unfold sortGuard
  rw [interp_member hD, interp_sortsDomain]

theorem sat_codomain : (I ⊧ᴵ codomainPat) ↔ Codomain I := by
  unfold codomainPat guarded conjList
  constructor
  · intro h σ hσ x y hs hy
    have h1 := h ⟨fun _ => σ, fun _ _ => False⟩ x
    rw [interpret_impl, interp_sortGuard hD, interp_included hD] at h1
    exact interp_inhOf_evar.mp (h1 hσ x (interp_sNext.mpr ⟨y, interp_inhOf_evar.mpr hy, hs⟩))
  · intro h e m
    rw [interpret_impl, interp_sortGuard hD, interp_included hD]
    intro hσ a ha
    obtain ⟨b, hb, hs⟩ := interp_sNext.mp ha
    exact interp_inhOf_evar.mpr (h _ hσ a b hs (interp_inhOf_evar.mp hb))

theorem sat_domain : (I ⊧ᴵ domainPat) ↔ Domain I := by
  unfold domainPat guarded conjList
  constructor
  · intro h σ hσ x y hs hx
    have h1 := h ⟨fun _ => σ, fun _ _ => False⟩ x
    rw [interpret_impl, interp_sortGuard hD, interp_included hD] at h1
    refine Classical.byContradiction fun hy => ?_
    have h2 := h1 hσ x (interp_sNext.mpr ⟨y, by rw [interpret_neg, interp_inhOf_evar]; exact hy, hs⟩)
    rw [interpret_neg, interp_inhOf_evar] at h2
    exact h2 hx
  · intro h e m
    rw [interpret_impl, interp_sortGuard hD, interp_included hD]
    intro hσ a ha
    obtain ⟨b, hb, hs⟩ := interp_sNext.mp ha
    rw [interpret_neg, interp_inhOf_evar] at hb ⊢
    exact fun hx => hb (h _ hσ a b hs hx)

theorem interp_someSort {e : Valuation M} {a : M} :
    (sExists ⟨2⟩ (sym .sortSort) (inhOf (.evar ⟨2⟩)) : P).interpret I e a ↔
      ∃ σ, IsSort I σ ∧ Inh I σ a := by
  rw [interp_sExists]
  constructor
  · rintro ⟨σ, hσ, ha⟩
    rw [interp_member hD] at hσ
    have hσ' : IsSort I σ := by
      have := (interp_sortsDomain (I := I) (m := σ)).mp (by simpa [sortsDomain] using hσ)
      exact this
    exact ⟨σ, hσ', by simpa using interp_inhOf_evar.mp ha⟩
  · rintro ⟨σ, hσ, ha⟩
    refine ⟨σ, ?_, interp_inhOf_evar.mpr (by simpa using ha)⟩
    rw [interp_member hD]
    have := (interp_sortsDomain (I := I) (e := ⟨Function.update e.evalEvar ⟨2⟩ σ, e.evalSvar⟩)
      (m := σ)).mpr hσ
    simpa [sortsDomain] using this

theorem sat_carried : (I ⊧ᴵ carriedPat) ↔ Carried I := by
  unfold carriedPat
  constructor
  · intro h x y hs
    have h1 := h ⟨fun _ => y, fun _ _ => False⟩ x
    rw [interpret_impl, interp_defined hD, interp_member hD, interp_someSort hD] at h1
    exact h1 ⟨x, interp_sNext.mpr ⟨y, rfl, hs⟩⟩
  · intro h e m
    rw [interpret_impl, interp_defined hD, interp_member hD, interp_someSort hD]
    rintro ⟨a, ha⟩
    obtain ⟨b, hb, hs⟩ := interp_sNext.mp ha
    have hb' : b = e.evalEvar ⟨1⟩ := hb
    exact hb' ▸ h a b hs

/-- **The sorted step**: the three sentences hold exactly where every step has both ends in one
sort and, at every sort, both ends or neither. -/
theorem sorted_iff :
    ((I ⊧ᴵ codomainPat) ∧ (I ⊧ᴵ domainPat) ∧ (I ⊧ᴵ carriedPat)) ↔
      ∀ x y, Steps I x y → (∃ σ, IsSort I σ ∧ Inh I σ x ∧ Inh I σ y) ∧
        ∀ σ, IsSort I σ → (Inh I σ x ↔ Inh I σ y) := by
  rw [sat_codomain hD, sat_domain hD, sat_carried hD]
  constructor
  · rintro ⟨hc, hd, hk⟩ x y hs
    obtain ⟨σ, hσ, hy⟩ := hk x y hs
    exact ⟨⟨σ, hσ, hc σ hσ x y hs hy, hy⟩, fun τ hτ => ⟨hd τ hτ x y hs, hc τ hτ x y hs⟩⟩
  · intro h
    refine ⟨fun σ hσ x y hs => ((h x y hs).2 σ hσ).mpr, fun σ hσ x y hs => ((h x y hs).2 σ hσ).mp,
      fun x y hs => ?_⟩
    obtain ⟨⟨σ, hσ, -, hy⟩, -⟩ := h x y hs
    exact ⟨σ, hσ, hy⟩

/-- A model with no step satisfies the three sentences. -/
theorem sorted_of_noSteps (h : ∀ x y, ¬ Steps I x y) :
    (I ⊧ᴵ codomainPat) ∧ (I ⊧ᴵ domainPat) ∧ (I ⊧ᴵ carriedPat) :=
  (sorted_iff hD).mpr fun x y hs => absurd hs (h x y)

/-- A model whose steps lie in the squares of its carriers, the carriers of two sorts sharing no
element, satisfies the three sentences: the image of a model of sorted matching logic. -/
theorem sorted_of_squares (hsq : ∀ x y, Steps I x y → ∃ σ, IsSort I σ ∧ Inh I σ x ∧ Inh I σ y)
    (hdisj : ∀ σ τ a, IsSort I σ → IsSort I τ → Inh I σ a → Inh I τ a → σ = τ) :
    (I ⊧ᴵ codomainPat) ∧ (I ⊧ᴵ domainPat) ∧ (I ⊧ᴵ carriedPat) := by
  refine (sorted_iff hD).mpr fun x y hs => ?_
  obtain ⟨σ, hσ, hx, hy⟩ := hsq x y hs
  refine ⟨⟨σ, hσ, hx, hy⟩, fun τ hτ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hdisj σ τ x hσ hτ hx h]; exact hy
  · rw [← hdisj σ τ y hσ hτ hy h]; exact hx

/-- The image of `\next{S}`'s signature (G-next-arity, `•⟦S⟧ ⊆ ⟦S⟧`) at a sort term that denotes a
sort element, from the codomain sentence. -/
theorem nextArity_of_codomain (hc : I ⊧ᴵ codomainPat) {e : Valuation M} {S : P} {σ m : M}
    (hS : ∀ a, S.interpret I e a ↔ a = σ) (hσ : IsSort I σ) :
    (sNext (inhOf S) ⊆⊆ inhOf S).interpret I e m := by
  rw [interp_included hD]
  intro a ha
  obtain ⟨b, hb, hs⟩ := interp_sNext.mp ha
  exact (interp_inhOf_of hS).mpr ((sat_codomain hD).mp hc σ hσ a b hs ((interp_inhOf_of hS).mp hb))

/-- The domain item at a sort term that denotes a sort element: no element of `S` steps to an
element outside `S` (`•¬⟦S⟧ ⊆ ¬⟦S⟧`), from the domain sentence. -/
theorem nextDomain_of_domain (hd : I ⊧ᴵ domainPat) {e : Valuation M} {S : P} {σ m : M}
    (hS : ∀ a, S.interpret I e a ↔ a = σ) (hσ : IsSort I σ) :
    (sNext (∼ inhOf S) ⊆⊆ ∼ inhOf S).interpret I e m := by
  rw [interp_included hD]
  intro a ha
  obtain ⟨b, hb, hs⟩ := interp_sNext.mp ha
  rw [interpret_neg, interp_inhOf_of hS] at hb ⊢
  exact fun hx => hb ((sat_domain hD).mp hd σ hσ a b hs hx)

/-- Every element of `•⊤` is in some sort, from the codomain and carried sentences. -/
theorem source_carried (hc : I ⊧ᴵ codomainPat) (hk : I ⊧ᴵ carriedPat) {x y : M}
    (hs : Steps I x y) : ∃ σ, IsSort I σ ∧ Inh I σ x := by
  obtain ⟨σ, hσ, hy⟩ := (sat_carried hD).mp hk x y hs
  exact ⟨σ, hσ, (sat_codomain hD).mp hc σ hσ x y hs hy⟩

/-- **The unguarded closure from the sorted step**: `∀y. •y ⊆ D` holds where, at every sort
element `σ`, a step between two elements of `σ` that ends at `y` starts in `D`. The hypothesis is
what the closures at the sorts give together; `Domain` is not read. -/
theorem closure_of_sorted (hc : I ⊧ᴵ codomainPat) (hk : I ⊧ᴵ carriedPat) {e : Valuation M}
    {y : EVar} {D : P} {m : M}
    (hcl : ∀ σ, IsSort I σ → ∀ a b, Steps I a b → Inh I σ a → Inh I σ b →
      D.interpret I ⟨Function.update e.evalEvar y b, e.evalSvar⟩ a) :
    (∀∀ y (sNext (.evar y) ⊆⊆ D) : P).interpret I e m := by
  unfold Pattern.universal
  rw [interpret_neg, interpret_exists]
  rintro ⟨b, hb⟩
  rw [interpret_neg] at hb
  refine hb ((interp_included hD).mpr fun a ha => ?_)
  obtain ⟨b', hb', hs⟩ := interp_sNext.mp ha
  have hbb : b' = b := by
    have : b' = Function.update e.evalEvar y b y := hb'
    simpa using this
  subst hbb
  obtain ⟨σ, hσ, hy⟩ := (sat_carried hD).mp hk a b' hs
  exact hcl σ hσ a b' hs ((sat_codomain hD).mp hc σ hσ a b' hs hy) hy

end

/-! ## In the text's theory -/

/-- Each sentence of the sorted step is in the text's theory. -/
theorem specFull_sortedStep (k : Kore.Definition) {φ : P}
    (h : φ ∈ [codomainPat, domainPat, carriedPat]) : Spec.specFull k φ := by
  rw [← sortedStepItems_pats] at h
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h
  refine Or.inl (Or.inl ⟨it, List.mem_append_right _ ?_, rfl⟩)
  unfold Spec.convSentences
  exact List.mem_append_right _ hit

/-- A model of the text's theory has the sorted step. -/
theorem sorted_of_specFull {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) :
    Codomain I ∧ Domain I ∧ Carried I := by
  have hD : DefOK I := defOK_of fun x => hI _ (Or.inl (Or.inr ⟨x, rfl⟩))
  exact ⟨(sat_codomain hD).mp (hI _ (specFull_sortedStep k (by simp))),
    (sat_domain hD).mp (hI _ (specFull_sortedStep k (by simp))),
    (sat_carried hD).mp (hI _ (specFull_sortedStep k (by simp)))⟩

/-! ## The gate of a closure family -/

/-- **Every rule of the text is written at the sort `C`, with no sort variable.** The gate of a
certifier of Γ's closure (`Faithful.stepClosureItem`), `C` the top cell's sort as the reader names
it (`srtOf c topCellSort`).

Why a gate (lane L24b, the (G) check; `test/StepSortG.lean` exhibits it). The reader takes a
`\rewrites{S}` axiom as a rule at any sort `S`: it checks the right side's operands against `S`
(`rhsOperandSort`) and never compares `S` with the top cell's sort. `Faithful.prioRuleK` then
writes every rule at the top cell's sort, in Γ's rule item and in the closure's disjunct. On the
catalogue's `empty-module` with the one rule `\rewrites{SortBool}(true, false)` added, as
`KoreAML.Print.item` prints the sentences:
- spec states the rule and the closure at `SortBool`: `true ∧ ⊤[Bool] … → •(false ∧ ⊤[Bool])`;
- Γ states `∀y. •y ⊆ (true ∧ ⊤[SortGeneratedTopCell] ∧ … ∧ y ∈ (false ∧ ⊤[SortGeneratedTopCell]))`.
Read off those sentences, not proved in Lean: spec's rule sentence makes `true` step to `false`,
so Γ's closure fails in every model of spec where `true` is outside the top cell's carrier. No
sentence of spec puts it inside; no such model is constructed here (main has no model of
`specFull`), and spec does not state the carriers of two sorts disjoint. On that condition Γ's item
is not entailed, the reader's Γ is wrong on such a text ((G)), and a closure family must not
certify it. Inside the gate no rule's sort differs from the sort Γ writes it at; that each disjunct
of Γ's closure is one of spec's closure at that sort is still to be shown (one axiom may be read
as several rules).

Of the 194 texts of L19's census (2026-11-25) none is outside the gate: 131 have every rule at
`SortGeneratedTopCell`, 63 have no rule, none has a rule with sort variables. -/
def rulesAtSort (k : Kore.Definition) (C : Kore.KSort) : Bool :=
  (Spec.rules k).all fun r => r.ad.ax.sortVars.isEmpty && decide (r.sort = C)

end KCore.SortedStep
