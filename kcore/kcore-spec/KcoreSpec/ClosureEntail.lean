/-
  KCore. The closure family (lane L24c): Γ's step closure (`Faithful.stepClosureItem`,
  `∀y. •y ⊆ ⋁D`, `D` over the top cell's rules) from the text's theory.

  The argument, in a model of `Spec.specFull k`:
  - every step has both ends in one sort element `σ` (`SortedStep.closure_of_sorted`: the codomain
    and carried sentences);
  - `σ` is what a ground sort `S` of the text denotes (`SortBridge.bridge_of_specFull`, under
    `ParamsDistinct`);
  - at a ground sort no rule stands at, spec's closure is `\implies{S}(\next{S}(Y), \bottom{S}())`
    (`Spec.closureSchema_noRule`), so no step has both ends in `S` (`noStep_of_noRule`);
  - so `∀y. •y ⊆ D` holds where, at each ground sort a rule stands at, a step between two of its
    elements that ends at `y` starts in `D` (`sat_closure_core`).

  Inside the gate `SortedStep.rulesAtSort k C` the only such sort is the top cell's, `C`
  (`sat_closure`), and what is left is `TopClosed I c`: at `C`, a step ends at `y` only from an
  element of Γ's disjunction. `sat_stepClosure` gives Γ's item from the gates and `TopClosed`.

  What is proved here beyond that: `TopClosed` where the text has no rule, so the checker
  `TieCheck.closureEntailed` (distinct parameters, no rule in the text) is sound
  (`closureEntailed_sound`). `TieCheck.tieCheck` passes the closure's item by family 1 or by it, and
  the tie at an accepted pair is proved here (`TieCheck.own_of_tieCheck`, `tieForwardOwn_of`).

  What is owed (`TopMatchSound`, a statement): `TopClosed` at a text with rules, from spec's closure
  at `C` (`Spec.closureAxiom?`, in `specFull` where no rule at `C` has a competitor, in
  `readingsFull` under `kk:t03-applied-rule-blocks#applied-blocks` otherwise: `topReadingOK`), each
  of its disjuncts matched to one of Γ's. The disjuncts differ in form (spec: `∃x̄. G ∧_C Y ∈_C R`
  with sorted connectives, the text's variables in order of first occurrence; Γ:
  `∃x̄. L ⋀ y ∈∈ R` over the reader's canonical variables), so the match is by disjunct, behind a
  lemma for the body, never of the two sentences whole.

  `ParamsDistinct` is a gate (`paramsDistinctB`), since the tie is stated of any text and semantics;
  it refuses no text the reader accepts (`paramsDistinctB_of_read`): KORE's validity, which the
  reader checks, refuses a repeated sort variable at every sort declaration
  (`paramsDistinct_of_valid`).
-/
import KcoreSpec.SortBridge
import KcoreSpec.ModelStep
import KcoreSpec.TieCheck
import KcoreSpec.Parse

set_option autoImplicit false

namespace KCore.ClosureEntail

open ML KoreAML
open KCore.SortedStep KCore.SortBridge KCore.TieCheck
open KCore.Faithful (stepClosureItem)
open KCore.Faithful.Model (stepF tablesLen)

variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-! ## The gates -/

theorem paramsDistinct_of {ds : List SortDecl} (h : paramsDistinctB ds = true) : ParamsDistinct ds :=
  fun d hd => of_decide_eq_true (List.all_eq_true.mp h d hd)

/-! ## Distinct parameters, from KORE's validity -/

theorem memD_iff {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, Kore.memD x l = true ↔ x ∈ l
  | [] => by simp [Kore.memD]
  | y :: ys => by simp [Kore.memD, memD_iff (l := ys)]

/-- A list with no repeat after `seen` has no duplicate and shares no element with `seen`. -/
theorem nodup_of_repeats_nil {α : Type} [DecidableEq α] : ∀ {xs seen : List α},
    Kore.repeats seen xs = [] → xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen
  | [], _, _ => by simp
  | x :: xs, seen, h => by
    unfold Kore.repeats at h
    by_cases hm : Kore.memD x seen = true
    · simp [hm] at h
    · simp only [hm, Bool.false_eq_true, ite_false] at h
      obtain ⟨hnd, hdis⟩ := nodup_of_repeats_nil h
      refine ⟨List.nodup_cons.mpr ⟨fun hx => hdis x hx (List.mem_cons_self), hnd⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact fun hs => hm (memD_iff.mpr hs)
      · exact fun hs => hdis z hz (List.mem_cons_of_mem _ hs)

theorem sortVarKey_injective : Function.Injective sortVarKey := by
  rintro ⟨⟨⟨a⟩⟩⟩ ⟨⟨⟨b⟩⟩⟩ h
  simp only [sortVarKey, VarKey.sortVar.injEq] at h
  rw [h]

/-- **Validity reaches every sort declaration the bridge reads**: in a valid text, each declared
sort's parameters are pairwise distinct. `Kore.valid` walks every sentence of every module
(`Kore.violations`), `Kore.Definition.sortDecls` reads the sort and hooked-sort declarations among
them, and at each of those validity refuses a repeated sort variable (kore-syntax.md's Validity,
the condition on a sort declaration; `Kore.Condition.repeatedSortVar`). -/
theorem paramsDistinct_of_valid {k : Kore.Definition} (h : Kore.valid k = .ok ()) :
    ParamsDistinct k.sortDecls := by
  intro sd hsd
  simp only [Kore.Definition.sortDecls, List.mem_flatMap, List.mem_filterMap] at hsd
  obtain ⟨m, hm, s, hs, hsd⟩ := hsd
  have hv := Kore.valid_iff.mp h
  unfold Kore.violations at hv
  rw [List.flatMap_eq_nil_iff] at hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hmod := hv (m, i) (List.mem_zipIdx_iff_getElem?.mpr hi)
  unfold Kore.moduleViolations at hmod
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hmod
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  have hsen := hmod.2 (s, j) (List.mem_zipIdx_iff_getElem?.mpr hj)
  rw [List.map_eq_nil_iff] at hsen
  unfold Kore.sentenceConds at hsen
  rw [List.append_eq_nil_iff] at hsen
  have hsen := hsen.2
  cases s <;> simp only [Option.some.injEq, reduceCtorEq] at hsd
  all_goals
    subst hsd
    exact List.Pairwise.map sortVarKey (fun _ _ hne heq => hne (sortVarKey_injective heq))
      (nodup_of_repeats_nil (List.map_eq_nil_iff.mp hsen)).1

/-- **A text the reader accepts has each declared sort's parameters distinct** (`Parse.parse_valid`,
`paramsDistinct_of_valid`). -/
theorem paramsDistinct_of_read {k : Kore.Definition} {d : Definition} (h : Parse.parse k = .ok d) :
    ParamsDistinct k.sortDecls :=
  paramsDistinct_of_valid (Parse.parse_valid h)

/-- The gate `paramsDistinctB` refuses no text the reader accepts. -/
theorem paramsDistinctB_of_read {k : Kore.Definition} {d : Definition}
    (h : Parse.parse k = .ok d) : paramsDistinctB k.sortDecls = true :=
  List.all_eq_true.mpr fun sd hsd => decide_eq_true (paramsDistinct_of_read h sd hsd)

/-- The closure at the sort `C` is in the theory under the chosen readings: no rule at `C` has a
competitor (the closure is `specFull`'s), or `kk:t03-applied-rule-blocks#applied-blocks` is chosen
(Γ's competitors are read applied: `Faithful.prioRuleK` negates `applies`, the left side with its
`requires`). -/
def topReadingOK (Cs : List Spec.ConvReading) (k : Kore.Definition) (C : Kore.KSort) : Bool :=
  Spec.closureFree (Spec.rules k) C || decide (Spec.ConvReading.appliedRuleBlocks ∈ Cs)

/-- The three gates of the family: distinct parameters, every rule at the top cell's sort with no
sort variable, and the closure at that sort in the theory. -/
def gates (Cs : List Spec.ConvReading) (k : Kore.Definition) (c : Semantics) : Bool :=
  paramsDistinctB k.sortDecls && rulesAtSort k (srtOf c topCellSort) &&
    topReadingOK Cs k (srtOf c topCellSort)

/-! ## Γ's closure, its variable and its disjuncts -/

/-- The variable `y` of Γ's closure. -/
def closureVar (c : Semantics) : EVar :=
  ⟨tablesLen (c.rules.map (Faithful.prioRuleK c)) 0 + 1⟩

/-- The disjuncts of Γ's closure, one per rule of the semantics. -/
def closureDisjuncts (c : Semantics) : List P :=
  ((c.rules.map (Faithful.prioRuleK c)).foldl (stepF (closureVar c)) ([], [], 0)).2.1

theorem stepClosure_pat (c : Semantics) :
    (stepClosureItem c).pat =
      ∀∀ (closureVar c) (sNext (.evar (closureVar c)) ⊆⊆ disjList (closureDisjuncts c)) := rfl

/-- **What is left at the top cell's sort**: a step between two elements of the sort `C` denotes
that ends at `y` starts in Γ's disjunction. -/
def TopClosed (I : Interpretation KoreAML.Sym M) (c : Semantics) : Prop :=
  ∀ σ, IsSort I σ → Denotes I (srtOf c topCellSort) σ → ∀ (e : Valuation M) (a b : M),
    Steps I a b → Inh I σ a → Inh I σ b →
      (disjList (closureDisjuncts c)).interpret I
        ⟨Function.update e.evalEvar (closureVar c) b, e.evalSvar⟩ a

/-- **The family's soundness, as a statement** for a matcher `topMatch` of spec's closure at the
top cell's sort against Γ's disjuncts: inside the gates, where it accepts, every model of the
text's theory under the chosen readings is `TopClosed`. With `sat_stepClosure` that is Γ's item.
`topClosed_of_noRules` is the case of a text with no rule; the case with rules is owed. -/
def TopMatchSound (topMatch : Kore.Definition → Semantics → Bool) : Prop :=
  ∀ (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) (c : Semantics), gates Cs k c = true → topMatch k c = true →
    ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
      I ⊧ᴵP theory Rs Cs Hs k → TopClosed I c

/-! ## No step at a sort with no rule -/

/-- The form of spec's closure at a sort no rule stands at:
`Y ∈ ⟦S⟧ → ((•Y →_S ⊥_S) = ⟦S⟧)`. -/
theorem noRuleClosure_pat (k : Kore.Definition) (S : Kore.KSort) :
    ∃ (t : VarTable) (Y : EVar),
      (Spec.axiomItem k ⟨0, "kk:t02-step-successors",
        ⟨[], .implies S (.next S (Spec.ev "Y" S)) (.bottom S), []⟩⟩).pat =
      ((Y ∈∈ inhOf (trSort t S)) ⇒
        (sImp (trSort t S) (sNext (.evar Y)) (sBot (trSort t S)) ≡ inhOf (trSort t S))) :=
  ⟨_, _, rfl⟩

/-- **No step lies in a sort no rule stands at**, in a model of the text's theory: spec's closure
there has no disjunct. -/
theorem noStep_of_noRule {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {S : Kore.KSort}
    (hS : Spec.groundSort k.sortDecls S = true)
    (h : (Spec.rules k).filter (Spec.reaches · S) = []) {σ : M} (hden : Denotes I S σ) {a b : M}
    (hs : Steps I a b) (ha : Inh I σ a) (hb : Inh I σ b) : False := by
  have hD : DefOK I := defOK_of fun x => hI _ (Or.inl (Or.inr ⟨x, rfl⟩))
  obtain ⟨t, Y, hpat⟩ := noRuleClosure_pat k S
  let e : Valuation M := ⟨fun _ => b, fun _ _ => False⟩
  have hax := hI _ (Spec.closureSchema_noRule k S hS h) e a
  rw [hpat, interpret_impl, interp_member hD, interp_equal hD] at hax
  have hinh : ∀ m, (inhOf (trSort t S)).interpret I e m ↔ Inh I σ m := fun m =>
    interp_inhOf_of (hden t e)
  have h1 := (hax ((hinh _).mpr hb) a).mpr ((hinh a).mpr ha)
  rw [interp_sImp] at h1
  have h2 := h1.2 (interp_sNext.mpr ⟨b, rfl, hs⟩)
  rw [sBot, interp_sNot] at h2
  refine h2.1 ?_
  unfold sTop
  rw [interp_sExists]
  refine ⟨a, (interp_member hD).mpr ((interp_inhOf_of (hden t _)).mpr ?_), ?_⟩
  · simpa using ha
  · simp

/-! ## The closure from the closures at the sorts -/

/-- **The unguarded closure in a model of the text's theory**: `∀y. •y ⊆ D` holds where, at every
ground sort a rule stands at, a step between two of its elements that ends at `y` starts in `D`.
The sorts no rule stands at have no step (`noStep_of_noRule`). -/
theorem sat_closure_core [Inhabited M] {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k)
    (hnd : ParamsDistinct k.sortDecls) {e : Valuation M} {y : EVar} {D : P} {m : M}
    (hcl : ∀ S σ, Spec.groundSort k.sortDecls S = true → IsSort I σ → Denotes I S σ →
      (Spec.rules k).filter (Spec.reaches · S) ≠ [] → ∀ a b, Steps I a b → Inh I σ a → Inh I σ b →
        D.interpret I ⟨Function.update e.evalEvar y b, e.evalSvar⟩ a) :
    (∀∀ y (sNext (.evar y) ⊆⊆ D) : P).interpret I e m := by
  have hD : DefOK I := defOK_of fun x => hI _ (Or.inl (Or.inr ⟨x, rfl⟩))
  have hbr := bridge_of_specFull hI hnd
  refine closure_of_sorted hD (hI _ (specFull_sortedStep k (by simp)))
    (hI _ (specFull_sortedStep k (by simp))) fun σ hσ a b hs ha hb => ?_
  obtain ⟨S, hS, hden⟩ := hbr.2 σ hσ
  by_cases hno : (Spec.rules k).filter (Spec.reaches · S) = []
  · exact (noStep_of_noRule hI hS hno hden hs ha hb).elim
  · exact hcl S σ hS hσ hden hno a b hs ha hb

/-- Inside the gate no rule stands at a sort other than `C`. -/
theorem noRule_of_gate {k : Kore.Definition} {C S : Kore.KSort} (hg : rulesAtSort k C = true)
    (hSC : S ≠ C) : (Spec.rules k).filter (Spec.reaches · S) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr hreach
  have hr' := List.all_eq_true.mp hg r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
  have hne : r.sort ≠ S := fun h => hSC (h.symm.trans hr'.2)
  simp [Spec.reaches, hr'.1, hne] at hreach

/-- **The closure inside the gate**: every rule at the sort `C`, the closure holds where a step
between two elements of `C` that ends at `y` starts in `D`. -/
theorem sat_closure [Inhabited M] {k : Kore.Definition} {C : Kore.KSort}
    (hI : I ⊧ᴵP Spec.specFull k) (hnd : ParamsDistinct k.sortDecls) (hg : rulesAtSort k C = true)
    {e : Valuation M} {y : EVar} {D : P} {m : M}
    (hC : ∀ σ, IsSort I σ → Denotes I C σ → ∀ a b, Steps I a b → Inh I σ a → Inh I σ b →
      D.interpret I ⟨Function.update e.evalEvar y b, e.evalSvar⟩ a) :
    (∀∀ y (sNext (.evar y) ⊆⊆ D) : P).interpret I e m := by
  refine sat_closure_core hI hnd fun S σ _ hσ hden hno => ?_
  by_cases hSC : S = C
  · subst hSC; exact hC σ hσ hden
  · exact absurd (noRule_of_gate hg hSC) hno

/-- **Γ's closure from the gates and `TopClosed`.** -/
theorem sat_stepClosure [Inhabited M] {Cs : List Spec.ConvReading} {k : Kore.Definition}
    {c : Semantics} (hI : I ⊧ᴵP Spec.specFull k) (hg : gates Cs k c = true)
    (ht : TopClosed I c) : I ⊧ᴵ (stepClosureItem c).pat := by
  simp only [gates, Bool.and_eq_true] at hg
  intro e m
  rw [stepClosure_pat]
  exact sat_closure hI (paramsDistinct_of hg.1.1) hg.1.2 fun σ hσ hden a b => ht σ hσ hden e a b

/-! ## The text with no rule -/

/-- **`closureEntailed` is sound**: at a text with distinct parameters and no rule, every model of
the text's theory satisfies Γ's closure, whatever the semantics: no step lies in any sort. -/
theorem closureEntailed_sound [Inhabited M] {k : Kore.Definition} {c : Semantics}
    (h : closureEntailed k = true) (hI : I ⊧ᴵP Spec.specFull k) :
    I ⊧ᴵ (stepClosureItem c).pat := by
  simp only [closureEntailed, Bool.and_eq_true, List.isEmpty_iff] at h
  intro e m
  rw [stepClosure_pat]
  exact sat_closure_core hI (paramsDistinct_of h.1) fun S σ _ _ _ hno =>
    absurd (by rw [h.2]; rfl) hno

/-- `TopClosed` at a text with no rule: no step has both ends in the top cell's sort. -/
theorem topClosed_of_noRules {k : Kore.Definition} {c : Semantics} (hI : I ⊧ᴵP Spec.specFull k)
    (hk : Spec.rules k = [])
    (hC : Spec.groundSort k.sortDecls (srtOf c topCellSort) = true) : TopClosed I c :=
  fun _ _ hden _ _ _ hs ha hb =>
    (noStep_of_noRule hI hC (by rw [hk]; rfl) hden hs ha hb).elim

end KCore.ClosureEntail

/-! ## The tie, with the closure family

`tieCheck` passes the closure's item by family 1 or by `closureEntailed` (`closurePass`); the tie
at an accepted pair is proved here, above the closure family's soundness. -/

namespace KCore.TieCheck

open ML KoreAML Faithful

/-- **The forward tie at one accepted pair**: under the three schema hypotheses, every model of the
text's theory is a model of `Γown` at the detached names: `ΓownC` (`ownC_of_tieCheckSound`) and the
closure's item, by family 1 (`closureOK`) or by the closure family
(`ClosureEntail.closureEntailed_sound`). -/
theorem own_of_tieCheck {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs Cs k c = true)
    (hdv : SchemaDvArity Rs Cs Hs k c) (hdom : SchemaDomains Rs Cs Hs k c)
    (hfb : SchemaFallback Rs Cs Hs k c)
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP Γown c (detNames k c) := by
  simp only [tieCheck, closurePass, Bool.and_eq_true, Bool.or_eq_true] at ht
  have hs : tieCheckSound Rs Cs k c = true := by
    simp only [tieCheckSound, Bool.and_eq_true]; exact ht.1
  exact own_of_ownC (ownC_of_tieCheckSound hs hdv hdom hfb M I hI) fun hcl =>
    ht.2.elim (fun h => sat_itemOK hI h hcl)
      (fun h => ClosureEntail.closureEntailed_sound h fun φ hφ => hI φ (Or.inl hφ))

/-- **The forward tie, generic** (`TieForwardOwn`), for the text's full theory under the chosen
readings, from one hypothesis per schema part at every accepted pair. -/
theorem tieForwardOwn_of (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheck Rs Cs k c = true → SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, tieCheck Rs Cs k c = true → SchemaFallback Rs Cs Hs k c) :
    M1.TieForwardOwn (theory Rs Cs Hs) (tieCheck Rs Cs) := by
  intro k c ht
  have hd : detachedB c (detSorts k) (detSyms k) = true := by
    simp only [tieCheck, Bool.and_eq_true] at ht
    exact ht.1.1
  exact ⟨detSorts k, detSyms k, hd, fun M _ I hI =>
    own_of_tieCheck ht (hdv k c ht) (hdom k c ht) (hfb k c ht) M I hI⟩

/-- **`tieCheckComplete`'s tie** is `tieForwardOwn_of`'s: the checker is `tieCheck`. -/
theorem tieForwardOwn_complete (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheck Rs Cs k c = true → SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, tieCheck Rs Cs k c = true → SchemaFallback Rs Cs Hs k c) :
    M1.TieForwardOwn (theory Rs Cs Hs) (tieCheckComplete Rs Cs) := fun k c ht =>
  tieForwardOwn_of Rs Cs Hs hdv hdom hfb k c ((tieCheckComplete_eq Rs Cs k c).symm.trans ht)

/-- **Soundness over the text's full theory** at an accepted pair, for a semantics `coreOK` accepts
whose functions meet `FnHyp`, under the three schema hypotheses
(`specSound_of_tieForwardOwn'`). -/
theorem specSound_of_tieCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheck Rs Cs k c = true → SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, tieCheck Rs Cs k c = true → SchemaFallback Rs Cs Hs k c)
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs Cs k c = true)
    (h : c.coreOK = true) (hf : FnHyp c) :
    ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
      (theory Rs Cs Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
      (theory Rs Cs Hs k ⊧ (den c y.val ⇒ famEx c r σ)) :=
  M1.specSound_of_tieForwardOwn' (theory Rs Cs Hs) (tieForwardOwn_of Rs Cs Hs hdv hdom hfb) ht h hf

end KCore.TieCheck
