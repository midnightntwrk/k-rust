/-
  Soundness per step over the text's theory, without `FnHyp` (lane L5c).

  `sound_at` (Sound.lean) gives `SoundC`'s two sentences over `Γc c` for one `StepBy`, from
  `coreOK` and `CondDecided` at the competitors and clauses whose conditions need a witness. The
  route of L5 carries them to the text's theory: a model of the text's theory is a model of `Γown`
  (`TieForwardOwn`), its extension (`extModel`) is a model of `Γc c` (`ext_model_cv`), and a
  pattern of the class `OwnSorted` comes back from the extension (`pull_back`). `own_of_Γc` is that
  route for one pattern of the class; the step's sentences (`sound_own_at`) and, for a rule without
  existential variables, `den x ⇒ •den y` (`closed_own_at`, from `famEx_closed`) are its instances.

  **`FnDet`.** `ext_model_cv` takes `FnDet c` and uses it once: `hypModel_of_fn` packs it into
  `HypModelCore c`, as the fourth conjunct of its field `hyp : HypFnModel c`. Within the proofs of
  `ext_model_cv` and `clauseFacts_cv` (their whole dependency closure in `KcoreSpec`, private
  declarations and raw projections included), `hyp` is read only through `.1`, `.2.1` and
  `.2.2.1` (`HypModelCore.trans`, `.ovlHyp`, `.fnSorts`, `clause_eqnFactsPre`, `ext_model_cv`),
  and `HypModelCore.det` is not used: the extension interprets the user's functions as the model
  does and reads only the hooks' graphs (`ResOf`), never `Eval`. So `FnDet` is carried and never
  read. It is not decided (it is a property of `Eval`), and a leaf module cannot build
  `HypModelCore c` without it; dropping it means splitting `HypFnModel`'s fourth conjunct off the
  structure the Cons* lemmas take. Here it is a named hypothesis of its own (`hdet : FnDet c`),
  not `FnHyp` and not inside another hypothesis.

  **The t03 readings.** `Γc`'s rule items guard by the competitors' left sides as written
  (`prioRuleK`, `applies`: `kk:t03-applied-rule-blocks#applied-blocks`), and so does the step's closure in `Γown`
  (`stepClosureItem`). `NotApplies` under applied-blocks implies `NotApplies` under
  `kk:t03-applied-rule-blocks#undefined-rhs-does-not-block` (a competitor whose conditions fail fails under both), so a
  `StepBy` step is a step under both readings, and `specSound_t03` states the sentences over each
  reading's theory, from the tie at that theory. The tie the tree proves (`tieForwardOwn_of`, under
  its three schema hypotheses) is checked at the conventions' readings `Cs` it is run under, and
  `specSound_tieCheck` gives the sentences in each model with its supplied free parameter graphs. Soundness is monotone in the theory
  (`tieForwardOwn_mono`). Under undefined-rhs the text's
  rule sentences are stronger than `Γc`'s, but its closure is weaker than `Γown`'s: where a
  competitor matches with its `requires` true and its right side undefined, the text gives a
  rule of a larger number a successor and `Γown`'s closure gives none. So the tie that asks the
  closure does not hold at such a text unless no model of its theory has an element at that
  configuration (not proved here: the shape is the reason). The non-vacuous form there is the tie
  at the sound part (`TieForwardSound`, D6): `ext_model_sound` makes the extension of a model of
  `ΓownSound` a model of `ΓsndC`, and `specSound_of_sndC` carries what `ΓsndC c` proves of a step
  to the text's theory, with no `SchemaFallback`.
-/
import KcoreSpec.SpecTransfer
import KcoreSpec.SpecConv
import KcoreSpec.TieCheck
import KcoreSpec.ClosureEntail
import KcoreSpec.ClosureMatch

set_option autoImplicit false

namespace KCore.Cons

open ML Faithful

section
variable {c : Semantics} {ss : List Srt} {ks : List Sym}

/-- **A theorem of `Γc c` of the class is a theorem of `Γown`**: the extension of a model of
`Γown` is a model of `Γc c` (`ext_model_cv`), and the pattern comes back (`pull_back`). -/
theorem own_of_Γc (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {V : List EVar} {W : List SVar} {k : OwnKind} {φ : KoreAML.P}
    (hb : OwnSorted (DetachedB.names c ss ks) V W k φ) (hφ : Γc c ⊧ φ) :
    Γown c (DetachedB.names c ss ks) ⊧ φ := by
  intro M _ I hI
  haveI : Inhabited (Ext M) := ⟨.inl default⟩
  have hc := clauseFacts_cv h (hypModel_of_fn h hdet)
  have hext := ext_model_cv h hdet hd hc.1 hc.2 hI
  have hΓ : extModel c (DetachedB.names c ss ks) I ⊧ᴵP Γc c := fun ψ hψ => hext ψ (.inl hψ)
  exact pull_back names_plain_rs (defOK_own_sg names_plain_rs (TieCheck.ownSound_of_own hI)) hb (hφ hΓ)

/-- The pattern of a configuration is of the class at any variables, at decided detached names. -/
theorem own_den (hd : detachedB c ss ks = true) (V : List EVar) (v : Config c) :
    OwnSorted (DetachedB.names c ss ks) V [] .ex (den c v.val) := by
  have hV : DetachedB.valuesB c ss ks = true := by
    simp only [detachedB, Bool.and_eq_true] at hd
    exact hd.1.2
  exact ownEx_kground_rs (kore_ground c v.val) fun σ' hσ hn' =>
    DetachedB.clean_spec (DetachedB.clean_val hV v.val _ v.property (top_ok_cv hd)) ⟨σ', hσ, hn'⟩

theorem not_next_names : ¬ DetachedB.names c ss ks .next := by
  rintro (⟨_, _, hh⟩ | ⟨_, _, hh⟩) <;> cases hh

/-! ### The sound part: `ΓsndC` to `ΓownSound`, reading neither `ΓFallback` nor the closure -/

/-- **A theorem of `ΓsndC c` of the class is a theorem of `ΓownSound`**: the extension of a model
of `ΓownSound` is a model of `ΓsndC c` (`ext_model_sound`), and the pattern comes back
(`pull_back`). No fallback premise and not the step's closure is read, of the model or of `c`. -/
theorem ownSound_of_sndC (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {V : List EVar} {W : List SVar} {k : OwnKind} {φ : KoreAML.P}
    (hb : OwnSorted (DetachedB.names c ss ks) V W k φ) (hφ : TieCheck.ΓsndC c ⊧ φ) :
    TieCheck.ΓownSound c (DetachedB.names c ss ks) ⊧ φ := by
  intro M _ I hI
  haveI : Inhabited (Ext M) := ⟨.inl default⟩
  have hc := clauseFacts_cv h (hypModel_of_fn h hdet)
  exact pull_back names_plain_rs (defOK_own_sg names_plain_rs hI) hb
    (hφ (ext_model_sound h hdet hd hc.1 hc.2 hI))

/-- **A step's two sentences, from `ΓsndC` to `ΓownSound`**: where `ΓsndC c` proves them, so does
the tie's sound part at decided detached names. The instances of the application name nothing
detached (`famExClean_of`, from `ruleVarsClean_of`, decided). -/
theorem sentences_ownSound (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (h1 : TieCheck.ΓsndC c ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ)))
    (h2 : TieCheck.ΓsndC c ⊧ (den c y.val ⇒ famEx c r σ)) :
    (TieCheck.ΓownSound c (DetachedB.names c ss ks) ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
    (TieCheck.ΓownSound c (DetachedB.names c ss ks) ⊧ (den c y.val ⇒ famEx c r σ)) := by
  have hcl := DetachedB.famExClean_of hd (DetachedB.ruleVarsClean_of h hd) r hs.mem σ hs.hσ
  obtain ⟨V, hV0⟩ := own0_famEx c r σ
  have hfam : OwnSorted (DetachedB.names c ss ks) V [] .ex (famEx c r σ) :=
    ownSorted_clean_sg hV0 fun σ' hσ hn => DetachedB.clean_spec hcl ⟨σ', hσ, hn⟩
  exact ⟨ownSound_of_sndC h hdet hd (own_impNext not_next_names (own_den hd V x) hfam) h1,
    ownSound_of_sndC h hdet hd (own_imp (own_den hd V y) hfam) h2⟩

/-- **The closed form, from `ΓsndC` to `ΓownSound`**: both sides are patterns of configurations,
of the class. -/
theorem closed_ownSound (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {x y : Config c} (h1 : TieCheck.ΓsndC c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val))) :
    TieCheck.ΓownSound c (DetachedB.names c ss ks) ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) :=
  ownSound_of_sndC h hdet hd (own_impNext not_next_names (own_den hd [] x) (own_den hd [] y)) h1

/-- **The two sentences of a step over `Γown`**, without `FnHyp`: `sound_at` over `Γc c`, carried
by `own_of_Γc`. The instances of the application name nothing detached (`famExClean_of`, from
`ruleVarsClean_of`, decided). -/
theorem sound_own_at (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    (Γown c (DetachedB.names c ss ks) ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
    (Γown c (DetachedB.names c ss ks) ⊧ (den c y.val ⇒ famEx c r σ)) := by
  have hsnd := sound_at c h x y r σ hs hw hc
  have hcl := DetachedB.famExClean_of hd (DetachedB.ruleVarsClean_of h hd) r hs.mem σ hs.hσ
  obtain ⟨V, hV0⟩ := own0_famEx c r σ
  have hfam : OwnSorted (DetachedB.names c ss ks) V [] .ex (famEx c r σ) :=
    ownSorted_clean_sg hV0 fun σ' hσ hn => DetachedB.clean_spec hcl ⟨σ', hσ, hn⟩
  exact ⟨own_of_Γc h hdet hd (own_impNext not_next_names (own_den hd V x) hfam) hsnd.1,
    own_of_Γc h hdet hd (own_imp (own_den hd V y) hfam) hsnd.2⟩

/-- **The closed form over `Γc c`**: for a rule without existential variables, x has y as a
successor in every model: `famEx_closed` makes the instances of the application y, and `sound_at`
gives x a successor among them. -/
theorem closed_Γc (h : c.coreOK = true) {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (hex : r.exs = [])
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    Γc c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) := by
  intro M _ I hI e m hx
  have h1 := (sound_at c h x y r σ hs hw hc).1 hI e m hx
  have hD : KoreAML.DefOK I := Faithful.defOK fun ψ hψ => hI ψ (.inl hψ)
  have h2 := famEx_closed c h hs hex hc hI e m
  rw [KoreAML.interp_equal hD] at h2
  obtain ⟨a, b, ha, hb, hab⟩ := h1
  exact ⟨a, b, ha, (h2 b).mp hb, hab⟩

/-- **The closed form over `Γown`**: `closed_Γc` carried by `own_of_Γc`; both sides are patterns
of configurations, of the class. -/
theorem closed_own_at (h : c.coreOK = true) (hdet : FnDet c) (hd : detachedB c ss ks = true)
    {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y) (hex : r.exs = [])
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    Γown c (DetachedB.names c ss ks) ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) :=
  own_of_Γc h hdet hd (own_impNext not_next_names (own_den hd [] x) (own_den hd [] y))
    (closed_Γc h hs hex hw hc)

end

end KCore.Cons

/-! ## Over the text's theory -/

namespace KCore.M1

open ML Faithful

variable (T : Kore.Definition → Premises KoreAML.Sym)

/-- **Soundness per step over the text's theory**, from the forward tie at that theory
(`TieForwardOwn T`), without `FnHyp`: for a semantics `coreOK` accepts, whose functions have at most
one result (`FnDet`, carried by `ext_model_cv` and not read, see the header), every step by a rule
under a substitution whose competitors and clauses with conditions to witness are decided
(`sound_at`'s `CondDecided`) is a theorem of `T k`: in every model, x has a successor among the
instances of the application, and y is one of them. -/
theorem specSound_step {tieCheck : Kore.Definition → Semantics → Bool} (hT : TieForwardOwn T tieCheck)
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck k c = true) (h : c.coreOK = true)
    (hdet : FnDet c) {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    (T k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (T k ⊧ (den c y.val ⇒ famEx c r σ)) := by
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  have hsnd := Cons.sound_own_at h hdet hd hs hw hc
  exact ⟨fun {M} _ {I} hI => hsnd.1 (hown M inferInstance I hI),
    fun {M} _ {I} hI => hsnd.2 (hown M inferInstance I hI)⟩

/-- **The closed form over the text's theory** (D7): for a rule without existential variables, under
`specSound_step`'s hypotheses, x has y as a successor in every model of `T k`. -/
theorem specSound_closed {tieCheck : Kore.Definition → Semantics → Bool} (hT : TieForwardOwn T tieCheck)
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck k c = true) (h : c.coreOK = true)
    (hdet : FnDet c) {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y) (hex : r.exs = [])
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    T k ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) := by
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  exact fun {M} _ {I} hI => Cons.closed_own_at h hdet hd hs hex hw hc (hown M inferInstance I hI)

/-- Where no rule and no clause has conditions to witness (`needsWitness`, decided), `sound_at`'s
side conditions hold. -/
theorem condDecided_of_none {c : Semantics} (hr : ∀ r ∈ c.rules, r.needsWitness c = false)
    (hf : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = false) {x : Config c} {r : Rule} :
    (∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c) ∧
    (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :=
  ⟨fun r' hr' _ hn _ => absurd hn (by rw [hr r' hr']; decide),
   fun fn hfn cl hcl hn => absurd hn (by rw [hf fn hfn cl hcl]; decide)⟩

/-! ## The text's theory with the readings (`TieCheck.theory`), and the two t03 readings -/

/-- **Soundness per step and the closed form, at each t03 reading** (Q1): for the theory with
`kk:t03-applied-rule-blocks#applied-blocks` and the theory with `kk:t03-applied-rule-blocks#undefined-rhs-does-not-block` (each beside the
other readings `Cs`), from the forward tie at each. A `StepBy` step is a step under both readings
(`NotApplies` under applied-blocks implies it under the other), so the statement over `StepBy` is
the one for each theory. At a text where a competitor's right side can be undefined at a match, the
tie at the second theory, which asks `Γown`'s closure, is not expected to hold (header). -/
theorem specSound_t03 (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) {tieA tieU : Kore.Definition → Semantics → Bool}
    (hA : TieForwardOwn (TieCheck.theory Rs (.appliedRuleBlocks :: Cs) Hs) tieA)
    (hU : TieForwardOwn (TieCheck.theory Rs (.undefinedRhsDoesNotBlock :: Cs) Hs) tieU)
    {k : Kore.Definition} {c : Semantics} (h : c.coreOK = true) (hdet : FnDet c)
    {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    (tieA k c = true →
      (TieCheck.theory Rs (.appliedRuleBlocks :: Cs) Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
      (TieCheck.theory Rs (.appliedRuleBlocks :: Cs) Hs k ⊧ (den c y.val ⇒ famEx c r σ)) ∧
      (r.exs = [] → TieCheck.theory Rs (.appliedRuleBlocks :: Cs) Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)))) ∧
    (tieU k c = true →
      (TieCheck.theory Rs (.undefinedRhsDoesNotBlock :: Cs) Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
      (TieCheck.theory Rs (.undefinedRhsDoesNotBlock :: Cs) Hs k ⊧ (den c y.val ⇒ famEx c r σ)) ∧
      (r.exs = [] → TieCheck.theory Rs (.undefinedRhsDoesNotBlock :: Cs) Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)))) :=
  ⟨fun ht => ⟨(specSound_step _ hA ht h hdet hs hw hc).1, (specSound_step _ hA ht h hdet hs hw hc).2,
      fun hex => specSound_closed _ hA ht h hdet hs hex hw hc⟩,
   fun ht => ⟨(specSound_step _ hU ht h hdet hs hw hc).1, (specSound_step _ hU ht h hdet hs hw hc).2,
      fun hex => specSound_closed _ hU ht h hdet hs hex hw hc⟩⟩

/-! ## A larger theory, and the tie the tree proves -/

/-- **The forward tie at a larger theory**: a model of the larger theory is a model of the smaller,
so the tie carries over. -/
theorem tieForwardOwn_mono {T T' : Kore.Definition → Premises KoreAML.Sym}
    {tieCheck : Kore.Definition → Semantics → Bool} (hT : TieForwardOwn T tieCheck)
    (hsub : ∀ k φ, T k φ → T' k φ) : TieForwardOwn T' tieCheck := by
  intro k c ht
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  exact ⟨ss, ks, hd, fun M hM I hI => hown M hM I fun φ hφ => hI φ (hsub k φ hφ)⟩

section WithParameters
variable (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    {k : Kore.Definition} {c : Semantics} (H : HookParams)

local notation "cH" => c.withHooks H
local notation "Tₕ" => (TieCheck.theory Rs Cs Hs k ∪ TieCheck.freeParameterGraphs k cH)

/-- Under the three schema obligations at accepted pairs, each step evaluated with `H` gives
the two rule-family sentences in every model whose own free parameter graphs agree with `H`.
For a rule with no existential variables, the target itself is a successor. -/
theorem specSound_tieCheck
    (hdv : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaNonFreeDomains Rs Cs Hs k c)
    (hfb : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaFallback Rs Cs Hs k c)
    (ht : TieCheck.tieCheck Rs Cs k cH = true) (h : (cH).coreOK = true)
    (hdet : FnDet cH) {x y : Config cH} {r : Rule} {σ : Subst} (hs : StepBy cH r σ x y)
    (hw : ∀ r' ∈ (cH).rules, r'.prio < r.prio → r'.needsWitness cH = true →
      (∃ σ', PatVal cH σ' r'.lhs x.val) → r'.CondDecided cH)
    (hc : ∀ fn ∈ (cH).fns, ∀ cl ∈ fn.clauses, cl.needsWitness cH = true → cl.CondDecided cH) :
    (Tₕ ⊧ (den cH x.val ⇒ KoreAML.sNext (famEx cH r σ))) ∧
    (Tₕ ⊧ (den cH y.val ⇒ famEx cH r σ)) ∧
    (r.exs = [] → Tₕ ⊧ (den cH x.val ⇒ KoreAML.sNext (den cH y.val))) := by
  have pass : TieCheck.tieCheckComplete Rs Cs k cH = true := ht
  have hd := TieCheck.detachedB_of_tieCheckSound (Bool.and_eq_true_iff.mp pass).1
  have transfer {φ : KoreAML.P} (hφ : Γown cH (TieCheck.detNames k cH) ⊧ φ) : Tₕ ⊧ φ := by
    intro M _ I hI
    exact hφ (TieCheck.own_of_tieCheck (c := c) H ht (hdv k cH ht) (hdom k cH ht) (hfb k cH ht)
      M I (fun ψ hψ => hI ψ (.inl hψ)) (fun ψ hψ => hI ψ (.inr hψ)))
  obtain ⟨hnext, htarget⟩ := Cons.sound_own_at h hdet hd hs hw hc
  exact ⟨transfer hnext, transfer htarget, fun hex => transfer (Cons.closed_own_at h hdet hd hs hex hw hc)⟩

end WithParameters

/-- With no free declaration the three conclusions hold over the text theory alone, under
the original all-pairs schema hypotheses. -/
theorem specSound_tieCheck_noFreeParameters (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, TieCheck.tieCheck Rs Cs k c = true → TieCheck.SchemaFallback Rs Cs Hs k c)
    {k : Kore.Definition} {c : Semantics} (hn : TieCheck.freeParameters c = [])
    (ht : TieCheck.tieCheck Rs Cs k c = true)
    (h : c.coreOK = true)
    (hdet : FnDet c) {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y)
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c) :
    (TieCheck.theory Rs Cs Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
    (TieCheck.theory Rs Cs Hs k ⊧ (den c y.val ⇒ famEx c r σ)) ∧
    (r.exs = [] → TieCheck.theory Rs Cs Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val))) := by
  obtain ⟨hnext, htarget, hclosed⟩ := specSound_tieCheck Rs Cs Hs (c := c) c.hooks hdv
    (fun k c ht => (hdom k c ht).nonFree) hfb ht h hdet hs hw hc
  have transfer {φ : KoreAML.P} (hφ : (TieCheck.theory Rs Cs Hs k ∪ TieCheck.freeParameterGraphs k c) ⊧ φ) :
      TieCheck.theory Rs Cs Hs k ⊧ φ := by
    intro M _ I hI
    exact hφ fun ψ hψ => hψ.elim (hI ψ) (TieCheck.freeGraphs_of_noFreeParameters hn I ψ)
  exact ⟨transfer hnext, transfer htarget, fun hex => transfer (hclosed hex)⟩


/-! ## From the tie's sound part, without `SchemaFallback` -/

/-- **The step's sentences over the text's theory, from the tie's sound part**
(`TieCheck.TieForwardSound`, at `ΓownSound`): whatever `ΓsndC c` proves of a step, the text's
theory proves. It reads no fallback premise and not the step's closure, so neither
`SchemaFallback` nor the closure's item is asked of the text. The sentences over `ΓsndC c` are what
a Clean step (one that reads no `Eval.rest`, silent `EvalTerm.hook` or `EvalTerm.param`) is to
have; `sound_at` gives them over `Γc c` only, its chain reading `Γ c` (L5d hand-back). -/
theorem specSound_of_sndC {check : Kore.Definition → Semantics → Bool}
    (hT : TieCheck.TieForwardSound T check) {k : Kore.Definition} {c : Semantics} (ht : check k c = true)
    (h : c.coreOK = true) (hdet : FnDet c) {x y : Config c} {r : Rule} {σ : Subst}
    (hs : StepBy c r σ x y)
    (h1 : TieCheck.ΓsndC c ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ)))
    (h2 : TieCheck.ΓsndC c ⊧ (den c y.val ⇒ famEx c r σ)) :
    (T k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (T k ⊧ (den c y.val ⇒ famEx c r σ)) := by
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  have hsnd := Cons.sentences_ownSound h hdet hd hs h1 h2
  exact ⟨fun {M} _ {I} hI => hsnd.1 (hown M inferInstance I hI),
    fun {M} _ {I} hI => hsnd.2 (hown M inferInstance I hI)⟩

/-- **The closed form over the text's theory, from the tie's sound part.** -/
theorem specClosed_of_sndC {check : Kore.Definition → Semantics → Bool}
    (hT : TieCheck.TieForwardSound T check) {k : Kore.Definition} {c : Semantics} (ht : check k c = true)
    (h : c.coreOK = true) (hdet : FnDet c) {x y : Config c}
    (h1 : TieCheck.ΓsndC c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val))) :
    T k ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) := by
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  exact fun {M} _ {I} hI => Cons.closed_ownSound h hdet hd h1 (hown M inferInstance I hI)
end KCore.M1
