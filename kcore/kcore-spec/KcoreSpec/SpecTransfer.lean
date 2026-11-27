/-
  Soundness carried through the registry expansion: the two sentences of `SoundC` about a step,
  which hold in every model of `Γc c` (`sound_hyp`), hold in every model of the theory without the
  detached names (`Γown c D`, RegistryOwn.lean), by way of that model's extension (`extModel`,
  ConsExtModel.lean) and back.

  - `pull_back`: a pattern of the class `OwnSorted` (ConsTransfer.lean), of any kind and with any
    free variables, that the extension satisfies, the model satisfies. `transfer_back` is this at
    a guarded premise; its proof reads only `transfer_rel` at the lifted valuation.
  - The two shapes: `φ ⇒ •ψ` and `φ ⇒ ψ` for `φ`, `ψ` of kind `ex` are of kind `co`
    (`own_impNext`, `own_imp`). The successor that `•ψ` asks for is an old element: next holds of
    old elements only, and an old element applied to an added one gives nothing in the extension
    (`appE`). So the existential `•` brings no witness from outside the model.
  - The instances of an application (`famEx`) are of the class at no name (`own0_famEx`): the
    pattern is in the fragment `KFrag` (ConsTransferFrag.lean). At the detached names it is of the
    class where it names none of them (`ownSorted_clean_sg`).
  - `sound_own`: for a semantics `coreOK` accepts, whose functions meet `FnHyp`, at decided
    detached names, where every instance of a rule names none of them (`FamExClean`), the two
    sentences hold in every model of `Γown`.

  `FamExClean` reduces to `RuleVarsClean` (`famExClean_of`): the sort of configurations is not
  detached (`top_ok_cv`); σ gives each variable a value of its sort (`WellSorted`) and a value of a
  sort outside the names names none (`clean_val`); the rule's right side names none
  (`clean_ruleRight`, from the rule's item and `listsB`) (`clean_famEx`). `RuleVarsClean`, that the
  sort of a rule's non-existential variable is not detached, holds for every semantics `coreOK`
  accepts (`ruleVarsClean_of`): `ruleSorted` puts every variable in the left side, a condition, the
  right side, the `ensures` or the right side's predicate, so one that is not existential is free in
  the rule's axiom (`ruleVar_free`), and the item guards each free variable by its sort, which then
  names none of the names (`ruleItem_keys`).

  `TieForwardOwn` is the forward tie the statements need: a model of the text's theory is a model of
  `Γown` at decided detached names. With it, `specSound_of_tieForwardOwn` gives `SpecSound`'s two
  conjuncts, without `Determined`.

  The agreement clauses of `RegistryConservative` alone do not carry the sentences back: every
  sub-interpretation induced on a subset of a model satisfies them at the inclusion
  (`restrict_agrees`), whether or not the subset holds the successors.
-/
import KcoreSpec.ConsConservative

set_option autoImplicit false

namespace KCore.Cons

open ML Faithful

/-! ## Pulling a pattern of the class back -/

section
variable {c : Semantics} {D : KoreAML.Sym → Prop} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- **Pull-back.** A pattern of the class, of any kind and with any free variables, that the
extension satisfies, the model satisfies: at the lifted valuation the extension gives an old
element exactly where the model gives it. -/
theorem pull_back (hD : ∀ σ, D σ → plainSym σ) (hI : KoreAML.DefOK I) {V : List EVar} {W : List SVar}
    {k : OwnKind} {φ : KoreAML.P} (hb : OwnSorted D V W k φ) (h : extModel c D I ⊧ᴵ φ) : I ⊧ᴵ φ :=
  fun e m => ((transfer_rel (c := c) hD hI hb e _ (rel_lift V W e)).1 m).mp (h (liftVal e) (.inl m))

end

section
variable {D : KoreAML.Sym → Prop} {V : List EVar} {W : List SVar}

/-- `φ ⇒ •ψ` is of kind `co` for `φ` and `ψ` of kind `ex`, where next is not detached. -/
theorem own_impNext {φ ψ : KoreAML.P} (hn : ¬ D .next) (hφ : OwnSorted D V W .ex φ)
    (hψ : OwnSorted D V W .ex ψ) : OwnSorted D V W .co (φ ⇒ KoreAML.sNext ψ) :=
  .impEO hφ (OwnSorted.toOld (.appE (.sym trivial hn) hψ.toOld))

/-- `φ ⇒ ψ` is of kind `co` for `φ` and `ψ` of kind `ex`. -/
theorem own_imp {φ ψ : KoreAML.P} (hφ : OwnSorted D V W .ex φ) (hψ : OwnSorted D V W .ex ψ) :
    OwnSorted D V W .co (φ ⇒ ψ) :=
  .impEO hφ hψ.toOld

end

/-! ## The instances of an application are of the class -/

/-- The equations that fix the variables are in the fragment. -/
theorem kfrag_fixK (c : Semantics) (r : Rule) (σ : Subst) (is : List Nat) :
    ∀ p ∈ fixK c r σ is, KFrag p := by
  intro p hp
  unfold fixK at hp
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hp
  split at hi
  · cases hi
    exact .equals (.var (varKore_sort_fg _)) (kfrag_of_kground (kore_ground c _))
  · cases hi

/-- The KORE pattern of the instances of an application. -/
def famExK (c : Semantics) (r : Rule) (σ : Subst) : Kore.Pattern :=
  let C := srtOf c topCellSort
  let vs := canonVars c r.vars
  let fixed := (List.range r.vars.length).filter fun i => !r.exs.contains i
  KoreAML.existsAll C ((fixed.filterMap (vs[·]?)).map KoreAML.Var.kore)
    (.and C (fixK c r σ fixed ++ [ruleRight c r]))

theorem famEx_eq (c : Semantics) (r : Rule) (σ : Subst) : famEx c r σ = KoreAML.denB (famExK c r σ) := rfl

/-- The KORE pattern of the instances is in the fragment. -/
theorem kfrag_famExK (c : Semantics) (r : Rule) (σ : Subst) : KFrag (famExK c r σ) := by
  unfold famExK
  refine kfrag_existsAll_fg _ (.and fun p hp => ?_) _ fun b hb => ?_
  · rcases List.mem_append.mp hp with hp | hp
    · exact kfrag_fixK c r σ _ p hp
    · rw [List.mem_singleton.mp hp]; exact kfrag_ruleRight_fg c r
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
    exact varKore_sort_fg v

/-- **The instances of an application are of the class at no name**, of kind `ex`, at the indices
of their free variables. -/
theorem own0_famEx (c : Semantics) (r : Rule) (σ : Subst) :
    ∃ V : List EVar, OwnSorted (fun _ => False) V [] .ex (famEx c r σ) :=
  ⟨_, own_kfrag_fg _ (kfrag_famExK c r σ) [] _ nil_sub fun _ hk =>
    List.mem_map_of_mem (f := (KoreAML.tableOf [] (famExK c r σ)).ev) hk⟩

/-! ## The two sentences in a model of the theory without the detached names -/

/-- Every instance of every rule, under a substitution that gives each variable a value of its
sort, names none of the names of `ss` and `ks`. -/
def FamExClean (c : Semantics) (ss : List Srt) (ks : List Sym) : Prop :=
  ∀ r ∈ c.rules, ∀ σ : Subst, c.WellSorted r.vars σ → DetachedB.clean c ss ks (famEx c r σ) = true

/-- **The two sentences pulled back** from the extension of a model of the theory without the
detached names, for a step whose rule's instances name none of them. -/
theorem sentences_pull_back {c : Semantics} {ss : List Srt} {ks : List Sym} (hd : detachedB c ss ks = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks)) {x y : Config c} {r : Rule} {σ : Subst}
    (hcl : DetachedB.clean c ss ks (famEx c r σ) = true)
    (h1 : extModel c (DetachedB.names c ss ks) I ⊧ᴵ (den c x.val ⇒ KoreAML.sNext (famEx c r σ)))
    (h2 : extModel c (DetachedB.names c ss ks) I ⊧ᴵ (den c y.val ⇒ famEx c r σ)) :
    (I ⊧ᴵ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (I ⊧ᴵ (den c y.val ⇒ famEx c r σ)) := by
  have hD : ∀ σ, DetachedB.names c ss ks σ → plainSym σ := names_plain_rs
  have hDI := defOK_own_sg hD hI
  have hV : DetachedB.valuesB c ss ks = true := by
    simp only [detachedB, Bool.and_eq_true] at hd
    exact hd.1.2
  obtain ⟨V, hV0⟩ := own0_famEx c r σ
  have hfam : OwnSorted (DetachedB.names c ss ks) V [] .ex (famEx c r σ) :=
    ownSorted_clean_sg hV0 fun σ' hσ hn => DetachedB.clean_spec hcl ⟨σ', hσ, hn⟩
  have hden : ∀ v : Config c, OwnSorted (DetachedB.names c ss ks) V [] .ex (den c v.val) := fun v =>
    ownEx_kground_rs (kore_ground c v.val) fun σ' hσ hn' =>
      DetachedB.clean_spec (DetachedB.clean_val hV v.val _ v.property (top_ok_cv hd)) ⟨σ', hσ, hn'⟩
  have hnext : ¬ DetachedB.names c ss ks .next := by
    rintro (⟨_, _, hh⟩ | ⟨_, _, hh⟩) <;> cases hh
  exact ⟨pull_back hD hDI (own_impNext hnext (hden x) hfam) h1, pull_back hD hDI (own_imp (hden y) hfam) h2⟩

/-- **Soundness over the theory without the detached names**: for a semantics `coreOK` accepts,
whose functions meet `FnHyp`, at decided detached names whose rules' instances name none of them,
every step by a rule under a substitution is a theorem of `Γown`: in every model of it, x has a
successor among the instances of the application, and y is one of them. The extension of the model
is a model of `Γc c` (`ext_model_cv`), where `sound_hyp` gives the two sentences, and they come back
(`sentences_pull_back`). -/
theorem sound_own (c : Semantics) (ss : List Srt) (ks : List Sym) (h : c.coreOK = true) (hf : FnHyp c)
    (hd : detachedB c ss ks = true) (hcl : FamExClean c ss ks)
    {x y : Config c} {r : Rule} {σ : Subst} (hs : StepBy c r σ x y) :
    (Γown c (DetachedB.names c ss ks) ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
    (Γown c (DetachedB.names c ss ks) ⊧ (den c y.val ⇒ famEx c r σ)) := by
  have hdet : FnDet c := (fnModel_of_fnHyp h hf).1
  have hc := clauseFacts_cv h (hypModel_of_fn h hdet)
  have hsnd := (sound_hyp c h hf).2 x y r σ hs
  have key : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
      I ⊧ᴵP Γown c (DetachedB.names c ss ks) →
      (I ⊧ᴵ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (I ⊧ᴵ (den c y.val ⇒ famEx c r σ)) := by
    intro M _ I hI
    haveI : Inhabited (Ext M) := ⟨.inl default⟩
    have hext := ext_model_cv h hdet hd hc.1 hc.2 hI
    have hΓ : extModel c (DetachedB.names c ss ks) I ⊧ᴵP Γc c := fun φ hφ => hext φ (.inl hφ)
    exact sentences_pull_back hd (TieCheck.ownSound_of_own hI) (hcl r hs.mem σ hs.hσ) (hsnd.1 hΓ) (hsnd.2 hΓ)
  exact ⟨fun hI => (key hI).1, fun hI => (key hI).2⟩

/-! ## The agreement clauses alone -/

/-- The sub-interpretation a subset `S` of a model induces: a symbol and an application hold of an
element of `S` what they hold of it in the model. -/
def restrictI {M' : Type} (I' : Interpretation KoreAML.Sym M') (S : M' → Prop) :
    Interpretation KoreAML.Sym {m // S m} where
  evalSymb σ m := m.val ∈ I'.evalSymb σ
  evalApp a b m := m.val ∈ I'.evalApp a.val b.val

/-- **Every induced sub-interpretation meets the agreement clauses** of `RegistryConservative` at
the inclusion, at every symbol: injectivity, agreement of symbols and of application on the subset.
So those clauses say nothing of where a successor lies, and they do not carry `•`-sentences back
without a further property of the expansion. -/
theorem restrict_agrees {M' : Type} (I' : Interpretation KoreAML.Sym M') (S : M' → Prop) :
    Function.Injective (Subtype.val : {m // S m} → M') ∧
    (∀ σ m, m.val ∈ I'.evalSymb σ ↔ m ∈ (restrictI I' S).evalSymb σ) ∧
    (∀ a b m, m.val ∈ I'.evalApp a.val b.val ↔ m ∈ (restrictI I' S).evalApp a b) :=
  ⟨fun _ _ h => Subtype.ext h, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end KCore.Cons

/-! ## Reducing `FamExClean` to the rule -/

namespace KCore.DetachedB

open ML Faithful

theorem cleanBy_den_andC {bad : KoreAML.Sym → Bool} [NoBuiltin bad] {C : Kore.KSort}
    (hC : cleanBy bad (KoreAML.trSort [] C) = true) :
    ∀ ps : List Kore.Pattern, (∀ p ∈ ps, cleanBy bad (KoreAML.den p) = true) →
      cleanBy bad (KoreAML.den (.and C ps)) = true
  | [], _ => by simp only [KoreAML.den, KoreAML.tr, KoreAML.trAndList, cleanBy_sTop, hC]
  | [p], h => by
    have hp := h p (List.mem_singleton_self _)
    simp only [KoreAML.den, KoreAML.tr, KoreAML.trAndList] at hp ⊢
    exact hp
  | p :: q :: ps, h => by
    have ih := cleanBy_den_andC hC (q :: ps) fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    have hp := h p (List.mem_cons_self ..)
    simp only [KoreAML.den, KoreAML.tr] at ih hp ⊢
    rw [KoreAML.trAndList]
    simp only [KoreAML.sAnd, cleanBy_and, hp, ih, Bool.and_self]

variable {c : Semantics} {ss : List Srt} {ks : List Sym}

theorem cleanBy_srtOf (s : Srt) : cleanBy (isName c ss ks) (KoreAML.trSort [] (srtOf c s)) = sOK c ss ks s := by
  unfold srtOf; rw [cleanBy_srt]; rfl

/-- **The instances of an application name none of the names** where σ gives each variable a value
of its sort, the rule's right side names none, and neither does the sort of a variable that is not
existential: the sort of configurations is not detached (`top_ok_cv`), and a value of a sort without
a name names none (`clean_val`). -/
theorem clean_famEx (hd : detachedB c ss ks = true) {r : Rule} {σ : Subst} (hσ : c.WellSorted r.vars σ)
    (hR : clean c ss ks (KoreAML.den (ruleRight c r)) = true)
    (hvs : ∀ (i : Nat) (s : Srt), r.vars[i]? = some s → r.exs.contains i = false → sOK c ss ks s = true) :
    clean c ss ks (famEx c r σ) = true := by
  have hV : valuesB c ss ks = true := by
    simp only [detachedB, Bool.and_eq_true] at hd
    exact hd.1.2
  have hfix : ∀ i ∈ (List.range r.vars.length).filter (fun i => !r.exs.contains i), r.exs.contains i = false :=
    fun i hi => by simpa using (List.mem_filter.mp hi).2
  rw [Cons.famEx_eq, clean_eq_cleanBy]
  unfold KoreAML.denB
  rw [cleanBy_tr_den]
  unfold Cons.famExK
  rw [cleanBy_den_existsAll, Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi, hvi⟩ := List.mem_filterMap.mp hv
    have hlt : i < r.vars.length := by
      have := (List.getElem?_eq_some_iff.mp hvi).1
      rwa [canonVars_length] at this
    have hgd : (canonVars c r.vars).getD i default = v := by
      rw [List.getD_eq_getElem?_getD, hvi]; rfl
    rw [canonVars_getD c hlt] at hgd
    subst hgd
    have hs : r.vars[i]? = some (r.vars.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have := hvs i _ hs (hfix i hi)
    show cleanBy _ (KoreAML.trSort [] (KoreAML.srt _)) = true
    rw [cleanBy_srt]; exact this
  · refine cleanBy_den_andC (by rw [cleanBy_srtOf]; exact Cons.top_ok_cv hd) _ fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · unfold fixK at hp
      obtain ⟨i, hi, hp⟩ := List.mem_filterMap.mp hp
      split at hp
      · rename_i v s g _ hs hg
        cases hp
        obtain ⟨g', hg', hgs⟩ := hσ i s hs
        rw [hg] at hg'
        cases hg'
        have hsok := hvs i s hs (hfix i hi)
        refine cleanBy_den_equals (by rw [cleanBy_srtOf]; exact hsok) (by rw [cleanBy_srtOf]; exact Cons.top_ok_cv hd)
          (by simp [KoreAML.den, KoreAML.tr]) ?_
        exact clean_val hV g s hgs hsok
      · cases hp
    · rw [List.mem_singleton.mp hp]; exact hR

theorem cleanBy_den_rewrites_right {bad : KoreAML.Sym → Bool} [NoBuiltin bad] {s : Kore.KSort} {p q : Kore.Pattern}
    (h : cleanBy bad (KoreAML.den (.rewrites s p q)) = true) : cleanBy bad (KoreAML.den q) = true := by
  cases hq : cleanBy bad (KoreAML.den q)
  · simp only [KoreAML.den] at hq h
    simp [KoreAML.tr, KoreAML.sRewrites, KoreAML.sNext, KoreAML.sImp, KoreAML.sOr, KoreAML.sAnd, KoreAML.sym,
      cleanBy_app, cleanBy_sNot, hq] at h
  · rfl

/-- **A rule's right side names none of the names**: the rule's item names none (`listsB`), and
its pattern is a `\rewrites` to the right side. -/
theorem clean_ruleRight (hd : detachedB c ss ks = true) {r : Rule} (hr : r ∈ c.rules) :
    clean c ss ks (KoreAML.den (ruleRight c r)) = true := by
  have hL : listsB c ss ks = true := by
    simp only [detachedB, Bool.and_eq_true] at hd
    exact hd.1.1.2
  simp only [listsB, Bool.and_eq_true, List.all_eq_true] at hL
  have hit := hL.1.1.2 _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun r => KoreAML.trAxiom [] []
      ⟨0, "kernel", { sortVars := [], pattern := prioRuleK c r, attributes := [] }⟩) hr)))
  rw [clean_eq_cleanBy] at hit ⊢
  unfold KoreAML.trAxiom at hit
  simp only [cleanBy_imp, cleanBy_eq, Bool.and_eq_true] at hit
  have hP := hit.2.1
  rw [cleanBy_tr_den] at hP
  unfold prioRuleK at hP
  dsimp only at hP
  split at hP <;> exact cleanBy_den_rewrites_right hP

/-- The sort of every variable of every rule that is not existential names none of the names
(`ruleVarsClean_of`). -/
def RuleVarsClean (c : Semantics) (ss : List Srt) (ks : List Sym) : Prop :=
  ∀ r ∈ c.rules, ∀ (i : Nat) (s : Srt), r.vars[i]? = some s → r.exs.contains i = false → sOK c ss ks s = true

/-- `FamExClean` from `RuleVarsClean`. -/
theorem famExClean_of (hd : detachedB c ss ks = true) (hv : RuleVarsClean c ss ks) : Cons.FamExClean c ss ks :=
  fun r hr _ hσ => clean_famEx hd hσ (clean_ruleRight hd hr) (hv r hr)

/-- A variable of a rule's left side, `requires` or left predicate is free in the left side's
conjunction, whatever follows it. -/
theorem ruleLeft_free {r : Rule} {i : Nat} (hi : i < r.vars.length)
    (hocc : i ∈ varOccs r.lhs ∨ (∃ t, r.req = some t ∧ i ∈ varOccs t) ∨ i ∈ varOccsCond r.vars.length r.pre)
    (tl : List Kore.Pattern) :
    canonKey c r.vars i ∈ KoreAML.freeOf [] (.and (srtOf c topCellSort)
      (([Term.kore c (canonVars c r.vars) r.lhs,
        reqPat c (srtOf c topCellSort) (r.req.map (Term.kore c (canonVars c r.vars)))] ++
        Cond.conj c (canonVars c r.vars) (srtOf c topCellSort) r.pre) ++ tl)) := by
  rcases hocc with hL | ⟨t, ht, hit⟩ | hP
  · exact Model.freeOf_and_memB (Model.kore_freeOf c _ r.lhs hL) (List.mem_cons_self ..)
  · refine Model.freeOf_and_memB ?_ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [ht]; simp only [Option.map_some, reqPat]
    rw [KoreAML.freeOf]
    exact List.mem_append_left _ (Model.kore_freeOf c _ t hit)
  · have hT : r.pre.isTop = false := by
      cases hq : r.pre
      case top => rw [hq] at hP; simp [varOccsCond] at hP
      all_goals rfl
    refine Model.freeOf_and_memB (Model.condKore_keys (bound := []) (srtOf c topCellSort) r.pre hi hP rfl).1 ?_
    simp [Cond.conj, hT]

/-- **Every variable of a rule but the existential ones is free in its axiom's pattern**: by
`ruleSorted` it occurs in the left side, a condition (both in the axiom's left conjunction), or
the right side, the `ensures` or `post`, which are free in the right side (`ruleRight_keysPP`). -/
theorem ruleVar_free (h : c.coreOK = true) {r : Rule} (hr : r ∈ c.rules) {i : Nat} (hi : i < r.vars.length)
    (hex : r.exs.contains i = false) : canonKey c r.vars i ∈ KoreAML.freeOf [] (prioRuleK c r) := by
  have hrule : c.ruleSorted r = true := by
    have hok := Semantics.sortedOK_sorted (Semantics.coreOK_parts h).1
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.2 r hr
  obtain ⟨-, hocc, -⟩ := Model.ruleSorted_partsPP hrule
  have hx : i ∉ r.exs := fun hm => by simp [hm] at hex
  have hR : (i ∈ varOccs r.rhs ∨ (∃ t, r.ens = some t ∧ i ∈ varOccs t) ∨ i ∈ varOccsCond r.vars.length r.post) →
      canonKey c r.vars i ∈ KoreAML.freeOf [] (ruleRight c r) :=
    (Model.ruleRight_keysPP hrule).1 i hi hx
  unfold prioRuleK
  dsimp only
  split
  · rw [KoreAML.freeOf]
    rcases hocc i hi with hL | hQ | hP | hO
    · exact List.mem_append_left _ (ruleLeft_free hi (.inl hL) _)
    · exact List.mem_append_left _ (ruleLeft_free hi (.inr (.inl hQ)) _)
    · exact List.mem_append_left _ (ruleLeft_free hi (.inr (.inr hP)) _)
    · exact List.mem_append_right _ (hR hO)
  · rw [KoreAML.freeOf]
    rcases hocc i hi with hL | hQ | hP | hO
    · exact List.mem_append_left _ (ruleLeft_free hi (.inl hL) _)
    · exact List.mem_append_left _ (ruleLeft_free hi (.inr (.inl hQ)) _)
    · exact List.mem_append_left _ (ruleLeft_free hi (.inr (.inr hP)) _)
    · exact List.mem_append_right _ (hR hO)

/-- **The guard of every free variable of a rule's axiom names none of the names**: the rule's
item names none (`listsB`), and it guards each free variable of its pattern by its sort. -/
theorem ruleItem_keys (hd : detachedB c ss ks = true) {r : Rule} (hr : r ∈ c.rules) :
    ∀ k ∈ KoreAML.freeOf [] (prioRuleK c r), keyClean (isName c ss ks) k = true := by
  have hL : listsB c ss ks = true := by
    simp only [detachedB, Bool.and_eq_true] at hd
    exact hd.1.1.2
  simp only [listsB, Bool.and_eq_true, List.all_eq_true] at hL
  have hit := hL.1.1.2 _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun r => KoreAML.trAxiom [] []
      ⟨0, "kernel", { sortVars := [], pattern := prioRuleK c r, attributes := [] }⟩) hr)))
  rw [clean_eq_cleanBy] at hit
  unfold KoreAML.trAxiom at hit
  simp only [cleanBy_imp, cleanBy_conjList, List.all_map, Function.comp_def, cleanBy_guardOf, all_eraseDups,
    List.map_nil, List.nil_append, Bool.and_eq_true] at hit
  exact fun k hk => List.all_eq_true.mp hit.1 k hk

/-- **`RuleVarsClean` holds** for a semantics `coreOK` accepts, at decided detached names: the
sort of a rule's variable that is not existential is the sort its axiom's item guards it by, since
the variable is free in the axiom's pattern (`ruleVar_free`), and that item names none of the names
(`ruleItem_keys`). -/
theorem ruleVarsClean_of (h : c.coreOK = true) (hd : detachedB c ss ks = true) : RuleVarsClean c ss ks := by
  intro r hr i s hs hex
  have hi : i < r.vars.length := (List.getElem?_eq_some_iff.mp hs).1
  have hk := ruleItem_keys hd hr _ (ruleVar_free h hr hi hex)
  have hgd : r.vars.getD i 0 = s := by rw [List.getD_eq_getElem?_getD, hs]; rfl
  rw [canonKey_eq c hi, hgd] at hk
  simp only [keyClean, cleanBy_srt] at hk
  exact hk

end KCore.DetachedB

/-! ## The forward tie the statements need -/

namespace KCore.M1

open ML Faithful

variable (spec : Kore.Definition → Premises KoreAML.Sym)

/-- **The forward tie, at the theory without the detached names.** For every text and semantics
the checker accepts, there are registry sorts and hooked symbols, detached as decided, such that
every model of the text's theory is a model of `Γown c D` at their names. `registry_conservative`
then gives the expansion (`extModel`), and the sentences come back from it (`sentences_pull_back`).
An expansion given only up to the agreement clauses of `RegistryConservative` does not suffice
(`restrict_agrees`). `Γown` is cut from `Γc c ∪ Γstep c` and the step's closure names nothing
detached (`listsB`), so this tie asks a model of `spec k` to satisfy the closure, which `spec k`
(without `closure k`) does not state. The form for soundness is the tie at the sound part
(`TieCheck.TieForwardSound`, at `ΓownSound`), whose extension is a model of `ΓsndC`
(`ext_model_sound`). -/
def TieForwardOwn (tieCheck : Kore.Definition → Semantics → Bool) : Prop :=
  ∀ (k : Kore.Definition) (c : Semantics), tieCheck k c = true →
    ∃ (ss : List Srt) (ks : List Sym), detachedB c ss ks = true ∧
      ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
        I ⊧ᴵP spec k → I ⊧ᴵP Γown c (DetachedB.names c ss ks)

/-- **Soundness over the text's theory from the forward tie**, for a semantics `coreOK` accepts,
whose functions meet `FnHyp`, where the sorts of the rules' non-existential variables are not
detached at any decided detached names (`RuleVarsClean`, which `ruleVarsClean_of` gives, so
`specSound_of_tieForwardOwn'` drops it). It needs no
`Determined`: `sound_hyp` covers every step under `FnHyp`. -/
theorem specSound_of_tieForwardOwn {tieCheck : Kore.Definition → Semantics → Bool}
    (hT : TieForwardOwn spec tieCheck) {k : Kore.Definition} {c : Semantics} (ht : tieCheck k c = true)
    (h : c.coreOK = true) (hf : FnHyp c)
    (hv : ∀ ss ks, detachedB c ss ks = true → DetachedB.RuleVarsClean c ss ks) :
    ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
      (spec k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (spec k ⊧ (den c y.val ⇒ famEx c r σ)) := by
  intro x y r σ hs
  obtain ⟨ss, ks, hd, hown⟩ := hT k c ht
  have hsnd := Cons.sound_own c ss ks h hf hd (DetachedB.famExClean_of hd (hv ss ks hd)) hs
  exact ⟨fun {M} _ {I} hI => hsnd.1 (hown M inferInstance I hI), fun {M} _ {I} hI => hsnd.2 (hown M inferInstance I hI)⟩

/-- **Soundness over the text's theory from the forward tie**, for a semantics `coreOK` accepts and
whose functions meet `FnHyp`: `specSound_of_tieForwardOwn` with `RuleVarsClean` discharged
(`ruleVarsClean_of`). -/
theorem specSound_of_tieForwardOwn' {tieCheck : Kore.Definition → Semantics → Bool}
    (hT : TieForwardOwn spec tieCheck) {k : Kore.Definition} {c : Semantics} (ht : tieCheck k c = true)
    (h : c.coreOK = true) (hf : FnHyp c) :
    ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
      (spec k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (spec k ⊧ (den c y.val ⇒ famEx c r σ)) :=
  specSound_of_tieForwardOwn spec hT ht h hf fun _ _ hd => DetachedB.ruleVarsClean_of h hd

end KCore.M1
