/-
  KCore. The closure family's match at the top cell's sort (lane L24e): `TopClosed` at a text with
  rules, from spec's closure at that sort.

  Spec's closure at `C` is `\implies{C}(\next{C}(Y), ⋁_r ∃x̄_r. \and{C}(G_r, \in{C,C}(Y, R_r)))`
  (`Spec.closureAxiom?`), one disjunct per rule of the text at `C`; Γ's is
  `∀y. •y ⊆ ⋁_r ∃x̄_r. (L_r ⋀ y ∈∈ R_r)` (`Faithful.stepClosureItem`), one per rule of the
  semantics. The two sentences are not compared whole. In a model of the text's theory, at a step
  `a → b` between two elements of `C`:
  - spec's sentence at `Y := b` puts `a` in one of spec's disjuncts (`sat_specClosure`);
  - that disjunct, its `\in{C,C}(Y, R)` read as the membership `Y ∈∈ R` (`specDisjunct`,
    `specDisjunct_of_tr`: what `⌈Y ∧ R⌉{C,C}` holds at some element gives, whatever the sorts);
  - `disjunctsCover` puts the witnessed element in a disjunct of Γ, `Y` paired with `y`. A generated binder for
    an application result takes its witness from the source context (`cutDisjunctLe_sound`).
  The direction is the opposite of the rule items': spec's guard `G_r` inside Γ's left side `L_r`,
  and under a negation Γ's competitors inside spec's.

  `topMatch` decides, never assumes, the form it reads: `C` a ground sort of the text, spec's
  closure there formed, its sentence's only free variable `Y`, of sort `C`, and each of spec's
  disjuncts covered by Γ's disjunction. In particular a written union can use two generated
  disjuncts. `topMatch_sound` is
  `ClosureEntail.TopMatchSound topMatch`.

  `TieCheck.tieCheck` passes the closure's item by family 1, by `closureEntailed` or, inside the
  gates, by `topMatch` (`TieCheck.closurePass`); the tie at an accepted pair is proved at the end
  of this file (`TieCheck.own_of_tieCheck`, `tieForwardOwn_of`).
-/
import KcoreSpec.ClosureEntail

set_option autoImplicit false

namespace KCore.ClosureEntail

open ML KoreAML
open KCore.SortedStep KCore.SortBridge KCore.TieCheck

variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-! ## Spec's disjunct, its `\in` read as a membership

`specDisjunct` is in ClosureCheck.lean, below `TieCheck`. -/

/-- **The body lemma**: spec's disjunct as the translation writes it is inside `specDisjunct`.
`\in{S,S}(Y, R)` is `⌈Y ∧ R⌉{S,S}`; where it holds at any element, `Y` and `R` meet, whatever `S`
denotes. -/
theorem specDisjunct_of_tr (hD : DefOK I) {t : VarTable} {aliases : List String} {S : Kore.KSort}
    {g : Kore.Pattern} {Y : Kore.EVar} {R : Kore.Pattern} {m : M} :
    ∀ {xs : List Kore.EVar} {e : Valuation M},
      (tr ⟨t, aliases⟩ (Spec.existsAll S xs (.and S [g, .in S S (.var (.evar Y)) R]))).interpret I e m →
      (specDisjunct t aliases xs g Y R).interpret I e m
  | [], e, h => by
    simp only [Spec.existsAll, List.foldr_nil, tr, trAndList] at h
    rw [interp_sAnd] at h
    obtain ⟨hg, hin⟩ := h
    unfold sIn at hin
    obtain ⟨_, _, x, _, _, hx, _⟩ := interp_sCeil_raw.mp hin
    rw [interp_sAnd, interp_evar] at hx
    simp only [specDisjunct, List.foldr_nil]
    rw [interpret_conj, interp_member hD]
    exact ⟨hg, hx.1 ▸ hx.2⟩
  | x :: xs, e, h => by
    simp only [Spec.existsAll, List.foldr_cons, tr] at h
    simp only [specDisjunct, List.foldr_cons]
    rw [interp_sExists] at h ⊢
    obtain ⟨a, ha, hb⟩ := h
    exact ⟨a, ha, specDisjunct_of_tr hD (xs := xs) hb⟩

/-! ## Spec's closure at a step -/

/-- A sorted disjunction that holds at `m`, outside `⊥`, holds by one of its operands. -/
theorem exists_of_trOrList {ctx : Ctx} {s : P} {e : Valuation M} {m : M}
    (hbot : ¬ (sBot s).interpret I e m) :
    ∀ {ps : List Kore.Pattern}, (trOrList ctx s ps).interpret I e m →
      ∃ p ∈ ps, (tr ctx p).interpret I e m
  | [], h => by
    simp only [trOrList] at h
    exact absurd h hbot
  | [p], h => by
    simp only [trOrList] at h
    exact ⟨p, List.mem_cons_self, h⟩
  | p :: q :: ps, h => by
    simp only [trOrList] at h
    rcases (interp_sOr.mp h).2 with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hr'⟩ := exists_of_trOrList hbot (ps := q :: ps) h
      exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩

/-- `Spec.disjK`'s translation is the sorted disjunction's. -/
theorem tr_disjK (ctx : Ctx) (S : Kore.KSort) :
    ∀ ds : List Kore.Pattern, tr ctx (Spec.disjK S ds) = trOrList ctx (trSort ctx.vars S) ds
  | [] => by simp only [Spec.disjK, tr, trOrList]
  | [d] => by simp only [Spec.disjK, trOrList]
  | d :: d' :: ds => by simp only [Spec.disjK, tr]

/-- Each element of an accepted `mapM` is the image of an element of the list. -/
theorem mem_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨x', hx', hfx⟩ := mem_of_mapM_some hbs y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx⟩

/-- **Spec's closure at a step**: where the sentence
`Y ∈ ⟦S⟧ → ((•Y →_S ⋁_S ds) = ⟦S⟧)` holds, a step `a → b` between two elements of `S` puts `a` in
one of the disjuncts, at `Y := b`. -/
theorem sat_specClosure (hD : DefOK I) {t : VarTable} {aliases : List String} {S : Kore.KSort}
    {Y : EVar} {ds : List Kore.Pattern} {σ : M} (hden : Denotes I S σ)
    (hax : I ⊧ᴵ ((Y ∈∈ inhOf (trSort t S)) ⇒
      (sImp (trSort t S) (sNext (.evar Y)) (tr ⟨t, aliases⟩ (Spec.disjK S ds)) ≡ inhOf (trSort t S))))
    {e : Valuation M} {a b : M} (heY : e.evalEvar Y = b)
    (hs : Steps I a b) (ha : Inh I σ a) (hb : Inh I σ b) :
    ∃ d ∈ ds, (tr ⟨t, aliases⟩ d).interpret I e a := by
  have hax := hax e a
  rw [interpret_impl, interp_member hD, interp_equal hD] at hax
  have hinh : ∀ (e' : Valuation M) m, (inhOf (trSort t S)).interpret I e' m ↔ Inh I σ m := fun e' m =>
    interp_inhOf_of (hden t e')
  have h1 := (hax ((hinh _ _).mpr (heY ▸ hb)) a).mpr ((hinh _ a).mpr ha)
  rw [interp_sImp] at h1
  have h2 := h1.2 (interp_sNext.mpr ⟨b, heY.symm, hs⟩)
  rw [tr_disjK] at h2
  refine exists_of_trOrList (fun hbot => ?_) h2
  rw [sBot, interp_sNot] at hbot
  refine hbot.1 ?_
  unfold sTop
  rw [interp_sExists]
  refine ⟨a, (interp_member hD).mpr ((hinh _ _).mpr ?_), ?_⟩
  · simpa using ha
  · simp

/-! ## The matcher's soundness

`topMatch` is in ClosureCheck.lean, below `TieCheck`. -/

/-- Spec's closure at the top cell's sort is in the theory inside the gates. -/
theorem closure_in_theory {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {C : Kore.KSort}
    (hr : topReadingOK Cs k C = true) (hC : Spec.groundSort k.sortDecls C = true)
    {ax : Kore.Axiom} (h : Spec.closureAxiom? (Spec.rules k) .appliedBlocks C = some ax) :
    theory Rs Cs Hs k (Spec.axiomItem k ⟨0, "kk:t02-step-successors", ax⟩).pat := by
  by_cases hfree : Spec.closureFree (Spec.rules k) C = true
  · exact Or.inl (Spec.closureSchema_specFull k C hC hfree h)
  · simp only [topReadingOK, hfree, Bool.false_or, decide_eq_true_eq] at hr
    exact Or.inr (Or.inr (Or.inr ⟨.appliedRuleBlocks, hr,
      C, hC, Or.inr ⟨ax, Bool.eq_false_iff.mpr hfree, h, rfl⟩⟩))

/-- Within the carrier of the sort, the two folds of a competitor list have the same
interpretation. At a singleton the written disjunction is the operand itself. -/
private theorem anyOfC_iff_trOrList (hD : DefOK I) {ctx : Ctx} {S : Kore.KSort}
    (hf : (trSort ctx.vars S).isFreeEvar topVar = false) {e : Valuation M} {m : M}
    (hm : (inhOf (trSort ctx.vars S)).interpret I e m) :
    ∀ ps, (tr ctx (anyOfC S ps)).interpret I e m ↔
      (trOrList ctx (trSort ctx.vars S) ps).interpret I e m
  | [] => by simp [anyOfC, tr, trOrList]
  | [p] => by
    simp only [anyOfC, tr, trOrList, interp_sOr, sBot, interp_sNot, interp_sTop hD hf, hm]
    simp
  | p :: q :: ps => by
    change (sOr _ (tr ctx p) (tr ctx (anyOfC S (q :: ps)))).interpret I e m ↔
      (sOr _ (tr ctx p) (trOrList ctx _ (q :: ps))).interpret I e m
    simp only [interp_sOr, anyOfC_iff_trOrList hD hf hm (q :: ps)]

/-- A sorted negation tests its operand only within its carrier. There the competitor
disjunction may end in sorted bottom even when some operand denotes elements outside the sort. -/
private theorem guardWithBottom_interp (hD : DefOK I) {ctx : Ctx} {r : Spec.RuleAx}
    {cs : List Spec.RuleAx} {g : Kore.Pattern} (hc : cs.isEmpty = false)
    (hf : (trSort ctx.vars r.sort).isFreeEvar topVar = false)
    (hg : Spec.guardedLhs? .appliedBlocks r cs = some g) (e : Valuation M) (m : M) :
    (tr ctx g).interpret I e m → (tr ctx (guardWithBottom r cs)).interpret I e m := by
  cases cs with
  | nil => cases hc
  | cons c cs =>
    have apps : ∀ qs : List Spec.RuleAx, qs.mapM (Spec.app? .appliedBlocks) = some (qs.map (·.lhs)) := by
      intro qs
      induction qs with
      | nil => rfl
      | cons q qs ih => simp [List.mapM_cons, Spec.app?, ih]
    simp only [Spec.guardedLhs?, apps, Option.map_some, Option.some.injEq, List.map_map] at hg
    subst g
    simp only [guardWithBottom, tr, trAndList, interp_sAnd, interp_sNot, tr_disjK]
    rintro ⟨hl, ⟨hn, hi⟩, hd⟩
    exact ⟨hl, ⟨fun h => hn ((anyOfC_iff_trOrList hD hf hi _).mp h), hi⟩, hd⟩

/-- Inclusion of guards carries through the disjunct's binders and successor membership. -/
private theorem specDisjunct_mono {t : VarTable} {aliases : List String} {g g' : Kore.Pattern}
    {Y : Kore.EVar} {R : Kore.Pattern}
    (hg : ∀ e m, (tr ⟨t, aliases⟩ g).interpret I e m → (tr ⟨t, aliases⟩ g').interpret I e m) :
    ∀ xs e m, (specDisjunct t aliases xs g Y R).interpret I e m →
      (specDisjunct t aliases xs g' Y R).interpret I e m
  | [], e, m, h => by
    simp only [specDisjunct, List.foldr_nil, interpret_conj] at h ⊢
    exact ⟨hg e m h.1, h.2⟩
  | x :: xs, e, m, h => by
    change (sExists _ _ (specDisjunct t aliases xs g Y R)).interpret I e m at h
    change (sExists _ _ (specDisjunct t aliases xs g' Y R)).interpret I e m
    obtain ⟨a, ha, hb⟩ := interp_sExists.mp h
    exact interp_sExists.mpr ⟨a, ha, specDisjunct_mono hg xs _ m hb⟩

private theorem connectiveLe_sound [Inhabited M] {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k)
    {ee : List (EVar × EVar)} {p q : P} {e f : Valuation M} {m : M}
    (h : connectiveLe k ee p q = true) (he : Rename.Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [connectiveLe, Bool.or_eq_true, Option.any_eq_true] at h
  rcases h with (((h | h) | ⟨d, _, (h | h) | h⟩) | ⟨d, _, h⟩)
  · exact compareBranch_sound h he hs hp
  · exact scopedBranch_sound (RhsEntail.definedLaw hI) h he hs hp
  · exact d.membershipMatch_sound hI h he hs hp
  · exact d.resultMatch_sound hI h he hs hp
  · exact d.unblocked_sound hI h he hs hp
  · exact d.projectionMatch_sound hI h he hs hp

/-- A cover selects an actual generated disjunct at the witnessed configuration. -/
theorem disjunctsCover_sound [Inhabited M] {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k)
    {ee : List (EVar × EVar)} {p : P} {ds : List P} {e f : Valuation M} {m : M}
    (h : disjunctsCover k ee p ds = true) (he : Rename.Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) : ∃ q ∈ ds, q.interpret I f m := by
  simp only [disjunctsCover, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ((⟨q, hq, h⟩ | h) | ⟨q, hq, h⟩) | h
  · refine ⟨q, hq, ?_⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have hsets : Rename.Agree [] e.evalSvar f.evalSvar := by
        rw [hs]
        exact Rename.agree_nil _
      exact Rename.renLe_interp _ h he hsets m hp
    · exact cutDisjunctLe_sound hI h he hs hp
  · exact False.elim (emptyBranch_sound hI h e m hp)
  · exact ⟨q, hq, connectiveLe_sound hI h he hs hp⟩
  · exact requirementsCover_sound hI h he hs hp

/-- **The match is sound** (`TopMatchSound`): inside the gates, where `topMatch` accepts, every
model of the text's theory under the chosen readings is `TopClosed`. -/
theorem topMatch_sound : TopMatchSound topMatch := by
  intro Rs Cs Hs k c hg hm M _ I hI σ _ hden e a b hs ha hb
  have hD : DefOK I := defOK_of fun x => sat_definedness hI x
  simp only [gates, Bool.and_eq_true] at hg
  unfold topMatch at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨hC, hm⟩ := hm
  split at hm
  case h_2 => cases hm
  rename_i ax Y hax hY
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  obtain ⟨⟨⟨hfree, hsort⟩, hYC⟩, hall⟩ := hm
  have hth := hI _ (closure_in_theory (Rs := Rs) (Hs := Hs) hg.2 hC hax)
  -- the sentence's form
  unfold Spec.closureAxiom? at hax
  obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.mp hax
  rw [hY] at hsort hfree hall hth
  have hpat : (Spec.axiomItem k ⟨0, "kk:t02-step-successors",
      ⟨[], .implies (srtOf c topCellSort) (.next (srtOf c topCellSort) (.var (.evar Y)))
        (Spec.disjK (srtOf c topCellSort) ds), []⟩⟩).pat =
      ((tableOf [] (.implies (srtOf c topCellSort) (.next (srtOf c topCellSort) (.var (.evar Y)))
        (Spec.disjK (srtOf c topCellSort) ds))).ev (evarKey Y) ∈∈
          inhOf (trSort (tableOf [] (.implies (srtOf c topCellSort)
            (.next (srtOf c topCellSort) (.var (.evar Y))) (Spec.disjK (srtOf c topCellSort) ds)))
            (srtOf c topCellSort))) ⇒
        (tr ⟨tableOf [] (.implies (srtOf c topCellSort) (.next (srtOf c topCellSort) (.var (.evar Y)))
          (Spec.disjK (srtOf c topCellSort) ds)), k.aliasNames⟩
          (.implies (srtOf c topCellSort) (.next (srtOf c topCellSort) (.var (.evar Y)))
            (Spec.disjK (srtOf c topCellSort) ds)) ≡
          inhOf (trSort (tableOf [] (.implies (srtOf c topCellSort)
            (.next (srtOf c topCellSort) (.var (.evar Y))) (Spec.disjK (srtOf c topCellSort) ds)))
            (srtOf c topCellSort))) := by
    simp only [Spec.axiomItem, trAxiom, List.map_nil, List.nil_append, hfree, hsort, List.map_cons,
      conjList, evarKey, guardOf, hYC]
  rw [hpat] at hth
  simp only [tr] at hth
  generalize tableOf [] (.implies (srtOf c topCellSort) (.next (srtOf c topCellSort) (.var (.evar Y)))
    (Spec.disjK (srtOf c topCellSort) ds)) = t at hth hall
  -- the valuation of spec's side: `Y` at `b`
  let e' : Valuation M :=
    ⟨Rename.lft [(t.ev (evarKey Y), closureVar c)] (Function.update e.evalEvar (closureVar c) b),
      e.evalSvar⟩
  have heY : e'.evalEvar (t.ev (evarKey Y)) = b := by
    simp [e', Rename.lft]
  obtain ⟨d, hd, hda⟩ := sat_specClosure hD hden hth heY hs ha hb
  obtain ⟨r, hr, hrd⟩ := mem_of_mapM_some hds d hd
  have hmr := hall r hr
  simp only [Spec.closureDisjunct?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hrd
  obtain ⟨cs, hcs, g, hgd, rfl⟩ := hrd
  simp only [hcs, hgd] at hmr
  rw [hY] at hda
  have hsd := specDisjunct_of_tr hD hda
  apply TieUnion.interp_disjList.mpr
  suffices h : ∃ guard, disjunctsCover k
      [(t.ev (evarKey Y), closureVar c)] (specDisjunct t k.aliasNames
        (Spec.freeEVars r.ad.ax.pattern) guard Y r.rhs) (closureDisjuncts c) = true ∧
      (specDisjunct t k.aliasNames (Spec.freeEVars r.ad.ax.pattern) guard Y r.rhs).interpret I e' a by
    obtain ⟨_, hm, hd⟩ := h
    exact disjunctsCover_sound (fun φ hφ => hI φ (Or.inl hφ)) hm (e := e')
      (f := ⟨Function.update e.evalEvar (closureVar c) b, e.evalSvar⟩)
      (Rename.lft_agree _ _) rfl hd
  simp only [Bool.or_eq_true] at hmr
  rcases hmr with hm | hm
  · exact ⟨g, hm, hsd⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    exact ⟨_, hm.2, specDisjunct_mono (guardWithBottom_interp hD hm.1.1 hm.1.2 hgd) _ _ _ hsd⟩

end KCore.ClosureEntail

/-! ## The tie, with the closure family

`tieCheck` passes the closure's item by family 1, by `closureEntailed` or by `closureMatched`
(`closurePass`); the tie at an accepted pair is proved here, above the closure family's
soundness. -/

namespace KCore.TieCheck

open ML KoreAML Faithful

/-- At a semantics accepted with `H`, each model of the selected theory with that interpretation
of the free parameters satisfies every own premise, including its free parameter graphs.
The text still owes all non-free domain premises and the fallback at this same `H`. -/
theorem own_of_tieCheck {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics} (H : HookParams)
    (ht : tieCheck Rs Cs k (c.withHooks H) = true)
    (hdv : SchemaDvArity Rs Cs Hs k (c.withHooks H)) (hdom : SchemaNonFreeDomains Rs Cs Hs k (c.withHooks H))
    (hfb : SchemaFallback Rs Cs Hs k (c.withHooks H))
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hfree : I ⊧ᴵP freeParameterGraphs k (c.withHooks H)) :
    I ⊧ᴵP Γown (c.withHooks H) (detNames k (c.withHooks H)) := by
  let cH := c.withHooks H
  simp only [tieCheck, closurePass, closureMatched, Bool.and_eq_true, Bool.or_eq_true] at ht
  have hs : tieCheckSound Rs Cs k cH = true := by
    simp only [tieCheckSound, Bool.and_eq_true]; exact ht.1
  have sound := ownSound_of_tieCheckSound_at hs hdv hI fun φ hφ clean =>
    (domainsSchema_split.mp hφ.1).elim (fun h => hdom M hM I hI φ ⟨h, hφ.2⟩ clean) (fun h => hfree φ ⟨h, clean⟩)
  exact own_of_ownC (ownC_of_sound sound (hfb M hM I hI)) fun hcl =>
    ht.2.elim
      (fun h => h.elim (fun h => sat_itemOK hI h hcl)
        (fun h => ClosureEntail.closureEntailed_sound h fun φ hφ => hI φ (Or.inl hφ)))
      (fun h => ClosureEntail.sat_stepClosure (fun φ hφ => hI φ (Or.inl hφ)) h.1
        (ClosureEntail.topMatch_sound Rs Cs Hs k cH h.1 h.2 M hM I hI))

/-- The original model implication at a text with no free parameter.
Specialize the parameter interpretation to the one already in `c`. -/
theorem own_of_tieCheck_noFreeParameters {Rs Cs Hs k c} (hn : freeParameters c = [])
    (ht : tieCheck Rs Cs k c = true) (hdv : SchemaDvArity Rs Cs Hs k c)
    (hdom : SchemaDomains Rs Cs Hs k c) (hfb : SchemaFallback Rs Cs Hs k c)
    (M : Type) [Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP Γown c (detNames k c) :=
  own_of_tieCheck (c := c) c.hooks ht hdv hdom.nonFree hfb M I hI (freeGraphs_of_noFreeParameters hn I)

/-- When the text entails even the free graphs, every model already agrees with `c.hooks`.
This recovers the former implication wherever its full domain hypothesis is available. -/
theorem own_of_tieCheck_fullDomains {Rs Cs Hs k c}
    (ht : tieCheck Rs Cs k c = true) (hdv : SchemaDvArity Rs Cs Hs k c)
    (hdom : SchemaDomains Rs Cs Hs k c) (hfb : SchemaFallback Rs Cs Hs k c)
    (M : Type) [Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP Γown c (detNames k c) :=
  own_of_tieCheck (c := c) c.hooks ht hdv hdom.nonFree hfb M I hI (hdom.freeGraphs (by
    simp only [tieCheck, Bool.and_eq_true] at ht
    exact ht.1.1.1.1) hI)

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
    exact ht.1.1.2
  exact ⟨detSorts k, detSyms k, hd, fun M _ I hI =>
    own_of_tieCheck_fullDomains ht (hdv k c ht) (hdom k c ht) (hfb k c ht) M I hI⟩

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
  fun x y r σ (hs : StepByAt c [] r σ x y) =>
    M1.specSound_of_tieForwardOwn' (theory Rs Cs Hs)
      (tieForwardOwn_of Rs Cs Hs hdv hdom hfb) ht h hf x y r σ hs

end KCore.TieCheck
