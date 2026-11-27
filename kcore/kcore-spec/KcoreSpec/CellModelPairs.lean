import KcoreSpec.CellGenerators

/-! Distinctness of generator pairs over the semantic subsort relation, including the conditional item for a shared lower bound. -/

set_option autoImplicit false
namespace KCore.Faithful.Model.Witnessed
open ML CellCollection Overload

variable {c : Semantics} {es : List Row} {N : Srt} {T : GroundTerm → GroundTerm → Prop}

theorem byFn_kinds_fnF (h : HypModelCore c es) {o : OvlSig} {kg : CtorSig} (hkg : kg ∈ c.ovlOver o)
    (hb : c.ovlByFn kg = true) :
    kg ∈ kernelSyms c ∧ c.isCtor kg.name = false ∧ isHook kg.name = false ∧ c.isParam kg.name = false ∧
      c.isOvl kg.name = false := by
  obtain ⟨fn, hfn, hlf, hsig⟩ := OvlLaws.byFn_fn hkg hb
  have hmem : fn ∈ c.allFns := List.mem_append_left _ hfn
  have hk := List.all_eq_true.mp h.fns fn hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
  have hl : fn.label = kg.name := by rw [hsig]
  rw [hl] at hk
  refine ⟨?_, hk.1.1, hk.1.2, hk.2, c.isOvl_of_lookupFn hlf⟩
  rw [hsig]
  exact fn_sig_mem hmem

/-- **What the model's cases read of an overloading symbol**, from `HypModelCore`. -/
theorem ovlAtF_of (h : HypModelCore c es) {o : OvlSig} (ho : o ∈ c.ovls) : OvlAtF c o where
  names := h.namesK
  mem := ho
  lookup := OvlLaws.lookupOvl_of_nodup h.ovlsOnce ho
  isOvl := h.ovlHyp.fnFacts.isOvl o ho
  sorts := h.symSorts (ovl_kernel ho)
  over := fun kg hkg s hs => by
    cases hb : c.ovlByFn kg with
    | true => exact h.symSorts (byFn_kinds_fnF h hkg hb).1 s (List.mem_cons_of_mem _ hs)
    | false => exact h.symSorts (known_kernel (OvlLaws.known_of_not_byFn hkg hb)) s (List.mem_cons_of_mem _ hs)

private def UncoveredGen (c : Semantics) (es : List Row) : Gen → List GroundTerm → Prop
  | .inj _, _ => True
  | .ctor k, vs => c.isOvl k.name = true → uncovered c es k.name vs = true

private theorem free_of_unc {g : Gen} {vs} (u : UncoveredGen c es g vs) : Free c es g vs := by
  cases g with
  | inj => exact .inr trivial
  | ctor k =>
    cases ho : c.isOvl k.name with
    | false => exact .inl (fnOvl_ctor_false ho)
    | true => exact .inr (u ho)

private theorem terminal_ctor (h : HypModelCore c es) {k : CtorSig} {ps} (mem : k ∈ c.ctorSigs) :
    ∀ j, ¬ Below c ps k j := by
  rintro j ⟨⟨o,ho,_,_⟩,_⟩
  rw [OvlLaws.lookupOvl_none_of_ctor h.ovlHyp mem] at ho
  cases ho

theorem ctor_value (H : Admitted c es) (h : HypModelCore c es) {k : CtorSig} {vs}
    (mem : k ∈ c.ctorSigs) (hv : sortsOf c es vs = some k.args) :
    Overload.value c es k vs = .ctor k.name vs := by
  obtain ⟨_,args⟩ := Args.of_sorted hv
  have hg : Gen.ctor k ∈ (c.gens k.result).filter (!c.isOpenGen ·) :=
    List.mem_filter.mpr ⟨gens_ctor mem, by simp [ctor_free H (.inl mem)]⟩
  exact value_raw H h.trans h.ovlHyp.fnFacts (gen_known h hg).1 args (terminal_ctor h mem)

private theorem genVal_unc (H : Admitted c es) (h : HypModelCore c es) {k : CtorSig} {vs}
    (hg : Gen.ctor k ∈ (c.gens N).filter (!c.isOpenGen ·)) (hv : sortsOf c es vs = some k.args)
    (u : UncoveredGen c es (.ctor k) vs) : genVal c es N (.ctor k) vs = .ctor k.name vs := by
  obtain ⟨_,args⟩ := Args.of_sorted hv
  have hk := (gen_known h hg).1
  apply value_raw H h.trans h.ovlHyp.fnFacts hk args
  rcases OvlLaws.knownSig_cases_ovlF h.ovlHyp.fnFacts hk with ⟨hc,hn⟩ | ⟨_,o,ho,rfl⟩
  · rintro _ ⟨⟨_,ho,_,_⟩,_⟩
    rw [hn] at ho; contradiction
  · exact terminal_of_uncovered H h.trans h.ovlHyp.fnFacts args (u (OvlLaws.ovl_facts_ovlF h.ovlHyp.fnFacts ho).2.2.1)

private theorem inj_edge (h : HypModelCore c es) {a} (hg : Gen.inj a ∈ (c.gens N).filter (!c.isOpenGen ·)) :
    (a,N) ∈ c.subsorts := by
  rcases mem_gensF h hg with ⟨_,_,_,he⟩ | ⟨_,_,_,he⟩ | ⟨_,edge,he⟩ <;> cases he
  exact edge

private theorem single_args {vs a} (h : sortsOf c es vs = some [a]) : ∃ v, vs = [v] ∧ sortOf c es v = some a := by
  obtain ⟨_,args⟩ := Args.of_sorted h
  cases args with
  | cons hv tail => cases tail; exact ⟨_,rfl,hv⟩

private theorem sat_distUnc_of (adm : Admitted c es) (h : HypModelCore c es) {g g' : Gen} (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·)) (hg' : g' ∈ (c.gens N).filter (!c.isOpenGen ·))
    (hne : ∀ vs ws, sortsOf c es vs = some g.argSorts → sortsOf c es ws = some g'.argSorts →
      UncoveredGen c es g vs → UncoveredGen c es g' ws → genVal c es N g vs ≠ genVal c es N g' ws) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.distUncItem (c.sortName N) (Gen.toK c g) (Gen.toK c g') (ovlArgsOf c g)
      (ovlArgsOf c g')).pat := by
  have hn := h.namesK
  intro e m
  unfold KoreAML.Cons.distUncItem
  dsimp only
  simp only [toK_argSorts]
  refine ConsEntail.guarded_intro fun hgd => ?_
  obtain ⟨vs, hxs, hvs⟩ := memGuards_vals (T := T) hn _ g.argSorts (gen_args_numbered h (List.mem_filter.mp hg).1) (by simp [xs_length])
    (fun w hw => hgd w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
  obtain ⟨ws, hys, hws⟩ := memGuards_vals (T := T) hn _ g'.argSorts (gen_args_numbered h (List.mem_filter.mp hg').1) (by simp [xs_length])
    (fun w hw => hgd w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))))
  have unc : ∀ (g0 : Gen), g0 ∈ (c.gens N).filter (!c.isOpenGen ·) → ∀ (x : List EVar) (us : List GroundTerm) (z : EVar), z ∉ x →
      x.map e.evalEvar = us.map Elem.val → sortsOf c es us = some g0.argSorts →
      (∀ w ∈ (match ovlArgsOf c g0 with
        | some covs => [KoreAML.Cons.uncoveredP (g0.argSorts.map c.sortName) covs x z]
        | none => []), w.interpret (stdI_T c es T) e m) → UncoveredGen c es g0 us := by
    intro g0 hg0 x us z hz hx hus hw
    cases g0 with
    | inj a => trivial
    | ctor k =>
      intro hio
      rcases mem_gensF h hg0 with ⟨k', hk', -, he⟩ | ⟨o, ho, -, he⟩ | ⟨a, -, he⟩
      · cases he; rw [isOvl_of_ctorSigs hk'] at hio; cases hio
      · cases he
        have hlo := OvlLaws.lookupOvl_of_mem h.ovlHyp ho
        have hov : ovlArgsOf c (.ctor o.sig) = some ((c.ovlOver o).map fun kg => kg.args.map c.sortName) := by
          simp [ovlArgsOf, hio, hlo]
        rw [hov] at hw
        exact uncGuard_ovlF adm h (ovlAtF_of h ho) hz hx hus (hw _ (List.mem_singleton_self _))
      · cases he
  have hu := unc g hg (KoreAML.Cons.xs 0 (g.argSorts.map c.sortName).length) vs
    ⟨(g.argSorts.map c.sortName).length + (g'.argSorts.map c.sortName).length + 1⟩
    (notMem_xs_z (by omega)) hxs hvs
    (fun w hw => hgd w (List.mem_append_left _ (List.mem_append_right _ hw)))
  have hu' := unc g' hg' (KoreAML.Cons.xs (g.argSorts.map c.sortName).length (g'.argSorts.map c.sortName).length) ws
    ⟨(g.argSorts.map c.sortName).length + (g'.argSorts.map c.sortName).length + 1⟩
    (notMem_xs_z (by omega)) hys hws
    (fun w hw => hgd w (List.mem_append_right _ hw))
  rw [KoreAML.interp_notEqual defOK_std]
  intro heq
  have := heq (.val (genVal c es N g vs))
  rw [interp_genPat_vars, interp_genPat_vars, hxs, hys, (gs_gen adm h hg hvs (free_of_unc hu)).1,
    (gs_gen adm h hg' hws (free_of_unc hu')).1] at this
  exact hne vs ws hvs hws hu hu' (Elem.val.inj (this.mp rfl))
theorem sat_pairItem (H : Admitted c es) (h : HypModelCore c es) {g g' : Gen} (hp : (g, g') ∈ pairs ((c.gens N).filter (!c.isOpenGen ·))) {it : KoreAML.Item}
    (hit : it ∈ (match g, g' with
      | .inj a, .inj b =>
        if c.le a b || c.le b a then []
        else match c.lowerBounds a b with
          | [] => [KoreAML.Cons.distItem (c.sortName N) (Gen.toK c g) (Gen.toK c g')]
          | lbs => [distLbItem (c.sortName N) (c.sortName a) (c.sortName b) (lbs.map c.sortName)]
      | _, _ =>
        if c.distGuarded g g' then
          [KoreAML.Cons.distUncItem (c.sortName N) (Gen.toK c g) (Gen.toK c g')
            (ovlArgsOf c g) (ovlArgsOf c g')]
        else [KoreAML.Cons.distItem (c.sortName N) (Gen.toK c g) (Gen.toK c g')])) :
    stdI_T c es T ⊧ᴵ it.pat := by
  obtain ⟨hg, hg'⟩ := pairs_mem hp
  have hci {k : CtorSig} {b : Srt} {vs ws : List GroundTerm}
      (hb : Gen.inj b ∈ (c.gens N).filter (!c.isOpenGen ·))
      (hs : sortsOf c es ws = some [b]) : GroundTerm.ctor k.name vs ≠ genVal c es N (.inj b) ws := by
    have edge := inj_edge h hb
    obtain ⟨_,args⟩ := Args.of_sorted hs
    cases args with
    | cons hv tail =>
      cases tail
      intro eq
      have orig := congrArg (origin es N) eq
      change origin es N _ = origin es N (embed c es b N _) at orig
      simp only [List.headD_cons] at orig
      rw [origin_ctor,origin_embed H h.trans hv (OvlLaws.le_of_mem edge)] at orig
      have le := (decompose H h.trans hv).2.1
      rw [← orig] at le
      rcases OvlLaws.le_iff.mp le with rfl | rev
      · exact h.ovlHyp.irrefl _ edge
      · exact h.ovlHyp.irrefl _ (h.trans _ _ _ edge rev)
  have hctor : ∀ {k : CtorSig}, Gen.ctor k ∈ (c.gens N).filter (!c.isOpenGen ·) → c.isOvl k.name = false → k ∈ c.ctorSigs := by
    intro k hk hio
    rcases mem_gensF h hk with ⟨k', hk', -, he⟩ | ⟨o, ho, -, he⟩ | ⟨a, -, he⟩
    · cases he; exact hk'
    · cases he
      rw [h.ovlHyp.fnFacts.isOvl o ho] at hio
      cases hio
    · cases he
  cases g with
  | ctor k =>
    cases g' with
    | ctor k' =>
      have hkk := gen_known h hg
      have hkk' := gen_known h hg'
      by_cases hdg : c.distGuarded (.ctor k) (.ctor k') = true
      · simp only [hdg, ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        refine sat_distUnc_of H h hg hg' fun vs ws hvs hws hu hu' he => ?_
        rw [genVal_unc H h hg hvs hu, genVal_unc H h hg' hws hu', GroundTerm.ctor.injEq] at he
        exact pairs_ctor_names H h hp he.1
      · simp only [hdg, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        have hfo : c.fnOvl (.ctor k) = false ∧ c.fnOvl (.ctor k') = false := by
          simp only [Semantics.distGuarded, Bool.or_eq_true, not_or, Bool.not_eq_true] at hdg
          exact hdg.1
        refine sat_dist_of H h hg hg' hfo.1 hfo.2 fun vs ws hvs hws he => ?_
        obtain ⟨_,av⟩ := Args.of_sorted hvs
        obtain ⟨_,aw⟩ := Args.of_sorted hws
        obtain ⟨l,us,L,_⟩ := value_form H h.trans h.ovlHyp.fnFacts hkk.1 av (.inl hfo.1)
        obtain ⟨r,ts,R,_⟩ := value_form H h.trans h.ovlHyp.fnFacts hkk'.1 aw (.inl hfo.2)
        have orig := congrArg (origin es N) he
        have lv := origin_embed H h.trans L.sorted L.le
        have rv := origin_embed H h.trans R.sorted R.le
        rw [hkk.2] at lv
        rw [hkk'.2] at rv
        simp only [genVal,L.value_eq,R.value_eq,hkk.2,hkk'.2,lv,rv,origin_ctor] at orig
        have eq : l.name = r.name := (GroundTerm.ctor.inj (congrArg Prod.snd orig)).1
        have reach {k l : CtorSig} {ps} (res : Resolves c ps k l) : l.name ∈ c.ovlClosure k.name :=
          res.reach h.ovlHyp.fnFacts _ (by have := OvlLaws.ovlRank_le (c := c) k.name; omega)
        simp only [Semantics.distGuarded, hfo.1, hfo.2, Bool.or_self, Bool.false_or] at hdg
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
          List.contains_iff_mem, not_and] at hdg
        cases ho : c.isOvl k.name || c.isOvl k'.name with
        | true =>
          simp only [Bool.or_eq_true] at ho
          exact hdg ho ⟨l.name, reach L.resolves, eq.symm ▸ reach R.resolves⟩
        | false =>
          simp only [Bool.or_eq_false_iff] at ho
          obtain rfl := resolves_unique h.ovlHyp.fnFacts L.resolves (.terminal (terminal_ctor h (hctor hg ho.1)))
          obtain rfl := resolves_unique h.ovlHyp.fnFacts R.resolves (.terminal (terminal_ctor h (hctor hg' ho.2)))
          exact pairs_ctor_names H h hp eq
    | inj b =>
      have hkk := gen_known h hg
      by_cases hdg : c.isOvl k.name = true
      · have hdg' : c.distGuarded (.ctor k) (.inj b) = true := by simp [Semantics.distGuarded, hdg]
        simp only [hdg', ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        refine sat_distUnc_of H h hg hg' fun vs ws hvs hws hu _ he => ?_
        rw [genVal_unc H h hg hvs hu] at he
        exact hci (k := k) hg' hws he
      · have hdg' : c.distGuarded (.ctor k) (.inj b) = false := by simpa [Semantics.distGuarded] using hdg
        simp only [hdg', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        refine sat_dist_of H h hg hg' (fnOvl_ctor_false (by simpa using hdg)) rfl fun vs ws hvs hws he => ?_
        simp only [genVal] at he
        rw [ctor_value H h (hctor hg (by simpa using hdg)) hvs] at he
        exact hci (k := k) hg' hws he
  | inj a =>
    cases g' with
    | ctor k' =>
      by_cases hdg : c.isOvl k'.name = true
      · have hdg' : c.distGuarded (.inj a) (.ctor k') = true := by simp [Semantics.distGuarded, hdg]
        simp only [hdg', ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        refine sat_distUnc_of H h hg hg' fun vs ws hvs hws _ hu' he => ?_
        rw [genVal_unc H h hg' hws hu'] at he
        exact hci (k := k') hg hvs he.symm
      · have hdg' : c.distGuarded (.inj a) (.ctor k') = false := by simpa [Semantics.distGuarded] using hdg
        simp only [hdg', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hit
        rw [hit]
        refine sat_dist_of H h hg hg' rfl (fnOvl_ctor_false (by simpa using hdg)) fun vs ws hvs hws he => ?_
        simp only [genVal] at he
        rw [ctor_value H h (hctor hg' (by simpa using hdg)) hws] at he
        exact hci (k := k') hg hvs he.symm
    | inj b =>
      have ha : (a, N) ∈ c.subsorts := by
        rcases mem_gensF h hg with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨a', ha', he⟩
        · cases he
        · cases he
        · cases he; exact ha'
      have hb : (b, N) ∈ c.subsorts := by
        rcases mem_gensF h hg' with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨b', hb', he⟩
        · cases he
        · cases he
        · cases he; exact hb'
      dsimp only at hit
      cases hle : (c.le a b || c.le b a) with
      | true => rw [hle] at hit; simp at hit
      | false =>
        rw [hle] at hit
        simp only [Bool.false_eq_true, ↓reduceIte] at hit
        cases hl : c.lowerBounds a b with
        | nil =>
          rw [hl] at hit
          rw [List.mem_singleton.mp hit]
          refine sat_dist_of H h hg hg' rfl rfl fun vs ws hvs hws he => ?_
          obtain ⟨v, rfl, hv⟩ := single_args hvs
          obtain ⟨w, rfl, hw⟩ := single_args hws
          obtain ⟨x, hxl, -⟩ := common_origin H h hle ha hb hv hw he
          rw [hl] at hxl
          exact absurd hxl List.not_mem_nil
        | cons l ls =>
          rw [hl] at hit
          rw [List.mem_singleton.mp hit, ← hl]
          exact sat_distLb H h ha hb hle

end KCore.Faithful.Model.Witnessed
