import KcoreSpec.CellModelCons
import KcoreSpec.CellModelOverload
import KcoreSpec.CellBack
import KcoreSpec.ConsOverlap

/-! Functionality, injectivity and conditional distinctness of the generators in the witnessed model. -/

set_option autoImplicit false
namespace KCore.Faithful.Model.Witnessed
open ML CellCollection Overload

variable {c : Semantics} {es : List Row} {N : Srt} {T : GroundTerm → GroundTerm → Prop}

theorem HypModelCore.ovlHyp (h : HypModelCore c es) : OvlLaws.OvlHyp c :=
  ⟨h.ovlOK,h.trans,(show OvlOK c from h.sound.2.2.2.2.2.2.2.2).irrefl⟩

theorem HypModelCore.raw_open (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params) (hr : k.raw = true) :
    c.isOpenGen (.ctor k.sig) = true := by
  show (c.lookupOpen k.sig.name).isSome = true
  rw [(Semantics.raw_lookup h.ids hk hr (Semantics.raw_of_sortedOKClEx h.sound.1 hk hr).2.2.1).2]
  rfl

/-- The generators `consItemsK` writes functionality, injectivity and distinctness for (those that
are no open generator): the constructors, the overloading symbols and the injections. -/
theorem mem_gensF (h : HypModelCore c es) {N : Srt} {g : Gen} (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·)) :
    (∃ k ∈ c.ctorSigs, k.result = N ∧ g = .ctor k) ∨ (∃ o ∈ c.ovls, o.sig.result = N ∧ g = .ctor o.sig) ∨
      (∃ a, (a, N) ∈ c.subsorts ∧ g = .inj a) := by
  obtain ⟨hg, ho⟩ := List.mem_filter.mp hg
  rcases mem_gens hg with h1 | h2 | h3 | ⟨k, hk, hraw, -, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · simp [h.raw_open hk hraw] at ho

theorem gen_args_numbered (h : HypModelCore c es) {N : Srt} {g : Gen} (hg : g ∈ c.gens N) :
    ∀ s ∈ g.argSorts, s < nRegSorts + c.sortNames.length := by
  rcases mem_gens hg with ⟨k, hk, -, rfl⟩ | ⟨o, ho, -, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨k, hk, -, -, rfl⟩
  · exact fun s hs => h.symSorts (ctor_kernel hk) s (List.mem_cons_of_mem _ hs)
  · exact fun s hs => h.symSorts (ovl_kernel ho) s (List.mem_cons_of_mem _ hs)
  rotate_left
  · exact fun s hs => h.symSorts (kernel_param hk) s (List.mem_cons_of_mem _ hs)
  · intro s hs
    rw [show (Gen.inj a).argSorts = [a] from rfl, List.mem_singleton] at hs
    subst hs
    exact (h.subSorts ha).1

theorem gen_known (h : HypModelCore c es) {k : CtorSig} (hg : Gen.ctor k ∈ (c.gens N).filter (!c.isOpenGen ·)) : OvlLaws.KnownSig c k ∧ k.result = N := by
  rcases mem_gensF h hg with ⟨k', hk', hr, he⟩ | ⟨o, ho, hr, he⟩ | ⟨a, -, he⟩
  · cases he
    refine ⟨?_, hr⟩
    unfold OvlLaws.KnownSig
    rw [lookupSig_eq, List.find?_append]
    cases hf : c.ctorSigs.find? (·.name == k.name) with
    | none => exact absurd (List.find?_eq_none.mp hf k hk') (by simp)
    | some k'' =>
      have hm := List.mem_of_find?_eq_some hf
      have hn : k''.name = k.name := by simpa using List.find?_some hf
      rw [inj_of_nodup_map (nodup_of_eq_true h.ctors) k'' hm k hk' hn]
      rfl
  · cases he
    exact ⟨(OvlLaws.ovl_facts_ovlF h.ovlHyp.fnFacts (OvlLaws.lookupOvl_of_nodup h.ovlsOnce ho)).2.2.2.2.1, hr⟩
  · cases he

theorem gensF_eq (H : Admitted c es) (h : HypModelCore c es) (N : Srt) :
    (c.gens N).filter (!c.isOpenGen ·) =
      (c.ctorSigs.filter (·.result == N)).map .ctor ++ (c.ovlSigs.filter (·.result == N)).map .ctor ++
        (sortBy id ((c.subsorts.filter (·.2 == N)).map (·.1))).map .inj := by
  unfold Semantics.gens
  simp only [List.filter_append]
  have h1 : ((c.ctorSigs.filter (·.result == N)).map Gen.ctor).filter (!c.isOpenGen ·) =
      (c.ctorSigs.filter (·.result == N)).map Gen.ctor :=
    List.filter_eq_self.mpr fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [ctor_free H (.inl (List.mem_filter.mp hk).1)]
  have h2 : ((c.ovlSigs.filter (·.result == N)).map Gen.ctor).filter (!c.isOpenGen ·) =
      (c.ovlSigs.filter (·.result == N)).map Gen.ctor :=
    List.filter_eq_self.mpr fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [ctor_free H (.inr (List.mem_filter.mp hk).1)]
  have h3 : ((((c.params.filter (·.raw)).map (·.sig)).filter (·.result == N)).map Gen.ctor).filter
      (!c.isOpenGen ·) = [] :=
    List.filter_eq_nil_iff.mpr fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
      obtain ⟨hp, hr⟩ := List.mem_filter.mp hp
      simp [h.raw_open hp hr]
  have h4 : ((sortBy id ((c.subsorts.filter (·.2 == N)).map (·.1))).map Gen.inj).filter (!c.isOpenGen ·) =
      (sortBy id ((c.subsorts.filter (·.2 == N)).map (·.1))).map Gen.inj :=
    List.filter_eq_self.mpr fun g hg => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
      rfl
  rw [h1, h2, h3, h4, List.append_nil]

theorem pairs_ctor_names (H : Admitted c es) (h : HypModelCore c es) {N : Srt} {k k' : CtorSig}
    (hp : (Gen.ctor k, Gen.ctor k') ∈ pairs ((c.gens N).filter (!c.isOpenGen ·))) : k.name ≠ k'.name := by
  have hnd : (((c.gens N).filter (!c.isOpenGen ·)).filterMap genKey).Nodup := by
    rw [gensF_eq H h N]
    rw [List.filterMap_append, List.filterMap_append, keys_ctor, keys_ctor, keys_inj, List.append_nil]
    have ho : (c.ovlSigs.map (·.name)).Nodup := by
      simpa [Semantics.ovlSigs, Function.comp_def] using h.ovlsOnce
    refine List.nodup_append.mpr ⟨((List.filter_sublist).map _).nodup (nodup_of_eq_true h.ctors),
      ((List.filter_sublist).map _).nodup ho, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k2, hk2, he⟩ := List.mem_map.mp hb
    obtain ⟨o, hom, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk2).1
    have h1 := OvlLaws.lookupOvl_none_of_ctor h.ovlHyp (List.mem_filter.mp hk1).1
    rw [← he, OvlLaws.lookupOvl_of_mem h.ovlHyp hom] at h1
    cases h1
  intro he
  exact pairs_key_ne genKey _ hnd _ _ hp k.name rfl (by show some k'.name = some k.name; rw [he])

theorem target_numbered (h : HypModelCore c es) {g : Gen} (hg : g ∈ c.gens N) :
    N < nRegSorts + c.sortNames.length := by
  rcases mem_gens hg with ⟨k,hk,rfl,rfl⟩ | ⟨o,ho,rfl,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨p,hp,_,rfl,rfl⟩
  · exact h.symSorts (ctor_kernel hk) _ (.head _)
  · exact h.symSorts (ovl_kernel ho) _ (.head _)
  · exact (h.subSorts ha).2
  · exact h.symSorts (kernel_param hp) _ (.head _)

private theorem sorts_cons {v vs ss} (h : sortsOf c es (v::vs) = some ss) :
    ∃ a as, sortOf c es v = some a ∧ sortsOf c es vs = some as ∧ a::as = ss := by
  simp only [sortsOf] at h
  split at h <;> cases h
  exact ⟨_,_,by assumption,by assumption,rfl⟩

private theorem sorts_single {vs s} (h : sortsOf c es vs = some [s]) :
    ∃ v, vs = [v] ∧ sortOf c es v = some s := by
  obtain ⟨_,args⟩ := Args.of_sorted h
  cases args with
  | cons hv tail => cases tail; exact ⟨_,rfl,hv⟩

noncomputable def genVal (c : Semantics) (es : List Row) (N : Srt) : Gen → List GroundTerm → GroundTerm
  | .ctor k, vs => Overload.value c es k vs
  | .inj a, vs => embed c es a N (vs.headD (.ctor 0 []))

def Free (c : Semantics) (es : List Row) (g : Gen) (vs : List GroundTerm) : Prop :=
  c.fnOvl g = false ∨ match g with
    | .ctor k => uncovered c es k.name vs = true
    | .inj _ => True

private theorem freeAt (H : Admitted c es) (h : HypModelCore c es) {k : CtorSig} {ps vs}
    (args : Args c es ps k.args vs) (free : Free c es (.ctor k) vs) : FreeAt c (ps.map Prod.fst) k :=
  free.imp_right (terminal_of_uncovered H h.trans h.ovlHyp.fnFacts args)

theorem gs_gen (H : Admitted c es) (h : HypModelCore c es) {g : Gen}
    (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·)) {vs : List GroundTerm}
    (hv : sortsOf c es vs = some g.argSorts) (free : Free c es g vs) :
    (∀ m, GS (stdI_T c es T) (c.sortName N) (Gen.toK c g) (vs.map Elem.val) m ↔ m = .val (genVal c es N g vs)) ∧
    sortOf c es (genVal c es N g vs) = some N := by
  cases g with
  | ctor k =>
    obtain ⟨hk,rfl⟩ := gen_known h hg
    obtain ⟨_,args⟩ := Args.of_sorted hv
    obtain ⟨l,us,form,read⟩ := value_form H h.trans h.ovlHyp.fnFacts hk args (freeAt H h args free)
    refine ⟨fun m => (AtT.symE_vals_with (J := stdI_T c es T) (res := result c es)
      (fun _ _ _ _ => Iff.rfl) rfl h.namesK (known_kernel hk) args.length m).trans (read m),?_⟩
    change sortOf c es (Overload.value c es k vs) = _
    rw [form.value_eq]
    exact sortOf_embed H h.trans form.sorted form.le
  | inj a =>
    obtain ⟨v,rfl,hs⟩ := sorts_single hv
    have edge : (a,N) ∈ c.subsorts := by
      rcases mem_gensF h hg with ⟨_,_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,edge,eq⟩ <;> cases eq
      exact edge
    obtain ⟨ha,hn⟩ := h.subSorts edge
    exact ⟨gs_inj h.namesK (List.mem_range.mpr ha) (List.mem_range.mpr hn) v,
      sortOf_embed H h.trans hs (OvlLaws.le_of_mem edge)⟩

theorem gen_injective (H : Admitted c es) (h : HypModelCore c es) {g : Gen}
    (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·)) {vs ws : List GroundTerm}
    (hv : sortsOf c es vs = some g.argSorts) (hw : sortsOf c es ws = some g.argSorts)
    (f : Free c es g vs) (f' : Free c es g ws) (eq : genVal c es N g vs = genVal c es N g ws) : vs = ws := by
  cases g with
  | ctor k =>
    obtain ⟨_,args⟩ := Args.of_sorted hv
    obtain ⟨_,args'⟩ := Args.of_sorted hw
    exact value_injective H h.trans h.ovlHyp.fnFacts (gen_known h hg).1 args args'
      (freeAt H h args f) (freeAt H h args' f') eq
  | inj a =>
    obtain ⟨v,rfl,hs⟩ := sorts_single hv
    obtain ⟨w,rfl,hs'⟩ := sorts_single hw
    have edge : (a,N) ∈ c.subsorts := by
      rcases mem_gensF h hg with ⟨_,_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,edge,eq⟩ <;> cases eq
      exact edge
    have le := OvlLaws.le_of_mem edge
    have pr (u : GroundTerm) := project_iff (u := u) H h.trans le (sortOf_embed H h.trans hs le)
    exact congrArg (fun x => [x]) (Option.some.inj
      (((pr v).mpr ⟨hs,rfl⟩).symm.trans ((pr w).mpr ⟨hs',eq.symm⟩)))

/-- Membership guards of numbered sorts hold of values of those sorts. -/
theorem memGuards_vals (hn : NamesApartK c) {e : Valuation Elem} {m : Elem} :
    ∀ (xs : List EVar) (ss : List Srt), (∀ s ∈ ss, s < nRegSorts + c.sortNames.length) → xs.length = ss.length →
    (∀ w ∈ KoreAML.Cons.memGuards xs (ss.map c.sortName), w.interpret (stdI_T c es T) e m) →
    ∃ vs, xs.map e.evalEvar = vs.map Elem.val ∧ sortsOf c es vs = some ss
  | [], [], _, _, _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | x :: xs, s :: ss, hs, hl, hg => by
    rw [List.map_cons, memGuards_cons] at hg
    have h1 := hg _ (List.mem_cons_self ..)
    rw [KoreAML.interp_member defOK_std] at h1
    obtain ⟨v, hv, hvs⟩ := inSort_val ((inhOf_sort hn (hs s (List.mem_cons_self ..)) e _).mp h1)
    obtain ⟨vs, h3, h4⟩ := memGuards_vals hn xs ss (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      (by simpa using hl) (fun w hw => hg w (List.mem_cons_of_mem _ hw))
    exact ⟨v :: vs, by simp [hv, h3], by simp only [sortsOf,hvs,h4]⟩

private theorem inputs (h : HypModelCore c es) {g : Gen} (hg : g ∈ c.gens N) {xs : List Elem}
    (len : xs.length = (Gen.toK c g).argSorts.length)
    (hs : ∀ (i : Nat) x s, xs[i]? = some x → (Gen.toK c g).argSorts[i]? = some s → InS (stdI_T c es T) s x) :
    ∃ vs, xs = vs.map Elem.val ∧ sortsOf c es vs = some g.argSorts := by
  rw [toK_argSorts] at hs len
  have all := ConsEntail.all2_inS _ _ len hs
  have num := gen_args_numbered h hg
  generalize g.argSorts = ss at num all ⊢
  clear hs len
  induction ss generalizing xs with
  | nil => cases all; exact ⟨[],rfl,rfl⟩
  | cons s ss ih =>
    cases all with
    | cons head tail =>
      obtain ⟨v,rfl,hv⟩ := (inS_iff h.namesK (List.mem_range.mpr (num s (.head _))) _).mp head
      obtain ⟨vs,rfl,hvs⟩ := ih (fun a ha => num a (.tail _ ha)) tail
      exact ⟨v::vs,rfl,by simp only [sortsOf,hv,hvs]⟩

theorem sat_funItem (H : Admitted c es) (h : HypModelCore c es) {g : Gen} (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·))
    (noFn : c.fnOvl g = false) : stdI_T c es T ⊧ᴵ (KoreAML.Cons.funItem (c.sortName N) (Gen.toK c g)).pat := by
  refine ConsEntail.funItem_of defOK_std fun xs len hs => ?_
  obtain ⟨vs,rfl,hvs⟩ := inputs h (List.mem_filter.mp hg).1 len hs
  obtain ⟨gr,sorted⟩ := gs_gen (T := T) H h hg hvs (.inl noFn)
  exact ⟨_, (inS_iff h.namesK (List.mem_range.mpr (target_numbered h (List.mem_filter.mp hg).1)) _).mpr
    ⟨_,rfl,sorted⟩, gr⟩

theorem sat_injItem (H : Admitted c es) (h : HypModelCore c es) {g : Gen} (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·))
    (noFn : c.fnOvl g = false) : stdI_T c es T ⊧ᴵ (KoreAML.Cons.injItem (c.sortName N) (Gen.toK c g)).pat := by
  refine ConsEntail.injItem_of defOK_std fun xs ys lx ly hx hy eq => ?_
  obtain ⟨vs,rfl,hvs⟩ := inputs h (List.mem_filter.mp hg).1 lx hx
  obtain ⟨us,rfl,hus⟩ := inputs h (List.mem_filter.mp hg).1 ly hy
  have read := eq (.val (genVal c es N g vs))
  rw [(gs_gen H h hg hvs (.inl noFn)).1,(gs_gen H h hg hus (.inl noFn)).1] at read
  exact congrArg (List.map Elem.val) (gen_injective H h hg hvs hus (.inl noFn) (.inl noFn) (Elem.val.inj (read.mp rfl)))

theorem sat_dist_of (H : Admitted c es) (h : HypModelCore c es) {g j : Gen}
    (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·)) (hj : j ∈ (c.gens N).filter (!c.isOpenGen ·))
    (fg : c.fnOvl g = false) (fj : c.fnOvl j = false)
    (apart : ∀ vs us, sortsOf c es vs = some g.argSorts → sortsOf c es us = some j.argSorts →
      genVal c es N g vs ≠ genVal c es N j us) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.distItem (c.sortName N) (Gen.toK c g) (Gen.toK c j)).pat := by
  refine ConsEntail.distItem_of defOK_std fun xs ys lx ly hx hy eq => ?_
  obtain ⟨vs,rfl,hvs⟩ := inputs h (List.mem_filter.mp hg).1 lx hx
  obtain ⟨us,rfl,hus⟩ := inputs h (List.mem_filter.mp hj).1 ly hy
  have read := eq (.val (genVal c es N g vs))
  rw [(gs_gen H h hg hvs (.inl fg)).1,(gs_gen H h hj hus (.inl fj)).1] at read
  exact apart vs us hvs hus (Elem.val.inj (read.mp rfl))

theorem uncGuard_ovlF {o : OvlSig} (adm : Admitted c es) (h : HypModelCore c es) (H : OvlAtF c o) {x : List EVar} {z : EVar} (hz : z ∉ x) {e : Valuation Elem}
    {m : Elem} {vs : List GroundTerm} (hxs : x.map e.evalEvar = vs.map Elem.val)
    (hvs : sortsOf c es vs = some o.sig.args)
    (hg : (KoreAML.Cons.uncoveredP (o.sig.args.map c.sortName) ((c.ovlOver o).map fun kg => kg.args.map c.sortName)
      x z).interpret (stdI_T c es T) e m) :
    uncovered c es o.sig.name vs = true := by
  have hn := H.names
  obtain ⟨ps,args⟩ := Args.of_sorted hvs
  have F := h.ovlHyp.fnFacts
  apply (uncovered_iff adm h.trans F H.lookup args).mpr
  intro kg hkg fit
  have ab := over_fits F H.lookup hkg
  obtain ⟨us,proj⟩ := args.project adm h.trans ab fit
  have args' := args.of_project adm h.trans ab proj
  have lifted := args.values adm h.trans (args'.lift adm h.trans ab)
  have len := args.length
  have len' := args'.length
  have hxl : x.length = vs.length := by simpa using congrArg List.length hxs
  unfold KoreAML.Cons.uncoveredP at hg
  have hd := conjList_mem hg _ (List.mem_map.mpr ⟨kg.args.map c.sortName, List.mem_map_of_mem hkg, rfl⟩)
  obtain ⟨w, hw, hwi⟩ := KoreAML.TieUnion.interp_disjList.mp hd
  obtain ⟨⟨⟨A, B⟩, xi⟩, hmem, hF⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
  simp only [List.length_zip, List.length_map] at hi
  simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at hie
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hie
  dsimp only at hF
  have hA := H.over kg hkg _ (List.getElem_mem (show i < kg.args.length by omega))
  have hB := H.sorts _ (List.mem_cons_of_mem _ (List.getElem_mem (show i < o.sig.args.length by omega)))
  have hAB : kg.args[i]'(by omega) ≠ o.sig.args[i]'(by omega) := by
    intro he
    rw [he] at hF
    simp at hF
  have hneq : (c.sortName (kg.args[i]'(by omega)) == c.sortName (o.sig.args[i]'(by omega))) = false := by
    rw [beq_eq_false_iff_ne]
    intro he
    exact hAB (hn.2.2 _ (List.mem_range.mpr hA) _ (List.mem_range.mpr hB) he)
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hF
  subst hF
  rw [interpret_neg] at hwi
  apply hwi
  have hex : e.evalEvar (x[i]'(by omega)) = .val (vs[i]'(by omega)) := by
    have := congrArg (·[i]?) hxs
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < x.length by omega),
      List.getElem?_eq_getElem (show i < vs.length by omega), Option.map_some, Option.some.injEq] at this
    exact this
  have hu := args'.get i (by omega) (by omega)
  have hback : embed c es kg.args[i] o.sig.args[i] us[i] = vs[i] := by
    have eq := congrArg (·[i]?) lifted
    rw [List.getElem?_eq_getElem (show i < vs.length by omega),
      List.getElem?_eq_getElem (show i < (liftArgs c es kg.args o.sig.args us).length by simp [liftArgs]; omega)] at eq
    simpa only [liftArgs,List.getElem_map,List.getElem_zip,Option.some.injEq] using eq.symm
  have hxz : x[i]'(by omega) ≠ z := fun he => hz (he ▸ List.getElem_mem _)
  unfold KoreAML.Cons.liesP
  rw [KoreAML.interp_sExists]
  refine ⟨.val (us[i]), ?_, ?_⟩
  · rw [KoreAML.interp_member defOK_std]
    simp only [Function.update_same]
    exact (inhOf_sort hn hA _ _).mpr hu
  · rw [KoreAML.interp_equal defOK_std]
    intro b
    rw [KoreAML.interp_evar, inj_sing hn (List.mem_range.mpr hA) (List.mem_range.mpr hB) (fun m => by
      rw [KoreAML.interp_evar]; simp only [Function.update_same]; exact Iff.rfl) b, hback]
    simp only [Function.update_noteq hxz, hex]

private theorem raw_ovl (adm : Admitted c es) (h : HypModelCore c es) {o : OvlSig} (O : OvlAtF c o)
    {vs} (hv : sortsOf c es vs = some o.sig.args) (hu : uncovered c es o.sig.name vs = true) :
    (∀ m, GS (stdI_T c es T) (c.sortName o.sig.result) (Gen.toK c (.ctor o.sig)) (vs.map Elem.val) m ↔
      m = .val (.ctor o.sig.name vs)) ∧ sortOf c es (.ctor o.sig.name vs) = some o.sig.result := by
  have F := h.ovlHyp.fnFacts
  obtain ⟨_,_,_,hc,hk,_⟩ := OvlLaws.ovl_facts_ovlF F O.lookup
  obtain ⟨_,args⟩ := Args.of_sorted hv
  have last := terminal_of_uncovered adm h.trans F args hu
  obtain ⟨_,_,_,read⟩ := value_form adm h.trans F hk args (.inr last)
  have eq := value_raw adm h.trans F hk args last
  exact ⟨fun m => (AtT.symE_vals_with (J := stdI_T c es T) (res := result c es) (fun _ _ _ _ => Iff.rfl)
    rfl h.namesK (ovl_kernel O.mem) args.length m).trans (eq ▸ read m),
    by simp only [sortOf,hc,O.lookup,hv,beq_self_eq_true,hu,Bool.and_self,ite_true]⟩

theorem sat_funUnc_ovlF (adm : Admitted c es) (h : HypModelCore c es) {o : OvlSig} (H : OvlAtF c o) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.funUncItem (c.sortName o.sig.result) (Gen.toK c (.ctor o.sig))
      ((c.ovlOver o).map fun kg => kg.args.map c.sortName)).pat := by
  have hn := H.names
  have hargs : ∀ s ∈ o.sig.args, s < nRegSorts + c.sortNames.length :=
    fun s hs => H.sorts s (List.mem_cons_of_mem _ hs)
  intro e m
  unfold KoreAML.Cons.funUncItem
  dsimp only
  simp only [toK_argSorts]
  refine ConsEntail.guarded_intro fun hgd => ?_
  obtain ⟨vs, hxs, hvs⟩ := memGuards_vals (T := T) hn _ o.sig.args hargs (by simp [xs_length]; rfl)
    (fun w hw => hgd w (List.mem_append_left _ hw))
  have hu : uncovered c es o.sig.name vs = true :=
    uncGuard_ovlF adm h H (notMem_xs_z (by omega)) hxs hvs (hgd _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  rw [KoreAML.interp_sExists]
  refine ⟨.val (.ctor o.sig.name vs), ?_, ?_⟩
  · rw [KoreAML.interp_member defOK_std]
    simp only [Function.update_same]
    exact (inhOf_sort hn (H.sorts _ (List.mem_cons_self ..)) _ _).mpr ((raw_ovl (T := T) adm h H hvs hu).2)
  · rw [KoreAML.interp_equal defOK_std]
    intro a
    rw [interp_genPat_vars, KoreAML.interp_evar]
    simp only [Function.update_same]
    rw [map_update_xs 0 _ _ _ _ (fun i hi he => by simp only [EVar.mk.injEq, List.length_map] at he hi; omega), hxs]
    exact (raw_ovl adm h H hvs hu).1 a

theorem sat_injUnc_ovlF (adm : Admitted c es) (h : HypModelCore c es) {o : OvlSig} (H : OvlAtF c o) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.injUncItem (c.sortName o.sig.result) (Gen.toK c (.ctor o.sig))
      ((c.ovlOver o).map fun kg => kg.args.map c.sortName)).pat := by
  have hn := H.names
  have hargs : ∀ s ∈ o.sig.args, s < nRegSorts + c.sortNames.length :=
    fun s hs => H.sorts s (List.mem_cons_of_mem _ hs)
  intro e m
  unfold KoreAML.Cons.injUncItem
  dsimp only
  simp only [toK_argSorts]
  refine ConsEntail.guarded_intro fun hgd => ?_
  obtain ⟨vs, hxs, hvs⟩ := memGuards_vals (T := T) hn _ o.sig.args hargs (by simp [xs_length]; rfl)
    (fun w hw => hgd w (List.mem_append_left _ (List.mem_append_left _ hw)))
  obtain ⟨ws, hys, hws⟩ := memGuards_vals (T := T) hn _ o.sig.args hargs (by simp [xs_length]; rfl)
    (fun w hw => hgd w (List.mem_append_left _ (List.mem_append_right _ hw)))
  have hu : uncovered c es o.sig.name vs = true :=
    uncGuard_ovlF adm h H (notMem_xs_z (by omega)) hxs hvs (hgd _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hu' : uncovered c es o.sig.name ws = true :=
    uncGuard_ovlF adm h H (notMem_xs_z (by omega)) hys hws
      (hgd _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
  rw [interpret_impl]
  intro heq
  rw [KoreAML.interp_equal defOK_std] at heq
  have hvw : vs = ws := by
    have := heq (.val (.ctor o.sig.name vs))
    rw [interp_genPat_vars, interp_genPat_vars, hxs, hys, (raw_ovl adm h H hvs hu).1,
      (raw_ovl adm h H hws hu').1] at this
    exact (GroundTerm.ctor.inj (Elem.val.inj (this.mp rfl))).2
  subst hvw
  rw [← hys] at hxs
  apply KoreAML.interp_conjList
  intro w hw
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hw
  rw [KoreAML.interp_equal defOK_std]
  intro z
  rw [KoreAML.interp_evar, KoreAML.interp_evar, zip_map_eq e.evalEvar _ _ hxs _ hab]

theorem common_origin (H : Admitted c es) (h : HypModelCore c es) {a b v w}
    (ab : (c.le a b || c.le b a) = false) (an : (a,N) ∈ c.subsorts) (bn : (b,N) ∈ c.subsorts)
    (hv : sortOf c es v = some a) (hw : sortOf c es w = some b)
    (eq : embed c es a N v = embed c es b N w) :
    ∃ d ∈ c.lowerBounds a b, ∃ x, sortOf c es x = some d ∧ embed c es d a x = v ∧ embed c es d b x = w := by
  have same := congrArg (origin es N) eq
  rw [origin_embed H h.trans hv (OvlLaws.le_of_mem an),origin_embed H h.trans hw (OvlLaws.le_of_mem bn)] at same
  have ha := (decompose H h.trans hv).2.1
  have hb := (decompose H h.trans hw).2.1
  rw [← same] at hb
  rcases OvlLaws.le_iff.mp ha with ea | da
  · rw [ea] at hb; simp [hb] at ab
  rcases OvlLaws.le_iff.mp hb with eb | db
  · rw [eb] at ha; simp [ha] at ab
  exact ⟨_,mem_lowerBounds_of da db,_,(decompose H h.trans hv).1.sorted,from_origin H h.trans hv,
    same.symm ▸ from_origin H h.trans hw⟩

theorem sat_distLb (H : Admitted c es) (h : HypModelCore c es) {a b}
    (an : (a,N) ∈ c.subsorts) (bn : (b,N) ∈ c.subsorts) (ab : (c.le a b || c.le b a) = false) :
    stdI_T c es T ⊧ᴵ (distLbItem (c.sortName N) (c.sortName a) (c.sortName b) ((c.lowerBounds a b).map c.sortName)).pat := by
  have ha := List.mem_range.mpr (h.subSorts an).1
  have hb := List.mem_range.mpr (h.subSorts bn).1
  have hn := List.mem_range.mpr (h.subSorts an).2
  refine ConsEntail.distLb_of_witness defOK_std fun hx hy graph => ?_
  obtain ⟨v,rfl,hv⟩ := (inS_iff h.namesK ha _).mp hx
  obtain ⟨w,rfl,hw⟩ := (inS_iff h.namesK hb _).mp hy
  have eq := graph (.val (embed c es a N v))
  rw [gs_inj h.namesK ha hn,gs_inj h.namesK hb hn] at eq
  obtain ⟨d,hd,x,hs,lv,lw⟩ := common_origin H h ab an bn hv hw (Elem.val.inj (eq.mp rfl))
  have num := List.mem_range.mpr (h.subSorts (mem_lowerBounds hd).1).1
  exact ⟨_,List.mem_map_of_mem hd,.val x,(inS_iff h.namesK num _).mpr ⟨x,rfl,hs⟩,
    fun m => (gs_inj h.namesK num ha x m).trans (by rw [lv]),
    fun m => (gs_inj h.namesK num hb x m).trans (by rw [lw])⟩

end KCore.Faithful.Model.Witnessed
