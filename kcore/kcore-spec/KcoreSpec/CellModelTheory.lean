import KcoreSpec.CellModelNoJunk

/-! The witnessed standard model satisfies the generator theory for every transition relation. -/

set_option autoImplicit false
namespace KCore.Faithful.Model.Witnessed
open ML CellCollection Overload

variable {c : Semantics} {es : List Row} {N : Srt} {T : GroundTerm → GroundTerm → Prop}

theorem evars_den {e : Valuation Elem} :
    ∀ (xs : List EVar) (us : List GroundTerm), xs.map e.evalEvar = us.map Elem.val →
      All2 (fun φ x => ∀ m, φ.interpret (stdI_T c es T) e m ↔ m = x) (xs.map Pattern.evar) (us.map Elem.val)
  | [], [], _ => .nil
  | [], _ :: _, he => by simp at he
  | _ :: _, [], he => by simp at he
  | x :: xs, u :: us, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact .cons (fun m => by rw [KoreAML.interp_evar, he.1]) (evars_den xs us he.2)

private theorem liftArgs_den (H : Admitted c es) (tr : Trans c) (hn : NamesApartK c) {e : Valuation Elem} (F : (String × String) × EVar → KoreAML.P)
    (hF : ∀ A B xi, F ((A, B), xi) = if A == B then Pattern.evar xi else
      KoreAML.appList (KoreAML.sym (.symbol "inj")) [KoreAML.Cons.sortP A, KoreAML.Cons.sortP B, .evar xi]) :
    ∀ (as bs : List Srt) (xs : List EVar) (us : List GroundTerm),
      (∀ s ∈ as, s < nRegSorts + c.sortNames.length) → (∀ s ∈ bs, s < nRegSorts + c.sortNames.length) →
      xs.map e.evalEvar = us.map Elem.val → as.length = bs.length → us.length = as.length → sortsOf c es us = some as →
      All2 (fun φ x => ∀ m, φ.interpret (stdI_T c es T) e m ↔ m = x)
        ((((as.map c.sortName).zip (bs.map c.sortName)).zip xs).map F) ((liftArgs c es as bs us).map Elem.val)
  | [], _, _, _, _, _, _, _, _, _ => by simp [liftArgs]; exact .nil
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, he, _, hu, _ => by
    simp at he; subst he; simp at hu
  | _ :: _, _ :: _, _ :: _, [], _, _, he, _, hu, _ => by simp at hu
  | a :: as, b :: bs, x :: xs, u :: us, ha, hb, he, hl, hu, hsort => by
    obtain ⟨_,arg⟩ := Args.of_sorted hsort
    have hv : sortOf c es u = some a := arg.get 0 (by simp) (by simp)
    have tail : sortsOf c es us = some as := by cases arg with | cons _ rest => exact rest.sorted
    simp only [List.map_cons, List.cons.injEq] at he
    have hla : liftArgs c es (a :: as) (b :: bs) (u :: us) = embed c es a b u :: liftArgs c es as bs us := rfl
    rw [hla, List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.map_cons]
    have han := ha a (List.mem_cons_self ..)
    have hbn := hb b (List.mem_cons_self ..)
    refine .cons (fun m => ?_) (liftArgs_den H tr hn F hF as bs xs us (fun s hs => ha s (List.mem_cons_of_mem _ hs))
      (fun s hs => hb s (List.mem_cons_of_mem _ hs)) he.2 (by simpa using hl) (by simpa using hu) tail)
    rw [hF]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, KoreAML.interp_evar, he.1, embed_self H tr hv]
    · have hne : (c.sortName a == c.sortName b) = false := by
        rw [beq_eq_false_iff_ne]
        intro hs
        exact hab (hn.2.2 _ (List.mem_range.mpr han) _ (List.mem_range.mpr hbn) hs)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [inj_sing hn (List.mem_range.mpr han) (List.mem_range.mpr hbn) (fun m => by rw [KoreAML.interp_evar, he.1]) m]

/-- Lifting an overload's arguments and then applying its symbol gives precisely the
embedded results of the overload at the original arguments. -/
theorem sat_ovlEq (H : Admitted c es) (h : HypModelCore c es) {o : OvlSig} (ho : o ∈ c.ovls)
    {g : CtorSig} (hg : g ∈ c.ovlOver o) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.ovlEqItem (toK c o.sig) (toK c g)).pat := by
  have O := ovlAtF_of h ho
  have F := h.ovlHyp.fnFacts
  have fit := over_fits F O.lookup hg
  have mem : g ∈ kernelSyms c := by
    cases fn : c.ovlByFn g with
    | false => exact known_kernel (OvlLaws.known_of_not_byFn hg fn)
    | true => exact (byFn_kinds_fnF h hg fn).1
  have num := h.symSorts mem
  have gn := fun s hs => num s (.tail _ hs)
  have onum := h.symSorts (ovl_kernel ho)
  have on_ := fun s hs => onum s (.tail _ hs)
  intro e m
  unfold KoreAML.Cons.ovlEqItem
  dsimp only
  simp only [toK,List.length_map]
  apply ConsEntail.guarded_intro
  intro guard
  obtain ⟨vs,vars,sv⟩ := memGuards_vals (T := T) h.namesK _ g.args gn (by simp [xs_length]) guard
  obtain ⟨ps,args⟩ := Args.of_sorted sv
  have app {z} := interp_symList (I := stdI_T c es T) (c.symName g.name) _ (vs.map Elem.val)
    (evars_den _ _ vars) z
  have outputs (z) (hit : result c es g vs z) : ∃ w, z = .val w ∧ sortOf c es w = some g.result := by
    cases fn : c.ovlByFn g with
    | false => exact result_value H h.trans F (OvlLaws.known_of_not_byFn hg fn) args hit
    | true =>
      obtain ⟨_,hc,hh,hp,hov⟩ := byFn_kinds_fnF h hg fn
      have none : c.lookupParam g.name = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hp)
      simp only [result,hc,hh,none,hov,Bool.false_eq_true,ite_false] at hit
      obtain ⟨w,_,hs,rfl⟩ := hit
      exact ⟨_,rfl,hs⟩
  apply (KoreAML.interp_equal defOK_std).mpr
  intro z
  rw [interp_symList _ _ ((liftArgs c es g.args o.sig.args vs).map Elem.val)
    (liftArgs_den H h.trans h.namesK _ (fun _ _ _ => rfl) _ _ _ _ gn on_ vars fit.length args.length sv) z,
    symE_vals h (ovl_kernel ho) (args.lift H h.trans fit).length]
  have step : result c es o.sig (liftArgs c es g.args o.sig.args vs) z ↔
      ∃ w, result c es g vs (.val w) ∧ z = .val (embed c es g.result o.sig.result w) := by
    cases fn : c.ovlByFn g with
    | false => exact result_step H h.trans F O.lookup hg (OvlLaws.known_of_not_byFn hg fn) args z
    | true =>
      obtain ⟨_,hc,hh,hp,hov⟩ := byFn_kinds_fnF h hg fn
      have none : c.lookupParam g.name = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hp)
      rw [result_step_fn H h.trans F O.lookup hg fn args]
      simp only [Answer,fn,ite_true,result,hc,hh,none,hov,Bool.false_eq_true,ite_false,Elem.val.injEq]
      constructor
      · rintro ⟨w,⟨hs,ev⟩,rfl⟩; exact ⟨w,⟨w,ev,hs,rfl⟩,rfl⟩
      · rintro ⟨w,⟨v,ev,hs,rfl⟩,rfl⟩; exact ⟨_,⟨hs,ev⟩,rfl⟩
  rw [step]
  have read (x) := (app (z := x)).trans (symE_vals h mem args.length x)
  by_cases same : g.result = o.sig.result
  · simp only [← same,beq_self_eq_true,ite_true]
    rw [read]
    constructor
    · rintro ⟨w,hit,rfl⟩
      obtain ⟨_,eq,hs⟩ := outputs _ hit
      cases eq
      rwa [embed_self H h.trans hs]
    · intro hit
      obtain ⟨w,rfl,hs⟩ := outputs _ hit
      exact ⟨w,hit,congrArg Elem.val (embed_self H h.trans hs).symm⟩
  · have ne : (c.sortName g.result == c.sortName o.sig.result) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => same (h.namesK.2.2 _ (List.mem_range.mpr (num _ (.head _))) _
        (List.mem_range.mpr (onum _ (.head _))) eq)
    simp only [ne,Bool.false_eq_true,ite_false,interp_injApp]
    have gr := gs_inj (T := T) (es := es) h.namesK (List.mem_range.mpr (num _ (.head _)))
      (List.mem_range.mpr (onum _ (.head _)))
    constructor
    · rintro ⟨w,hit,eq⟩
      exact ⟨.val w,(read _).mpr hit,(gr w z).mpr eq⟩
    · rintro ⟨x,hx,inj⟩
      have hit := (read x).mp hx
      obtain ⟨w,rfl,_⟩ := outputs _ hit
      exact ⟨w,hit,(gr w z).mp inj⟩

theorem HypModelCore.law_binary (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params) (hr : k.raw = true)
    (hl : k.assoc = true ∨ k.idem = true) : k.sig.args = [k.sig.result, k.sig.result] :=
  (Semantics.raw_of_sortedOKClEx h.sound.1 hk hr).2.1 (by rcases hl with hl | hl <;> simp [hl])

theorem fnOvl_gen_fnF (h : HypModelCore c es) {N : Srt} {g : Gen} (hg : g ∈ (c.gens N).filter (!c.isOpenGen ·))
    (hf : c.fnOvl g = true) :
    ∃ o ∈ c.ovls, g = .ctor o.sig ∧ o.sig.result = N ∧
      (match g with
        | .ctor k => if c.isOvl k.name then (c.lookupOvl k.name).map fun o => (c.ovlOver o).map fun kg => kg.args.map c.sortName
          else none
        | .inj _ => none) = some ((c.ovlOver o).map fun kg => kg.args.map c.sortName) := by
  rcases mem_gensF h hg with ⟨k, hk, -, rfl⟩ | ⟨o, ho, hr, rfl⟩ | ⟨a, -, rfl⟩
  · simp [Semantics.fnOvl, isOvl_of_ctorSigs hk] at hf
  · refine ⟨o, ho, rfl, hr, ?_⟩
    simp [h.ovlHyp.fnFacts.isOvl o ho, OvlLaws.lookupOvl_of_nodup h.ovlsOnce ho]
  · simp [Semantics.fnOvl] at hf

theorem satConsGoal (H : Admitted c es) (h : HypModelCore c es) (hl : OpenLaws c es) : (stdI_T c es T ⊧ᴵP ΓCons c) := by
  rintro φ (⟨it,hit,rfl⟩ | ⟨x,rfl⟩)
  rotate_left
  · intro e m
    simp only [definedness, Pattern.interpret]
    rintro ⟨a,ha⟩
    exact ha ⟨.app .defined [],_,rfl,rfl,True.intro⟩
  unfold consItemsK at hit
  dsimp only at hit
  rcases List.mem_append.mp hit with hit | hit
  rotate_left
  · -- the open generators' law items, each from its conjunct of `OpenLaws`
    obtain ⟨k, hk, hit⟩ := List.mem_flatMap.mp hit
    split at hit
    · rename_i hraw
      rcases List.mem_append.mp hit with hit | hit
      · split at hit
        · rename_i ha
          rw [List.mem_singleton.mp hit]
          exact sat_assocItem h hk (h.law_binary hk hraw (.inl ha)) ((hl k hk hraw).1 ha)
        · exact absurd hit List.not_mem_nil
      · split at hit
        · rename_i hi
          rw [List.mem_singleton.mp hit]
          exact sat_idemItem h hk (h.law_binary hk hraw (.inr hi)) ((hl k hk hraw).2 hi)
        · exact absurd hit List.not_mem_nil
    · exact absurd hit List.not_mem_nil
  rcases List.mem_append.mp hit with hit | hit
  rotate_left
  · obtain ⟨o, ho, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨kg, hkg, rfl⟩ := List.mem_map.mp hit
    exact sat_ovlEq H h ho hkg
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨N, hN, hit⟩ := List.mem_flatMap.mp hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · rcases List.mem_append.mp hit with hit | hit
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hit
          cases hf : c.fnOvl g with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact sat_funItem H h hg hf
          | true =>
            obtain ⟨o, ho, rfl, rfl, hov⟩ := fnOvl_gen_fnF h hg hf
            simp only [↓reduceIte, hov, Option.getD_some]
            exact sat_funUnc_ovlF H h (ovlAtF_of h ho)
        · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hit
          have hg := (List.mem_filter.mp hg').1
          cases hf : c.fnOvl g with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact sat_injItem H h hg hf
          | true =>
            obtain ⟨o, ho, rfl, rfl, hov⟩ := fnOvl_gen_fnF h hg hf
            simp only [↓reduceIte, hov, Option.getD_some]
            exact sat_injUnc_ovlF H h (ovlAtF_of h ho)
      · obtain ⟨⟨g, g'⟩, hp, hit⟩ := List.mem_flatMap.mp hit
        exact sat_pairItem H h hp hit
    · split at hit
      · exact absurd hit List.not_mem_nil
      · rw [List.mem_singleton.mp hit]
        exact sat_noJunk H h hN
  · obtain ⟨⟨a, b⟩, hab, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨⟨b0, d⟩, hbd0, rfl⟩ := List.mem_map.mp hit
    obtain ⟨hbd, hb0⟩ := List.mem_filter.mp hbd0
    have hb : b0 = b := by simpa using hb0
    rw [hb] at hbd
    exact sat_coh H h hab hbd

end KCore.Faithful.Model.Witnessed
