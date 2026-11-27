import KcoreSpec.CellModel
import KcoreSpec.ConsEntail

/-! The interpretation of membership, coherence and open parameter laws in the witnessed model. -/

set_option autoImplicit false

namespace KCore.Faithful.Model.Witnessed
open ML CellCollection

variable {c : Semantics} {es : List Row} {T : GroundTerm → GroundTerm → Prop}

theorem defOK_std : KoreAML.DefOK (stdI_T c es T) := fun _ _ => ⟨_,rfl,True.intro⟩

theorem HypModelCore.namesK (h : HypModelCore c es) : NamesApartK c := namesApartK_spec h.names

/-- Every sort of a kernel symbol is numbered. -/
theorem HypModelCore.symSorts (h : HypModelCore c es) {k : CtorSig} (hk : k ∈ kernelSyms c) :
    ∀ s ∈ k.result :: k.args, s < nRegSorts + c.sortNames.length := by
  have := h.sorts
  simp only [sortsNumbered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1 k hk

theorem HypModelCore.subSorts (h : HypModelCore c es) {a b : Srt} (hab : (a, b) ∈ c.subsorts) :
    a < nRegSorts + c.sortNames.length ∧ b < nRegSorts + c.sortNames.length := by
  have := h.sorts
  simp only [sortsNumbered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.1.1.2 (a, b) hab

theorem HypModelCore.trans (h : HypModelCore c es) : Trans c := by
  have sr := h.hyp.2.1
  simp only [Semantics.srReady, Bool.and_eq_true, List.all_eq_true] at sr
  intro a b d ab bd
  simpa using sr.1.2 (a,b) ab (b,d) bd

theorem inh_srt (s : Srt) (m : Elem) : KoreAML.Inh (stdI_T c es T) (.srt s) m ↔ inSort c es s m := by
  constructor
  · rintro ⟨i,hi,hm⟩
    have eq : i = .app .inh [] := hi
    subst i
    exact hm
  · exact fun h => ⟨_,rfl,h⟩

theorem isSort_iff (σ : Elem) : KoreAML.IsSort (stdI_T c es T) σ ↔ ∃ s ∈ kernelSorts c, σ = .srt s := by
  constructor
  · rintro ⟨s0, hs0, i, hi, h⟩
    have hs0' : s0 = .app .sortSort [] := hs0
    have hi' : i = .app .inh [] := hi
    subst hs0' hi'
    exact h
  · intro h
    exact ⟨.app .sortSort [], rfl, .app .inh [], rfl, h⟩

/-- The inhabitants of a numbered sort, by its name: its values. -/
theorem inhOf_sort (hn : NamesApartK c) {s : Srt} (hs : s < nRegSorts + c.sortNames.length)
    (e : Valuation Elem) (m : Elem) :
    (KoreAML.inhOf (KoreAML.sym (.sort ("Sort" ++ c.sortName s)))).interpret (stdI_T c es T) e m ↔ inSort c es s m := by
  change (KoreAML.inhOf (KoreAML.Cons.sortP (c.sortName s))).interpret (stdI_T c es T) e m ↔ _
  rw [KoreAML.interp_inhOf_of (sort_name hn (List.mem_range.mpr hs) e), inh_srt]

theorem inSort_val {s : Srt} {m : Elem} (h : inSort c es s m) : ∃ v, m = .val v ∧ sortOf c es v = some s := by
  cases m with
  | val v => exact ⟨v, rfl, h⟩
  | srt _ => exact h.elim
  | app _ _ => exact h.elim

theorem sortGuard_iff {x : EVar} {e : Valuation Elem} {m : Elem} :
    (KoreAML.sortGuard x).interpret (stdI_T c es T) e m ↔ ∃ s ∈ kernelSorts c, e.evalEvar x = .srt s := by
  unfold KoreAML.sortGuard
  rw [KoreAML.interp_member defOK_std, KoreAML.interp_sortsDomain, isSort_iff]

theorem inhOf_evar {x : EVar} {e : Valuation Elem} {s : Srt} (hx : e.evalEvar x = .srt s) (m : Elem) :
    (KoreAML.inhOf (.evar x)).interpret (stdI_T c es T) e m ↔ inSort c es s m := by
  rw [KoreAML.interp_inhOf_of (σ := .srt s) (fun a => by rw [KoreAML.interp_evar, hx]), inh_srt]

theorem ceilE_iff (s s' : Srt) (x m : Elem) : KoreAML.CeilE (stdI_T c es T) (.srt s) (.srt s') x m ↔ inSort c es s' m := by
  constructor
  · rintro ⟨a, ⟨a', ⟨h0, h0s, h1⟩, h2⟩, h3⟩
    have h0' : h0 = .app .ceil [] := h0s
    subst h0'
    have h1' : a' = .app .ceil [.srt s] := h1
    subst h1'
    have h2' : a = .app .ceil [.srt s, .srt s'] := h2
    subst h2'
    exact h3
  · intro hm
    exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, hm⟩

theorem sat_ceilDef : stdI_T c es T ⊧ᴵ KoreAML.ceilDefItem.pat := by
  intro e m
  unfold KoreAML.ceilDefItem
  dsimp only
  refine ConsEntail.guarded_intro (fun hg => ?_)
  obtain ⟨s, -, hs⟩ := sortGuard_iff.mp (hg _ (List.mem_cons_self ..))
  obtain ⟨s', -, hs'⟩ := sortGuard_iff.mp (hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [KoreAML.interp_equal defOK_std]
  intro a
  rw [inhOf_evar hs', KoreAML.interp_sCeil_raw]
  constructor
  · rintro ⟨σ, σ', x, h1, h2, -, h4⟩
    rw [KoreAML.interp_evar, hs] at h1
    rw [KoreAML.interp_evar, hs'] at h2
    subst h1 h2
    exact (ceilE_iff s s' x a).mp h4
  · intro ha
    exact ⟨.srt s, .srt s', e.evalEvar ⟨3⟩, by rw [KoreAML.interp_evar, hs], by rw [KoreAML.interp_evar, hs'],
      rfl, (ceilE_iff s s' _ a).mpr ha⟩

theorem inj_sing (hn : NamesApartK c) {a s : Srt} (ha : a ∈ kernelSorts c) (hs : s ∈ kernelSorts c)
    {ρ : Valuation Elem} {φ : KoreAML.P} {v : GroundTerm}
    (hx : ∀ y, φ.interpret (stdI_T c es T) ρ y ↔ y = .val v) (m : Elem) :
    (KoreAML.appList (KoreAML.sym (.symbol "inj"))
      [KoreAML.Cons.sortP (c.sortName a), KoreAML.Cons.sortP (c.sortName s), φ]).interpret (stdI_T c es T) ρ m ↔
      m = .val (embed c es a s v) := by
  rw [interp_injApp]
  simp only [hx, exists_eq_left, gs_inj hn ha hs]

theorem sat_coh (H : Admitted c es) (h : HypModelCore c es) {a b d : Srt}
    (ab : (a,b) ∈ c.subsorts) (bd : (b,d) ∈ c.subsorts) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.cohItem (c.sortName a) (c.sortName b) (c.sortName d)).pat := by
  have hn := h.namesK
  obtain ⟨ha,hb⟩ := h.subSorts ab
  have hd := (h.subSorts bd).2
  intro ρ m
  unfold KoreAML.Cons.cohItem
  dsimp only
  apply ConsEntail.guarded_intro
  intro g
  have hv := (KoreAML.interp_member defOK_std).mp (g _ (.head _))
  obtain ⟨v,eq,hs⟩ := (inS_iff hn (List.mem_range.mpr ha) _).mp ((Faithful.inS_iff ρ).mp hv)
  have hx (m) : (Pattern.evar ⟨1⟩ : KoreAML.P).interpret (stdI_T c es T) ρ m ↔ m = .val v := by
    rw [KoreAML.interp_evar, eq]
  apply (KoreAML.interp_equal defOK_std).mpr
  intro z
  rw [inj_sing hn (List.mem_range.mpr hb) (List.mem_range.mpr hd)
    (inj_sing hn (List.mem_range.mpr ha) (List.mem_range.mpr hb) hx),
    inj_sing hn (List.mem_range.mpr ha) (List.mem_range.mpr hd) hx,
    (value_laws H h.trans).2 (OvlLaws.le_of_mem ab) (OvlLaws.le_of_mem bd) hs]

theorem symE_vals (h : HypModelCore c es) {k : CtorSig} (mem : k ∈ kernelSyms c)
    {vs : List GroundTerm} (len : vs.length = k.args.length) (m : Elem) :
    SymE (stdI_T c es T) (c.symName k.name) (vs.map Elem.val) m ↔ result c es k vs m :=
  AtT.symE_vals_with (J := stdI_T c es T) (res := result c es) (fun _ _ _ _ => Iff.rfl)
    rfl h.namesK mem len m

private theorem symE_param2 (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params)
    (hl : k.sig.args.length = 2) (a b : GroundTerm) (m : Elem) :
    SymE (stdI_T c es T) (c.symName k.sig.name) [.val a, .val b] m ↔
      ∃ v, m = .val v ∧ paramVal c es k.sig.name [a,b] = some v := by
  have kinds := h.kinds
  simp only [kindsApart, Bool.and_eq_true, List.all_eq_true] at kinds
  have ks : c.isCtor k.sig.name = false ∧ isHook k.sig.name = false := by simpa using kinds.2 k hk
  obtain ⟨hc,hh⟩ := ks
  have existsP : (c.lookupParam k.sig.name).isSome = true := by
    rw [Semantics.lookupParam_eq, List.find?_isSome]
    exact ⟨k,hk,by simp⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp existsP
  rw [show [.val a, .val b] = [a,b].map Elem.val from rfl, symE_vals h (kernel_param hk) (by simp [hl])]
  simp only [result, hc, hh, hp, Bool.false_eq_true, ite_false, paramVal, Option.bind_eq_bind, Option.bind_some,
    Option.filter_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨v, hv, hs, rfl⟩
    exact ⟨v,rfl,hv,hs⟩
  · rintro ⟨v,rfl,hv,hs⟩
    exact ⟨v,hv,hs,rfl⟩

private theorem tr_apL (tbl : KoreAML.VarTable) (f : String) (ps : List Kore.Pattern) :
    KoreAML.tr ⟨tbl, []⟩ (KoreAML.ap f ps) =
      KoreAML.appList (KoreAML.sym (.symbol f)) (ps.map (KoreAML.tr ⟨tbl, []⟩)) := by
  unfold KoreAML.ap
  rw [KoreAML.tr_app0, trArgs_appList]

theorem law_guards (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params) {P : Kore.Pattern}
    {tbl : KoreAML.VarTable} {e : Valuation Elem} {m : Elem}
    (hgs : (KoreAML.conjList ((([KoreAML.Rv].map KoreAML.sortVarKey) ++ KoreAML.freeOf [] P).eraseDups.map
      (KoreAML.guardOf tbl))).interpret (stdI_T c es T) e m) :
    KoreAML.IsSort (stdI_T c es T) (e.evalEvar (tbl.ev (.sortVar "R"))) ∧
    ∀ n, KoreAML.VarKey.evar n (KoreAML.srt (c.sortName k.sig.result)) ∈ KoreAML.freeOf [] P →
      ∃ v, e.evalEvar (tbl.ev (.evar n (KoreAML.srt (c.sortName k.sig.result)))) = .val v ∧
        sortOf c es v = some k.sig.result := by
  have hks : k.sig ∈ kernelSyms c :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)))
  have hres := h.symSorts hks _ (List.mem_cons_self ..)
  have hguard : ∀ k' ∈ (([KoreAML.Rv].map KoreAML.sortVarKey) ++ KoreAML.freeOf [] P).eraseDups,
      (KoreAML.guardOf tbl k').interpret (stdI_T c es T) e m := fun k' hk' =>
    conjList_mem hgs _ (List.mem_map.mpr ⟨k', hk', rfl⟩)
  refine ⟨?_, fun n hn => ?_⟩
  · have := hguard (.sortVar "R") (List.mem_eraseDups.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨KoreAML.Rv, List.mem_singleton_self _, rfl⟩)))
    obtain ⟨s, hs, he⟩ := sortGuard_iff.mp this
    rw [he]; exact (isSort_iff _).mpr ⟨s, hs, rfl⟩
  · have hg := hguard _ (List.mem_eraseDups.mpr (List.mem_append_right _ hn))
    rw [KoreAML.interp_guard_evar defOK_std, trSort_srt] at hg
    exact inSort_val ((inhOf_sort h.namesK hres e _).mp hg)

/-- A variable read at its value. -/
theorem ev_read {tbl : KoreAML.VarTable} {e : Valuation Elem} {n : String} {s : Kore.KSort} {v : GroundTerm}
    (hv : e.evalEvar (tbl.ev (.evar n s)) = .val v) (m : Elem) :
    (KoreAML.tr ⟨tbl, []⟩ (KoreAML.ev n s)).interpret (stdI_T c es T) e m ↔ m = .val v := by
  unfold KoreAML.ev
  rw [KoreAML.tr, KoreAML.interp_evar]
  exact Iff.of_eq (congrArg (m = ·) hv)

/-- The two sides of the associativity sentence at values: `f(f(a, b), d)` is the value
`paramVal` gives `f(a, b)` and then that with d. -/
theorem symE_param2_bind (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params) (hl : k.sig.args.length = 2)
    (a b d : GroundTerm) (m : Elem) :
    (∃ y, SymE (stdI_T c es T) (c.symName k.sig.name) [Elem.val a, Elem.val b] y ∧
      SymE (stdI_T c es T) (c.symName k.sig.name) [y, Elem.val d] m) ↔
      ∃ w, m = .val w ∧ (paramVal c es k.sig.name [a, b]).bind (fun ab => paramVal c es k.sig.name [ab, d]) = some w := by
  constructor
  · rintro ⟨y, hy, hy2⟩
    obtain ⟨v, rfl, hv⟩ := (symE_param2 h hk hl a b y).mp hy
    obtain ⟨w, rfl, hw⟩ := (symE_param2 h hk hl v d m).mp hy2
    exact ⟨w, rfl, by simp [hv, hw]⟩
  · rintro ⟨w, rfl, hw⟩
    cases hv : paramVal c es k.sig.name [a, b] with
    | none => simp [hv] at hw
    | some v =>
      simp only [hv, Option.bind_some] at hw
      exact ⟨.val v, (symE_param2 h hk hl a b _).mpr ⟨v, rfl, hv⟩, (symE_param2 h hk hl v d _).mpr ⟨w, rfl, hw⟩⟩

/-- `sat_assocItem` at the transition `T`. -/
theorem sat_assocItem (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params)
    (hb : k.sig.args = [k.sig.result, k.sig.result]) (ha : OpenAssoc c es k.sig.name k.sig.result) :
    stdI_T c es T ⊧ᴵ (KoreAML.trAxiom [] [] ⟨0, "kernel", assocAxK c k⟩).pat := by
  have hn := h.namesK
  have hks : k.sig ∈ kernelSyms c :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)))
  have hres := h.symSorts hks _ (List.mem_cons_self ..)
  have hl : k.sig.args.length = 2 := by rw [hb]; rfl
  intro e m
  unfold KoreAML.trAxiom
  dsimp only
  generalize hP : (assocAxK c k).pattern = P
  have hsortP : KoreAML.sortOf [] P = some KoreAML.R := by rw [← hP]; rfl
  simp only [hsortP]
  rw [interpret_impl]
  intro hgs
  have hsv : (assocAxK c k).sortVars = [KoreAML.Rv] := rfl
  rw [hsv] at hgs ⊢
  generalize htb : KoreAML.tableOf [KoreAML.Rv] P = tbl at hgs ⊢
  let S := KoreAML.srt (c.sortName k.sig.result)
  let f := c.symName k.sig.name
  have hPeq : P = .equals S KoreAML.R
      (KoreAML.ap f [KoreAML.ap f [KoreAML.ev "K1" S, KoreAML.ev "K2" S], KoreAML.ev "K3" S])
      (KoreAML.ap f [KoreAML.ev "K1" S, KoreAML.ap f [KoreAML.ev "K2" S, KoreAML.ev "K3" S]]) := by
    rw [← hP]; rfl
  have hfree : KoreAML.freeOf [] P = [.evar "K1" S, .evar "K2" S, .evar "K3" S,
      .evar "K1" S, .evar "K2" S, .evar "K3" S] := by rw [hPeq]; rfl
  obtain ⟨hRs, hval⟩ := law_guards h hk hgs
  obtain ⟨a, hea, hsa⟩ := hval "K1" (by rw [hfree]; simp [S])
  obtain ⟨b, heb, hsb⟩ := hval "K2" (by rw [hfree]; simp [S])
  obtain ⟨d, hed, hsd⟩ := hval "K3" (by rw [hfree]; simp [S])
  have hSres : ∀ x, (KoreAML.trSort tbl S).interpret (stdI_T c es T) e x ↔ x = .srt k.sig.result := fun x => by
    rw [trSort_srt]; exact sort_name hn (List.mem_range.mpr hres) e x
  have hRr : ∀ x, (KoreAML.trSort tbl KoreAML.R).interpret (stdI_T c es T) e x ↔ x = e.evalEvar (tbl.ev (.sortVar "R")) :=
    fun x => by rw [trSort_R, KoreAML.interp_evar]
  have hresS : KoreAML.IsSort (stdI_T c es T) (.srt k.sig.result) := (isSort_iff _).mpr ⟨_, List.mem_range.mpr hres, rfl⟩
  have hsorts : sortsOf c es [a, b, d] = some [k.sig.result, k.sig.result, k.sig.result] :=
    by simp only [sortsOf,hsa,hsb,hsd]
  rw [KoreAML.interp_equal defOK_std]
  intro x
  rw [hPeq, KoreAML.tr, KoreAML.interp_sEquals defOK_std sat_ceilDef hSres hRr hresS hRs,
    KoreAML.interp_inhOf_of hRr]
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun y _ => ?_⟩⟩
  simp only [tr_apL, List.map_cons, List.map_nil]
  rw [interp_symL _ (ev_read hea) (ev_read heb) (ev_read hed), interp_symR _ (ev_read hea) (ev_read heb) (ev_read hed),
    symE_param2_bind h hk hl, ha a b d hsorts]
  constructor
  · rintro ⟨w, rfl, hw⟩
    cases hv : paramVal c es k.sig.name [b, d] with
    | none => simp [hv] at hw
    | some v =>
      simp only [hv, Option.bind_some] at hw
      exact ⟨.val v, (symE_param2 h hk hl b d _).mpr ⟨v, rfl, hv⟩, (symE_param2 h hk hl a v _).mpr ⟨w, rfl, hw⟩⟩
  · rintro ⟨z, hz, hz2⟩
    obtain ⟨v, rfl, hv⟩ := (symE_param2 h hk hl b d z).mp hz
    obtain ⟨w, rfl, hw⟩ := (symE_param2 h hk hl a v y).mp hz2
    exact ⟨w, rfl, by simp [hv, hw]⟩

/-- `sat_idemItem` at the transition `T`. -/
theorem sat_idemItem (h : HypModelCore c es) {k : ParamSig} (hk : k ∈ c.params)
    (hb : k.sig.args = [k.sig.result, k.sig.result]) (hi : OpenIdem c es k.sig.name k.sig.result) :
    stdI_T c es T ⊧ᴵ (KoreAML.trAxiom [] [] ⟨0, "kernel", idemAxK c k⟩).pat := by
  have hn := h.namesK
  have hks : k.sig ∈ kernelSyms c :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)))
  have hres := h.symSorts hks _ (List.mem_cons_self ..)
  have hl : k.sig.args.length = 2 := by rw [hb]; rfl
  intro e m
  unfold KoreAML.trAxiom
  dsimp only
  generalize hP : (idemAxK c k).pattern = P
  have hsortP : KoreAML.sortOf [] P = some KoreAML.R := by rw [← hP]; rfl
  simp only [hsortP]
  rw [interpret_impl]
  intro hgs
  have hsv : (idemAxK c k).sortVars = [KoreAML.Rv] := rfl
  rw [hsv] at hgs ⊢
  generalize htb : KoreAML.tableOf [KoreAML.Rv] P = tbl at hgs ⊢
  let S := KoreAML.srt (c.sortName k.sig.result)
  have hPeq : P = .equals S KoreAML.R
      (KoreAML.ap (c.symName k.sig.name) [KoreAML.ev "K" S, KoreAML.ev "K" S]) (KoreAML.ev "K" S) := by
    rw [← hP]; rfl
  have hfree : KoreAML.freeOf [] P = [.evar "K" S, .evar "K" S, .evar "K" S] := by rw [hPeq]; rfl
  obtain ⟨hRs, hval⟩ := law_guards h hk hgs
  obtain ⟨a, hea, hsa⟩ := hval "K" (by rw [hfree]; simp [S])
  have hSres : ∀ x, (KoreAML.trSort tbl S).interpret (stdI_T c es T) e x ↔ x = .srt k.sig.result := fun x => by
    rw [trSort_srt]; exact sort_name hn (List.mem_range.mpr hres) e x
  have hRr : ∀ x, (KoreAML.trSort tbl KoreAML.R).interpret (stdI_T c es T) e x ↔ x = e.evalEvar (tbl.ev (.sortVar "R")) :=
    fun x => by rw [trSort_R, KoreAML.interp_evar]
  have hresS : KoreAML.IsSort (stdI_T c es T) (.srt k.sig.result) := (isSort_iff _).mpr ⟨_, List.mem_range.mpr hres, rfl⟩
  rw [KoreAML.interp_equal defOK_std]
  intro x
  rw [hPeq, KoreAML.tr, KoreAML.interp_sEquals defOK_std sat_ceilDef hSres hRr hresS hRs,
    KoreAML.interp_inhOf_of hRr]
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun y _ => ?_⟩⟩
  simp only [tr_apL, List.map_cons, List.map_nil]
  rw [interp_symList _ _ [Elem.val a, Elem.val a] (.cons (ev_read hea) (.cons (ev_read hea) .nil)) y,
    symE_param2 h hk hl, hi a hsa, ev_read hea]
  constructor
  · rintro ⟨w, rfl, hw⟩; cases hw; rfl
  · rintro rfl; exact ⟨a, rfl, rfl⟩

end KCore.Faithful.Model.Witnessed
