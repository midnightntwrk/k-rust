import KcoreSpec.CellModelPairs

/-! Every value at a constructor sort is in a generated branch of its written no-junk sentence. -/

set_option autoImplicit false
namespace KCore.Faithful.Model.Witnessed
open ML CellCollection Overload
open KCore.NamesApart (lib_sorts_lt lib_ok)

variable {c : Semantics} {es : List Row} {N : Srt} {T : GroundTerm → GroundTerm → Prop}

theorem consSorts_numbered (h : HypModelCore c es) {N : Srt} (hN : N ∈ consSorts c) :
    N < nRegSorts + c.sortNames.length := by
  have hreg : ∀ s, s < nRegSorts → s < nRegSorts + c.sortNames.length :=
    fun s hs => Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  have hown : ∀ s ∈ c.userSorts, s < nRegSorts + c.sortNames.length := by
    have hids := h.ids
    unfold Semantics.idsOK at hids
    simp only [Bool.and_eq_true, beq_iff_eq] at hids
    have he : c.ownSorts = _ := hids.1.1
    intro s hs
    by_cases hge : nRegSorts ≤ s
    · have hs' : s ∈ c.ownSorts := List.mem_filter.mpr ⟨hs, decide_eq_true hge⟩
      rw [he] at hs'
      exact (List.mem_range'_1.mp hs').2
    · exact hreg _ (Nat.lt_of_not_le hge)
  unfold consSorts at hN
  rcases List.mem_append.mp (List.mem_filter.mp hN).1 with h1 | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> exact hreg _ (by decide)
  · rw [mem_sortBy] at h1
    simp only [List.mem_append] at h1
    rcases h1 with h1 | h1
    · exact hown _ h1
    · unfold Semantics.libCtorSorts at h1
      exact hreg _ (lib_sorts_lt (lib_ok h.ids) _ (List.mem_filter.mp h1).1).1
private theorem ctor_cases {f : Sym} {ts : List GroundTerm} {s : Srt} :
    sortOf c es (.ctor f ts) = some s ↔
      (∃ k, lookupSig c.ctorSigs f = some k ∧ sortsOf c es ts = some k.args ∧ s = k.result) ∨
      (lookupSig c.ctorSigs f = none ∧ ∃ o, c.lookupOvl f = some o ∧ sortsOf c es ts = some o.sig.args ∧
        uncovered c es f ts = true ∧ s = o.sig.result) ∨
      (lookupSig c.ctorSigs f = none ∧ c.lookupOvl f = none ∧ ∃ k, c.lookupOpen f = some k ∧
        sortsOf c es ts = some k.sig.args ∧ c.keepsRaw f ts = true ∧ s = k.sig.result) := by
  constructor
  · intro h
    simp only [sortOf] at h
    split at h
    · rename_i k hk
      split at h
      · rename_i he; cases h; exact .inl ⟨k, hk, beq_iff_eq.mp he, rfl⟩
      · cases h
    · rename_i hk
      split at h
      · rename_i o ho
        split at h
        · rename_i he
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          cases h; exact .inr (.inl ⟨hk, o, ho, he.1, he.2, rfl⟩)
        · cases h
      · rename_i ho
        split at h
        · rename_i k hko
          split at h
          · rename_i he
            simp only [Bool.and_eq_true, beq_iff_eq] at he
            cases h; exact .inr (.inr ⟨hk, ho, k, hko, he.1, he.2, rfl⟩)
          · cases h
        · cases h
  · rintro (⟨k, hk, he, rfl⟩ | ⟨hk, o, ho, he, hu, rfl⟩ | ⟨hk, ho, k, hko, he, hkr, rfl⟩)
    · simp [sortOf, hk, he]
    · simp [sortOf, hk, ho, he, hu]
    · simp [sortOf, hk, ho, hko, he, hkr]

theorem gs_open (h : HypModelCore c es) {f : Sym} {ws : List GroundTerm} {kp : ParamSig}
    (hko : c.lookupOpen f = some kp) (hws : sortsOf c es ws = some kp.sig.args) (hkr : c.keepsRaw f ws = true)
    (hv : sortOf c es (.ctor f ws) = some kp.sig.result) (N : String) :
    GS (stdI_T c es T) N (Gen.toK c (.ctor kp.sig)) (ws.map Elem.val) (.val (.ctor f ws)) := by
  obtain ⟨hkp, hraw, hn, hreg⟩ := c.lookupOpen_spec hko
  subst hn
  have hlp := (Semantics.raw_lookup h.ids hkp hraw hreg).1
  have hi := (Semantics.raw_of_sortedOKClEx h.sound.1 hkp hraw).1
  have kinds := h.kinds
  simp only [kindsApart, Bool.and_eq_true, List.all_eq_true] at kinds
  obtain ⟨hc,hh⟩ : c.isCtor kp.sig.name = false ∧ isHook kp.sig.name = false := by simpa using kinds.2 kp hkp
  have hraw' : (c.hooks.app kp.sig.name ws).getD (.ctor kp.sig.name ws) = .ctor kp.sig.name ws := by
    unfold Semantics.keepsRaw at hkr
    cases ha : c.hooks.app kp.sig.name ws with
    | none => rfl
    | some w =>
      rw [ha] at hkr
      exact GroundTerm.cmp_eq _ _ (by simpa using hkr)
  obtain ⟨_,args⟩ := Args.of_sorted hws
  apply (symE_vals h (kernel_param hkp) args.length _).mpr
  simp only [result,hc,hh,hlp,Bool.false_eq_true,ite_false]
  exact ⟨_,by simp [paramAnswer,hi,hraw,hraw'],hv,rfl⟩

private theorem guarded_result {p : Bool} {a b : Srt} (h : (if p then some a else none) = some b) : a = b := by
  split at h <;> cases h
  rfl

theorem generator_of_value (H : Admitted c es) (h : HypModelCore c es) (hN : N ∈ consSorts c) {w}
    (hw : sortOf c es w = some N) : ∃ g ∈ c.gens N, ∃ vs, sortsOf c es vs = some g.argSorts ∧
      GS (stdI_T c es T) (c.sortName N) (Gen.toK c g) (vs.map Elem.val) (.val w) := by
  have hg := H.generators
  simp only [CellCollection.genWf, Bool.and_eq_true, List.all_eq_true] at hg
  have noColl : c.collOf N = none := Option.isNone_iff_eq_none.mp (hg.1.1.2 N hN).1.1.1.2
  cases w with
  | ctor f vs =>
    rcases ctor_cases.mp hw with ⟨k,hk,hvs,rfl⟩ | ⟨_,o,ho,hvs,hu,rfl⟩ | ⟨_,_,p,hp,hvs,hr,rfl⟩
    · obtain ⟨mem,rfl⟩ := lookupSig_spec hk
      have gm := gens_ctor mem
      have gf : Gen.ctor k ∈ (c.gens k.result).filter (!c.isOpenGen ·) := List.mem_filter.mpr ⟨gm,by simp [ctor_free H (.inl mem)]⟩
      refine ⟨_,gm,vs,hvs,((gs_gen (T := T) H h gf hvs (.inl (fnOvl_ctor_false (isOvl_of_ctorSigs mem)))).1 _).mpr ?_⟩
      exact congrArg Elem.val (ctor_value H h mem hvs).symm
    · obtain ⟨mem,rfl,_,_,_⟩ := OvlLaws.ovl_parts h.ovlOK ho
      obtain ⟨_,args⟩ := Args.of_sorted hvs
      have gmem := gens_of_ovl mem
      have gf : Gen.ctor o.sig ∈ (c.gens o.sig.result).filter (!c.isOpenGen ·) := List.mem_filter.mpr
        ⟨gmem,by simp [ctor_free H (.inr (List.mem_map_of_mem mem))]⟩
      have eq := value_raw H h.trans h.ovlHyp.fnFacts (gen_known h gf).1 args
        (terminal_of_uncovered H h.trans h.ovlHyp.fnFacts args hu)
      exact ⟨_,gmem,vs,hvs,((gs_gen (T := T) H h gf hvs (.inr hu)).1 _).mpr (congrArg Elem.val eq.symm)⟩
    · obtain ⟨mem,raw,_,_⟩ := c.lookupOpen_spec hp
      exact ⟨_,gens_open mem raw,vs,hvs,gs_open h hp hvs hr hw _⟩
  | inj a b x =>
    obtain ⟨edge,ht,hx,none,img,rfl⟩ := inj_iff.mp hw
    have eq := embed_at_ordinary H h.trans hx edge none ht img
    exact ⟨_,(List.mem_filter.mp (gensF_inj edge)).1,[x],by change sortsOf c es [x] = some [a]; simp only [sortsOf,hx],
      (gs_inj h.namesK (List.mem_range.mpr (h.subSorts edge).1) (List.mem_range.mpr (h.subSorts edge).2) x _).mpr
        (congrArg Elem.val eq.symm)⟩
  | dv s l =>
    simp only [sortOf] at hw
    split at hw <;> try contradiction
    cases hw
    rename_i ok
    rw [cons_no_literal H hN l] at ok
    contradiction
  | map s xs =>
    simp only [sortOf] at hw
    split at hw <;> try contradiction
    rename_i k lookup
    split at hw <;> try contradiction
    obtain rfl := guarded_result hw
    rw [noColl] at lookup
    contradiction
  | set s xs | list s xs =>
    simp only [sortOf] at hw
    split at hw <;> try contradiction
    rename_i k ss lookup _
    obtain rfl := guarded_result hw
    rw [noColl] at lookup
    contradiction

theorem sat_noJunk (H : Admitted c es) (h : HypModelCore c es) (hN : N ∈ consSorts c) :
    stdI_T c es T ⊧ᴵ (KoreAML.Cons.noJunkItem (c.sortName N) ((c.gens N).map (Gen.toK c))).pat := by
  apply ClosedEntail.noJunkItem_of defOK_std
  intro y hy
  obtain ⟨w,rfl,hw⟩ := (inS_iff h.namesK (List.mem_range.mpr (consSorts_numbered h hN)) _).mp hy
  obtain ⟨g,hg,vs,hs,gr⟩ := generator_of_value (T := T) H h hN hw
  refine ⟨_,List.mem_map_of_mem hg,_,?_,gr⟩
  rw [toK_argSorts]
  exact all2_map_left (fields_inS h.namesK (fun s mem => List.mem_range.mpr (gen_args_numbered h hg s mem)) hs)

end KCore.Faithful.Model.Witnessed
