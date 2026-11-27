import KcoreSpec.SchemaDomainHooks

/-! Sufficient checks for the original four disjuncts of `SchemaDomains`.
All ownership tests use the names already selected by the tie. -/

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful KoreAML

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics}

private abbrev sortOwn (k : Kore.Definition) (c : Semantics) :=
  DetachedB.sOK c (detSorts k) (detSyms k)

private abbrev symbolOwn (k : Kore.Definition) (c : Semantics) :=
  DetachedB.kOK c (detSorts k) (detSyms k)

private abbrev headOwn (k : Kore.Definition) (c : Semantics) :=
  DetachedB.appOK c (detSorts k) (detSyms k)

/-- A graph can be own only if the head and its explicit sort arguments are own. -/
private theorem ownHead {f : KCore.Sym} {ps : List Kore.Pattern} {rhs : P}
    (h : own k c (KoreAML.den (symApp c f ps) ≡ rhs) = true) : headOwn k c f = true := by
  obtain ⟨head, xs, _, hw⟩ := symApp_head c f
  unfold own at h
  rw [DetachedB.clean_eq, KoreAML.den, hw, tr_instApp, trArgs_appList,
    DetachedB.clean_appList, instHeadP_appList_irs, DetachedB.clean_appList] at h
  change DetachedB.appOK _ _ _ _ = true
  rw [DetachedB.appOK_of_symApp _ _ _ hw]
  simpa only [sym, DetachedB.clean_symbol, List.all_map, Function.comp_def, DetachedB.clean_sortP]
    using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- A detached sort need not occur in the rendering of a value of that sort.
In particular a collection renders as its unit, element or concatenation.
Check the heads of all such renderings before eliminating a distinctness item. -/
private def valuesMentionDetached (k : Kore.Definition) (c : Semantics) (s : Srt) : Bool :=
  !sortOwn k c s &&
    (c.ctorSigs ++ c.ovlSigs ++ (c.params.filter (·.raw)).map (·.sig)).all
      (fun d => d.result != s || !symbolOwn k c d.name) &&
    (c.collOf s).all (fun d =>
      !symbolOwn k c d.unit && !symbolOwn k c d.elem && !symbolOwn k c d.concat)

private theorem nonOwnValue {v : GroundTerm} {s : Srt} (hv : c.sortOf v = some s)
    (h : valuesMentionDetached k c s = true) : own k c (KCore.den c v) = false := by
  simp only [valuesMentionDetached, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hs, hct⟩, hcoll⟩ := h
  unfold own
  cases v with
  | dv t l =>
    obtain ⟨_, rfl⟩ := sortOf_dv.mp hv
    unfold KCore.den KoreAML.den
    rw [GroundTerm.kore, tr_dv]
    simpa [sortOwn, DetachedB.sOK, Cons.sortP, sym, DetachedB.isName] using hs
  | inj a b t =>
    obtain ⟨_, _, _, rfl⟩ := sortOf_inj.mp hv
    rw [den_inj, DetachedB.clean_appList]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    simp only [Cons.sortP, sym, DetachedB.clean_symbol]
    change (_ && (_ && (sortOwn k c s && _))) = false
    rw [hs]; simp
  | ctor f ts =>
    have miss (d : CtorSig)
        (hd : d ∈ c.ctorSigs ++ c.ovlSigs ++ (c.params.filter (·.raw)).map (·.sig))
        (hr : d.result = s) (hn : d.name = f) : symbolOwn k c f = false := by
      simpa [hr, hn] using List.all_eq_true.mp hct d hd
    have hm : symbolOwn k c f = false := by
      rcases c.sortOf_ctor_iff.mp hv with ⟨d, hd, _, rfl⟩ | ⟨_, o, ho, _, _, rfl⟩ | ⟨_, _, p, hp, _, _, rfl⟩
      · exact miss _ (List.mem_append_left _ (List.mem_append_left _ (lookupSig_spec hd).1)) rfl (lookupSig_spec hd).2
      · exact miss _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
          (f := (·.sig)) (List.mem_of_find?_eq_some ho)))) rfl (by simpa using List.find?_some ho)
      · obtain ⟨hp, hr, hn, _⟩ := c.lookupOpen_spec hp
        exact miss _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, hr⟩))) rfl hn
    rw [den_ctor, trArgs_appList, DetachedB.clean_appList]
    simp only [sym, DetachedB.clean_symbol]
    change (symbolOwn k c f && _) = false
    rw [hm]; rfl
  | map t es | list t es | set t es =>
    obtain ⟨rfl, hex⟩ := (by first | exact sortOf_map_sort hv | exact sortOf_list_sort hv |
      exact sortOf_set_sort hv : s = t ∧ (c.collOf t).isSome = true)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hex
    rw [hd] at hcoll
    change ((!symbolOwn k c d.unit && !symbolOwn k c d.elem) && !symbolOwn k c d.concat) = true at hcoll
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcoll
    obtain ⟨⟨hu, he⟩, hc⟩ := hcoll
    unfold KCore.den
    rw [GroundTerm.kore, Semantics.collSig, hd]
    cases es with
    | nil =>
      first | rw [GroundTerm.koreEntries, DetachedB.clean_ap] | rw [GroundTerm.koreElems, DetachedB.clean_ap]
      change (symbolOwn k c d.unit && _) = false
      rw [hu]; rfl
    | cons e es =>
      cases es with
      | nil =>
        first | rw [GroundTerm.koreEntries, GroundTerm.koreEntry, DetachedB.clean_ap] |
          rw [GroundTerm.koreElems, DetachedB.clean_ap]
        change (symbolOwn k c d.elem && _) = false
        rw [he]; rfl
      | cons e' es =>
        first | rw [GroundTerm.koreEntries, DetachedB.clean_ap] | rw [GroundTerm.koreElems, DetachedB.clean_ap]
        · change (symbolOwn k c d.concat && _) = false
          rw [hc]; rfl
        · intro h; cases h

private def paramGraph (c : Semantics) (p : ParamSig) (vs : List GroundTerm) : P :=
  KoreAML.den (symApp c p.sig.name (GroundTerm.koreList c vs)) ≡
    match c.paramVal p.sig.name vs with | some v => KCore.den c v | none => ⊥

/-- The sorted conditional has both branch equations. A retained nullary parameter may
have an explicit equation for the actual answer.
The existence of an implementation alone says nothing about entailment. -/
private def parameterCovered (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) (p : ParamSig) : Bool :=
  !headOwn k c p.sig.name || (statedIteHead k c p && statedValueSort k c p.sig.result) ||
    p.sig.args.isEmpty &&
    (certify1 (textSentences Rs Cs k) (paramGraph c p []) ||
      match c.paramVal p.sig.name [] with
      | some (.dv s l) => literalGraphCheck Rs Cs k c p.sig.name [] s l
      | _ => false)

private theorem statedParameter {p : ParamSig} {vs : List GroundTerm}
    (h : parameterCovered Rs Cs k c p = true) (ha : c.sortsOf vs = some p.sig.args)
    (ho : own k c (paramGraph c p vs) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ paramGraph c p vs := by
  have hh := ownHead ho
  simp only [parameterCovered, hh, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.isEmpty_iff, Bool.or_eq_true] at h
  rcases h with ⟨hh, hs⟩ | h
  · exact graph_of_statedIte hh ha hI (values_of_statedValueSort hs hI).1
  rw [h.1] at ha
  obtain rfl := EmptyInh.sortsOf_nil_of ha
  rcases h.2 with hf | hl
  · exact certify1_sound hf (sat_textSentences hI)
  · split at hl
    · next s l he =>
        unfold paramGraph
        rw [he]
        exact graph_of_literalGraphCheck (xs := []) hl hI
    · contradiction

/-- A finite sufficient condition for the whole schema.
A retained result sort requires a value proof. A distinctness pattern contains only the
two rendered values, so its coverage also checks how values of a detached sort render. -/
def schemaDomainsCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) : Bool :=
  let stated := statedValueSort k c
  (List.range (nRegSorts + c.sortNames.length)).all (fun s => !sortOwn k c s || stated s) &&
  (distinctSorts c).all (fun s => stated s || valuesMentionDetached k c s) &&
  hookSigs.all (fun sig => !headOwn k c sig.name || statedScalarHook Rs Cs k c sig) &&
  c.params.all (parameterCovered Rs Cs k c)

/-- Every model of the selected text theory satisfies every own item of the original
domains schema when its four families are covered. `coreOK` supplies sort numbering. -/
theorem schemaDomains_of_check (hc : c.coreOK = true) (h : schemaDomainsCheck Rs Cs k c = true) :
    SchemaDomains Rs Cs Hs k c := by
  simp only [schemaDomainsCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hval, hap⟩, hh⟩, hp⟩ := h
  intro M _ I hI φ hφ hclean
  have ho := own_of_clean hclean
  obtain ⟨⟨hφ, hnj⟩, -⟩ := hφ
  rcases hφ with ⟨sig, vs, r, hsig, hvs, hr, hn, rfl⟩ | ⟨p, vs, hmem, hvs, rfl⟩ |
    ⟨v, s, hv, rfl⟩ | ⟨v, w, s, hs, hv, hw, hne, rfl⟩ | hj
  · have head := ownHead ho
    have stated : statedScalarHook Rs Cs k c sig = true := by simpa [head] using hh sig hsig
    cases r <;> exact graph_of_statedScalarHook hsig stated hvs hr hn hI
  · exact statedParameter (hp p hmem) hvs ho hI
  · have hs := sortOf_numbered_of (hypSound_of_core hc) (sortsNumbered_of_core hc) (Semantics.coreOK_ovls hc) hv
    rw [own, DetachedB.clean_sExists] at ho
    have hsort : sortOwn k c s = true := (Bool.and_eq_true_iff.mp ho).1
    have stated : statedValueSort k c s = true := by simpa [hsort] using hval s (List.mem_range.mpr hs)
    exact (values_of_statedValueSort stated hI).1 v hv
  · rcases Bool.or_eq_true_iff.mp (hap s (List.contains_iff_mem.mp hs)) with stated | hd
    · exact (values_of_statedValueSort stated hI).2 _ _ hv hw hne
    · rw [own, DetachedB.clean_neg, DetachedB.clean_and] at ho
      exact (Bool.noConfusion ((Bool.and_eq_true_iff.mp ho).1.symm.trans (nonOwnValue hv hd)))
  · exact (hnj hj).elim

end KCore.TieCheck
