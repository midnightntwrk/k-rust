import KcoreSpec.SchemaObligations

/-! From the sort declaration to the singleton and apartness families of ΓDomains.
The check ranges over the possible constructors of ground values, independently of which
literals occur in the text. It also applies to a user sort with a registry carrier. -/

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful KoreAML

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics} {s : Srt}

/-- The only ground terms sorted at `s` are domain values. -/
def onlyDomainValues (c : Semantics) (s : Srt) : Bool :=
  c.ctorSigs.all (·.result != s) && c.ovlSigs.all (·.result != s) &&
    c.subsorts.all (·.2 != s) && c.params.all (fun p => !(p.raw && p.sig.result == s)) &&
    (c.collOf s).isNone

theorem dv_of_onlyDomainValues {v : GroundTerm} (h : onlyDomainValues c s = true)
    (hv : c.sortOf v = some s) : ∃ l, v = .dv s l ∧ dvOK c.lib s l = true := by
  simp only [onlyDomainValues, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨hct, hov⟩, hsub⟩, hpr⟩, hcoll⟩ := h
  cases v with
  | ctor f ts =>
    rcases c.sortOf_ctor_iff.mp hv with ⟨sig, hk, _, rfl⟩ | ⟨_, o, ho, _, _, rfl⟩ |
      ⟨_, _, p, hp, _, _, rfl⟩
    · exact (hct _ (lookupSig_spec hk).1 rfl).elim
    · exact (hov _ (List.mem_map_of_mem (f := (·.sig)) (List.mem_of_find?_eq_some ho)) rfl).elim
    · obtain ⟨hm, hr, _, _⟩ := c.lookupOpen_spec hp
      simpa [hr] using hpr p hm
  | inj a b t =>
    obtain ⟨hab, _, _, rfl⟩ := OvlLaws.sortOf_inj_iff.mp hv
    exact (hsub _ hab rfl).elim
  | dv t l =>
    obtain ⟨hl, rfl⟩ := sortOf_dv.mp hv
    exact ⟨_, rfl, hl⟩
  | map t es => obtain ⟨rfl, hk⟩ := sortOf_map_sort hv; rw [hcoll] at hk; cases hk
  | list t es => obtain ⟨rfl, hk⟩ := sortOf_list_sort hv; rw [hcoll] at hk; cases hk
  | set t es => obtain ⟨rfl, hk⟩ := sortOf_set_sort hv; rw [hcoll] at hk; cases hk

/-- Every value can be used as a typed literal of this scalar carrier in a hook sentence. -/
def scalarValueShape (c : Semantics) (s : Srt) : Bool :=
  let t := c.lib.carrier s
  onlyDomainValues c s && Spec.litSorts.contains t &&
    (t == Srt.string || !c.lib.tokenSorts.contains t) &&
    (t == Srt.string || t == Srt.bytes || !c.lib.byteSorts.contains t)

theorem literal_of_scalarValueShape {v : GroundTerm} (h : scalarValueShape c s = true)
    (hv : c.sortOf v = some s) : ∃ l, v = .dv s l ∧ Spec.litOf (c.lib.carrier s) l = true := by
  simp only [scalarValueShape, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hshape, ht⟩, htok⟩, hbyte⟩ := h
  obtain ⟨l, rfl, hl⟩ := dv_of_onlyDomainValues hshape hv
  refine ⟨_, rfl, ?_⟩
  cases l with
  | int _ | bool _ | float _ _ _ => exact hl
  | tok t =>
    simp only [dvOK, Spec.litOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at htok hbyte
    rcases hl with ((he | he) | ⟨hm, -⟩) | ⟨he | hm, hb⟩
    · rw [he] at ht
      exact absurd ht (by decide)
    · exact Or.inl he
    · rcases htok with he | hn
      · exact Or.inl he
      · exact (Bool.noConfusion (hm.symm.trans hn))
    · exact Or.inr ⟨he, hb⟩
    · rcases hbyte with (he | he) | hn
      · exact Or.inl he
      · exact Or.inr ⟨he, hb⟩
      · exact (Bool.noConfusion (hm.symm.trans hn))

private theorem int_literal {l : Lit} (h : Spec.litOf Srt.int l = true) : ∃ i, l = .int i := by
  cases l <;> first | exact ⟨_, rfl⟩ | exact Bool.noConfusion (show false = true from h)

private theorem bool_literal {l : Lit} (h : Spec.litOf Srt.bool l = true) : ∃ b, l = .bool b := by
  cases l <;> first | exact ⟨_, rfl⟩ | exact Bool.noConfusion (show false = true from h)

private theorem string_literal {l : Lit} (h : Spec.litOf Srt.string l = true) : ∃ t, l = .tok t := by
  cases l <;> first | exact ⟨_, rfl⟩ | exact Bool.noConfusion (show false = true from h)

/-- kk:t405-hook-attribute [ruling.kore] (3) states singletonhood and apartness for the
literals of this carrier at the declared sort. -/
def statedValueSort (k : Kore.Definition) (c : Semantics) (s : Srt) : Bool :=
  let t := c.lib.carrier s
  let S := srtOf c s
  scalarValueShape c s && (
    (t == Srt.int && (Spec.intSorts k).any (fun T => decide (T = S))) ||
    (t == Srt.bool && (Spec.hookedSorts k "BOOL.Bool").any (fun T => decide (T = S))) ||
    (t == Srt.string && (Spec.hookedSorts k "STRING.String").any (fun T => decide (T = S))))

/-- Both value families of ΓDomains, at every ground value of the checked sort. -/
theorem values_of_statedValueSort (h : statedValueSort k c s = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    (∀ v, c.sortOf v = some s →
      I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c v ≡ .evar ⟨1⟩)) ∧
    (∀ v w, c.sortOf v = some s → c.sortOf w = some s → GroundTerm.cmp v w ≠ .eq →
      I ⊧ᴵ ∼(KCore.den c v ⋀ KCore.den c w)) := by
  simp only [statedValueSort, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, exists_eq_right] at h
  obtain ⟨hshape, hsort⟩ := h
  constructor
  · intro v hv
    obtain ⟨l, rfl, hl⟩ := literal_of_scalarValueShape hshape hv
    apply value_of_domainLiteral _ hI
    rcases hsort with (⟨ht, hs⟩ | ⟨ht, hs⟩) | ⟨_, hs⟩
    · refine .inl ⟨hs, ?_⟩
      obtain ⟨i, rfl⟩ := int_literal (ht ▸ hl)
      simp [Lit.text]
    · obtain ⟨b, rfl⟩ := bool_literal (ht ▸ hl)
      exact .inr (.inr ⟨hs, by cases b <;> decide⟩)
    · exact .inr (.inl hs)
  · intro v w hv hw hne
    obtain ⟨l, rfl, hl⟩ := literal_of_scalarValueShape hshape hv
    obtain ⟨r, rfl, hr⟩ := literal_of_scalarValueShape hshape hw
    have ne : l ≠ r := by rintro rfl; exact hne (GroundTerm.cmp_refl _)
    apply distinct_of_domainLiterals _ hI
    rcases hsort with (⟨ht, hs⟩ | ⟨ht, hs⟩) | ⟨ht, hs⟩
    · refine .inl ⟨hs, ?_⟩
      obtain ⟨i, rfl⟩ := int_literal (ht ▸ hl)
      obtain ⟨j, rfl⟩ := int_literal (ht ▸ hr)
      exact ⟨i, j, intTok?_intRepr i, intTok?_intRepr j, fun e => ne (e ▸ rfl)⟩
    · obtain ⟨a, rfl⟩ := bool_literal (ht ▸ hl)
      obtain ⟨b, rfl⟩ := bool_literal (ht ▸ hr)
      refine .inr (.inr ⟨hs, ?_⟩)
      cases a <;> cases b <;> first | exact (ne rfl).elim | decide
    · obtain ⟨a, rfl⟩ := string_literal (ht ▸ hl)
      obtain ⟨b, rfl⟩ := string_literal (ht ▸ hr)
      exact .inr (.inl ⟨hs, fun e => ne (congrArg Lit.tok e)⟩)

end KCore.TieCheck
