import KcoreSpec.FnClauseApart
import KcoreSpec.Confined

/-! # Function determinism from clause results

A requires-only variable can change whether an equation applies. Once two matches
apply, agreement needs only the variables of the right side and the ensures.
-/

set_option autoImplicit false

namespace KCore.Det

open Exec

private theorem fixedAtArg {c : Semantics} {σ τ : Subst} {ps : List Term} {vs : List GroundTerm}
    (hm : PatVals c σ ps vs) (hm' : PatVals c τ ps vs) {i : Nat}
    (h : ps.any (Term.beq (.var i)) = true) : σ.lookup i = τ.lookup i := by
  obtain ⟨p, hp, eq⟩ := List.any_eq_true.mp h
  obtain ⟨_, hv, hw⟩ := patVals_pairs hm hm' (.var i) ((Term.beq_sound eq).symm ▸ hp)
  exact (PatVal.var_inv hv).trans (PatVal.var_inv hw).symm

/-- The variables read by the result of an ordinary clause. Its premise was
already established by both applications in `Coherent`. -/
def resultVars (cl : Clause) : List Nat :=
  varOccs cl.rhs ++ cl.ens.toList.flatMap varOccs

/-- An ordinary clause has match-independent results when each result variable
is a whole argument. Other variables may occur freely in its requires. -/
def resultFixed (cl : Clause) : Bool :=
  cl.exs.isEmpty && (resultVars cl).all fun i => cl.pats.any (Term.beq (.var i))

theorem resultFixed_sound {c : Semantics} {cl : Clause} (h : resultFixed cl = true) :
    MatchIndependent c cl := by
  simp only [resultFixed, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    List.any_eq_true] at h
  refine (matchIndependent_iff_noExs h.1).mpr ?_
  intro vs σ τ ha hb _ _ _ _ _
  have fixed (i : Nat) (hi : i ∈ resultVars cl) : σ.lookup i = τ.lookup i :=
    fixedAtArg ha.2.1 hb.2.1 (by simpa only [List.any_eq_true] using h.2 i hi)
  refine .inl ⟨h.1, h.1, rfl, rfl, fun i hi => fixed i (List.mem_append_left _ hi), ?_⟩
  intro t ht i hi
  apply fixed
  simp [resultVars, ht, hi]

/-- For an existential result the two matches range over the same instances
when each declared variable is either varied by the binder or fixed by an
argument. Check the scope of each term and predicate that an instance reads. -/
def instancesFixed (cl : Clause) : Bool :=
  !cl.exs.isEmpty &&
  (List.range cl.vars.length).all (fun i => cl.exsFree.contains i || cl.pats.any (Term.beq (.var i))) &&
  (resultVars cl ++ varOccsCond cl.vars.length cl.post).all (· < cl.vars.length)

private theorem instIs_eq_of_gives {c : Semantics} {cl : Clause} {σ : Subst} {r : Option GroundTerm}
    {v : GroundTerm} (hd : InstDet c cl σ) (hg : cl.Gives c σ v) (hi : InstIs c σ cl r) :
    r = some v := by
  obtain ⟨⟨b, hb, hu⟩, hd⟩ := hd
  have hpost : ¬ Holds c cl.vars.length σ cl.post false := fun h =>
    Bool.false_ne_true ((hu _ h).symm.trans (hu _ hg.2.2))
  rcases hd with ⟨t, w, ht, he, hw, hdet⟩ | hp | ⟨he, hdet⟩ | ⟨z, hz, hdet, hens, _⟩
  · exact (hw (hdet _ (self_mem_subterms _) _ _ he (hg.2.1 _ ht))).elim
  · exact (hpost hp).elim
  · cases hdet _ (self_mem_subterms _) _ _ he hg.1
  · cases hi with
    | gives hr _ _ => exact hdet _ (self_mem_subterms _) _ _ hr hg.1
    | fails _ hf =>
      cases hf with
      | ens ht he hw =>
        obtain ⟨hy, hd'⟩ := hens _ ht
        exact (hw (hd' _ (self_mem_subterms _) _ _ he hy)).elim
      | post hp => exact (hpost hp).elim
      | rhs he => cases hdet _ (self_mem_subterms _) _ _ he hz

private def instanceVars (cl : Clause) := resultVars cl ++ varOccsCond cl.vars.length cl.post

private theorem transferInstance {c : Semantics} {cl : Clause} {σ τ : Subst}
    (ha : ∀ i ∈ instanceVars cl, σ.lookup i = τ.lookup i) :
    (∀ v, cl.Gives c σ v → cl.Gives c τ v) ∧ (∀ r, InstIs c σ cl r → InstIs c τ cl r) := by
  have hr : ∀ i ∈ varOccs cl.rhs, σ.lookup i = τ.lookup i := fun i hi =>
    ha i (List.mem_append_left _ (List.mem_append_left _ hi))
  have he {t : Term} (ht : cl.ens = some t) : ∀ i ∈ varOccs t, σ.lookup i = τ.lookup i := by
    intro i hi
    apply ha
    simp [instanceVars, resultVars, ht, hi]
  have hp : ∀ i ∈ varOccsCond cl.vars.length cl.post, σ.lookup i = τ.lookup i :=
    fun i hi => ha i (List.mem_append_right _ hi)
  refine ⟨fun _ ⟨rhs, ens, post⟩ => ⟨EvalTerm.congr rhs hr, fun _ ht => EvalTerm.congr (ens _ ht) (he ht),
    post.congr_NI hp⟩, ?_⟩
  intro r h
  cases h with
  | gives rhs ens post => exact .gives (EvalTerm.congr rhs hr) (fun _ ht => EvalTerm.congr (ens _ ht) (he ht)) (post.congr_NI hp)
  | fails post h =>
    apply InstIs.fails (post.congr_NI hp)
    cases h with
    | ens ht ev hw => exact .ens ht (EvalTerm.congr ev (he ht)) hw
    | post post => exact .post (post.congr_NI hp)
    | rhs ev => exact .rhs (EvalTerm.congr ev hr)

/-- An instance at one match corresponds to an instance at the other. The
matches may differ outside the clause's variables, even off the binder. -/
private theorem correspondingInstance {c : Semantics} {cl : Clause} {σ τ ρ : Subst}
    (fixed : ∀ i < cl.vars.length, i ∉ cl.exsFree → σ.lookup i = τ.lookup i)
    (bound : ∀ i ∈ instanceVars cl, i < cl.vars.length)
    (off : AgreeOff cl.exsFree σ ρ) (ws : c.WellSorted cl.vars ρ) :
    ∃ υ, AgreeOff cl.exsFree τ υ ∧ c.WellSorted cl.vars υ ∧
      ∀ i ∈ instanceVars cl, ρ.lookup i = υ.lookup i := by
  refine ⟨mixSubst cl.vars.length ρ τ, ?_, ?_, ?_⟩
  · intro i hi
    rw [mixSubst_lookup]
    split
    · exact (off i hi).trans (fixed i ‹_› hi)
    · rfl
  · intro i s hs
    obtain ⟨v, hv, hvs⟩ := ws i s hs
    exact ⟨v, by simpa [mixSubst_lookup, (List.getElem?_eq_some_iff.mp hs).1] using hv, hvs⟩
  · intro i hi
    simp [mixSubst_lookup, bound i hi]

/-- Each existing existential result is unique, including the result `none`.
This proves self-coherence directly. Existence of a result at every deciding
match is a separate obligation of `MatchIndependent`. -/
theorem instancesFixed_sound {c : Semantics} {cl : Clause} (h : instancesFixed cl = true) :
    Coherent c cl cl := by
  simp only [instancesFixed, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, List.mem_range, decide_eq_true_eq] at h
  have hx : cl.exs ≠ [] := fun he => by have hh := h.1.1; rw [he] at hh; cases hh
  intro vs σ τ ha hb _ _ _ hid _
  have fixed : ∀ i < cl.vars.length, i ∉ cl.exsFree → σ.lookup i = τ.lookup i := fun i hi off =>
    fixedAtArg ha.2.1 hb.2.1 ((h.1.2 i hi).resolve_left off)
  refine .inr fun r r' hr hr' => ?_
  obtain ⟨_, hr⟩ := hr.resolve_left fun h => hx h.1
  obtain ⟨_, hr'⟩ := hr'.resolve_left fun h => hx h.1
  rcases hr with ⟨ρ, v, off, ws, gives, _, rfl⟩ | ⟨rfl, _, all⟩
  · obtain ⟨υ, off', ws', eq⟩ := correspondingInstance fixed h.2 off ws
    have agree (r' : Option GroundTerm) (hi : InstIs c υ cl r') : some v = r' :=
      (instIs_eq_of_gives (hid hx ρ off ws) gives
        ((transferInstance fun i hi => (eq i hi).symm).2 _ hi)).symm
    rcases hr' with ⟨_, _, _, _, _, all, rfl⟩ | ⟨rfl, _, all⟩ <;> exact agree _ (all υ off' ws')
  · rcases hr' with ⟨υ, v, off', ws', gives, _, rfl⟩ | ⟨rfl, _⟩
    · obtain ⟨ρ, off, ws, eq⟩ :=
        correspondingInstance (fun i hi hn => (fixed i hi hn).symm) h.2 off' ws'
      exact instIs_eq_of_gives (hid hx ρ off ws) ((transferInstance eq).1 _ gives) (all ρ off ws)
    · rfl


/-- A sort with neither a generator nor an admitted class of domain values.
Emptiness here is a statement about sorted ground terms. -/
def noGroundValues (c : Semantics) (s : Srt) : Bool :=
  c.litSort s && (s != Srt.int && s != Srt.bool && s != Srt.float &&
    s != Srt.string && s != Srt.bytes && s != Srt.kconfigVar)

theorem noGroundValues_sound {c : Semantics} {s : Srt} (h : noGroundValues c s = true)
    (v : GroundTerm) : c.sortOf v ≠ some s := by
  intro hv
  simp only [noGroundValues, Semantics.litSort, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hct, hov⟩, hsub⟩, hpr⟩, hcoll⟩, htok⟩, hbyte⟩, hcarr⟩, hs⟩ := h
  cases v with
  | ctor f ts =>
    rcases c.sortOf_ctor_iff.mp hv with ⟨k, hk, -, he⟩ | ⟨-, o, ho, -, -, he⟩ | ⟨-, -, k, hk, -, -, he⟩
    · exact hct k (lookupSig_spec hk).1 he.symm
    · exact hov o.sig (List.mem_map_of_mem (f := (·.sig)) (List.mem_of_find?_eq_some ho)) he.symm
    · obtain ⟨hm, hraw, -, -⟩ := c.lookupOpen_spec hk
      simpa [hraw, ← he] using hpr k hm
  | inj a b t =>
    obtain ⟨hab, -, -, rfl⟩ := OvlLaws.sortOf_inj_iff.mp hv
    exact hsub _ hab rfl
  | dv t l =>
    obtain ⟨hd, rfl⟩ := sortOf_dv.mp hv
    rw [dvOK_self (Lib.carrier_of_not _ (List.all_eq_true.mpr (fun k hk => by simpa using hcarr k hk))) l] at hd
    obtain ⟨⟨⟨⟨⟨hi, hb⟩, hf⟩, hs⟩, hy⟩, hk⟩ := hs
    cases l <;> simp only [beq_eq_false_iff_ne.mpr hi, beq_eq_false_iff_ne.mpr hb,
      beq_eq_false_iff_ne.mpr hf, beq_eq_false_iff_ne.mpr hs, beq_eq_false_iff_ne.mpr hy,
      beq_eq_false_iff_ne.mpr hk, htok, hbyte, Bool.false_or, Bool.false_and] at hd <;> cases hd
  | map _ _ => obtain ⟨rfl, hk⟩ := sortOf_map_sort hv; rw [Option.isNone_iff_eq_none.mp hcoll] at hk; cases hk
  | set _ _ => obtain ⟨rfl, hk⟩ := sortOf_set_sort hv; rw [Option.isNone_iff_eq_none.mp hcoll] at hk; cases hk
  | list _ _ => obtain ⟨rfl, hk⟩ := sortOf_list_sort hv; rw [Option.isNone_iff_eq_none.mp hcoll] at hk; cases hk

/-- An ordinary clause with a variable of an ungenerated sort admits no
well-sorted substitution, even when the variable occurs only on the right. -/
private theorem coherent_noGround {c : Semantics} {cl : Clause} (hx : cl.exs = [])
    (h : cl.vars.any (noGroundValues c) = true) : Coherent c cl cl := by
  intro vs σ τ ha _ _ _ _ _ _
  obtain ⟨s, hs, hempty⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨v, _, hv⟩ := (wellSortedAt_univ hx).mp ha.1 i _ (List.getElem?_eq_getElem hi)
  exact (noGroundValues_sound hempty v hv).elim

private def selfCheck (c : Semantics) (cl : Clause) : Bool :=
  resultFixed cl || instancesFixed cl ||
    (cl.exs.isEmpty && (c.clauseFixedL cl || cl.vars.any (noGroundValues c)))

/-- Agreement of the distinct clauses of one function, independently of self-coherence. -/
def agreementCheck (c : Semantics) (fn : Fn) : Bool :=
  (pairs fn.clauses).all (fun (a, b) => notCompeting a b || applicationsApart c a b) ||
    (fn.clauses.all (·.exs.isEmpty) && c.fnExclusiveIO (c.fns.map Fn.sig) fn)

/-- A sufficient check for single-valued function evaluation, including
undefined results. It uses uniqueness alone for existential results. -/
def fnDetCheck (c : Semantics) : Bool :=
  c.fns.all fun fn => fn.clauses.all (selfCheck c) && agreementCheck c fn

theorem checkedAgreement {c : Semantics} (hok : c.sortedOK = true) (hmc : MatchCtxO c)
    {fn : Fn} (hf : fn ∈ c.fns) (h : agreementCheck c fn = true) : ClausesAgree c fn := by
  obtain hd | hd := Bool.or_eq_true_iff.mp h
  · intro a b hp hprio
    obtain hn | apart := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hd (a,b) hp)
    · exact (notCompeting_iff.mp hn hprio).elim
    · exact ⟨fun _ _ _ ha hb => (applicationsApart_sound apart ha hb).elim,
        fun _ _ _ hb ha => (applicationsApart_sound apart ha hb).elim⟩
  · obtain ⟨hn, hi⟩ := Bool.and_eq_true_iff.mp hd
    have hx : ∀ cl ∈ fn.clauses, cl.exs = [] := fun cl hm => List.isEmpty_iff.mp (List.all_eq_true.mp hn cl hm)
    have hs := Semantics.sortedOK_sorted hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hs
    exact (fnExclusiveIO_sound hmc (hs.1.2 fn hf) hx
      (fun _ hm => Semantics.pats_noFnOvl hmc.ovlHyp (List.mem_append_left _ hf) hm) hi).agree hx

/-- Each pair of competing clauses is coherent. For one clause, `selfCheck`
covers its different matches. For distinct clauses, `agreementCheck` covers
the pair. Generated sort predicates satisfy the existing coherence lemmas. -/
theorem coherent_of_fnDetCheck {c : Semantics} (hc : c.coreOK = true) (check : fnDetCheck c = true) :
    CoherentAll c := by
  obtain ⟨hok, _, hha, _, hids⟩ := Semantics.coreOK_parts hc
  have hmc : MatchCtxO c := ⟨NamesApart.subsorts_trans_of hids hok, NamesApart.subsorts_irrefl_of hids hok,
    NamesApart.patHooks_of hha hids, Semantics.coreOK_ovls hc⟩
  intro f fn hl a ha b hb hprio
  have hf := (lookupFn_spec hl).1
  have hu := List.mem_append.mp hf
  have hag : ClausesAgree c fn := hu.elim
    (fun h => checkedAgreement hok hmc h (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check fn h)).2) sortPreds_agree
  by_cases heq : a = b
  · subst b
    obtain ⟨hpt, _, L, _, _, hrt, hens⟩ := Faithful.clause_ctxOccE hok hf ha
    have hpt' := Semantics.pats_nf hmc.ovlHyp hf ha hpt
    have hens' : reqOK (c.rhsCtx L) a.vars a.ens = true := by
      cases he : a.ens with
      | none => rfl
      | some t => simpa [reqOK, he] using hens t he
    rcases hu with hu | hp
    · have hs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check fn hu)).1 a ha
      simp only [selfCheck, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hs
      rcases hs with (h | h) | ⟨hx, h | h⟩
      · exact (resultFixed_sound h).1
      · exact instancesFixed_sound h
      · exact (clauseFixedL_sound hmc hpt' hrt hens' h hx).1
      · exact coherent_noGround hx h
    · exact (clauseFixed_sound hmc hpt' hrt hens' (sortPreds_fixed hp a ha) (Semantics.sortPreds_exs hp a ha)).1
  · rcases mem_pairs_of_ne ha hb heq with hp | hp
    · exact (hag _ _ hp hprio).1
    · apply (hag b a hp ?_).2
      exact hprio.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

/-- Soundness of the executable determinism check at every function and every
argument list of a core semantics. -/
theorem fnDet_of_check {c : Semantics} (hc : c.coreOK = true) (h : fnDetCheck c = true) : FnDet c :=
  fnDet_of_coherent (coherent_of_fnDetCheck hc h)

end KCore.Det
